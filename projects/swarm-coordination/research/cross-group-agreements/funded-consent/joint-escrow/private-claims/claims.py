"""Functional custody of private bids with an exact eligibility-only interface."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,sqlite3,subprocess
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio
from trade import terms
T=((0,1),(0,3),(2,1),(2,3))
CENTER=(0,3)
def token(a,e=1):return bytes([e*8+a])
def flag(t):return int(t==CENTER)
def direct(values):return len(values)==2 and values.count(CENTER)<2
def select(msg):
    return len(msg)==2 and all(x in (token(0),token(1)) for x in msg) and msg.count(token(1))<2

def one_lot(report,side,true,mode,coin):
    z=terms(*report,F(mode),coin)
    return 0 if z is None else z[1]-true if side==0 else true-z[0]

def compare():
    n=0
    for truth,nondelivery,outgoing in product(product(T,repeat=2),product(range(2),repeat=2),product(range(2),repeat=2)):
        f=tuple(flag(t) for t in truth)
        if sum(f)>1:continue
        for who,side in product(range(2),repeat=2):
            vv=truth[who][side];p=list(truth[who]);p[side]=(2 if side==0 else 4)-p[side]
            dev=list(truth);dev[who]=tuple(p)
            def pay(z):
                g=select([token(flag(t)) for t,off in zip(z,nondelivery) if not off])
                if not g or outgoing[who]:return 0
                return sum(one_lot(z[who],side,vv,1,c) for c in range(8))
            assert pay(truth)>=pay(dev);n+=1
    assert all(select([token(flag(t)) for t in p])==direct(list(p)) for p in product(T,repeat=2))
    print(n,'truthfulness checks over fixed exogenous input and output loss masks')
    print('The two compiled flags give exactly the same complete decision as both full bid pairs')

def holder(db):
    # In the model only the local authority loads the old pair. The
    # scheduler receives the compiled claim, never the two raw values.
    with sqlite3.connect(db) as c:
        x=c.execute('select cost,val from private').fetchone()
    print(flag(x))

def live(profile,lost,return_lost,old_report_only=False):
    radio=Radio(3)
    pp=[subprocess.Popen([HERE/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) for _ in range(2)]
    def op(i,a):
        print(a,file=pp[i].stdin,flush=True);return pp[i].stdout.readline().strip()
    try:
        with TemporaryDirectory() as td:
            W=Path(td);private=[W/f'site{i}' for i in range(2)];bank=W/'bank'
            for f,t in zip(private,profile):
                with sqlite3.connect(f) as c:
                    c.execute('create table private(cost int,val int)');c.execute('insert into private values (?,?)',t)
            with sqlite3.connect(bank) as c:
                c.executescript('create table reserve(q int);insert into reserve values(4);create table receipts(site int, debit int);')
            assert op(0,'o')=='old'
            assert radio.send('.0625','Side','B',b'G')[:3]==(1,1,b'G')
            values=[]
            for t,n,private_db,drop in zip(('.125','.250'),('A','C'),private,lost):
                raw=subprocess.check_output([sys.executable,'-B',__file__,'--holder',str(private_db)],text=True)
                z=radio.send(t,n,'B',token(int(raw)),bool(drop))[2]
                if z is not None:values.append(z)
            assert radio.rx_local('B')==3-sum(lost)
            gate=select(values)
            assert gate==((not any(lost)) and direct(list(profile)))
            calls=[]
            for i,(t,j,private_db,flagdown) in enumerate(zip(('.375','.5'),('A','C'),private,return_lost)):
                grant=radio.send(t,'B',j,token(int(gate)),bool(flagdown))[2]
                with sqlite3.connect(private_db) as c:local=c.execute('select cost,val from private').fetchone()
                reward=terms(*local,F(1),0)
                # This deliberately weakened fallback allows a low-cost
                # disclosed branch on silence but blocks a sponsored one.
                # It is tested only as an incentive negative control.
                bypass=old_report_only and local!=CENTER and grant!=token(1)
                if reward is not None and (grant==token(1) or bypass):
                    with sqlite3.connect(bank) as c:
                        c.execute('begin immediate')
                        q,=c.execute('select q from reserve').fetchone()
                        d=int(4*(reward[1]-reward[0]));assert d<=q
                        assert op(i,'p')=='prepared' and op(i,'c')=='c'
                        c.execute('update reserve set q=?',(q-d,))
                        c.execute('insert into receipts values (?,?)',(i,d))
                    calls.append(i)
            if not old_report_only:
                target=[i for i,(v,h) in enumerate(zip(profile,return_lost)) if gate and not h and terms(*v,F(1),0) is not None]
                assert calls==target
            return tuple(calls)
    finally:
        for p in pp:p.stdin.close();assert p.wait(timeout=4)==0;p.stdout.close()
        radio.close()

def main():
    compare()
    n=0
    for p,l,d in product(product(T,repeat=2),product(range(2),repeat=2),[(0,0),(0,1),(1,0)]):
        live(p,l,d);n+=1
    t=(CENTER,(0,1));s=((0,1),(0,1))
    assert 0 not in live(t,(0,1),(0,0),True)
    assert 0 in live(s,(0,1),(0,0),True)
    print(n,'native split-port schedules; the old physical diagnostic survives each')
    print('Selective local success on silence gives a high bidder a reason to under-report')
if __name__=='__main__':
    if '--holder' in sys.argv:holder(sys.argv[-1])
    else:main()
