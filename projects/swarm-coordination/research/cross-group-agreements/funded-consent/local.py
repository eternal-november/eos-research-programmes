"""Public lot, private reports and an effect-side reserved subsidy."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from fractions import Fraction as F
import sys,sqlite3,subprocess
from trade import terms
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

SCHEMA="""create table escrow(amount integer, held integer, rev integer);
create table bids(who text primary key, bid int);
create table receipt(id int primary key, buyer_charge int, seller_receipt int, subsidy int);"""

def owner(db,kind,k=0,held=0):
    with sqlite3.connect(db) as c:
        c.execute('begin immediate')
        if kind=='open':c.execute('insert into escrow values (?,?,1)',(k,held))
        elif kind=='withdraw':c.execute('update escrow set amount=0,rev=rev+1 where held=0')
        elif kind in ('seller','buyer'):c.execute('insert into bids values (?,?)',(kind,k))
        else:raise AssertionError(kind)

def run(c,v,K,coin,late=False,held=True,wire=True,mode='lottery'):
    radio=Radio(8)
    p=subprocess.Popen([HERE/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    calls=[]
    def physical(x):
        print(x,file=p.stdin,flush=True);calls.append(x);return p.stdout.readline().strip()
    def net(t,a,b,data,lost=False):
        return radio.send(t,a,b,data,lost)[2]
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'e'
            with sqlite3.connect(db) as q:q.executescript(SCHEMA)
            spec=[sys.executable,'-B',__file__,'--owner',str(db)]
            def src(*a):subprocess.run(spec+list(map(str,a)),check=True)
            assert physical('o')=='old'
            assert net('.08','A','Far',b'OLD')==b'OLD'
            src('open',int(4*K),int(held))
            # The economic controller is fixed before bids/coin. Observable
            # message is a status report, not the encumbrance itself.
            with sqlite3.connect(db) as q:public,rev=q.execute('select amount,rev from escrow').fetchone()
            assert public==4*K and rev==1
            assert (net('.1','P','B',bytes([public]),not wire) is not None)==wire
            src('buyer',v);src('seller',c)
            assert net('.15','C','B',bytes([c]))==bytes([c])
            assert net('.20','A','B',bytes([v]))==bytes([v])
            if late and c==0 and v==3:src('withdraw')
            with sqlite3.connect(db) as q:
                q.execute('begin immediate')
                now,e,r=q.execute('select amount,held,rev from escrow').fetchone()
                bids=dict(q.execute('select who,bid from bids'))
                tt=terms(bids['seller'],bids['buyer'],F(public,4),coin,mode)
                if tt is None:res='pass';settled=None
                else:
                    b,s=(int(4*w) for w in tt);delta=s-b
                    if delta>now or (delta and r!=rev):
                        res='owed';settled=None
                    else:
                        assert physical('p')=='prepared'
                        assert physical('c')=='c'
                        q.execute('update escrow set amount=amount-?',(delta,))
                        q.execute('insert into receipt values (1,?,?,?)',(b,s,delta))
                        res='complete';settled=tt
            with sqlite3.connect(db) as q:
                got=q.execute('select buyer_charge,seller_receipt,subsidy from receipt').fetchone()
                available,=q.execute('select amount from escrow').fetchone()
            if settled:
                assert got==tuple(int(4*x) for x in (*settled,settled[1]-settled[0]))
                assert available==now-got[2] and calls==['o','p','c']
            else:assert got is None and calls==['o'] and available==now
            assert net('.45','Side','B',b'G')==b'G'
            return res,settled
    finally:
        p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close();radio.close()

def main():
    totals=[]
    for K in (F(0),F(1,2),F(1)):
        wins=0;delta=F(0)
        for c,v,coin in product((0,2),(1,3),range(8)):
            res,tt=run(c,v,K,coin,late=True,held=True,wire=bool(coin%2))
            assert tt==terms(c,v,K,coin)
            wins+=res=='complete'
            if tt:delta+=tt[1]-tt[0]
        assert wins==8*(5+K)/2 and delta==8*K
        totals.append(wins)
    a=sum(run(c,v,F(0),coin,mode='posted')[0]=='complete'
           for c,v,coin in product((0,2),(1,3),range(8)))
    assert a==16
    # After reports, an unlocked sponsor can withdraw precisely in the
    # central branch. True high buyer gains from reporting the low type.
    truthful=run(0,3,F(1),0,late=True,held=False,wire=True)
    false=run(0,1,F(1),0,late=True,held=False,wire=True)
    assert truthful==('owed',None) and false==('complete',(F(1),F(1)))
    assert 3-false[1][0]==2
    print(130,'pinned warehouse/radio runs including two incentive witnesses: the balanced posted offer serves',a,'of 32')
    print('Locked lottery completes',*totals,'of 32; independent old service survives')
    print('A report-dependent unlocked withdrawal gives a high buyer a two-unit incentive to under-report')
if __name__=='__main__':
    if '--owner' in sys.argv:owner(sys.argv[2],sys.argv[3],*map(int,sys.argv[4:]))
    else:main()
