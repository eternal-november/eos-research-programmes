"""Compose two precommitted subsidized lots without pooling private identity."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess,sys
from trade import terms
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio
T=((0,1),(0,3),(2,1),(2,3))
CENTER=(0,3)
def table(truthful_or_reported,coin,budget,exclusive):
    sums=tuple(truthful_or_reported)
    if exclusive and sums.count(CENTER)>1:return (None,None)
    K=F(1) if exclusive else F(budget,2)
    r=tuple(terms(c,v,K,k) for (c,v),k in zip(sums,coin))
    assert sum(y-x for tt in r if tt is not None for x,y in [tt])<=budget
    return r
def utility(t,my,side):
    if not t:return F(0)
    return (t[1]-my) if side==0 else (my-t[0])
def check():
    n=0
    for e,b in [(1,1),(0,1),(0,2)]:
        for truth in product(T,repeat=2):
            if e and truth.count(CENTER)>1:continue
            for lot,side in product(range(2),repeat=2):
                alter=list(truth);this=list(truth[lot])
                this[side]=(2 if side==0 else 4)-this[side];alter[lot]=tuple(this)
                def total(prof):
                    return sum(utility(table(prof,coins,b,e)[lot],truth[lot][side],side)
                               for coins in product(range(8),repeat=2))
                assert total(truth)>=total(alter);n+=1
    # Uniform marginals, never both central, via known cross-lot cohort.
    def gain(profiles,B,excl):
        return sum(sum((z[1]-z[0]) for t,z in zip(table(prof,coins,B,excl),prof) if t)
                   for prof in profiles for coins in product(range(8),repeat=2))/(F(len(profiles))*64)
    assert gain([(T[i],T[(i+1)%4]) for i in range(4)],1,True)==F(5,2)
    assert gain(list(product(T,repeat=2)),1,False)==F(19,8)
    print(n,'unilateral deviations checked against the full pre-effect report gate')
    print('One escrow unit permits 5/2 composed gains with source-qualified exclusion, 19/8 on the full product')

def live(profile,budget,exclusive):
    radio=Radio(8)
    pp=[subprocess.Popen([HERE/'berth'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) for _ in range(2)]
    def op(i,a):
        print(a,file=pp[i].stdin,flush=True);return pp[i].stdout.readline().strip()
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'book'
            with sqlite3.connect(db) as c:
                c.executescript('create table bank(q int);create table reports(k int,byte int);create table settled(lot int, debit int);')
                c.execute('insert into bank values (?)',(budget*4,))
            assert op(0,'o')=='old'
            assert radio.send('.0625','Side','B',b'G')[:3]==(1,1,b'G')
            for i,(lot,sender) in enumerate(zip(profile,('A','C'))):
                for j,bid in enumerate(lot):
                    t=f'{(i*2+j+2)/16:.4f}'
                    data=radio.send(t,sender,'B',bytes([bid]))[2];assert data==bytes([bid])
                    with sqlite3.connect(db) as c:c.execute('insert into reports values (?,?)',(2*i+j,data[0]))
            with sqlite3.connect(db) as c:
                c.execute('begin immediate')
                got=[v for _,v in c.execute('select k,byte from reports order by k')]
                named=(tuple(got[:2]),tuple(got[2:]));assert len(got)==4 and named==profile
                selection=table(named,(0,0),budget,exclusive)
                holds=tuple(0 if t is None else int(4*(t[1]-t[0])) for t in selection)
                bank,=c.execute('select q from bank').fetchone()
                assert sum(holds)<=bank
                # Reserve the whole current joint offer before calling the
                # physically separate execution ports.
                c.execute('update bank set q=q-?',(sum(holds),))
                for i,t in enumerate(selection):
                    if t:
                        assert op(i,'p')=='prepared' and op(i,'c')=='c'
                        c.execute('insert into settled values (?,?)',(i,holds[i]))
            with sqlite3.connect(db) as c:
                assert c.execute('select q from bank').fetchone()==(4*budget-sum(holds),)
                assert len(c.execute('select lot from settled').fetchall())==sum(t is not None for t in selection)
            return sum(t is not None for t in selection)
    finally:
        for p in pp:p.stdin.close();assert p.wait(timeout=5)==0;p.stdout.close()
        radio.close()

def main():
    check()
    for e,b,p in product(range(2),(1,2),product(T,repeat=2)):
        if e and b==2:continue
        n=live(p,b,e)
        assert n==sum(t is not None for t in table(p,(0,0),b,e))
    assert live((CENTER,CENTER),1,True)==0
    assert live((CENTER,CENTER),1,False)==2
    print('50 native joint-report scenarios; prohibited overlapping reports never spend the one-unit exclusive reserve')
if __name__=='__main__':main()
