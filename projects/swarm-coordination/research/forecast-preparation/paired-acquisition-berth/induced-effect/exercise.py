"""Identical passive paired data, different response to the preparation act."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
import sqlite3
from audit import *
from pilot import START,RESERVE0,RESERVE1,TARGET,D,DATA,reach

INDUCED=edge(RESERVE1,(1,4))

def source_after_preparation(bits,response,actual_pose):
    parts={e for e,b in zip(PANELS,bits) if b}
    if response and actual_pose==RESERVE1:
        parts.add(INDUCED)
    return parts,walls+tuple(panel(e) for e in sorted(parts))

def costly_utility():
    q=Q(3,4)
    risk=q/2; good=COST; bad=COST+Q(1,2)
    assert good<risk<bad
    endpoint=lambda prob:((1-prob)*(risk-good),prob*(bad-risk))
    assert endpoint(Q(1,4))==(Q(3,32),Q(3,32))
    for r in range(81):
        assert max(endpoint(Q(r,80)))>=Q(3,32)
    print("same identified ordinary failure 3/8; reserve-optimal in quiet law, ordinary-optimal in induced law")
    print("without the response test randomized minimax regret 3/32 at reserve probability 1/4")

class Owner:
    def __init__(self,db,response,enabled,exercise):
        self.db=db;self.mode=response;self.scope='calibration voucher' if exercise else 'old survey'
        db.executescript("CREATE TABLE positions(t PRIMARY KEY,i,j);"
                         "CREATE TABLE barriers(t PRIMARY KEY,new);"
                         "CREATE TABLE custody(scope PRIMARY KEY,carrier,value)")
        db.execute("INSERT INTO custody VALUES(?,'A',?)",(self.scope,DATA))
        if enabled:db.execute("INSERT INTO positions VALUES(0,?,?)",RESERVE0)
        db.commit()
    def step(self,r,bits):
        assert self.db.execute("SELECT i,j FROM positions ORDER BY t DESC LIMIT 1").fetchone()==RESERVE0
        p,s=source_after_preparation(bits,self.mode,RESERVE0)
        t=reach(RESERVE0,RESERVE1,p,s)
        assert len(t)==2 and t[-1]==RESERVE1
        a=self.db.execute("SELECT carrier,value FROM custody WHERE scope=?",(self.scope,)).fetchone()
        assert a==("A",DATA)
        assert r.send("0.125","A","B",DATA)==(1,1,DATA,1,1)
        self.db.execute("UPDATE custody SET carrier='B' WHERE scope=?",(self.scope,))
        self.db.execute("INSERT INTO positions VALUES(1,?,?)",t[-1])
        if self.mode:self.db.execute("INSERT INTO barriers VALUES(1,'adjacent service panel')")
        self.db.commit()
        return self.qualified(bits)
    def qualified(self,bits):
        xy0=self.db.execute("SELECT i,j FROM positions ORDER BY t DESC LIMIT 1").fetchone()
        changed=bool(self.db.execute("SELECT COUNT(*) FROM barriers").fetchone()[0])
        p,scene=source_after_preparation(bits,changed,xy0)
        assert (INDUCED in p)==changed
        return xy0,p,scene

def trial(bits,resp,reserve,exercise=False,clip=False):
    assert not exercise or reserve
    if not reserve:
        assert source_after_preparation(bits,False,None)==source_after_preparation(bits,True,None)
    # Discriminator is physics at the preparation cut, not a modeled
    # informative label passed into a dispatcher.
    r=Pipe()
    try:
        with TemporaryDirectory() as d,closing(sqlite3.connect(Path(d)/"layout.db")) as db:
            owner=Owner(db,resp,reserve,exercise)
            if reserve:
                cur,panels,scene=owner.step(r,bits)
                assert cur==RESERVE1
            else:panels,scene=source_after_preparation(bits,resp,None);cur=START
            if exercise:
                _,v=map(xy,INDUCED);u=xy(cur);mid=tuple((a+b)/2 for a,b in zip(u,v))
                measurement=ray(cur,mid,scene)[1]
                assert measurement in (None,panel(INDUCED)[0])
                # Existing calibration maintenance still completes.
                route=shortest(G[1],3,PANELS+(INDUCED,))
                assert len(route)-1==T and RESERVE1 not in route
                for i,z in enumerate(route):
                    if i:assert not block(route[i-1],z,scene,R)
                assert r.send("7.0625","Side","Base",b"DIAG")== (1,1,b"DIAG",4,4)
                assert r.send("7.125","A","Far",b"MAINT")==(1,1,b"MAINT",5,5)
                y=bytes((int(measurement is not None),))
                if clip:
                    assert r.send("7.1875","Private","Base",b"I")[2]==b"I"
                result=r.send("7.25","B","Base",y)
                assert result[:2]==(1,int(not clip))
                return result[2]
            d=distances(TARGET,panels);moves=d.get(cur)
            if moves is not None:
                r0=reach(cur,TARGET,panels,scene);assert len(r0)-1==moves
                if reserve and moves<=D:assert START not in r0
            assert r.send("16.125","Side","Surface2",b"DIAG")== (1,1,b"DIAG",4,4)
            paid=None
            if moves is not None and moves<=D:
                engine,value=db.execute("SELECT carrier,value FROM custody WHERE scope='old survey'").fetchone()
                assert engine==("B" if reserve else "A") and value==DATA
                paid=r.send("16.25",engine,"Surface2",DATA)[2]
            return moves,paid
    finally:r.close()

def main():
    assert mask(INDUCED)=={INDUCED}
    worlds=list(product(range(2),repeat=2))
    for b in worlds:
        assert trial(b,False,False)==trial(b,True,False)
        assert trial(b,False,True)==(15,DATA)
        d,v=trial(b,True,True)
        assert (d is None or d>D)==bool(b[0]) and (v is None)==bool(b[0])
        for resp,clip in product((False,True),repeat=2):
            assert trial(b,resp,True,True,clip)==(None if clip else bytes((resp,)))
    print("16 native paired deployment controls, 16 actual preparation-probe delivery cases")
    costly_utility()
if __name__=="__main__":main()
