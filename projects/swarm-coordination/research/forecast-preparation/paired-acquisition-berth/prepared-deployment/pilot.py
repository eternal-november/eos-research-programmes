"""Dependent actual-source check of the forecast's formerly authored payoff."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from audit import *
import sqlite3

START=(0,2)
RESERVE0=(1,2)
RESERVE1=(1,3)
TARGET=(6,3)
D=15
DATA=b"S"

def reach(a,b,remove,scene):
    ds=distances(b,remove)
    trail=[a]
    while a!=b:
        t=min(v for v in base[a] if edge(a,v) not in remove and ds.get(v,999)==ds[a]-1)
        assert not block(a,t,scene,R)
        trail.append(t);a=t
    return tuple(trail)

def trial(bits,reserve,erased=False):
    panels={e for e,b in zip(PANELS,bits) if b}
    scene=walls+tuple(panel(e) for e in sorted(panels))
    # B starts adjacent to A before release, receives existing task @ .125
    # and takes one real certified positioning drive before deadline clock.
    radio=Pipe()
    try:
        with TemporaryDirectory() as tmp,closing(sqlite3.connect(Path(tmp)/"scope.db")) as c:
            c.executescript("CREATE TABLE owner(occ PRIMARY KEY,epoch,carrier,data);")
            c.execute("INSERT INTO owner VALUES('named old survey',1,'A',?)",(DATA,));c.commit()
            cut=START; prep=0
            if reserve:
                assert not block(START,RESERVE0,walls,Q(0))
                j=radio.send("0.125","A","B",DATA)
                assert j==(1,1,DATA,1,1)
                if not erased:
                    c.execute("UPDATE owner SET epoch=2,carrier='B' WHERE occ='named old survey'")
                    c.commit()
                tr=reach(RESERVE0,RESERVE1,set(PANELS),walls+tuple(map(panel,PANELS)))
                cut=tr[-1];prep=len(tr)-1;assert prep==1
            owner=c.execute("SELECT epoch,carrier,data FROM owner WHERE occ='named old survey'").fetchone()
            permitted=owner==(2,"B",DATA) if reserve else owner==(1,"A",DATA)
            road=reach(cut,TARGET,panels,scene);need=len(road)-1
            if reserve:
                # A is parked at START throughout B's drive. The lattice
                # is 2.5 m wide, so any avoiding cardinal edge stays at
                # least 2.5 m from that center (both radii = .29).
                assert START not in road and START not in tr
            assert need==distances(TARGET,panels)[cut]
            assert radio.send("16.125","Side","Surface2",b"DIAG")== (1,1,b"DIAG",4,4)
            result=None
            if permitted and need<=D:
                result=radio.send("16.25",owner[1],"Surface2",DATA)[2]
                assert result==DATA
            assert (result is not None)==(not erased and (reserve or bits!=(1,1)))
            return need,prep,result
    finally:radio.close()

def main():
    for bits,reserve in product(product(range(2),repeat=2),(False,True)):
        d,p,o=trial(bits,reserve)
        print(bits,reserve,"deadline drives",d,"prep",p,"settled",int(o is not None))
    assert trial((1,1),True,True)[-1] is None
    print("timely scope required; reaching the goal with a copied byte is not authority")
if __name__=="__main__":main()
