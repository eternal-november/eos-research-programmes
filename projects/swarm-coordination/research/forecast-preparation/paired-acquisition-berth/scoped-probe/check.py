"""Production-scoped response cannot be inferred from voucher rehearsal."""
from fractions import Fraction as Q
from contextlib import closing
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
import sqlite3
from exercise import *

CSTART=(1,4)
BSTAGE=(2,2)
SCOPE="production old survey"

def trial(b,latent,arm):
    assert b!=(1,1) # prequalified test plant, ordinary completes in band
    reserve=arm!="plain";probe=arm in ("live","protected")
    protect=arm=="protected"
    removed={e for e,c in zip(PANELS,b) if c}
    scene=walls+tuple(panel(e) for e in sorted(removed))
    r=Pipe()
    try:
        with TemporaryDirectory() as root,closing(sqlite3.connect(Path(root)/"task.db")) as db:
            db.executescript("CREATE TABLE write_authority(epoch PRIMARY KEY,scope,who);"
                             "CREATE TABLE copy_at(who PRIMARY KEY,scope,body);")
            db.execute("INSERT INTO write_authority VALUES (0,?,'A')",(SCOPE,));db.commit()
            # Supplementary task carrier goes first, using a separate
            # offered copy and an actual route before the test act.
            if protect:
                assert not block(START,RESERVE0,scene,Q(0))
                a=r.send("0.0625","A","C",DATA)
                assert a==(1,1,DATA,1,1)
                db.execute("INSERT INTO copy_at VALUES ('C',?,?)",(SCOPE,a[2]))
                c=reach(RESERVE0,CSTART,removed,scene)
                assert c==(RESERVE0,RESERVE1,CSTART) and START not in c and BSTAGE not in c
            current=START
            meas=None
            if reserve:
                inbound=reach(BSTAGE,RESERVE0,removed,scene)
                assert inbound==(BSTAGE,RESERVE0)
                a=r.send("0.125","A","B",DATA)
                # Prior copy also charges the original sender.
                assert a==(1,1,DATA,1+int(protect),1)
                q=SCOPE if probe else "rehearsal voucher"
                db.execute("INSERT INTO copy_at VALUES ('B',?,?)",(q,a[2]))
                if probe:db.execute("INSERT INTO write_authority VALUES(1,?,'B')",(q,))
                t=reach(RESERVE0,RESERVE1,removed,scene)
                assert t==(RESERVE0,RESERVE1) and CSTART not in t
                # Trigger uses the actual new pose and source class, not
                # a caller-supplied inference or general radio identity.
                new=probe and latent and b[0]==1 and t[-1]==RESERVE1
                if new:
                    assert mask(INDUCED)=={INDUCED}
                    removed.add(INDUCED)
                    scene=walls+tuple(panel(e) for e in sorted(removed))
                p0,p1=map(xy,INDUCED)
                aim=tuple((a+b)/2 for a,b in zip(p0,p1))
                hit=ray(t[-1],aim,scene)[1]
                assert hit in (None,panel(INDUCED)[0])
                y=bytes((int(hit is not None),))
                assert r.send("7.0625","Side","Base",b"DIAG")==(1,1,b"DIAG",4,4)
                meas=r.send("7.25","B","Base",y)[2]
                assert meas==y
                if probe:current=RESERVE1
                if protect:
                    assert db.execute("SELECT scope,body FROM copy_at WHERE who='C'").fetchone()==(SCOPE,DATA)
                    # C already holds the exact bytes before the probe;
                    # exclusive future send authority is actually moved
                    # after the test, not inferred from possession.
                    db.execute("INSERT INTO write_authority VALUES(2,?,'C')",(SCOPE,))
                    current=CSTART
            else:
                assert r.send("7.0625","Side","Base",b"DIAG")==(1,1,b"DIAG",4,4)
            db.commit()
            who,=db.execute("SELECT who FROM write_authority ORDER BY epoch DESC LIMIT 1").fetchone()
            d=distances(TARGET,removed)[current]
            if d<=D:
                path=reach(current,TARGET,removed,scene)
                if reserve:assert set(path).isdisjoint({z for z in (START,RESERVE1,CSTART)
                                                       if z!=current and (z in (START,RESERVE1) or protect)})
                assert r.send("16.25",who,"Surface2",DATA)[2]==DATA
            return meas,d,d<=D
    finally:r.close()

def main():
    for b in ((0,0),(0,1),(1,0)):
        x={arm:tuple(trial(b,u,arm) for u in (0,1)) for arm in ("plain","voucher","live","protected")}
        assert x["plain"][0]==x["plain"][1] and x["plain"][0][-1]
        assert x["voucher"][0]==x["voucher"][1]==(b"\x00",15,True)
        if b[0]:
            assert x["live"]==((b"\x00",15,True),(b"\x01",17,False))
            assert x["protected"]==((b"\x00",14,True),(b"\x01",14,True))
        else:
            assert x["live"]==((b"\x00",15,True),)*2 and x["protected"]==((b"\x00",14,True),)*2
        print(b,x)
    print("24 native controls; voucher or safe branch cannot identify the source; protected exact production exercise can")
if __name__=="__main__":main()
