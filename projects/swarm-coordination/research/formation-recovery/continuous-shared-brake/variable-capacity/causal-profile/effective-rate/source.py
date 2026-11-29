"""Authored continuous plant effect authority, separate from its requester."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from itertools import product
import sqlite3,sys,json


W=((1,0,1),(0,1,1))
def setup(db):
    db.executescript("""
    CREATE TABLE state (cut INTEGER, v1, v2, gap, epoch INTEGER, owner TEXT, cap INTEGER);
    INSERT INTO state VALUES (0,'1','1','0',0,'none',0);
    CREATE TABLE outcomes (cut INTEGER PRIMARY KEY, epoch INTEGER, owner TEXT,
                           applied TEXT, replay TEXT);

    """)
def install(db,t,cap,owner):
    assert db.execute('select cut from state').fetchone()==(t,)
    db.execute('update state set epoch=?,owner=?,cap=?',(t+1,owner,cap))
    db.commit()

def apply(db,t,epoch,actor,mode,requested):
    db.execute('begin immediate')
    cut,l,r,g,term,owner,cap=db.execute('select * from state').fetchone()
    assert cut==t
    l,r,g=map(F,(l,r,g))
    accepted=(epoch,actor)==(term,owner)
    if mode=="shared_local":
        # Only this held authority sees both physical balances and the live cap.
        assert requested is None
        amount=min(F(cap),2*l,2*r) if accepted else F(0)
    else:
        assert mode=="exact_remote" and requested is not None
        amount=F(requested) if accepted else F(0)
        assert 0<=amount<=cap and amount<=2*l and amount<=2*r
    after=[l-amount/2,r-amount/2,g+r-l]
    # Constant equal per-body rate over the unit interval; equal initial
    # velocities make the gap constant throughout the interval.
    assert l==r
    # A requested-but-denied source cut elapses without driving either brake.
    db.execute('update state set cut=?,v1=?,v2=?,gap=?',(t+1,*map(str,after)))
    db.execute('insert into outcomes values (?,?,?,?,?)',
               (t,term,actor,str(amount),json.dumps(list(map(str,after)))))
    db.commit()
    return after,amount

def trial(path,w,mode):
    path=Path(path)
    with closing(sqlite3.connect(path.with_name("separate.db"),isolation_level=None)) as y:
        y.execute("create table duty(name text primary key, settled_at integer)")
        y.execute("insert into duty values ('old-diagnostic',0)")
        assert y.execute("select * from duty").fetchall()==[('old-diagnostic',0)]
    with closing(sqlite3.connect(path,isolation_level=None)) as x:
        setup(x)
        history=()
        remaining=F(2)
        applied=[]
        repl=[]
        for t,c in enumerate(w):
            actor="remote" if mode=="remote" else "local"
            effective="spare" if mode=="retired" and t==2 else actor
            install(x,t,c,effective)
            # The requester only gets previous-cut capacity reports. The
            # controller does not receive the actual rate for this cut.
            live_floor=min(v[t] for v in W if v[:t]==history)
            saved_request=min(F(live_floor),remaining) if mode=="remote" else None
            st,n=apply(x,t,t+1,actor,
                       "exact_remote" if mode=="remote" else "shared_local",saved_request)
            applied.append(n)
            remaining-=n
            repl.append(st)
            history=(*history,c)
        assert all(s[0]==s[1]>=0 and s[2]==0 for s in repl)
        assert x.execute('select count(*) from outcomes').fetchone()==(3,)
        return list(map(str,applied)),remaining==0

def main():
    seen=0
    for w,mode in product(W,("remote","local","retired")):
        with TemporaryDirectory() as d:
            args=[sys.executable,"-B",__file__,"child",str(Path(d)/"actuator.db"),"".join(map(str,w)),mode]
            from subprocess import check_output
            observed=json.loads(check_output(args,text=True))
        assert observed[1]==(mode=="local" or mode=="remote" and w==W[1])
        print("capacity","".join(map(str,w)),mode,"actual use",observed[0],"stop",int(observed[1]),"side done")
        seen+=1
    print(seen,'source effect processes with independently recorded outcomes')
if __name__=="__main__":
    if len(sys.argv)>1:
        _,_,path,bits,mode=sys.argv
        print(json.dumps(trial(path,tuple(map(int,bits)),mode)))
    else:
        main()
