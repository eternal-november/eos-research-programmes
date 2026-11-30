"""Source-qualified round trip around an actual late panel in a published maze."""
from itertools import product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import sqlite3,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio
from world import *

HERE=Path(__file__).resolve().parent
A=(0,0); B=(1,7)
PANEL=((0,0),(0,1))
BAD=mask(PANEL)
CONTACT=tuple(p for p in nodes if p!=B and not block(p,B,walls,Q(0))
              and sum((a-b)**2 for a,b in zip(xy(p),xy(B)))<=25)
assert BAD=={PANEL}

def moves(p,removed):
    # The receiver is physically occupied and not a carry-through vertex.
    return tuple(q for q in base[p] if q!=B and edge(p,q) not in removed)

def reachable(p,T,removed):
    s={p}
    for _ in range(T):s|={q for a in tuple(s) for q in moves(a,removed)}
    return s

def shortest(goal,removed):
    out={goal:0};q=deque(out)
    while q:
        p=q.popleft()
        for a in moves(p,removed):
            if a not in out:out[a]=out[p]+1;q.append(a)
    return out

def path(p,q,removed):
    d=shortest(q,removed);ans=[p]
    while ans[-1]!=q:
        nxt=min(v for v in moves(ans[-1],removed) if d.get(v)==d[ans[-1]]-1)
        assert edge(ans[-1],nxt) in E and edge(ans[-1],nxt) not in removed
        ans.append(nxt)
    return ans

def decide(report,hold,modes,direct=False):
    if direct:
        possibilities=[]
        for out in range(report):
            for p in sorted(reachable(A,out,()) & set(CONTACT)):
                for back in range(hold-out):
                    if all(A in reachable(p,back,x) for x in modes):
                        possibilities.append((out+1+back,out,p));break
        return min(possibilities,default=None)
    out=shortest(A,())
    tails=[shortest(A,x) for x in modes]
    return min(((out[p]+1+max(t[p] for t in tails),out[p],p)
                for p in CONTACT if p in out and all(p in t for t in tails)
                and out[p]+1<=report and out[p]+1+max(t[p] for t in tails)<=hold),
                default=None)

def depart(db,installed):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select count(*) from custodied").fetchone()[0]==1
        c.execute("update scope set panel=?,generation=generation+1",(int(installed),))

def trial(report,hold,provide,panel_at_return,direct):
    r=Radio(6)
    with TemporaryDirectory() as t:
        db=Path(t)/"site"
        with sqlite3.connect(db) as c:
            c.executescript("create table scope(panel int,generation int); insert into scope values(0,0);"
                            "create table custodied(id text primary key);")
        try:
            assert r.send(".125","A","J",b"Q")[:3]==(1,1,b"Q")
            s=r.send(".25","Private","J",b"S",not provide)[2]
            decision=decide(report,hold,(frozenset(),BAD),direct) if s==b"S" else None
            seq=[];full=0
            if decision:
                high,t1,site=decision
                seq=path(A,site,frozenset())
                assert len(seq)-1==t1 and not block(seq[-1],B,walls,Q(0))
                assert r.send(str(t1+.5),"J","B",b"Q")[:3]==(1,1,b"Q")
                with sqlite3.connect(db) as c:c.execute("insert into custodied values ('Q')")
                assert r.send(str(t1+1.5),"B","J",b"K")[:3]==(1,1,b"K")
                check_output([sys.executable,"-B",str(HERE/"transfer.py"),str(db),str(int(panel_at_return))])
                with sqlite3.connect(db) as c:installed,g=c.execute("select * from scope").fetchone()
                assert g==1
                back=path(site,A,BAD if installed else frozenset())
                scene=walls+((panel(PANEL),) if installed else ())
                assert all(not block(a,b,scene,R) for a,b in zip(back,back[1:]))
                seq+=back[1:];full=len(seq)
                assert full<=high<=hold and seq[-1]==A
            assert r.send("36.5","Side","Far",b"G")[:3]==(1,1,b"G")
            return decision,full,tuple(seq),tuple(r.tape)
        finally:r.close()

def main():
    out=shortest(A,());post=shortest(A,BAD)
    t=[(out[x],post[x],x) for x in CONTACT]
    assert sorted(t)==[(13,21,(0,7)),(14,18,(3,7)),(15,19,(2,7))]
    n=0
    for d,e,s,p in product((14,15),(32,33),(0,1),(0,1)):
        q=trial(d,e,s,p,False)
        assert q==trial(d,e,s,p,True)
        assert bool(q[0])==bool(d==15 and e==33 and s)
        if q[0]:assert q[0]==(33,14,(3,7))
        n+=2
    print(n,"native report/custody controls with exact public SDF sweeps")
    print("earliest contact 13, forced return 21; better contact 14, return 18, plus one receipt cut")
    print("same frozen source envelope: independent time-expanded direct matches")
if __name__=="__main__":
    if len(sys.argv)>1:depart(sys.argv[1],bool(int(sys.argv[2])))
    else:main()
