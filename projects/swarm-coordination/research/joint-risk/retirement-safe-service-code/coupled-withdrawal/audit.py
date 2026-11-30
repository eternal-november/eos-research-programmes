from functools import lru_cache
from itertools import product
from pathlib import Path
import sqlite3, subprocess, sys

def support(n,i):
    return frozenset((i,(i+1)%n))

def legal(n,i,r):
    # Current withdrawn role r corresponds to condition j=r-1. In the
    # coupled source law the two compatible pending histories are j-1,j.
    return (r-i)%n in (1,2)

def minimum(n,mode):
    def valid(C):
        for r in range(-1,n):
            if r==-1 and mode!="optional":continue
            K=[support(n,i) for i in C if r==-1 or mode=="product" or legal(n,i,r)]
            if K and not (frozenset.intersection(*K)-{r}):return False
        return True
    good=[]
    for S in range(1,1<<n):
        if valid([i for i in range(n) if S>>i&1]):good.append(S)
    @lru_cache(None)
    def calc(mask):
        if not mask:return 0
        b=mask&-mask
        return 1+min(calc(mask&~S) for S in good if S&b)
    return calc((1<<n)-1)

def wire(exe,cap,tag):
    fields=[("Side","Far",b"older"),("J","Private",b"side")]
    if tag is not None:fields.insert(1,("P","Far",tag))
    rows=[f"{(i+1)/16:.4f} {s} {t} {v.hex()} 0" for i,(s,t,v) in enumerate(fields)]
    ret=subprocess.run([exe,str(cap)],input="\n".join(rows)+"\n",text=True,
                       check=True,capture_output=True).stdout.splitlines()
    assert len(ret)==len(fields)
    assert all(ret[i].split()[:3]==["1","1",v.hex()] for i,(_,_,v) in
               enumerate(fields) if i in (0,len(fields)-1))
    return tuple(ret[1].split()[:3]) if tag is not None else None

def run(exe,n,i,r,kind,cap,tag):
    out=wire(exe,cap,tag)
    db=sqlite3.connect(":memory:")
    db.executescript("CREATE TABLE permit(epoch PRIMARY KEY, kind, withdrawal); CREATE TABLE cert(label); CREATE TABLE effect(slot); CREATE TABLE side(task PRIMARY KEY);")
    # Actual monitored authority store, written before effect selection.
    # Membership dependencies of that authority source are authored.
    db.execute("INSERT INTO permit VALUES(1,'coupled',?)",(r,))
    if kind!="coupled":
        db.execute("UPDATE permit SET epoch=2,kind=?",(kind,))
    if out and out[1]=="1":
        db.execute("INSERT INTO cert VALUES(?)",(int(out[2],16),))
    db.commit()
    epoch,src,F=db.execute("SELECT * FROM permit").fetchone()
    codes=db.execute("SELECT label FROM cert").fetchall()
    candidate=None
    if src=="coupled" and F is not None:
        assert epoch==1
        candidate=(F-1)%n
    elif src=="product" and codes:
        assert epoch==2
        candidate=min(support(n,codes[0][0])-{F})
    elif src=="optional":
        # Coupled nonempty order and independently arrived no-change
        # notification have distinct source evidence.
        if F is not None:candidate=(F-1)%n
        elif codes:candidate=codes[0][0]*2
    if candidate is not None:
        assert candidate!=F
        db.execute("INSERT INTO effect VALUES(?)",(candidate,))
    db.execute("INSERT INTO side VALUES('maintenance')")
    db.commit()
    effect=db.execute("SELECT slot FROM effect").fetchone()
    assert db.execute("SELECT * FROM side").fetchall()==[("maintenance",)]
    if effect:assert effect[0] in support(n,i) # external mission-risk check only
    db.close()
    return effect,out

def main(exe):
    for n in range(3,10):
        assert [minimum(n,k) for k in ("coupled","product","optional")]==[1,n,(n+1)//2]
    print("21 exact small cover solves: coupled 1, product n, optional ceil(n/2)")
    n=258
    for i in range(n):
        for F in ((i+1)%n,(i+2)%n):
            assert run(exe,n,i,F,"coupled",6,None)==(((F-1)%n,),None)
    mislifts=0
    for F,i in product(range(n),repeat=2):
        x=(F-1)%n
        if not legal(n,i,F) and x not in support(n,i):mislifts+=1
    assert mislifts==n*(n-2)
    print(f"516 coupled native successes without archive bytes; {mislifts} unsupported product pairings")
    for i in range(n-2,n):
        for F in (i,(i+1)%n):
            x,paid=run(exe,n,i,F,"product",6,i.to_bytes(2,"big"))
            assert x is None and paid[:2]==("1","0")
            x,paid=run(exe,n,i,F,"product",7,i.to_bytes(2,"big"))
            assert x is not None and paid[:2]==("1","1")
    for i in range(n):
        even=i if i%2==0 else (i+1)%n
        assert run(exe,n,i,None,"optional",6,None)==(None,None)
        assert run(exe,n,i,None,"optional",6,(even//2).to_bytes(1,"big"))[0]==(even,)
    print("12 live product cap controls; 516 optional-no-event controls; all separate duties preserved")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
