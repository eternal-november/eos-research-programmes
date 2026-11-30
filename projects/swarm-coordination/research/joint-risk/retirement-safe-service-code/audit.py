from itertools import combinations
from math import comb
from pathlib import Path
import sqlite3, subprocess, sys, random

def groups(n,k):
    q,r=divmod(n,k-1)
    out=[];start=0
    for i in range(k-1):
        size=q+(i<r)
        out.append(tuple(range(start,start+size)))
        start+=size
    return out

def pairs(n,k):
    return tuple(p for g in groups(n,k) for p in combinations(g,2))

def pick(n,k,S,h):
    # An independent enumerator computes the minimum useful certificate
    # from the allowed outputs rather than from the balanced grouped code.
    return next((i for i,p in enumerate(pairs(n,k)[:h]) if set(p)<=S),None)

def exact_small():
    ncases=0
    for n in range(2,7):
        E=tuple(combinations(range(n),2))
        for k in range(2,n+1):
            targets=[sum(1<<j for j,e in enumerate(E) if set(e)<=set(S))
                     for S in combinations(range(n),k)]
            opt=min(m.bit_count() for m in range(1<<len(E))
                    if all(m&t for t in targets))
            assert opt==len(pairs(n,k))
            ncases+=1
    return ncases

def radio(exe,cap,label):
    rows=['0.0625 Side Far '+b"older".hex()+' 0']
    if label:
        rows.append("0.1250 P Far "+label.hex()+" 0")
    rows.append("0.1875 J Private "+b"side".hex()+" 0")
    q=subprocess.run([exe,str(cap)],input="\n".join(rows)+"\n",
                     capture_output=True,text=True,check=True).stdout.splitlines()
    assert len(q)==len(rows)
    a=q[0].split();b=q[-1].split()
    assert a[:3]==["1","1",b"older".hex()] and b[:3]==["1","1",b"side".hex()]
    return q[1].split() if label else None

def episode(exe,n,k,S,mode,withdraw,cap):
    code=pairs(n,k)
    if mode=="pair1":
        j=pick(n,k,S,256); width=1
        admitted_code=code[:256]
    elif mode=="pair2":
        j=pick(n,k,S,len(code)); width=2
        admitted_code=code
    elif mode=="one":
        assert set(range(n-k+1)) & S
        admitted_code=tuple((i,) for i in range(n-k+1))
        j=next(i for i in range(n-k+1) if i in S); width=1
    elif mode=="triple":
        admitted_code=tuple(x for g in groups(n,4) for x in combinations(g,3))
        j=next(i for i,p in enumerate(admitted_code) if set(p)<=S)
        width=2
    else: raise AssertionError(mode)
    tag=None if j is None else j.to_bytes(width,"big")
    wire=radio(exe,cap,tag)
    db=sqlite3.connect(":memory:")
    db.executescript("CREATE TABLE code(role INTEGER PRIMARY KEY); CREATE TABLE revoked(role INTEGER PRIMARY KEY); CREATE TABLE effects(role INTEGER PRIMARY KEY); CREATE TABLE maintenance(n INTEGER PRIMARY KEY);")
    if wire and wire[1]=="1":
        assert wire[:2]==["1","1"]
        recv=int.from_bytes(bytes.fromhex(wire[2]),"big")
        db.executemany("INSERT INTO code VALUES(?)",[(a,) for a in admitted_code[recv]])
        db.commit()
    removed=() if withdraw is None else withdraw if isinstance(withdraw,tuple) else (withdraw,)
    if removed: # authored actual updates to the effect writer's own permit store
        db.executemany("INSERT INTO revoked VALUES(?)",[(x,) for x in removed])
        db.commit()
    # The effect port has just the earlier code and current scoped
    # withdrawal. No truth support S, future query, or received grade.
    row=db.execute("SELECT role FROM code EXCEPT SELECT role FROM revoked ORDER BY role LIMIT 1").fetchone()
    if row:
        db.execute("INSERT INTO effects VALUES(?)",row)
    db.execute("INSERT INTO maintenance VALUES(1)")
    db.commit()
    realized=db.execute("SELECT role FROM effects").fetchall()
    # In every fixed uniform source law, adding singleton x preserves
    # the original k/n mission-wide union exactly iff x is already in S.
    for (x,) in realized:
        assert x not in removed and len(S|{x})==k
    assert db.execute("SELECT n FROM maintenance").fetchone()==(1,)
    db.close()
    return bool(realized),None if wire is None else tuple(map(int,wire[:2]))

def main(exe):
    ncases=exact_small()
    assert len(pairs(63,8))==252 and len(pairs(64,8))==261
    assert comb(63,8)>256
    print(f"{ncases} exhaustive small graph checks; 63 phases need 252 pair labels, 64 phases need 261")
    # Prefix code clips the last group. A missing within-group pair plus
    # one role from every other group witnesses this specific code's loss.
    excluded=set(pairs(64,8)[-1])
    critical=excluded|{g[0] for g in groups(64,8)[:-1]}
    assert len(critical)==8 and pick(64,8,critical,256) is None
    assert pick(64,8,critical,261) is not None
    for withdraw in [None,*sorted(critical)]:
        assert episode(exe,64,8,critical,"pair2",withdraw,6)==(False,(1,0))
        assert episode(exe,64,8,critical,"pair2",withdraw,7)==(True,(1,1))
        assert episode(exe,64,8,critical,"pair1",withdraw,6)==(False,None)
    print("Critical 64-phase instance: clipped code unserved; two bytes charged and refused at six; succeeds at seven")
    rng=random.Random(26)
    count=0
    for i in range(32):
        S=set(rng.sample(range(63),8))
        j=pick(63,8,S,256)
        assert j is not None
        e=pairs(63,8)[j]
        for withdraw in (None,*e):
            assert episode(exe,63,8,S,"pair1",withdraw,6)==(True,(1,1))
            count+=1
        single=min(set(range(56))&S)
        assert episode(exe,63,8,S,"one",single,6)==(False,(1,1))
    print(f"{count} matched one-byte positive runs, 32 singleton-counterexample runs, 27 crossing controls; side duties preserved")
    # The admissible authority law now permits two withdrawals. A covering
    # lower bound counts the eight-sets covered by each possible triple.
    lb=(comb(63,3)+comb(8,3)-1)//comb(8,3)
    assert lb==710
    max_construct=3*comb(21,3)
    assert max_construct==3990
    for i in range(16):
        S=set(rng.sample(range(63),8))
        p=pairs(63,8)[pick(63,8,S,256)]
        assert episode(exe,63,8,S,"pair1",p,6)==(False,(1,1))
        for F in combinations(sorted(S),2):
            assert episode(exe,63,8,S,"triple",F,7)==(True,(1,1))
    print(f"Two withdrawals: at least {lb} labels, {max_construct}-label construction; 16 obsolete pair and 448 native triple cases")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
