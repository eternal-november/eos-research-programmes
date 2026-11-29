"""Qualification from owned native receive-debit state and enrolled tickets."""
from fractions import Fraction as F
from dataclasses import dataclass
from subprocess import run
from frontier import sharpen
from bridge import interval
import sys

@dataclass(frozen=True)
class Scope:
    before:int
    after:tuple
    chosen:int
    generation:int=1

# Independent budgets belong to labelled receiver scopes. A common
# source episode manifest, not their addresses, pairs the scopes.
def cert(audit, scopes):
    lines=[f"{s.before} {len(s.after)} "+" ".join(map(str,s.after)) for s in scopes]
    result=run([audit],input="\n".join(lines)+"\n",text=True,capture_output=True,check=True)
    return list(map(int,result.stdout.split()))

def direct(wire,scopes):
    inputs,ix=[],[]
    for s in scopes:
        for t in (10,18):
            entries=[(0,"P","D")]
            for bg in (s.before,s.chosen):
                if 0<=bg<=t: entries.append((bg,"P","B"))
            entries.append((t,"Q","R"))
            entries.sort(key=lambda row:row[0])
            ix.append(next(j for j,z in enumerate(entries) if z[-1]=="R"))
            inputs.append(f"1 {len(entries)} "+" ".join(f"{k} 1 {p} {v}" for k,p,v in entries))
    raw=run([wire],input="\n".join(inputs)+"\n",text=True,capture_output=True,check=True)
    out=[]
    for i,r in zip(ix,raw.stdout.splitlines(),strict=True):
        vs=r.split()
        assert vs[0]=="P:D"
        out.append(int(vs[i]!="Q:R"))
    return list(zip(out[::2],out[1::2]))

Q=[(0,0)]*10+[(0,1),(0,1),(1,0),(1,0),(1,1),(1,1)]

def population(high):
    # Keep the two changed X marginals balanced. Each populated
    # joint exposure also admits a Y change in its enrolled window.
    P=Q.copy()
    dirty=[0,15] if high else [10,12]
    for i in dirty:P[i]=(1-Q[i][0],Q[i][1])
    clean={0:Scope(-1,(-1,),-1),1:Scope(10,(-1,),-1)}
    x={ (1,0):Scope(9,(-1,),-1), (0,1):Scope(-1,(12,),12) }
    y={ 0:Scope(-1,(-1,12),-1), 1:Scope(9,(-1,18),18) }
    rows=[]
    for i in range(len(Q)):
        rows.extend((x[P[i][0],Q[i][0]],y[Q[i][1]]) if i in dirty
                    else (clean[Q[i][0]],clean[Q[i][1]]))
    return P,rows,dirty

def envelope(flags, current=1):
    # Keyed roster audited outside the statistic. An unqualified
    # component is possibly disturbed, never "observed clean."
    expected={(r,j) for r in range(16) for j in range(2)}
    assert set(flags)<=expected
    ds=[[int(flags.get((r,j),(None,1))[0]!=current or flags[(r,j)][1])
         for j in range(2)] for r in range(16)]
    return tuple(F(s,16) for s in (sum(d[0] for d in ds),sum(d[1] for d in ds),sum(any(d) for d in ds)))

def main(audit,wire):
    universe=[Scope(b,af,ch) for b in (-1,9,10)
               for af in ((-1,),(11,),(12,),(17,),(18,),(-1,12),(-1,18),(12,18))
               for ch in af]
    cc=cert(audit,universe)
    dd=direct(wire,universe)
    grouped={}
    for s,(p,q) in zip(universe,dd,strict=True):
        grouped[s.before,s.after]=max(grouped.get((s.before,s.after),0),int(p!=q))
    assert all(c==grouped[s.before,s.after] for s,c in zip(universe,cc,strict=True))
    print(len(universe),"native paired comparisons against one pre-dispatch certificate; no measured report sent by certifier")
    for hi in (False,True):
        P,rows,dirty=population(hi)
        cs,actual=cert(audit,rows),direct(wire,rows)
        assert cs==[int(r in dirty) for r in range(16) for _ in range(2)]
        for i,((px,qx),(py,qy)) in enumerate(zip(actual[::2],actual[1::2])):
            assert (px,py)==P[i] and (qx,qy)==Q[i]
        keyed={divmod(i,2):(s.generation,c) for i,(s,c) in enumerate(zip(rows,cs))}
        ax,ay,du=envelope(keyed)
        assert ax==ay==du==F(1,8)
        base=(F(1,4),)*4+(F(1,8),)
        assert interval(*base,ax,ay)==(0,F(1,4))
        assert sharpen(*base,ax,ay,du)==(F(1,16),F(3,16))
        risk=F(sum(any(x) for x in P),16)
        assert risk==(F(7,16) if hi else F(5,16))
        # A common positional row is now missing one scope. Mark
        # as possibly dirty rather than copying X's unrelated proof.
        k=next((i,1) for i in range(16) if i not in dirty)
        lost=keyed.copy();del lost[k]
        lx,ly,lu=envelope(lost)
        assert lu==F(3,16) and sharpen(*base,lx,ly,lu)==(F(1,32),F(7,32))
        stale=keyed.copy();stale[k]=(0,0)
        assert envelope(stale)==envelope(lost)
        print("risk",risk,"joint cap 7/16 passes; missing or retired scope raises bound to 15/32")
    # If a putatively disallowed later ticket is actually admitted,
    # reusing the old certificate can understate supported changes.
    old=Scope(-1,(-1,),-1); moved=Scope(-1,(12,),12,generation=2)
    assert cert(audit,(old,moved))==[0,1]
    assert direct(wire,(old,moved))==[(0,0),(0,1)]
    print("new ticket on changed scope invalidates an unchanged old zero flag")
if __name__=="__main__":main(*sys.argv[1:])
