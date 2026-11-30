"""Read source versions before requesting effects from the same live process."""
from itertools import product
from pathlib import Path
from dataclasses import dataclass, replace
import json, hashlib
from subprocess import Popen,PIPE

R=Path(__file__).resolve().parent
ENDPOINTS=("O","S","I")
ACCOUNTS=("P","J","Far","Base")
U={"O":1,"S":4,"I":4} # native payload lengths of the declared duty
def view(line):
    got=dict(t.split("=",1) for t in line.split())
    assert tuple(got)==ENDPOINTS
    rows=tuple(tuple(filter(None,got[k].split(","))) for k in ENDPOINTS)
    assert all(len(row)<=1 and all(x in ACCOUNTS for x in row) for row in rows)
    return rows

def h(rows):
    return hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
@dataclass(frozen=True)
class Edit:
    serial:int
    prior:str
    next:str
    entries:tuple
def diff(old,new,rev):
    # Reference publication adapter computes actual ordered native image
    # differences, including previously unbound endpoints.
    return Edit(rev,h(old),h(new),tuple((i,r) for i,r in enumerate(new) if r!=old[i]))
def follow(epoch,valid,edits,target):
    while epoch<target[0]:
        row=edits.get(epoch+1)
        if row is None:return None
        if row.serial!=epoch+1 or row.prior!=h(valid):return None
        nxt=list(valid); seen=set()
        for i,w in row.entries:
            if not 0<=i<len(valid) or i in seen:return None
            seen.add(i)
            nxt[i]=w
        valid=tuple(nxt)
        if h(valid)!=row.next:return None
        epoch+=1
    return valid if (epoch,h(valid))==target else None

class Cached:
    """Compare exact keys on complete live inputs, not last executed edges."""
    def __init__(self,cap,deadline):
        self.memo={};self.touched=[]
        self.cap=cap;self.deadline=deadline
    def certify(self,snap):
        # Open and previously unbound duties are still retained in scope.
        # Transpose the *current entire role inventory* before cache reuse.
        reverse={p:tuple(k for k,row in zip(ENDPOINTS,snap) if p in row) for p in ACCOUNTS}
        changed=[]
        for p,keys in reverse.items():
            exact=(keys,self.cap,self.deadline)
            if self.memo.get(p,[] )!=exact:
                self.memo[p]=exact;changed.append(p)
        self.touched.append(tuple(changed))
        return reverse
    def choose(self,snap):
        r=self.certify(snap)
        if not snap[0] or self.cap<U["O"]:return 0,0
        if not snap[1]:return 2,0
        # In scope I was charged independently during split at Base.
        # No old/new binding here targets Base in the published profiles.
        assert all(p!="Base" for row in snap[:2] for p in row)
        need=sum(U[q] for q in r[snap[1][0]])
        return (2,2) if need<=self.cap else (2,3) if self.deadline==3 and U["S"]<=self.cap else (2,0)

def direct(snap,cap,deadline):
    # Generate full schedule alternatives using exactly the same source
    # views. Independent I has already settled from a separate transmitter.
    values=[]
    for a,b in product((0,2),(0,2,3)):
        if b>deadline:continue
        pending={}
        for i,cmd in enumerate((a,b)):
            if not cmd:continue
            if not snap[i]:break
            k=(snap[i][0],cmd)
            pending[k]=pending.get(k,0)+U[ENDPOINTS[i]]
        else:
            if all(x<=cap for x in pending.values()):
                values.append((a,b))
    # Named old receipt outranks new duty for safe partial service;
    # then satisfy the new duty as early as feasible.
    return max(values,key=lambda z:(bool(z[0]),bool(z[1]),-z[1]))

def native(cap,shared,deadline,kind,late=0):
    with Popen([str(R/"radio/rejoin"),str(cap),str(shared),str(late)],stdin=PIPE,stdout=PIPE,text=True) as p:
        A,B,C=(view(p.stdout.readline()) for _ in range(3))
        assert A==(("P",),("Far",),("Base",))
        assert B==(("J",),(),("Base",))
        assert C==(("J",),("J" if shared else "Far",),("Base",))
        one,two=diff(A,B,1),diff(B,C,2)
        head=(2,h(C))
        aware=Cached(cap,deadline)
        aware.certify(A)
        if kind=="ordered":
            first=follow(0,A,{1:one},(1,h(B)))
            assert first==B
            aware.certify(first)
            current=follow(1,first,{2:two},head)
        elif kind=="late-first":
            # Second publication received first. It may be retained, not applied.
            assert follow(0,A,{2:two},head) is None
            current=follow(0,A,{2:two,1:one},head)
        elif kind=="missing-first":
            current=follow(0,A,{2:two},head)
            assert current is None
        elif kind=="dropped-edge":
            current=follow(0,A,{1:one,2:replace(two,entries=())},head)
            assert current is None
        elif kind=="stale-commit":
            # Negative fixed transport control: reuse intended disjointness.
            current=(B[0],("Far",),B[2])
        else:raise AssertionError(kind)
        if current is None:
            plan=(0,0)  # no authorization from incoherent dependency state
        else:
            plan=aware.choose(current)
            assert plan==direct(current,cap,deadline)
            assert all("Base" not in touched for touched in aware.touched[1:])
            if kind=="ordered":
                assert set(aware.touched[1])=={"P","J","Far"}
                assert aware.touched[2]==("J" if shared else "Far",)
        declared=(current[1][0] if current and current[1] and kind!="stale-commit" else "-")
        p.stdin.write("%d %d %s\n"%(*plan,declared));p.stdin.flush()
        actual=tuple(map(int,p.stdout.readline().split()))
        assert p.wait(timeout=3)==0
        old,new,independent,used_j,used_f,tx_o,tx_n,late_j,held=actual
        if late and kind=="ordered":
            assert (plan,declared,held,old,new,independent,used_j,used_f,tx_o,tx_n,late_j)==((2,2),"Far",1,1,0,1,1,0,1,0,1)
            return old,new,independent
        assert not held
        shared=shared or late
        assert independent==1 and old==int(bool(plan[0]))
        early=bool(plan[1]==2 and not (shared and cap==4 and plan[0]==2))
        assert new==(2 if early else 3 if plan[1]==3 else 0)
        assert used_j==old+4*(early and shared) and used_f==4*(early and not shared)
        assert tx_o==old and tx_n==4*bool(plan[1])
        assert late_j==4 if shared and new==3 else late_j==used_j
        return old,new,independent

def main():
    n=0
    for cap,shared,deadline,kind in product((4,5),(0,1),(2,3),
        ("ordered","late-first","missing-first","dropped-edge","stale-commit")):
        o,s,i=native(cap,shared,deadline,kind)
        if kind in ("missing-first","dropped-edge"):
            assert (o,s,i)==(0,0,1)
        elif shared and cap==4:
            assert (o,s,i)==(1,3 if deadline==3 and kind!="stale-commit" else 0,1)
        else:assert (o,s,i)==(1,2,1)
        n+=1
    assert n==40
    assert native(4,0,2,"ordered",1)==(1,0,1)
    assert native(4,0,2,"stale-commit",1)==(1,0,1) # same service, but actually charges failed S
    print("40 native broker traces: first handoff preserves the owed return; later rejoin may add a new consumer to its receiver.")
    print("A missing base or omitted native edge cannot authorize dispatch. The independent report ran during the split.")
    print("At cap four a shared successor must wait for the debit to expire, or stays owed at the tight cut.")
    print("The changed receiver is rechecked; the untouched independent receiver is retained. The matched direct schedule ties.")
    print("Two late-rebind controls: a local effect guard avoids charging a newly incompatible attempt, not a claim that the new duty settled.")
if __name__=="__main__":main()
