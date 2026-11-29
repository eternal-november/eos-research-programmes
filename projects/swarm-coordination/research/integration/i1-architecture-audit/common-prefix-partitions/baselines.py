from itertools import product
from random import Random

def rank(target,slots):
    acc=[-1]*len(slots)
    def tuck(bank,seen):
        for i,S in enumerate(slots):
            if not (S>>bank&1) or i in seen:continue
            seen.add(i)
            if acc[i]<0 or tuck(acc[i],seen):acc[i]=bank;return True
        return False
    return sum(tuck(bank,set()) for bank in range(target.bit_length()) if target>>bank&1)

def matroid_check():
    rng=Random(63651)
    def fixture(n):
        slots=[rng.randrange(1<<n) for i in range(rng.randrange(1,5))]
        # Outside-support dummy slots may each serve just their bank.
        slots.extend(1<<j for j in range(n) if rng.randrange(5)==0)
        return slots
    checks=0
    for _ in range(700):
        n=rng.randrange(2,7);whole=(1<<n)-1
        A=fixture(n);B=fixture(n)
        r=[rank(s,A) for s in range(1<<n)]
        t=[rank(s,B) for s in range(1<<n)]
        lens=[s.bit_count() for s in range(1<<n) if r[s]==t[s]==s.bit_count()]
        c=min(r[s]+t[whole^s] for s in range(1<<n))
        assert c==max(lens)
        for p in range(n+1):
            assert any(z>=n-p for z in lens)==(n-c<=p)
            checks+=1
    print(700,"exact paired rank comparisons;",checks,"fungible-prefix decisions")

def reduction_check():
    rng=Random(741);kept=0
    for q in (2,3,4):
        allE=list(product(range(q),repeat=3))
        for _ in range(140):
            E=tuple(e for e in allE if rng.randrange(4)==0)
            if any(not any(e[j]==a for e in E) for j in range(3) for a in range(q)):continue
            kept+=1
            # Direction from E: pick the one unserved bank per X.
            rs=list(product(*[[i for i,e in enumerate(E) if e[0]==a] for a in range(q)]))
            v=any(all(len({E[i][axis] for i in r})==q for axis in range(3)) for r in rs)
            w=False
            for r in rs:
                if all(all(sum(E[i][ax]==a for i in r)<=1 for a in range(q)) for ax in (1,2)):
                    c=set(range(len(E)))-set(r)
                    for a in range(q):assert sum(E[i][0]==a for i in c)==sum(e[0]==a for e in E)-1
                    w=True;break
            assert v==w
    E=((0,0,0),(0,1,1),(1,0,1),(1,1,0))
    assert all(any(E[i][ax]!=E[j][ax] for i in (0,1) for j in (2,3)) for ax in (1,2))
    assert not any(all(E[i][ax]!=E[j][ax] for ax in (1,2)) for i in (0,1) for j in (2,3))
    print(kept,"nondegenerate exact three-partition contrasts; parity is a two-mode separately feasible NO")
if __name__=="__main__":
    matroid_check();reduction_check()
