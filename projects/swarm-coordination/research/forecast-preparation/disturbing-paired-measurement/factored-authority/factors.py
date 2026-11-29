"""Exact max-sum elimination with hard binding relations (None)."""
from dataclasses import dataclass
from itertools import product
from random import Random

@dataclass(frozen=True)
class Factor:
    scope:tuple
    table:tuple
    def __post_init__(self):
        assert tuple(sorted(set(self.scope)))==self.scope and len(self.table)==2**len(self.scope)
    def read(self,st):
        k=0
        for a in self.scope:k=2*k+st[a]
        return self.table[k]

def valuations(scope):
    return (dict(zip(scope,t)) for t in product((0,1),repeat=len(scope)))

def combine(factors,a):
    v=0
    for f in factors:
        x=f.read(a)
        if x is None:return None
        v+=x
    return v

def brute(order,factors):
    return max((q for s in valuations(order) if (q:=combine(factors,s)) is not None),default=None)

def eliminate(order,factors):
    rank={v:i for i,v in enumerate(order)}
    assert len(rank)==len(order)
    buckets={x:[] for x in order}
    constants=[]
    def route(f):
        if f.scope:
            buckets[min(f.scope,key=rank.__getitem__)].append(f)
        else:
            constants.append(f)
    for f in factors:route(f)
    width,visits=0,0
    for x in order:
        bucket=buckets.pop(x)
        if not bucket:continue
        tail=tuple(sorted(set().union(*(f.scope for f in bucket))-{x}))
        width=max(width,len(tail))
        visits+=2**(len(tail)+1)
        out=[]
        for a in valuations(tail):
            values=[]
            for b in (0,1):
                a[x]=b
                q=combine(bucket,a)
                if q is not None:values.append(q)
            out.append(max(values,default=None))
        route(Factor(tail,tuple(out)))
    return combine(constants,{}),width,visits

def coverage(modes,stable,weights=None):
    # modes[i]=(set of marked common keys in mode zero, in mode one).
    E=set(stable)
    for a,b in modes:E|=a|b
    if weights is None:weights={x:1 for x in E}
    assert E<=set(weights) and all(weights[x]>=0 for x in E)
    occurrences={x:[] for x in E-stable}
    for i,(a,b) in enumerate(modes):
        for x in (a|b)-stable: occurrences[x].append((i,int(x in a),int(x in b)))
    out=[Factor((),(sum(weights[x] for x in stable),))]
    for x,terms in occurrences.items():
        if any(a and b for _,a,b in terms):
            out.append(Factor((),(weights[x],)));continue
        scope=tuple(i for i,_,_ in terms)
        flags=tuple((a,b) for _,a,b in terms)
        out.append(Factor(scope,tuple(weights[x]*any(m[st[i]] for i,m in zip(scope,flags))
                                     for st in valuations(scope))))
    return out

def main():
    tests=0
    rng=Random(85545)
    for n in range(1,9):
        for _ in range(96):
            E=range(8)
            modes=[tuple({x for x in E if rng.randrange(7)==0} for b in (0,1)) for i in range(n)]
            stable={x for x in E if rng.randrange(5)==0}
            fs=coverage(modes,stable,{x:rng.randrange(8) for x in E})
            for j in range(n-1):
                if rng.randrange(3)==0:
                    fs.append(Factor((j,j+1),tuple(None if rng.randrange(5)==0 else 0 for _ in range(4))))
            order=list(range(n));rng.shuffle(order)
            d,_,_=eliminate(order,fs)
            assert d==brute(range(n),fs)
            if d is not None:
                # Second independent reduction: evaluate explicit set unions
                # on complete mode tuples satisfying only authority factors.
                auth=[f for f in fs if None in f.table]
                ws={x:1 for x in E}
                weights=coverage(modes,stable,ws)
                q=eliminate(order,weights+auth)[0]
                assert q==max(len(stable|set().union(*(modes[i][p[i]] for i in range(n))))
                              for p in valuations(range(n)) if combine(auth,p) is not None)
            tests+=1
    print(tests,'exact direct valid-combination comparisons')
    # One key per adjacent pair. Its marked placement is potentially
    # affected by the two adjacent modes, no others.
    n=512
    modes=[({j} if j<n-1 else set(),{j-1} if j>0 else set()) for j in range(n)]
    a,resultWidth,visits=eliminate(list(range(n)),coverage(modes,set()))
    assert a==511 and resultWidth==1 and visits==2046
    print(n,'owners,',a,'max affected, induced width',resultWidth,'and',visits,'bucket assignments')
if __name__=="__main__":main()
