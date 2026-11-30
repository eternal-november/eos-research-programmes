"""Independent forward enumeration of all safe no-read prefixes and suffixes."""
from timed_retry_observer import *

def solve(cut,end,lag,cost,reservation=None,erasable=False,force_first=None):
    def complete(prefix,start,prior,allow_read,started):
        # Each element is one point in the same time-expanded physical state
        # product. No action may rely on the actual row selected by evaluator.
        at=[set() for _ in range(end+1)]
        if start>end:return False
        at[start].add((prefix,prior,started))
        for k in range(start,end+1):
            for p,s,attempted in at[k]:
                if p==A and all(v[3] is not None for v in s):return True
                if k==end:continue
                live=[v[0] for v in s if v[3] is not None and k>=v[3]+v[2]]
                if k<cut and (force_first is None or p==force_first or attempted) and p in GEOM:
                    after=tuple((w,c,z,k+1 if sent is None and p not in LOSSES[c] else sent) for w,c,z,sent in s)
                    if after!=s:at[k+1].add((p,after,True))
                if allow_read and k+cost<cut and k!=reservation:
                    for i in (1,2):
                        sample=tuple(optical(p,i,w if sent is not None and k>=sent+z else None) for w,c,z,sent in s)
                        if len(set(sample))<=1:continue
                        cuts=[tuple(x for x,result in zip(s,sample) if result==o) for o in set(sample)]
                        if erasable:cuts.append(s)
                        if all(complete(p,k+cost,ss,False,attempted) for ss in cuts):return True
                for q in base[p]+(p,):
                    if q!=B and all(edge(p,q) not in MASK[i] for i in live):
                        at[k+1].add((q,s,attempted))
        return False
    return complete(A,0,tuple((w,c,z,None) for w,c in HYP for z in lag),True,False)

def check():
    queries=[]
    for D,(C,E),cost in product(range(5),((12,20),(13,20),(14,20),(14,21),(15,22),(22,43)),(0,1)):
        queries.append((tuple(range(D+1)),C,E,cost,None,False,None))
    for reservation,erasure,first in product((11,None),(False,True),(V,W,None)):
        queries.append(((0,1,2,3),13,20,0,reservation,erasure,first))
    for ds,C,E,cost,reservation,erasure,first in queries:
        assert bool(synth(cost,C,E,ds,slots=tuple(i for i in range(C) if i!=reservation),
                    erasure=erasure,first={first} if first else None))==solve(C,E,ds,cost,reservation,erasure,first), (ds,C,E,cost,reservation,erasure,first)
    print(len(queries),"matched exhaustive forward observation-policy checks")
if __name__=="__main__":check()
