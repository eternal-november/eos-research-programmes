"""Exact finite comparison for a separately fixed cumulative retirement envelope."""
from itertools import product

def size(m):return m.bit_count()

def stamp(s,k):return s if size(s)<=k else None

def descends(s,k,d,new_k):
    assert size(d)+new_k<=k
    return None if s is None else stamp(s&~d,new_k)

def main():
    kernels=branches=0
    for n in range(1,9):
        S=range(1<<n)
        for k in range(n+1):
            D=[x for x in S if size(x)<=k]
            ext={}
            rev={}
            for s in S:
                result=tuple(not(s&~d) for d in D)
                cert=stamp(s,k)
                assert ext.setdefault(cert,result)==result
                assert rev.setdefault(result,cert)==cert
                kernels+=1
                for past in D:
                    residual=k-size(past)
                    assert descends(cert,k,past,residual)==stamp(s&~past,residual)
                    branches+=1
    a,b=3,5
    assert stamp(a,1)==stamp(b,1) and stamp(a&~1,1)!=stamp(b&~1,1)
    # At the new deletion of owner 1 both histories have the same old stamp,
    # seen first event and new request. That second removal opens only A.
    assert ((a&~1)&~2)==0 and ((b&~1)&~2)!=0
    print(f"{kernels} exact kernel signatures; {branches} bounded continuation stamp updates")
    print("Renewing the cap without renewing the evidence is not compositional.")
if __name__=="__main__":main()
