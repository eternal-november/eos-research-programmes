"""Fixed order availability index; emits count and first eligible transition."""
from itertools import product

class Chain:
    def __init__(self,order,blocked,shape="chain"):
        self.order=tuple(order)
        self.where={key:i for i,key in enumerate(order)}
        self.shape=shape
        self.n=len(order)
        self.size=1<<(self.n-1).bit_length()
        self.max=[-1]*(2*self.size)
        self.writes=0
        for j in blocked:
            self.max[self.size+self.where[j]]=self.where[j]
        for i in range(self.size-1,0,-1):
            self.max[i]=max(self.max[2*i],self.max[2*i+1])
    def update(self,key,blocked):
        i=self.size+self.where[key]
        self.max[i]=self.where[key] if blocked else -1
        self.writes=1
        while i>1:
            i//=2
            self.max[i]=max(self.max[2*i],self.max[2*i+1])
            self.writes+=1
    def cut(self):
        if self.shape=="forbidden":
            return self.n
        if self.shape=="cycle":
            return self.n if self.max[1]>=0 else 0
        return self.max[1]+1
    def query(self):
        k=self.cut()
        return (self.n-k,self.order[k] if k<self.n else None)

def direct(order,B,shape):
    if shape=="forbidden":return ()
    if shape=="cycle":return () if B else tuple(order)
    return tuple(j for i,j in enumerate(order) if set(order[i:]).isdisjoint(B))

def main():
    tests=0
    for n in range(1,9):
        order=tuple(range(n))
        for shape in ("chain","cycle","forbidden"):
            if shape=="cycle" and n<3 or shape=="forbidden" and n!=2:
                continue
            for b in range(1<<n):
                B={i for i in order if b&(1<<i)}
                C=Chain(order,B,shape)
                assert C.order[C.cut():]==direct(order,B,shape)
                for key in order:
                    C.update(key,key not in B)
                    r=direct(order,B^{key},shape)
                    assert C.query()==(len(r),r[0] if r else None)
                    C.update(key,key in B)
                    tests+=1
    for N in (32,128,512,2048):
        C=Chain(range(N),())
        C.update(N-1,True)
        assert C.query()==(0,None)
        print(N,'changed labelled results;',C.writes,'range-index writes (no list emitted)')
    restores=0
    for N in range(1,9):
        for mask in range(1<<N):
            full={i for i in range(N) if mask&(1<<i)}
            for x in range(N):
                C=Chain(range(N),full)
                for y in range(x+1,N):
                    C.update(y,False)
                assert (C.cut()==x+1)==(x in full)
                restores+=1
    print(tests,'exact direct lineage checks;',restores,'future-release bit recoveries')
if __name__=="__main__":main()
