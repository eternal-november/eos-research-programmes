from index import Index,DirectTree
import hashlib,json
from itertools import combinations,product

def digest(scope,items):
    return hashlib.sha256(json.dumps([scope,sorted(items)],separators=(',',':')).encode()).hexdigest()

class Mask:
    def __init__(self,rows):
        self.all=dict(rows)
        self.index=Index(rows)
        self.ref=DirectTree(rows)
        self.block=set()
        self.paid=set()
        self.edits=0
        self.scope=None
    def accept(self,scope,report):
        if report is None:return False
        actual,cb,seal,read=report
        if scope!=actual or not set(read)<=self.all.keys() or len(read)!=cb or len(set(read))!=cb:
            return False
        if digest(scope,read)!=seal:return False
        new=set(read)
        for j in self.block-new-self.paid:
            self.resume(j)
        for j in new-self.block-self.paid:
            self.index.settle(j);self.ref.settle(j);self.edits+=1
        self.block=new;self.scope=scope
        return True
    def resume(self,j):
        # Undo temporary *mask* only. Paid keys are retained separately and
        # never resumed. The Fenwick layout comes from the pinned index.
        assert j not in self.paid and j not in self.index.open
        self.index.open.add(j)
        k=self.ref.at[j]+self.ref.size
        assert self.ref.n[k]==0
        self.ref.n[k]=1
        while k>1:
            k//=2
            self.ref.n[k]=self.ref.n[2*k]+self.ref.n[2*k+1]
        i=self.index.at[j]+1
        while i<len(self.index.bits):
            self.index.bits[i]+=1;i+=i&-i
        self.edits+=1
    def settle(self,j):
        assert j not in self.paid
        if j in self.index.open:
            self.index.settle(j)
            self.ref.settle(j)
        self.paid.add(j)
    def view(self,scope,now):
        if self.scope!=scope:
            return None
        one=self.index.query(now,scope[-2:])
        assert self.ref.query(now,scope[-2:])==one
        return one

def exact(rows,scope,now,excluded,paid):
    one=sorted((t,j) for j,t in rows if j not in excluded|paid and
               max(scope[-2],now)<=t<scope[-1])
    return len(one),one[0] if one else None

def main():
    n=6;rows=[(j,j%3) for j in range(n)]
    cases=0
    sets=[set(T) for k in range(3) for T in combinations(range(n),k)]
    for old,new,one in product(sets,sets,range(n)):
        s=Mask(rows)
        a=("A",1,0,4);b=("B",2,1,3)
        assert s.accept(a,(a,len(old),digest(a,old),tuple(old)))
        s.settle(one)
        assert s.view(a,0)==exact(rows,a,0,old,{one})
        whole=(b,len(new),digest(b,new),tuple(new))
        assert s.view(b,0) is None
        if new:
            assert not s.accept(b,(*whole[:3],tuple(sorted(new)[1:])))
            assert s.view(b,0) is None
        before=s.edits
        assert s.accept(b,whole)
        assert s.edits-before==len((old^new)-{one})
        for t in range(4):
            assert s.view(b,t)==exact(rows,b,t,new,{one})
            cases+=1
        # Excluded/paid statuses must not get confused when C restores eligibility.
        c=("C",3,0,4)
        assert s.accept(c,(c,0,digest(c,()),()))
        assert s.view(c,0)==exact(rows,c,0,set(),{one})
    lower=0
    for N in range(2,11):
        universe=set(range(N))
        full=tuple(True for _ in universe)
        for mask in range((1<<N)-1):
            Q={j for j in universe if mask&(1<<j)}
            unseen=min(universe-Q)
            other=tuple(j!=unseen for j in range(N))
            assert [full[j] for j in Q]==[other[j] for j in Q]
            assert sum(full)!=sum(other)
            lower+=1
    assert lower==2035
    print(cases,'exact sparse-overlay comparisons; all-positive point transcripts need full coverage')
if __name__=="__main__":
    main()
