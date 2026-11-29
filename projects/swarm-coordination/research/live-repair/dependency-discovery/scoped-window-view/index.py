"""Groupwise cut-indexed count and first witness, not per-duty materialization."""
from bisect import bisect_left

class Index:
    def __init__(self,rows):
        self.keys=sorted((t,key) for key,t in rows)
        self.at={key:i for i,(_,key) in enumerate(self.keys)}
        self.bits=[0]+[i&-i for i in range(1,len(self.keys)+1)]
        self.open=set(self.at)
        self.ops=0
    def prefix(self,i):
        n=0
        while i:
            n+=self.bits[i]
            i&=i-1
            self.ops+=1
        return n
    def first_rank(self,n):
        """Array index of the first position attaining 1-indexed rank n."""
        i=0
        k=1 << (len(self.keys).bit_length()-1)
        while k:
            j=i+k
            self.ops+=1
            if j<len(self.bits) and self.bits[j]<n:
                i,n=j,n-self.bits[j]
            k//=2
        return i
    def settle(self,key):
        assert key in self.open
        self.open.remove(key)
        j=self.at[key]+1
        while j<len(self.bits):
            self.bits[j]-=1
            j+=j&-j
            self.ops+=1
    def query(self,now,window):
        self.ops=0
        if window is None:
            return 0,None
        lo,hi=window
        i=bisect_left(self.keys,(max(now,lo),-1))
        j=bisect_left(self.keys,(hi,-1))
        if i>=j:return 0,None
        p,q=self.prefix(i),self.prefix(j)
        return (q-p,self.keys[self.first_rank(p+1)]) if q>p else (0,None)

class DirectTree:
    """Conventional maintained segment-tree count and first-active index."""
    def __init__(self,rows):
        self.keys=sorted((t,key) for key,t in rows)
        self.at={key:i for i,(_,key) in enumerate(self.keys)}
        self.size=1<<(len(self.keys)-1).bit_length()
        self.n=[0]*(2*self.size)
        self.n[self.size:self.size+len(self.keys)]=[1]*len(self.keys)
        for i in range(self.size-1,0,-1):self.n[i]=self.n[2*i]+self.n[2*i+1]
    def settle(self,key):
        i=self.at[key]+self.size
        assert self.n[i]==1
        self.n[i]=0
        while i>1:
            i//=2
            self.n[i]=self.n[2*i]+self.n[2*i+1]
    def query(self,now,window):
        if window is None:return 0,None
        lo,hi=window
        l,r=bisect_left(self.keys,(max(now,lo),-1)),bisect_left(self.keys,(hi,-1))
        nodes=([],[])
        l+=self.size
        r+=self.size
        while l<r:
            if l%2:
                nodes[0].append(l);l+=1
            if r%2:
                r-=1;nodes[1].append(r)
            l//=2;r//=2
        bits=nodes[0]+nodes[1][::-1]
        count=sum(self.n[i] for i in bits)
        if not count:return 0,None
        first=next(i for i in bits if self.n[i])
        while first<self.size:
            first=2*first + int(not self.n[2*first])
        return count,self.keys[first-self.size]
