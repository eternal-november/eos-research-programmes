"""Finite perfect-information bargaining with already irreversible setup."""
from itertools import product
from dataclasses import dataclass

@dataclass(frozen=True)
class Offer:
    v:int
    w:int
    k:int
    p:int
    f:int
    entrant:bool
    def valid(self):
        return 0<=self.p<self.v and 0<=self.f<=self.w and self.k>=0

def continuation(x):
    if x.entrant and x.w-x.f-1>x.v-x.p:
        return 'entrant',(x.w-x.f-1,x.f-x.k,1)
    return 'incumbent',(x.v-x.p,x.p-x.k,0)

def solved(x):
    assert x.valid()
    who,u=continuation(x)
    return (who,u) if u[0]>0 and u[1]>0 else ('quit',(0,0,0))

def tree(x):
    # Exhaust all final decisions. B offers an integer transfer to D,
    # D participates only if strictly positive, B keeps C on a tie.
    possible=[('incumbent',(x.v-x.p,x.p-x.k,0))]
    if x.entrant:
        for give in range(x.w-x.f+1):
            if give>0:
                u=x.w-x.f-give,x.f-x.k,give
                possible.append(('entrant',u))
    selected=max(possible,key=lambda row:(row[1][0],row[0]=='incumbent'))
    return selected if min(selected[1][:2])>0 else ('quit',(0,0,0))

def threshold(x):
    # Four possible outputs: stable incumbent or stable actual replacement,
    # each with either positive participation on both sides or no preparation.
    protected=(not x.entrant) or x.p<=x.v-x.w+x.f+1
    if protected:
        return 'incumbent' if x.p>=x.k+1 else 'quit'
    return 'entrant' if x.f>=x.k+1 else 'quit'

def choose_offer(v,w,k,f,entrant):
    return max((solved(Offer(v,w,k,p,f,entrant)) for p in range(v)),
               key=lambda a:a[1][0])

def main():
    n=0
    for v,w,k,e in product(range(2,11),range(2,12),range(0,9),range(2)):
        for p,f in product(range(v),range(w+1)):
            x=Offer(v,w,k,p,f,bool(e));a=solved(x)
            assert a==tree(x) and a[0]==threshold(x)
            if a[0]=='incumbent':assert sum(a[1])==v-k
            elif a[0]=='entrant':assert sum(a[1])==w-k
            n+=1
    assert choose_offer(10,13,3,0,False)[0]=='incumbent'
    assert choose_offer(10,13,3,0,True)[0]=='quit'
    assert choose_offer(10,13,3,4,True)==('entrant',(8,1,1))
    assert choose_offer(10,13,3,6,True)==('incumbent',(6,1,0))
    print(n,'exact finite games match full backward induction')
    print('no entrusted successor: incumbent; unfunded entry: no preparation; earned fee 4: actual replacement; fee 6: incumbent')
if __name__=='__main__':main()
