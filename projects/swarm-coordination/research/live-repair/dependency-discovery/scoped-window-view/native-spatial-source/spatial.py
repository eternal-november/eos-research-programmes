from collections import defaultdict
from itertools import product
from index import Index,DirectTree

class View:
    def __init__(self,O):
        self.O=set(O)
        self.hit={}
        self.inc=defaultdict(set)
        self.writes=0
    def register(self,F):
        if F in self.hit:
            return
        self.hit[F]=len(F&self.O)
        for q in F:
            self.inc[q].add(F)
    def update(self,old,new):
        before,after=set(old),set(new)
        assert before<=self.O and not after&self.O
        for pts,k in ((before,-1),(after,1)):
            for q in pts:
                for F in self.inc[q]:
                    self.hit[F]+=k
                    assert self.hit[F]>=0
                    self.writes+=1
        self.O.difference_update(before)
        self.O.update(after)
    def clear(self,F):
        return self.hit[F]==0

def query(view,groups,scope,now,window):
    result=0, None
    for label,(F,A,B) in groups.items():
        if not view.clear(F):
            continue
        c,x=A.query(now,window)
        assert B.query(now,window)==(c,x)
        result=(result[0]+c,x if result[1] is None else result[1] if x is None else min(x,result[1]))
    return result

def pure():
    cells=range(4)
    masks=[frozenset(j for j in cells if i&(1<<j)) for i in range(16)]
    checks=0;incidental=0
    for O,P in product(masks,repeat=2):
        v=View(O)
        for F in masks:v.register(F)
        v.update(O-P,P-O)
        assert v.writes==8*len(O^P)
        for F in masks:
            assert v.hit[F]==len(F&P) and v.clear(F)==(not bool(F&P))
            if F&(O^P) and bool(F&O)==bool(F&P):
                incidental+=1
            checks+=1
    print(checks,'exact occupancy deltas;',incidental,'touched predicates with unchanged result')

if __name__=="__main__":pure()
