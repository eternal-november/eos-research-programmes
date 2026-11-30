from world import *
from itertools import combinations
# Return cells are constrained by the externally occupied receiver.
def back(goal,removed,receiver):
    line={goal:0};q=deque(line)
    while q:
        p=q.popleft()
        for v in base[p]:
            if v!=receiver and edge(v,p) not in removed and v not in line:
                q.append(v);line[v]=line[p]+1
    return line

def seek():
    pins=tuple((e,mask(e)) for e in sorted(E) if len(mask(e))==1)
    for A in ((0,0),(7,0),(0,7),(7,7),(1,1),(4,4)):
        for B in ((1,7), *(p for p in nodes if p!=(1,7))):
            if A==B:continue
            vis=[p for p in nodes if p not in (A,B) and not block(p,B,walls,Q(0))
                 and sum((a-b)**2 for a,b in zip(xy(p),xy(B)))<=25]
            d=back(A,(),B)
            ok=[p for p in vis if p in d]
            if len(ok)<2 or min(d[p] for p in ok)<3:continue
            laws=[]
            for f,g in pins:
                ret=back(A,g,B)
                if all(p in ret for p in ok):
                    laws.append((f,[(1+d[p]+ret[p],p,d[p],ret[p]) for p in ok]))
            for (p,first),(q,second) in combinations(laws,2):
                e=max(min(first)[0],min(second)[0])
                robust=min(max(x[0],y[0]) for x,y in zip(first,second))
                if robust>e:
                    print(A,B,p,q,min(first),min(second),e,robust,first,second)
                    return
if __name__=="__main__":seek()
