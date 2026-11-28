"""Joint exposure provenance from one exact clipped-brake history."""
from brake import step
from itertools import combinations, product
from fractions import Fraction as Q

def words(v):
    for xs in combinations(range(2*v),v):
        yield tuple(1 if i in xs else -1 for i in range(2*v))

def rows(v,w):
    for e in range(-1,len(w)):
        x=(v,v,0)
        path=[0]
        for i,a in enumerate(w):
            x=step(x,a,i==e,True);path.append(x[2])
        yield e,x,(-min(path),max(path))

def cuts(tr,d):
    table=[]
    for e,x,_ in tr:
        p,q,g=x
        u=(p,q,g+2*d*(q-p))
        z=step(u,1 if p else -1,False,True)
        assert z[:2]==(0,0)
        # One soft-deadline act on a no-evidence branch: None means non-stop.
        blind=[]
        for a in (-1,1):
            y=step(x,a,False,True)
            blind.append(max(abs(g),abs(y[2])) if y[:2]==(0,0) else None)
        table.append((e,max(abs(g),abs(u[2])),max(abs(u[2]),abs(z[2])),*blind))
    return table

def parts(tab,G):
    D,F=set(),set()
    P=[set(),set()]
    for e,c,f,l,r in tab:
        if c>G:D.add(e)
        if f>G:F.add(e)
        for E,p in zip(P,(l,r)):
            if p is None or p>G:E.add(e)
    return D,F,P

def risk(n,E):
    return min(Q(1),Q(len(E),n-1))

def direct(n,tr,A,E):
    return max(Q(len((A|E)-{x}),n-1) for x,_,_ in tr)

def coin(n,tr,A,P):
    m=[]
    for w,_,_ in tr:
        a=len((A|P[0])-{w})
        b=len((A|P[1])-{w})
        m.append((a,b-a))
    pts={Q(0),Q(1)}
    for (a,b),(c,d) in combinations(m,2):
        if b!=d:
            p=Q(c-a,b-d)
            if 0<=p<=1:pts.add(p)
    return min(max(Q(a+b*p,n-1) for a,b in m) for p in pts)

def run():
    fits=0; found=None; noncomposing=None
    delays=tuple(map(Q,("0","1/4","1/2","3/4")))
    for v in range(2,6):
        for w in words(v):
          tr=list(rows(v,w));n=len(tr)
          b=max(max(s) for _,_,s in tr)
          bycap={G:tuple(parts(cuts(tr,d),G) for d in delays)
                 for G in range(max(1,b-4),b+4)}
          for sgn,old,G in product(range(2),range(b+1),bycap):
            allr=bycap[G]
            a={e for e,_,s in tr if s[sgn]>old}
            if not a or len(a)>=n-1:continue
            c=min(risk(n,a|j) for j in allr[0][-1])
            if c<=risk(n,a): continue
            notold=[x for e,x,_ in tr if e not in a]
            ready=all(abs(g)<=G for p,q,g in notold)
            slopes=[(1 if q>p else -1)*g for p,q,g in notold if p!=q]
            latest=Q(G-1-max(slopes),2) if slopes else None
            for d,(df,f,_) in zip(delays,allr):
                assert risk(n,a|df|f)==direct(n,tr,a,df|f)
                assert (df|f<=a)==(ready and (latest is None or d<=latest))
                fits+=1
                if not noncomposing and df<=a and not f<=a:
                    noncomposing=(v,w,sgn,old,G,d,a,df,f)
            if found:continue
            for i,j in combinations(range(1,len(delays)),2):
                dx,fx,p=allr[i];dy,fy,_=allr[j]
                if dx and dx|fx<=a and not dy|fy<=a:
                    assert coin(n,tr,a,p)>risk(n,a)
                    found=(v,w,sgn,old,G,delays[i],delays[j],a,dx,fx,dy,fy,p,
                           coin(n,tr,a,p),risk(n,a),risk(n,a|dy|fy))
                    break
    assert found and noncomposing
    print("exact same-law source comparisons",fits)
    print("same-bit physical-price witness",repr(found))
    print("probe-only risk inadequate",repr(noncomposing))
if __name__=='__main__':run()
