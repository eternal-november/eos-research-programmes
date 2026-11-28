"""Sharp marginal envelope for the full old-plus-new service bundle."""
from itertools import combinations_with_replacement, product

def margins(words,n):
    return (tuple(sum(w[i]==0 for w in words) for i in range(n)),
            tuple(sum(w[i]==1 for w in words) for i in range(n)))

def service(words):
    return sum(len(set(w))==1 and w[0]!=2 for w in words)

def nester(p,l,q):
    return [tuple(0 if k<p[i] else 1 if k>=q-l[i] else 2 for i in range(len(p)))
            for k in range(q)]

def covering(p,l,q):
    # Cyclic E construction, then place each row's missed-arm/intermediate
    # mass wherever it covers the shared no-early region first.
    acc=0; early=[]
    for a in p:
        early.append({i%q for i in range(acc,acc+a)});acc+=a
    uncovered=set(range(q)).difference(*early)
    other=[]
    for a,b,e in zip(p,l,early):
        count=q-a-b
        m=set(sorted(uncovered)[:count])
        uncovered.difference_update(m)
        m.update(sorted(set(range(q))-e-m)[:count-len(m)])
        assert len(m)==count and not m.intersection(e)
        other.append(m)
    return [tuple(0 if i in e else 2 if i in m else 1 for e,m in zip(early,other))
            for i in range(q)]

checked=tuples=0
for n in (2,3):
  for q in (2,3,4):
    ext={}
    for worlds in combinations_with_replacement(tuple(product(range(3),repeat=n)),q):
        key=margins(worlds,n);z=service(worlds)
        lo,hi=ext.get(key,(q,0));ext[key]=(min(lo,z),max(hi,z));checked+=1
    local=tuple((p,l) for p in range(q+1) for l in range(q+1-p))
    for row in product(local,repeat=n):
        p,l=tuple(zip(*row))
        lower=max(0,sum(p)-(n-1)*q)+max(0,sum(l)-(n-1)*q)
        upper=min(p)+min(l)
        a,b=covering(p,l,q),nester(p,l,q)
        assert margins(a,n)==margins(b,n)==(p,l)
        assert ext[p,l]==(service(a),service(b))==(lower,upper)
        tuples+=1
print(f"unconditional bundle coupling laws {checked} marginal tuples {tuples}")
