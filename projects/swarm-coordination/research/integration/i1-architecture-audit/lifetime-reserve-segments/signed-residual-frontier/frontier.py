from itertools import combinations,product,permutations

def maximal(rows):
    r=set(map(frozenset,rows))
    return frozenset(x for x in r if not any(x<y for y in r))

def lift(S,positive,negative):
    return frozenset((S&positive)|(negative-S))

def summary(words,debits,refills):
    n=len(debits|refills)
    pre={frozenset(o[:j]) for o in words for j in range(n+1)}
    seg={frozenset(o[j:k]) for o in words for j in range(n+1) for k in range(j,n+1)}
    assert all(len(o)==n and set(o)==debits|refills for o in words)
    return (maximal(lift(x,debits,refills) for x in pre),
            maximal(lift(x,refills,debits) for x in pre),
            maximal(lift(x,debits,refills) for x in seg))

def concat(A,B,D1,R1,D2,R2):
    assert not (D1|R1)&(D2|R2)
    L,H,S=A; l,h,s=B
    low=maximal([x|R2 for x in L]+[D1|y for y in l])
    high=maximal([x|D2 for x in H]+[R1|y for y in h])
    seg=maximal([x|R2 for x in S]+[R1|y for y in s]+[a|b for a in H for b in l])
    return low,high,seg

def val(summary,d,r,amt,x,c):
    lo,hi,seg=summary
    total=lambda z:sum(amt[i] for i in z)
    a=max(map(total,lo))-total(r)
    b=max(map(total,seg))-total(r)
    if x<a or c<b:return None
    return min(x,c-max(map(total,hi))+total(d))+total(r)-total(d)

def project(frontiers,mutable,fixed):
    """Retain one largest constant term per mutable incidence pattern."""
    mutable=frozenset(mutable)
    output=[]
    for rows in frontiers:
        t={}
        for row in rows:
            variable=frozenset(row&mutable)
            v=sum(fixed[i] for i in row-mutable)
            t[variable]=max(t.get(variable,-1),v)
        output.append(t)
    return mutable,tuple(output)

def projected_value(record,d,r,retained,changes,x,c):
    mutable,parts=record
    if not set(changes)<=mutable:raise ValueError("new mutable label not admitted")
    assert set(retained)==d|r and mutable<=d|r
    amt=retained|changes
    weight=lambda S:sum(amt[i] for i in S)
    p=[max(intercept+weight(S) for S,intercept in t.items()) for t in parts]
    if x<p[0]-weight(r) or c<p[2]-weight(r):return None
    return weight(r)-weight(d)+min(x,c-p[1]+weight(d))

def simulate(o,d,amt,x,c):
    for i in o:
        x=min(c,x+(-amt[i] if i in d else amt[i]))
        if x<0:return None
    return x

def main():
    p=list(permutations(range(3)))
    names=set(range(3));d={0,1};r={2}
    D1={0,1};R1={2};D2={3,4};R2={5}
    n=0
    for a,b in product(range(1,64),repeat=2):
        q=tuple(o for j,o in enumerate(p) if a&(1<<j))
        s=tuple(tuple(i+3 for i in o) for j,o in enumerate(p) if b&(1<<j))
        W=tuple(x+y for x,y in product(q,s))
        f=concat(summary(q,D1,R1), summary(s,D2,R2),D1,R1,D2,R2)
        assert f==summary(W,D1|D2,R1|R2)
        n+=1
    for mask,amt in product(range(1,64),product((1,3,7),repeat=3)):
        W=tuple(o for j,o in enumerate(p) if mask&(1<<j));f=summary(W,d,r)
        for C in range(1,9):
            for x in range(C+1):
                outcomes=[simulate(o,d,amt,x,C) for o in W]
                assert val(f,d,r,amt,x,C)==(None if None in outcomes else min(outcomes))
    # The source licenses only label 2 to vary; two old archives coincide
    # for that consumer and separate only for a future label-0 revision.
    d={0,1,2};r={3};b={0:1,1:1,2:1,3:2}
    a,f=((0,2,3,1),),((1,2,3,0),)
    A,B=(summary(w,d,r) for w in (a,f))
    u,v=[project(t,{2},b) for t in (A,B)]
    assert u==v
    for c in range(1,6):
        for x in range(c+1):
            for k in range(1,6):
                assert projected_value(u,d,r,b,{2:k},x,c)==val(A,d,r,b|{2:k},x,c)
    try:projected_value(u,d,r,b,{0:2},2,2)
    except ValueError:pass
    else:raise AssertionError("unqualified revision")
    assert val(A,d,r,b|{0:2},2,2) is None
    assert val(B,d,r,b|{0:2},2,2)==0
    print(n,"qualified composition checks; exact reserve and crest preserved with capacity")
    print("bounded magnitude profile does not authorize a newly mutable label")
if __name__=="__main__":main()
