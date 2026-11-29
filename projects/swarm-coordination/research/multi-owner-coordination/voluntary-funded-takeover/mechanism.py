"""Private two-type, voluntary efficient takeover with an earmarked reserve."""
from itertools import product

W=tuple(product(range(2),repeat=2))
E=(1,1,0,1) # c_lo<v_lo<c_hi<v_hi
ix=lambda i,j:2*i+j

def gate(cost,val,margin):
    l,h=cost;a,b=val
    assert 0<=l<a<h<b
    if margin>min(h-l,b-a,a):return None
    return ((a-margin,a-margin,0,b-margin),(l+margin,h+margin,0,h+margin))

def validate(X,P,Q,c,v,d,r):
    for i,j in W:
        k=ix(i,j)
        if min(P[k],Q[k])<0 or Q[k]-P[k]>r:return False
        if not X[k] and (P[k] or Q[k]):return False
        u=v[j]*X[k]-P[k];w=Q[k]-c[i]*X[k]
        if X[k] and min(u,w)<d:return False
        b=ix(i,1-j);s=ix(1-i,j)
        if u<v[j]*X[b]-P[b] or w<Q[s]-c[i]*X[s]:return False
    return True

def direct(X,c,v,d,r):
    # Difference constraints x[l]-x[m] <= b, common node 8 fixed by subtraction.
    C=[];z=8
    def le(l,m,b):C.append((m,l,b))
    for i,j in W:
        k=ix(i,j);p=k;q=4+k
        le(z,p,0);le(z,q,0);le(q,p,r)
        if X[k]:
            le(p,z,v[j]-d);le(z,q,-c[i]-d)
        else:
            le(p,z,0);le(q,z,0)
        b=ix(i,1-j);s=ix(1-i,j)
        le(p,b,v[j]*(X[k]-X[b]))
        le(4+s,q,c[i]*(X[s]-X[k]))
    x=[0]*9
    for i in range(9):
        changed=False
        for a,b,w in C:
            if x[b]>x[a]+w:
                x[b]=x[a]+w;changed=True
        if not changed:
            y=[t-x[z] for t in x]
            assert validate(X,y[:4],y[4:8],c,v,d,r)
            return y[:4],y[4:8]
    return None

def verify():
    n=0
    import itertools
    for l,a,h,b in itertools.combinations(range(8),4):
        for d in range(5):
            cand=gate((l,h),(a,b),d)
            for r in range(12):
                possible=cand is not None and h-a+2*d<=r
                assert (direct(E,(l,h),(a,b),d,r) is not None)==possible,((l,a,h,b),d,r)
                if possible:assert validate(E,*cand,(l,h),(a,b),d,r)
                n+=1
    feasible=[]
    for X in product((0,1),repeat=4):
        # Count only lawful voluntary efficiency-domain service, never
        # force an inefficient transaction as a successful recovery.
        if any(x>e for x,e in zip(X,E)):continue
        if direct(X,(0,2),(1,3),0,0):feasible.append((sum(X),X))
    assert max(s for s,_ in feasible)==2
    print(n,"exact difference-constraint comparisons; zero reserve serves at most two positive type pairs")
if __name__=="__main__":verify()
