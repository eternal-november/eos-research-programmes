"""Composable exact off-path reserve in the private two-type takeover family."""
from itertools import product
LOLO,LOHI,HILO,HIHI=range(4)
C=(0,2)
V=(1,3)
TABLE=((1,1,0),(1,1,2),(0,0,0),(1,3,2)) # allocation, payer charge, supplier receipt
ZERO=(0,0,0)
def ndef(r):return sum(z==LOHI for z in r)
def flip(r,j,side):
    # Seller cost bit is 2; buyer value bit is 1.
    return (*r[:j],r[j]^(2 if side==0 else 1),*r[j+1:])

def mechanism(r,k,robust):
    if not robust:
        return tuple(TABLE[z] for z in r) if ndef(r)<=k else (ZERO,)*len(r)
    return tuple(TABLE[z] if ndef(r)-(z==LOHI)<=k else ZERO for z in r)

def utility(true,out,side):
    x,p,q=out
    return q-C[true//2]*x if side==0 else V[true%2]*x-p

def reserve(out):
    return sum(max(0,q-p) for x,p,q in out)

def verify():
    audited=0
    for n in range(1,6):
        allr=list(product(range(4),repeat=n))
        for k in range(n+1):
            for robust in (False,True):
                outcomes={r:mechanism(r,k,robust) for r in allr}
                assert max(map(reserve,outcomes.values()))==min(n,k+int(robust))
                for r in allr:
                    truth=ndef(r)<=k
                    if truth:
                        assert outcomes[r]==tuple(TABLE[z] for z in r)
                    if truth or robust:
                        for j,z in enumerate(r):
                            for side in (0,1):
                                u=utility(z,outcomes[r][j],side)
                                assert u>=0 and u>=utility(z,outcomes[flip(r,j,side)][j],side)
                                audited+=1
    print(audited,"own-report comparisons, exact reserves k and min(n,k+1) through five contracts")
if __name__=="__main__":verify()
