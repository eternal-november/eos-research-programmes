"""R3b development proof kernel — not the source binding verifier."""
from fractions import Fraction as Q
from itertools import product

def summarize(rows):
    n=len(rows)
    return tuple(Q(sum(xs),n) for xs in zip(*[(u,m,u^m,u&m) for u,m in rows]))

def joint_mass(pre,flips,post):
    # Site must export exact chances on the same onset cohort and arm;
    # these scalar checks cannot authenticate that antecedent.
    b=(pre+flips-post)/2
    p01,p10,p00=flips-b,pre-b,1-pre-flips+b
    if min(b,p01,p10,p00)<0:return None
    return b

def value(p,b,c=Q(1,4),f=Q(1,16)):
    baseline=p
    conditioned=p-b+c*p+f
    return baseline,conditioned

def main():
    cases=0
    witnesses=[{} for _ in range(3)]
    for nrow in range(1,9):
        for t in product(range(nrow+1),repeat=3):
            a,b,c=t;d=nrow-a-b-c
            if d<0:continue
            rows=[(0,0)]*a+[(0,1)]*b+[(1,0)]*c+[(1,1)]*d
            p,m,y,k=summarize(rows)
            assert joint_mass(p,m,y)==k
            assert value(p,k)[1]<p if k>p/4+Q(1,16) else value(p,k)[1]>=p
            candidates=value(p,k)
            assert candidates[1]-candidates[0]==p/4+Q(1,16)-k
            if nrow==8 and Q(1,4)<=p<=Q(3,4) and candidates[0]!=candidates[1]:
                z=(p,m,y)
                for i in range(3):
                    key=tuple(v for j,v in enumerate(z) if i!=j)
                    witnesses[i].setdefault(key,set()).add(candidates[1]<candidates[0])
            cases+=1
    assert all({False,True} in ws.values() for ws in witnesses)
    print('each of the three coordinates is necessary relative to dropping it from this interface')
    weak=summarize([(0,0),(0,0),(0,0),(0,1),(1,0),(1,0),(1,0),(1,1)])
    strong=summarize([(0,0),(0,1),(0,1),(0,1),(1,0),(1,1),(1,1),(1,1)])
    assert (weak[0],weak[2])==(strong[0],strong[2])==(Q(1,2),Q(1,2))
    stale=joint_mass(weak[0],strong[1],weak[2])
    assert stale==Q(3,8)
    assert value(weak[0],weak[-1])[1]==Q(9,16)
    assert value(weak[0],stale)[1]==Q(5,16)
    print(cases,'finite cohort types: exact scalar bridge; mixed-source value can be wrong despite valid cell masses')
if __name__=='__main__':main()
