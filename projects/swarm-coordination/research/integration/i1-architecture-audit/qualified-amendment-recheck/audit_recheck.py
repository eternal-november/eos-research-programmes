"""Scope change requires requalification, not wholesale loss of proof work."""
from itertools import product
import factors as F
from recheck import Memo,Query
from data_assays import warehouse,brake

def cap():
    names,src,bags=warehouse()
    fixed=frozenset(r for r in src if not r[names.index('shared')])
    edges=[(0,1),(0,2),(0,3)]
    states=[F.install(names,s,bags,edges) for s in (fixed,src)]
    q=Query((('late',False),),((1,'prior',1,0),(2,'ready',1,0),(3,'charged',0,4)))
    memo=Memo()
    answers=[]
    for t,s in zip(states,(fixed,src)):
        out=memo.evaluate(t,q)
        full=Memo();assert full.evaluate(t,q)==out
        answers.append((out,memo.visits,full.visits))
    assert answers[0][0]==(2,5) and answers[1][0]==(4,6)
    assert 0<answers[1][1]<answers[1][2]
    assert memo.evaluate(states[1],q)==(4,6) and memo.visits==0
    # Changing the observation or the cost question is not a hit on
    # the old claim. Preserve the new data even if the result coincides.
    for l,share,duration in product((None,False,True),repeat=3):
        obs=tuple((k,v) for k,v in zip(('late','shared','long'),(l,share,duration)) if v is not None)
        for sign in (-1,1):
            fresh=Query(obs,((3,'returned',sign,0),))
            direct=states[1].bound(dict(obs),{3:lambda r:r['returned']*sign})
            assert memo.evaluate(states[1],fresh)==direct
    return answers

def historical():
    names,bags,old,new=brake()
    a=F.install(names,old,bags,[(0,1)])
    b=F.install(names,new,bags,[(0,1)])
    memo=Memo()
    top=Query((),((1,'first',1,0),))
    assert memo.evaluate(a,top)==(len(old),1)
    assert memo.evaluate(b,top)==(len(new),1) # same upper bound, not same proof
    assert memo.visits>0
    # A report returning the same global maximum is not a proof that
    # every named local evidence cell still has an exact answer.
    groups={r[:4] for r in new}
    ambiguous=[]
    for g in groups:
        qs=tuple(zip(names,g))
        hi=Query(qs,((1,'first',1,0),))
        lo=Query(qs,((1,'first',-1,0),))
        n,v=memo.evaluate(b,hi)
        _,w=memo.evaluate(b,lo)
        assert memo.evaluate(a,hi)==a.bound(dict(qs),{1:lambda r:r['first']})
        assert (n,v)==b.bound(dict(qs),{1:lambda r:r['first']})
        if v!=-w:ambiguous.append(g)
    assert ambiguous and all(g[0] and not g[1] for g in ambiguous)

def main():
    x=cap(); historical()
    print("Stable subtree messages reused after qualified receiver-account change.")
    print("The old five-byte bound does not carry to a support that admits a shared-account six-byte demand.")
    print("Equal global extrema after the brake amendment do not preserve exact local historical inference.")
    print("All checked amended queries match complete rebuild; no runtime or I1 advantage inferred.")
if __name__=="__main__":main()
