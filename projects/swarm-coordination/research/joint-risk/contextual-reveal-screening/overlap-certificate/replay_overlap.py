"""Apply source proofs at the inherited model's risk gate before certification."""
from fractions import Fraction as Q
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
from clock_source import Scope
from risk_port import Port,Unqualified
import inherited as src

def verify():
    counts=Counter()
    witness=None
    portals=[json.loads(l) for l in Path('PORTAL.jsonl').read_text().splitlines()]
    for i,p in enumerate(portals):
        for n in (4,6,8,10,12):
            worlds=set(range(n))
            event=src.requests(p,n)
            for old in combinations(range(n),n//2):
                A=set().union(*(event(j,k) for k,j in enumerate(old)))
                x,y,*_=sorted(worlds-A)
                for mode,d in product(('good','aliased'),(min(A),x)):
                    scope=Scope(p,n,old,mode,d)
                    control=Port(scope,scope.cap)
                    best=Q(1)
                    cell0=({x,*sorted(worlds-{x,y})[:n//2-1]} if mode=='good'
                            else {x,y,*sorted(worlds-{x,y})[:n//2-2]})
                    cells=(cell0,worlds-cell0)
                    options=(event(x,n),event(y,n))
                    for policy in scope.policies():
                        reports=scope.margins(policy)
                        extra=event(d,n+1)|set().union(*(c&options[j] for c,j in zip(cells,policy)))
                        expected=max(Q(len((A|extra)-{v}),n-1) for v in worlds)
                        good,exact,_,independent=control.check(policy,reports,scope.exact(policy))
                        _,upper,_,_=control.check(policy,reports)
                        assert exact==expected and exact<=upper and good==(exact<=scope.cap)
                        best=min(best,exact)
                        counts['policy checks']+=1
                        counts['law vertex checks']+=n
                        counts['marginal-only false refusals']+=good and upper>scope.cap
                        r=scope.covered(policy)
                        assert (r is not None)==(extra<=A)
                        if r is not None:
                            assert control.check(policy,reports,r)==control.check(policy,reports,scope.exact(policy))
                            counts['one implication suffices']+=1
                        if (i,n,old,mode,d,policy)==(0,4,(0,1),'good',0,(1,0)):
                            witness=(str(exact),str(upper),str(independent))
                    assert best==scope.reference
                    counts['source comparisons']+=1

    assert witness==('2/3','1','5/6')
    assert counts['source comparisons']==sum(src.total(p) for p in portals)
    accepting=Scope(portals[0],4,(0,1),'good',0)
    same_but_new=Scope(portals[0],4,(0,1),'good',0)
    view=accepting.margins((0,1))
    att=accepting.covered((1,0))
    for scope,policy,m,receipt in (
        (accepting,(0,1),view,att),
        (same_but_new,(1,0),same_but_new.margins((1,0)),att),
        (accepting,(1,0),tuple(list(accepting.margins((1,0)))),att)
    ):
        try:Port(scope,scope.cap).check(policy,m,receipt)
        except Unqualified:pass
        else:raise AssertionError('scope or policy re-pairing accepted')
    return {'counts':dict(counts),'witness':dict(zip(('source','marginal-only','independent'),witness))}

if __name__=='__main__':print(json.dumps(verify(),sort_keys=True))
