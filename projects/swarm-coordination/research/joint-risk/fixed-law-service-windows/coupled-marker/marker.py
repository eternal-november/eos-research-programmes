"""Two matched channel couplings, not measured receiver characteristics."""
from fractions import Fraction as F
from itertools import product

def histories(theta,variant):
    for canonical,u in product((0,1),range(4)):
        vulnerable=canonical==theta
        old=u==0
        late=old or (vulnerable and u==1)
        marker=not vulnerable or u==(1 if variant=='danger' else 2)
        yield canonical,vulnerable,old,late,marker,F(1,8)

def evaluate(a,history):
    risk=success=F(0)
    for i,v,old,late,seen,p in history:
        q=a[i][seen]
        risk+= p if old else p*q*late
        success+=p*q*(not old and not late)
    return risk,success

if __name__=="__main__":
    laws={j:[tuple(histories(t,j)) for t in (0,1)] for j in ('danger','nonfailure')}
    for h in laws.values():
        for rows in h:
            for group,want in ((True,F(1,4)),(False,1)):
                assert sum(p*seen for _,v,_,_,seen,p in rows if v==group)*2==want
    assert tuple(laws['danger'][0])!=tuple(laws['nonfailure'][0])
    cap=F(5,16)
    for test,want in ((('danger',),(F(7,16),(F(1),F(1,2)))),
                      (('nonfailure',),(F(9,16),(F(1,2),F(1)))),
                      (('danger','nonfailure'),(F(5,16),(F(1,2),F(1,2))))):
        arms=[w for j in test for w in laws[j]]
        rows=[]
        for a in product((F(0),F(1,4),F(1,2),F(3,4),F(1)),repeat=4):
            q=(a[:2],a[2:])
            results=[evaluate(q,w) for w in arms]
            # Preserve max over true laws; no choice of theta after seeing the cue.
            if all(r<=cap for r,s in results):
                rows.append((min(s for r,s in results),q))
        assert max(r[0] for r in rows)==want[0]
        assert (want[0],(want[1],want[1])) in rows
        print('+'.join(test),'optimum',want)
