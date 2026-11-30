"""Two pinned executions, identical qualified pair laws, different mission risk."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import sqrt
import sys
from lp import bounds,law_bags,assignments

PARENT=Path(__file__).resolve().parent/'source'
sys.path.insert(0,str(PARENT))
from live import BASE,ORD,THETA,source
from radio_io import Radio

BAGS=((0,1),(1,2))
PARENTS=(None,0)
CAP=F(7,8)
AMEND=.950
B_MOD=1950
C_MOD=1700
NS=('retain','separate')
COHORTS=('isolated','coupled')

def execution(plant,case,theta,route=None):
    """Scenario worlds differ in lawful relay and older account bindings."""
    r=Radio(8)
    result={}
    selected=None
    due=sorted([(t*sqrt(2)/4096,n,t) for n in ORD for t in [BASE[n]+theta]]+[(AMEND,'old',0)])
    try:
        for time,n,q in due:
            if n=='old':
                # Complete prior diagnostic at its original deadline. The selected
                # risk policy sees its commitment, not the latent offset or route.
                dest='Private' if case=='coupled' else 'B'
                assert r.send(str(time),'Surface2',dest,b'D'*8)[:3]==(1,1,b'D'*8)
                selected=route() if callable(route) else route
                continue
            direct,relay=plant[q]
            grant=(n=='B' and q==B_MOD) or (n=='C' and q==C_MOD and case=='coupled')
            endpoint=('Side' if time<AMEND or selected=='separate' else 'Private') if n=='C' else 'Far'
            if grant and not direct:
                assert relay and r.send(str(time),n,'J',b'R')[:3]==(1,1,b'R')
                actual=r.send(str(time+1/64),'J',endpoint,b'R')
            else:
                actual=r.send(str(time),n,endpoint,b'R',not direct)
            assert actual[0]==1   # a missing delivery did not refund send capacity
            result[n]=int(actual[2] is None)
        assert r.send('2','Side','A',b'G')[:3]==(1,1,b'G')
        return tuple(result[n] for n in ORD),tuple(r.tape),selected
    finally:r.close()

def fixed(plant,case,policy):
    return [(execution(plant,case,h,policy)[0],F(1,4)) for h in THETA]

def product_risk(tbl):
    # This is the task's *negative control*. It chooses one compatible law,
    # not a theorem that the unknown fixed law has conditional independence.
    a,b=tbl
    zero_b=a[(0,0)]+a[(1,0)]
    return 1-(a[(0,0)]*b[(0,0)]/zero_b if zero_b else 0)

def main():
    plant=source({t+x for t in BASE.values() for x in THETA})
    laws={(case,act):fixed(plant,case,act) for case,act in product(COHORTS,NS)}
    def true(rows):return sum(p for x,p in rows if any(x))
    assert [true(laws[k,'retain']) for k in COHORTS]==[F(3,4),1]
    assert [true(laws[k,'separate']) for k in COHORTS]==[F(3,4)]*2
    t=law_bags(laws[COHORTS[0],"retain"],BAGS)
    assert t==law_bags(laws[COHORTS[1],'retain'],BAGS)
    assert bounds(BAGS,PARENTS,t)==(F(3,4),F(1))
    assert product_risk(t)==CAP
    print('native laws and bound interval:',*[true(laws[k,'retain']) for k in COHORTS],
          str(bounds(BAGS,PARENTS,t)), 'conditional independence:',product_risk(t))
    # A source-qualified separate route makes C-failure contained in A-or-B
    # failure. The AB table is unchanged. Do not give the optimizer a full
    # three-variable law, phase table, or candidate-specific exact survival bit.
    support={(0,0,1)}
    assert all(x not in support for k in COHORTS for x,_ in laws[k,'separate'])
    assert all(law_bags(laws[k,'separate'],((0,1),))==t[:1] for k in COHORTS)
    assert bounds(((0,1,2),(0,1)),(None,0),[None,t[0]],forbidden={0:support})==(F(3,4),)*2
    def select(form,lease,qualified):
        if bounds(BAGS,PARENTS,t,form)[1]<=CAP:return 'retain'
        if lease and qualified and bounds(((0,1,2),(0,1)),(None,0),[None,t[0]],form,
                                          forbidden={0:support})[1]<=CAP:
            return 'separate'
        return 'unresolved'
    checks=0
    for case,h,lease,qualified in product(COHORTS,THETA,(0,1),(0,1)):
        a=execution(plant,case,h,lambda:select("compact",lease,qualified))
        b=execution(plant,case,h,lambda:select("full",lease,qualified))
        assert a==b
        expected='separate' if lease and qualified else 'unresolved'
        assert a[2]==expected
        assert a[0]==laws[case,'separate' if expected=='separate' else 'retain'][THETA.index(h)][0]
        # unresolved keeps already paid and automatically delivered scheduled
        # duty effects as observed, but makes no new service guarantee.
        checks+=2
    print(checks,'matched native paired-law amendment executions; no selection sees offsets')
    print('the old paid diagnostic and independent report deliver in every execution')
if __name__=='__main__':main()
