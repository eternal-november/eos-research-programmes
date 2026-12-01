"""The same two fixed arms need not determine the best contingent rule."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from paired_gate_response import run
from gate_response_binding import STRONG

# Equal support over eight common trial identities (four per precursor).
# Both sets spend one hazard in each precursor group; they differ on
# whether the earlier carried report fails on a rescued closed panel.
OLDDROP=(frozenset((0,4)),frozenset((3,7)))
TARGET_FEE=Q(1,16)
ACTION_FEE=Q(1,2)

def trial(k,drops,arm,score=False):
    # Neither chosen arm nor the qualified precursor consults the eventual
    # older report result. It is produced separately after actuation.
    return run(1,3,k//4,int(k in STRONG),arm,deploy=score,second_report=k not in drops)

def law_of_fixed_arms(drops):
    fixed=[]
    for a in (0,1):
        res=[trial(k,drops,a) for k in range(8)]
        assert all(act==a and y==bits[1] for bits,act,y,_ in res)
        fixed.append(res)
    return tuple(fixed)

def exported(untreated,applied):
    # The three count exporters stay within the same predeclared design
    # cohort and the same scope of prior report semantics. No future
    # success/failure bit is an actor's runtime input.
    assert len(untreated)==len(applied)==8
    assert all((x[0][0],x[-1])==(y[0][0],y[-1]) for x,y in zip(untreated,applied))
    p=Q(sum(bits[0] for bits,_,_,_ in untreated),8)
    prior=Q(sum(not success for _,_,_,success in untreated),8)
    a=Q(sum(bits[0] and success for bits,_,_,success in untreated),8)
    m=Q(sum((bits[0]!=bits[1]) and success for bits,_,_,success in applied),8)
    y=Q(sum(terminal and success for _,_,terminal,success in applied),8)
    new=(a+m-y)/2
    return prior+a, new, p

def score(run,fee):
    return sum(Q(bool(y or not older))+ACTION_FEE*a for _,a,y,older in run)/8+fee

def policy(fixed_record):
    baseline,rescued,p=exported(*fixed_record)
    target=baseline-rescued+ACTION_FEE*p+TARGET_FEE
    return (target,'targeted') if target<baseline else (baseline,0)

def direct(drops):
    options=[]
    for a in product((0,1),repeat=2):
        choices=[]
        for k in range(8):
            u=k//4; act=a[u]; m=k in STRONG
            choices.append(Q(bool(k in drops or u^(act & m)))+ACTION_FEE*act)
        options.append((sum(choices)/8+(TARGET_FEE if a==(0,1) or a==(1,0) else 0),a))
    return min(options)

def main():
    src=tuple(map(law_of_fixed_arms,OLDDROP))
    # The two full observable fixed-arm report/failure laws agree, not just
    # raw gate or raw old-report marginals.
    for a in (0,1):
        assert Counter((y,h) for _,_,y,h in src[0][a])==Counter((y,h) for _,_,y,h in src[1][a])
    assert exported(*src[0])==(Q(5,8),Q(1,4),Q(1,2))
    assert exported(*src[1])==(Q(5,8),Q(3,8),Q(1,2))
    for i,(d,s) in enumerate(zip(OLDDROP,src)):
        v,a=policy(s)
        assert (v,a)==((Q(5,8),0),(Q(9,16),'targeted'))[i]
        replay=[trial(k,d,a,True) for k in range(8)]
        assert score(replay,TARGET_FEE if a=='targeted' else 0)==v==direct(d)[0]
        assert direct(d)[1]==((0,0),(0,1))[i]
        assert all((actual_older==(k not in d)) for k,(_,_,_,actual_older) in enumerate(replay))
    wrong=[trial(k,OLDDROP[0],'targeted',True) for k in range(8)]
    assert score(wrong,TARGET_FEE)==Q(11,16)>Q(5,8)
    print('two native joint fixed-arm report distributions agree, but optimal live conditional decisions differ')
    print('old-report-success prestate projection distinguishes choices: benefit 1/4 versus 3/8 and threshold 5/16')
    print('stale targeted deployment costs 11/16; correctly conditioned optimum 5/8')
    assert [sum(bool(y or not h) for _,_,y,h in
               (trial(k,d,'targeted',True) for k in range(8))) for d in OLDDROP]==[3,2]
    print('a joint failure cap of 1/3 is reachable only in the second design law')
if __name__=='__main__':main()
