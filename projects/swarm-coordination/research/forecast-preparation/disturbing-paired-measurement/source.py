"""Replay the timing side-effect in the pinned broker, with two distinct sinks."""
from collections import Counter
from fractions import Fraction as F
from subprocess import run
from bridge import interval
import sys

# Each pair is (failure at deployed cut, failure after protected pairing).
# Paired read is an authored barrier before the send, not a broker feature.
BG={(0,0):None,(1,0):9,(0,1):12,(1,1):10}
Q=[(0,0)]*10+[(0,1)]*2+[(1,0)]*2+[(1,1)]*2
LOW=[(0,0)]*10+[(1,1),(0,0),(0,0),(1,1)]+[(1,1)]*2
HIGH=[(1,0),(0,1)]+[(0,0)]*8+[(0,1)]*2+[(1,0)]*2+[(0,1),(1,0)]

def one(p,q,probe,backup=False):
    # The intact old diagnostic D sends at 0. An author's background
    # schedule supplies independently timed B. Deadline=probe at 10 or
    # 18. Two World instances model independent actual receiver budgets;
    # the empirical joint law couples their background schedules.
    jobs=[(0,1,"P","D")]
    bg=BG[p,q]
    if bg is not None:jobs.append((bg,1,"P","B"))
    jobs.append((probe,1,"Q","R"))
    jobs.sort(key=lambda r:r[0])
    line=lambda cap,rows:f"{cap} {len(rows)} "+" ".join(" ".join(map(str,r)) for r in rows)
    return (line(1,jobs),jobs,(line(1,[(probe,1,"Q","R")]) if backup else None))

def execute(wire,forms):
    inputs=[]
    for line,_,backup in forms:
        inputs.append(line)
        if backup:inputs.append(backup)
    raw=iter(run([wire],input="\n".join(inputs)+"\n",text=True,capture_output=True,check=True).stdout.splitlines())
    outcome=[]
    for _,jobs,backup in forms:
        row=next(raw).split()
        assert len(row)==len(jobs) and row[0]=="P:D"
        ix=next(i for i,r in enumerate(jobs) if r[-1]=="R")
        failed=(row[ix]!="Q:R")
        if backup:
            assert next(raw)=="Q:R"
            failed=False
        outcome.append(int(failed))
    assert next(raw,None) is None
    return list(zip(outcome[::2],outcome[1::2]))

def run_arm(wire,P,probe,backup=None):
    return execute(wire,[one(p[i],q[i],probe,backup==i) for p,q in zip(P,Q) for i in range(2)])

def main(wire):
    # In the paired arm protected receipt equivalence is pointwise, not
    # just equal aggregate frequencies. Original one-branch laws agree
    # for every adaptive sequence of choices on i.i.d. fresh episodes.
    for name,p,expected in [("common",LOW,F(1,4)),("spread",HIGH,F(1,2))]:
        assert run_arm(wire,p,10)==p
        assert run_arm(wire,p,18)==Q
        assert Counter(sum(x) for x in p)[0]==16*(1-expected)
        df=[sum(x[i]!=y[i] for x,y in zip(p,Q)) for i in range(2)]
        assert df==[2,2]
        for i in (0,1):
            assert sum(x[i] for x in p)==sum(x[i] for x in Q)==4
        staged=run_arm(wire,p,10,backup=0)
        assert sum(any(x) for x in staged)==4
        print(name,"deployment",expected,"paired 3/8; mismatch 1/8 each; staged 1/4")
    assert interval(F(1,4),F(1,4),F(1,4),F(1,4),F(1,8),F(1,8),F(1,8))==(0,F(1,4))
    print("two equal fixed-experiment transcript laws; opposite cap verdicts; one reserved sink repairs")
    print("retained old diagnostic in every branch/source/counterfactual replay")
if __name__=='__main__':main(sys.argv[1])
