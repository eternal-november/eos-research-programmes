from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction as F
from bisect import bisect_left
import sys
from residual import audit,odds,export,path,oracle,QUOTAS,T,LETTERS,future

def make_fixture():
    representatives={}
    for a,b in product(range(65),repeat=2):
        o=odds((64,64),a,b)
        representatives.setdefault(export(QUOTAS,o),(a,b,int(o<=T)))
    assert len(representatives)==10
    for rank,(a,b,yes) in sorted(representatives.items()): print(a,b,rank,yes)

def audit_wire(f):
    stats=defaultdict(Counter)
    for line in f:
        a,b,r,y,cap,arm,w,g,h,d=line.split()
        a,b,r,y,cap,arm,g,h=map(int,(a,b,r,y,cap,arm,g,h))
        k=(cap,arm);stats[k]["traces"]+=1
        assert (d=="D423");stats[k]["old_delivered"]+=1
        current=odds((64,64),a,b)
        answer=None
        if g>=0:
            stats[k]["received"]+=1
            if arm==2:
                n=g*256+h
                answer=oracle(odds((64,64),*divmod(n,65)),w)
            elif arm==0:
                answer=bool(g-ord("0"))
            else:
                c=g-ord("0")
                assert c==r
                if arm==1:answer=path(QUOTAS,c,w)
                else:
                    # Direct equivalent minimization: one fixed canonical
                    # odds for each response vector to every possible word.
                    answer=oracle(native[c],w)
            truth=oracle(current,w)
            if arm!=0:assert answer==truth
            stats[k]["confirmed"]+=answer==truth
            stats[k]["accepted"]+=bool(answer)
            stats[k]["false_accept_if_reused"]+=answer and not truth
            stats[k]["false_refusal_if_reused"]+=truth and not answer
    for key,g in sorted(stats.items()):
        print(key,sorted(g.items()))
    assert all(stats[c,1]==stats[c,3] for c in (6,7,9))

def main(f):
    audit()
    rows={}
    questions=list(future(QUOTAS))
    for a,b in product(range(65),repeat=2):
        o=odds((64,64),a,b)
        vector=tuple(oracle(o,w) for w in questions)
        rows.setdefault(vector,o)
    # Pick independently under the direct threshold-word profile, not
    # by storing raw history at the receiver.
    global native
    native={i:o for i,o in enumerate(sorted(rows.values()))}
    audit_wire(f)
if __name__=="__main__":
    if sys.argv[1]=="--fixture":make_fixture()
    else:
        with open(sys.argv[1]) as f:main(f)
