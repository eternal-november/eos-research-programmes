"""Exact distinct incentives for obtaining and using a lawful decision record."""
from fractions import Fraction as F
from itertools import product

def play(c,q,d,a,x,b,y):
    # Identified deviation supports may be different. In particular,
    # probability of observing a lost grant is not evidence of a skipped read.
    spend=-c-q*d
    skip=-a*x
    query_and_refuse=-c-q*b*y
    # At zero chance the later decision is not reachable under this support.
    return (not q or d<b*y) and spend>skip and (not q or spend>query_and_refuse)

def claim(c,q,d,a,x,b,y):
    return (not q or d<b*y) and a*x>c+q*d

n=0
for c,q,d,a,x,b,y in product(range(3),[F(0),F(1,2),F(1)],range(3),
                             [F(0),F(1,2),F(1)],range(5),
                             [F(0),F(1,2),F(1)],range(5)):
    assert play(c,q,d,a,x,b,y)==claim(c,q,d,a,x,b,y)
    n+=1
# Raising only the post-observation charge can never deter skipping.
for y in range(20):
    assert not play(1,F(1,2),1,0,0,1,y)
assert not play(1,F(1,2),1,F(1,2),3,F(1,2),3)
assert play(1,F(1,2),1,F(1,2),4,F(1,2),3)
print(n,"exact comparisons: both subgames and strict thresholds agree.")

# A conventional payment can remove the need to detect omission.
# With no fines and a performance toll t per successful eligible grant,
# strict effort is q*(t-d)>c and strict grant (when reachable) t>d.
for c,q,d,t in product(range(4),[F(0),F(1,2),F(1)],range(4),range(8)):
    aligned=(not q or t>d) and -c+q*(t-d)>max(0,-c)
    bound=q>0 and t>d+F(c)/q
    assert aligned==bound
print("384 offer comparisons: a high enough performance toll removes the omission charge when permitted.")
