"""Exact finite discretionary-inspection control, civil model only."""
from fractions import Fraction as F
from itertools import product

def qualifies(q_n,q_r,q_a,c,d,b,cap,kind):
    q={"finding":F(0),"complete":q_n,"attempt":q_a}[kind]
    return q*cap > c and q_r*b > d

def exhaustive():
    probs=[F(0),F(1,4),F(1,2),F(1)]
    verdicts=0
    for q_n,q_r,q_a,c,d,b,cap in product(probs,probs,probs,(1,2),(1,2),(2,3,4),(1,2,3,4)):
        for kind in ("finding","complete","attempt"):
            # Independent optimization over fees and pure strategies. True
            # refusal findings are the only funded outcome in the first mode.
            candidates=[]
            for fee in range(cap+1):
                outcomes = {"finding":(F(0),q_r*fee),
                            "complete":(q_n*fee,q_r*fee),
                            "attempt":(q_a*fee,fee)}[kind]
                for audit in (False,True):
                    if d >= (q_r*b if audit else 0):
                        continue
                    if ((outcomes[0]-c>0) if audit else (outcomes[0]-c<0)):
                        candidates.append(fee)
            assert bool(candidates)==qualifies(q_n,q_r,q_a,c,d,b,cap,kind)
            verdicts+=1
    return verdicts

def mixed(pi,q,c,d,b,fee):
    assert F(0)<pi<1 and q*fee>c
    refusal=c*(1-pi)/(pi*(q*fee-c))
    audit=d/(q*b)
    assert F(0)<refusal<1 and F(0)<audit<1
    posterior=pi*refusal/(1-pi+pi*refusal)
    assert posterior*q*fee==c and audit*q*b==d
    return refusal,audit

if __name__=="__main__":
    print(exhaustive(),"strict game/fee cases match the exact condition")
    r,a=mixed(F(1,2),F(1),F(1),F(1),F(3),F(3))
    print("Refusal-funded illustrative mixed equilibrium: refusal",r,"audit",a)
