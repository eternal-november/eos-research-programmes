import sys
from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction as F
from risk import score,likelihood,PRIORS,BASE,MUNION,audit,solve_admissions,optimal_randomized,original_order_optimum

CAPS=(F(1,4),F(1,3),F(2,5))
def count(raw):
    return tuple(sum(c!="-" for c in raw[i:i+2]) for i in (0,2)),tuple(
        sum(c=="1" for c in raw[i:i+2]) for i in (0,2))

def decode(v):
    if v=="-":return None
    if v[0]=="R":return count(v[1:])
    if v[0]=="C":
        q=int(v[1]);return (2,2),divmod(q,3)
    if v[0]=="B":
        q=int(v[1]); k=divmod(q,3);return (2,2),(k[1],k[0])
    q=ord(v[1])-ord("A");return (2,2-(q//9)),divmod(q%9,3)

def explicit(p,rs):
    ns,ks=rs
    w=[(1-p)*likelihood(ns,ks,0),p*likelihood(ns,ks,1)]
    return sum(a*b for a,b in zip(w,MUNION))/sum(w)

def main():
    audit()
    c=defaultdict(Counter)
    joint=defaultdict(F)
    controlled=defaultdict(F)
    policy={}
    for ns in ((2,2),(2,1)):
        selected,metrics=solve_admissions(ns,F(1,3),F(5,32))
        policy[ns]=selected
        print("precomputed cap-aware policy",ns,sorted(selected),[[str(a),str(b)] for a,b in metrics])
        rf,ru,coins=optimal_randomized(ns,F(1,3),F(5,32))
        raw,rawpolicy=original_order_optimum(ns,F(1,3),F(5,32))
        assert metrics[1][1]<=raw<=ru and rf<=F(5,32)
        print("stronger interfaces",ns,str(raw),str(ru),[(k,str(f)) for k,f in coins])
    mis=Counter()
    for row in open(sys.argv[1]):
        i,b,arm,collect_lost,export_lost,h,v,d=row.split()
        i,b,arm,collect_lost,export_lost=map(int,(i,b,arm,collect_lost,export_lost))
        tag=(b,arm,collect_lost,export_lost);c[tag]["trials"]+=1
        direct=count(h[1:]); got=decode(v)
        assert d=="D423";c[tag]["old_delivered"]+=1
        assert got is None or got==direct
        if got is not None:
            assert score(*got)==max(explicit(p,got) for p in PRIORS)
            c[tag]["qualified"]+=1
            if got[0]==(2,1):
                for qi,q in enumerate(CAPS):
                    # Independent unread samples carry no sign/evidence here.
                    mis[qi]+=int(score((2,2),got[1])<=q<score(*got))
        # Audit the same fixed prior over every realized physical branch.
        # Missing at collection is independent of source bit in this fixture.
        for qi,q in enumerate(CAPS):
            take=got is not None and score(*got)<=q
            c[tag,f"a{qi}"]["admit"]+=int(take)
            for pidx,p in enumerate(PRIORS):
                n,k=count("".join(str((i>>j)&1) for j in range(4)))
                for m in (0,1):
                    for x in range(8):
                        fail=x==0 or (take and m==1 and x<4)
                        if fail:joint[tag,qi,pidx]+=likelihood(n,k,m)*(p if m else 1-p)/8
                        if qi==1:
                            accepted=got is not None and got[1] in policy[got[0]]
                            fail2=x==0 or (accepted and m==1 and x<4)
                            good=accepted and not fail2
                            v0=likelihood(n,k,m)*(p if m else 1-p)/8
                            if fail2:controlled[tag,pidx,False]+=v0
                            if good:controlled[tag,pidx,True]+=v0
    for b,s,e in product((5,6,9),(0,1),(0,1)):
        assert c[b,0,s,e]==c[b,1,s,e]
        for q,p in product(range(len(CAPS)),range(2)):
            assert joint[(b,0,s,e),q,p]==joint[(b,1,s,e),q,p]
    for (tag,pidx,good),val in controlled.items():
        if not good:assert val<=F(5,32)
    for tag in ((6,3,0,0),(6,3,1,0),(6,3,1,1)):
        print("cap-aware plant audit",tag,
            [[str(controlled[tag,p,b]) for b in (False,True)] for p in range(2)])
    assert score((2,2),(0,1))==F(1,4)
    assert score((2,1),(0,1))==F(7,20)
    assert mis[1]>0
    print("unread-as-negative unsafe over-admissions by public menu",dict(sorted(mis.items())))
    for b,arm in product((5,6,9),range(4)):
        # Policy is frozen before which allowed transport condition occurs.
        # It must work across each declared availability condition and
        # each possible fixed prior, not choose a fresh law per observation.
        maxima=[max(joint[(b,arm,s,e),q,p]
                    for s,e,p in product(range(2),repeat=3)) for q in range(len(CAPS))]
        okay=[str(q) for q,m in zip(CAPS,maxima) if m<=F(5,32)]
        print("original cap",b,arm,[str(x) for x in maxima],okay)
    for b,arm,s,e in sorted(x for x in list(c) if len(x)==4 and all(isinstance(y,int) for y in x)):
        tag=(b,arm,s,e)
        assert c[tag]["old_delivered"]==16
        print(tag,sorted(c[tag].items()),[(str(joint[tag,q,0]),str(joint[tag,q,1])) for q in range(len(CAPS))])
if __name__=="__main__":main()
