"""Passively generate raw gaps from the actual stipulated physical prefix."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
import sys
sys.path.append(sys.argv[1])
from envelope import split,witness
from audit import direct_walk
from observe import feasible,true_bin_possible,quantized_common,audit

def raw_gap(seg,g,d,t):
    pre,_=split(seg,t)
    S=sum(h*c for h,c in seg)
    # This is genuinely the current physical position difference computed
    # from each robot's state, without a sign oracle in the decoder.
    x=F(0);y=g
    p=(S-d)/2;q=(S+d)/2
    for h,c in pre:
        b=c/2;x+=p*h-b*h*h/2;y+=q*h-b*h*h/2
        p-=b*h;q-=b*h
    return y-x

def sign_compatible(mode,values,t,a,eps,k,width):
    if mode.startswith("raw"):
        return tuple(s for s in (1,-1) if feasible(values,t,a,s,eps,k))
    bins=tuple(int(v//width) for v in values)
    return tuple(s for s in (1,-1) if true_bin_possible(t,bins,a,s,eps,k,width))

def main():
    audit()
    early=[(F(1),F(1)),(F(1),F(0)),(F(1),F(1))]
    late=[(F(1),F(0)),(F(2),F(1))]
    c=Counter()
    pairs=(F(0),F(1,2));g=F(2);a=F(1,2);eps=F(1);kk=F(1,4);M=F(2,3)
    for pl,s,base,de,delay,mode in product(range(2), (1,-1), (F(-1,4),F(0),F(1,4)),
                    (F(-1,8),F(0),F(1,8)), (F(1,16),F(1,4)),
                    ("rawDrift","rawIndependent","coarseBins","fineBins")):
        plan=(early,late)[pl]
        k=None if mode=="rawIndependent" else kk
        width=F(1,2) if mode=="coarseBins" else F(1,32)
        analog=[raw_gap(plan,g,s*a,t)-g+e for t,e in zip(pairs,(base,base+de))]
        assert feasible(analog,pairs,a,s,eps,k)
        choices=sign_compatible(mode,analog,pairs,a,eps,k,width)
        assert s in choices
        tau=pairs[-1]+delay
        if len(choices)>1:
            c[mode,pl,delay,"ambiguous"]+=1;continue
        cmds=witness(plan,a,g,M,M,tau)
        if cmds is None:
            c[mode,pl,delay,"after physical cut"]+=1;continue
        end=direct_walk(plan,a*choices[0],g,g-M,g+M,cmds[0 if choices[0]==1 else 1])
        assert abs(end-g)<=M
        c[mode,pl,delay,"safe modeled rest"]+=1
    for k,v in sorted(c.items()):print(*k,v)
    assert c["rawDrift",0,F(1,4),"after physical cut"]==18
    assert c["rawDrift",1,F(1,4),"safe modeled rest"]==18
    assert c["rawIndependent",0,F(1,16),"ambiguous"]==18
    assert c["fineBins",0,F(1,16),"safe modeled rest"]==18
    assert c["coarseBins",0,F(1,16),"ambiguous"]>0
    print("both temporal and deadline obstructions exercised without a radio packet")
if __name__=="__main__":main()
