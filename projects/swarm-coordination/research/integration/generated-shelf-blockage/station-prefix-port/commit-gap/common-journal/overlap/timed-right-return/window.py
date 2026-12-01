"""Keep future committed receiver charges when suggesting a real right slot."""
from fractions import Fraction as Q

def advise(old,choices,style,cap=6):
    old=[(name,Q(t),int(b)) for name,t,b in old]
    for name,t in choices:
        extra=(name,Q(t),1)
        if style=='literal':
            prefix=[]
            feasible=True
            for channel,at,size in sorted([*old,extra],key=lambda r:r[1]):
                used=sum(n for c,z,n in prefix if channel==c and at-z<=1)
                if used+size>cap:feasible=False
                prefix.append((channel,at,size))
            if feasible:return [name,str(Q(t))]
        else:
            # Only this candidate's recipient can change. Keep every
            # old load at an affected time, not only the current counter.
            local=[(x,z) for r,x,z in old if r==name]
            T=extra[1]
            if all(sum(n for v,n in (*local,(T,1)) if 0<=u-v<=1)<=cap
                   for u in (T,*(a for a,_ in local if T<=a<=T+1))):
                return [name,str(T)]
    return None
