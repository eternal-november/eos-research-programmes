from fractions import Fraction as F
from itertools import product
from envelope import admissible,construct,witness,integrate,split

def direct_walk(segments,d,g,L,U,cmd,with_extrema=False):
    """Independent verifier recomputes physical trajectories and checks
    exact cap profile and all stationary points of each gap parabola."""
    total=sum(h*c for h,c in segments)
    from collections import deque
    queue=deque((h,c) for h,c in segments if h)
    vr=(total-d)/2;vf=(total+d)/2
    pr=F(0);pf=g
    low=high=g
    for h,c,u in cmd:
        assert h>=0 and abs(u)<=c
        if not h:continue
        dur,expected=queue.popleft()
        assert c==expected and dur>=h
        if h!=dur:queue.appendleft((dur-h,expected))
        br=(c+u)/2;bf=(c-u)/2
        pre=pf-pr
        test=[pre,pre+(vf-vr)*h+u*h*h/2]
        if u!=0:
            when=(vr-vf)/u
            if 0<when<h:test.append(pre+(vf-vr)*when+u*when*when/2)
        low=min(low,*test);high=max(high,*test)
        assert L<=low<=high<=U
        pr+=vr*h-br*h*h/2;pf+=vf*h-bf*h*h/2
        vr-=br*h;vf-=bf*h
        assert vr>=0 and vf>=0
    assert not queue and vr==vf==0
    return (pf-pr,low,high) if with_extrema else pf-pr

def general():
    checks=0;bad=0;synth=0
    caps=list(product((F(0),F(1,2),F(1),F(2)),repeat=3))
    for durations,profile in product(((F(1),)*3,(F(1,2),F(1),F(3,2))),caps):
        seg=tuple(zip(durations,profile));C=sum(h*c for h,c in seg)
        if not C:continue
        for z,l,u in product((F(-1),F(-1,2),F(0),F(1,2),F(1)),(F(1,4),F(1),F(2)),(F(1,4),F(1),F(2))):
            d=z*C;g=F(3);L=g-l;U=g+u
            ans=admissible(seg,d,g,L,U)
            if ans is None:
                bad+=1;continue
            lo,hi=ans
            for q in (F(0),F(1,7),F(1,2),F(1)):
                y=lo+q*(hi-lo)
                assert direct_walk(seg,d,g,L,U,construct(seg,d,g,L,U,y))==y
                checks+=1
        for d,M,H,t in product((C/4,C/2),(F(1),F(2),F(3)),(F(0),F(1,2),F(1)),
                                       (F(0),F(1,2),F(1),F(3,2),F(2))):
            if H>M:continue
            p=witness(seg,d,F(3),M,H,t)
            if p is None:continue
            for signs,cmd in zip((d,-d),p):
                y=direct_walk(seg,signs,F(3),3-M,3+M,cmd)
                assert abs(y-3)<=H
                synth+=1
    print("variable-capacity terminal trajectories",checks,"margin ruled out",bad)
    print("hidden-sign trajectories with terminal bands",synth)

def examples():
    S=[(F(1),F(1)),(F(1),F(0)),(F(1),F(1))]
    L=[(F(1),F(0)),(F(2),F(1))]
    assert admissible(S,F(1),F(2),F(1),F(3))==(F(9,4),F(3))
    assert admissible(L,F(1),F(2),F(1),F(3)) is None
    assert integrate(S,F(1),"stop")[0]==F(1,2)
    assert integrate(L,F(1),"stop")[0]==F(3,2)
    print("same total, early or late:",[str(integrate(a,F(1),"stop")[0]) for a in (S,L)])
    d=F(1,2);g=F(2);M=F(2,3);H=M
    for f in (S,L):
        assert witness(f,d,g,M,H,F(0)) is not None
    assert witness(S,d,g,M,H,F(3,4)) is None
    assert witness(L,d,g,M,H,F(3,4)) is not None
    for seg,t in ((S,F(25,36)),(L,F(13,12))):
        p=witness(seg,d,g,M,H,t)
        assert p is not None
        assert witness(seg,d,g,M,H,t+F(1,10000)) is None
        for w,s in zip((d,-d),p):
            end,lo,hi=direct_walk(seg,w,g,g-M,g+M,s,True)
            assert max(hi-g,g-lo)==M
    print("notice at 3/4: first profile no, second yes, both immediate yes")
    print("sharp notice boundaries",F(25,36),F(13,12))

if __name__=="__main__":
    general();examples()
