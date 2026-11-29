import sys
from collections import Counter,defaultdict
from identification import *
def driver(f):
    signatures=defaultdict(Counter);sol={};mission=set();c=Counter()
    for line in f:
        if line.startswith("mission"):
            _,t,p,on,late=line.split()
            t,p,on,late=map(int,(t,p,on,late))
            assert bool(on)==(t==p) and late==1
            mission.add((t,p,on))
            continue
        *xs,a,b,d=line.split()
        j,k,t,edge,dither,cap,reserved,cut=map(int,xs)
        w=(0,j,k,t); pair_index=(*OLD,*BRIDGE)[edge]
        assert d==("D423" if edge==2 else "D4")
        paired=b!="-"
        assert a!="-"
        assert paired==(not cut and (edge!=2 or cap==8 or reserved))
        if paired: assert (int(a[1])^int(b[1]))==pair(w,pair_index)
        signatures[cap,reserved,cut,edge,w][a,b,d]+=1
        if paired:
            sol.setdefault((cap,reserved,cut,w),{})[pair_index]=int(a[1])^int(b[1])
        c["native calibration trials"]+=1
        if edge==2:c[f"bridge paired cap {cap}, reserved {reserved}"]+=paired
    hist=[(0,0,0,0),(0,0,1,1)]
    for edge,cut in product(range(3),range(2)):
        assert signatures[6,0,cut,edge,hist[0]]==signatures[6,0,cut,edge,hist[1]]
    for w in MS:
        assert using(tuple(sol[6,0,0,w]),w) is None
        table=sol[6,1,0,w]
        picked=table[(0,1)]^table[(1,2)]^table[(2,3)]
        assert (target(w),picked,1) in mission
        assert (target(w),1-target(w),0) in mission
    assert len(mission)==4
    audit()
    for k,v in sorted(c.items()):print(k,v)
    print("four mission arms; a false forecast was safe but missed timely service")
if __name__=="__main__":
    with open(sys.argv[1]) as ff:driver(ff)
