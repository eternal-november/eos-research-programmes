"""Civil paced corridor: one monotone change of link mode while jobs continue."""
from itertools import product
from random import Random
import heapq
import json

M=tuple(product(range(2),repeat=2))
FULL=tuple(product(M,repeat=2))

def restrictions(a,b,g,P):
    # A link uses its right station port, B uses its left one.
    if P>=2*g:return (False,False)
    if a[0][1]==b[0][0] or a[1][1]==b[1][0]:return None
    return (a[1][1]==b[0][0], a[0][1]==b[1][0]) # left-right >=1, <=1

def pair(f,u,v):
    if f is None:return False
    return (not f[0] or u-v>=1) and (not f[1] or u-v<=1)

def synth(menus,limits,g,P):
    if P<g:return None
    L,U=limits[0]
    bands=[(L,U)]
    flags=[]
    for a,b,(l,u) in zip(menus,menus[1:],limits[1:]):
        f=restrictions(a,b,g,P)
        if f is None:return None
        flags.append(f)
        lower,upper=f
        if lower:u=min(u,U-1)
        if upper:l=max(l,L-1)
        if l>u:return None
        L,U=l,u
        bands.append((l,u))
    cuts=[L]
    for f,(lo,hi) in zip(reversed(flags),reversed(bands[:-1])):
        right=cuts[-1]
        lo=max(lo,right+1) if f[0] else lo
        hi=min(hi,right+1) if f[1] else hi
        assert lo<=hi and pair(f,lo,right)
        cuts.append(lo)
    return tuple(reversed(cuts))

def difference_logic(menus,limits,g,P):
    """Independent conventional difference logic on the same bounds."""
    if P<g:return None
    n=len(limits)+1
    Z=n-1
    d=[[float('inf')]*n for _ in range(n)]
    for i in range(n):d[i][i]=0
    for i,(a,b) in enumerate(limits):
        d[Z][i]=b
        d[i][Z]=-a
    for i,(a,b) in enumerate(zip(menus,menus[1:])):
        if P>=2*g:continue
        if any(a[j][1]==b[j][0] for j in (0,1)):return None
        if a[1][1]==b[0][0]:d[i][i+1]=-1
        if a[0][1]==b[1][0]:d[i+1][i]=1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    if any(d[i][i]<0 for i in range(n)):return None
    return tuple(d[Z][:-1]), d

def no_overlap(menus,cuts,g,P):
    # independent dense inquiry through every transition and both
    # steady phases. Half-open reservation occupancy, no logic tests.
    busy={}
    for job in range(max(cuts)+3):
        for e,old_new in enumerate(menus):
            a,b=old_new[job>=cuts[e]]
            when=job*P+e*g
            for v,k in ((e,a),(e+1,b)):
                ring=busy.setdefault((v,k),[])
                if any(max(when,l)<min(when+g,r) for l,r in ring):return False
                ring.append((when,when+g))
    return True

def actual(menus,cuts,supply,g,rng):
    # Compare oracle-independent local switching on an advancing queue.
    # Source-side job IDs are used only for tape checking and custody,
    # NOT to determine a local mode: the mode uses a saturating count.
    heap=[(time,3,0,j) for j,time in enumerate(supply)]
    heapq.heapify(heap)
    count=[0]*len(cuts)
    port={};owned={};stage={};done=[]
    processed=0
    while heap:
        time,kind,e,j=heapq.heappop(heap)
        if kind==3:
            if e==0:owned[j]=0
            assert owned[j]==e and e not in stage
            current=count[e]>=cuts[e]
            assert current==(j>=cuts[e])
            a,b=menus[e][current]
            ports=((e,a),(e+1,b))
            assert not any(k in port for k in ports)
            port.update((k,j) for k in ports)
            stage[e]=(j,time+g,ports)
            count[e]=min(cuts[e],count[e]+1)
            heapq.heappush(heap,(time+rng.randrange(1,g+1),0,e,j))
            heapq.heappush(heap,(time+g,1,e,j))
        elif kind==0:
            assert owned[j]==e and stage[e][0]==j
            owned[j]=e+1 # real modeled effect, separate pad release
        else:
            got,d,ports=stage.pop(e)
            assert (got,d,owned[j])==(j,time,e+1)
            for k in ports:assert port.pop(k)==j
            if e+1==len(cuts):done.append((j,time))
            else:heapq.heappush(heap,(time,3,e+1,j))
        processed+=1
    assert not port and not stage
    assert done==[(j,t+len(cuts)*g) for j,t in enumerate(supply)]
    return processed

def main():
    rng=Random(29);n=0;checks=0;events=0
    for size in range(1,5):
        for g,P in ((1,0),(1,1),(1,2),(3,3),(3,5),(3,6)):
            for trial in range(100):
                menus=tuple(rng.choice(FULL) for _ in range(size))
                lim=tuple(tuple(sorted((rng.randrange(2,7),rng.randrange(2,7)))) for _ in range(size))
                tuples=tuple(product(*(range(a,b+1) for a,b in lim)))
                direct=[c for c in tuples if no_overlap(menus,c,g,P)]
                checks+=len(tuples)
                p=synth(menus,lim,g,P)
                alt=difference_logic(menus,lim,g,P)
                assert (p is not None)==bool(direct)==(alt is not None)
                if alt is not None:
                    a,closure=alt
                    assert a in direct
                    z=len(lim)
                    boundary=(0,z-1,z)
                    projected=set()
                    for u,v in product(range(lim[0][0],lim[0][1]+1),range(lim[-1][0],lim[-1][1]+1)):
                        values=(u,v,0)
                        if all(values[j]-values[i]<=closure[x][y]
                               for i,x in enumerate(boundary) for j,y in enumerate(boundary)):
                            projected.add((u,v))
                    assert projected=={(all_[0],all_[-1]) for all_ in direct}
                if p is not None:
                    assert p in direct
                    arrivals=[0]
                    for i in range(20):arrivals.append(arrivals[-1]+P+rng.randrange(g+1))
                    events+=actual(menus,p,arrivals,g,rng)
                n+=1
    # Every link swaps its two end ports; adjacent links therefore
    # conflict on each mixed pairing although both stable scopes work.
    swaps=(((0,1),(1,0)),)*32
    for size in (2,4,8,16,32):
        x=swaps[:size]
        assert synth(x,((2,size),)*size,1,1) is None
        y=synth(x,((2,size+1),)*size,1,1)
        assert y==tuple(range(size+1,1,-1))
        assert no_overlap(x,y,1,1)
        assert not no_overlap(x,(2,)*size,1,1)
        events+=actual(x,y,range(60),1,rng)
        assert synth(x,((2,2),)*size,1,2)==(2,)*size
    print(json.dumps(dict(exact_boolean_tests=n,full_interval_tuple_controls=checks,
                          same_interface_difference_control_ties=True, qualified_fifo_events=events,dense_swap_32_needs_at_least=33),indent=2))
if __name__=='__main__':main()
