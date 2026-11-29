"""RWARE movement witness for release against a qualified suffix horizon."""
from pathlib import Path
import sys
from itertools import product
from collections import Counter
from hashlib import sha1
src=Path(__file__).resolve().parent/'source'
sys.path.insert(0,str(src))
import isolated
pins={'isolated.py':'610a81b316a9b3538106387467c4e2f4437b28f4',
      'native_source.py':'9797bf36970d5eb14fef7a150fab7562c450dff6'}
for file,oid in pins.items():
    b=(src/file).read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==oid
N=isolated.load_native(src/'native_source.py')
T=N.Action
BENT=4                  # last lawful local entry cut, and earliest in the fixture
DEAD=8                  # supplier must complete its rebind movement at this cut
def paired(busy):
    # Calendar is observed/held, trajectory is not. Offset is undisclosed
    # but changes which suffix intersects the one fixed shared-slot use.
    return {(o,2+int(BENT+o < busy <= BENT+o+2)) for o in range(3)}
JOINT=paired(5)
PRODUCT=set(product({o for o,d in JOINT},{d for o,d in JOINT}))

def bound(rows):
    return max(BENT+o+d for o,d in rows)

def plant():
    w=isolated.make(N,False)
    w.shelfs=[]; w.request_queue=[]; w.goals=[]
    # Consumer crosses via (2,1) and (3,1); supplier's later rebind
    # physically enters (3,1). Only one request moves in a native call.
    a,b=w.agents
    a.x,a.y,a.dir=3,2,N.Direction.UP
    b.x,b.y,b.dir=1,1,N.Direction.RIGHT
    w._recalc_grid()
    return w

def step(w,a=T.NOOP,b=T.NOOP):
    assert sum(x==T.FORWARD for x in (a,b)) <=1
    N.step(w,[a.value,b.value])
def pos(x):return x.x,x.y

def simulate(offset,policy,terminal,reserved=5,rebind_first=False,qualified=JOINT):
    w=plant(); side=plant()
    a,b=w.agents
    enters=BENT+offset
    supplier_release={'entry expiry':BENT+2,'joint':bound(qualified),
                      'marginals':bound(PRODUCT),'proof only':None}[policy]
    # The observation supplied by the source is physical exit, not route
    # admission or an app reply. Qualification of delivery is separate.
    first_release=None; service_cut=None; clear=None; blocked=False
    request=None; side_count=0; theft=False
    def rebind(t):
        nonlocal first_release,service_cut,blocked,theft
        if first_release is None and (request is not None
            or (supplier_release is not None and t>=supplier_release)):
            first_release=t
            assert pos(a)==(3,2)
            step(w,a=T.FORWARD)
            service_cut=t if pos(a)==(3,1) else None
            if service_cut is None: blocked=True
            theft=clear is None
    for t in range(0,11):
        if rebind_first: rebind(t)
        clock_b=t-offset
        if t==enters:
            assert clock_b==BENT
            step(w,b=T.FORWARD)
        if t==reserved:
            assert pos(side.agents[0])==(3,2)
            step(side,a=T.LEFT)
            assert side.agents[0].dir==N.Direction.LEFT
            side_count+=1
        if t>enters and 1<b.x<4:
            if t!=reserved:
                step(w,b=T.FORWARD)
                if b.x==4 and clear is None: clear=t
        if terminal and clear is not None:
            request=t # delivered at this cut in this positive mode only
        if not rebind_first: rebind(t)
        assert len({pos(x) for x in w.agents})==2
    assert side_count==1
    return first_release,service_cut,clear,blocked,theft

def main():
    assert bound(JOINT)==8 and bound(PRODUCT)==9
    # The losing product member doesn't introduce either a new duration
    # or a new offset. It is only a new coupling of existing marginals.
    critical=(2,3)
    assert critical not in JOINT and critical in PRODUCT
    for offset,duration in JOINT:
        j=simulate(offset,'joint',False)
        assert j[1]==8 and j[2]==BENT+offset+duration and not j[4]
        m=simulate(offset,'marginals',False)
        assert m[1]==9 and not m[4]
        hold=simulate(offset,'proof only',False)
        assert hold[1] is None and hold[2]==j[2]
        early=simulate(offset,'entry expiry',False)
        assert early[4]
        for mode in ('joint','marginals','proof only'):
            received=simulate(offset,mode,True)
            assert received[1]==received[2] and not received[4]
    # Move the already owed independent work onto cut 7. The marginal
    # durations and offsets don't change, but the qualified joint law does.
    amended=paired(7)
    assert critical in amended and bound(amended)==9
    assert {o for o,d in amended}=={o for o,d in JOINT}
    assert {d for o,d in amended}=={d for o,d in JOINT}
    j=simulate(2,'joint',False,reserved=7)
    assert j[:2]==(8,None) and j[3:] == (True,True) and j[2]==9
    assert simulate(2,'joint',False,reserved=7,qualified=amended)[1:3]==(9,9)
    assert simulate(2,'marginals',False,reserved=7)[1:3]==(9,9)
    assert simulate(2,'entry expiry',False)==(6,6,None,False,True)
    reverse=simulate(2,'joint',False,rebind_first=True)
    assert reverse==(8,None,8,True,True)
    print('Opposite within-cut order invalidates release at the equality boundary.')
    print('RWARE movement: joint qualified bound 8, marginal product bound 9.')
    print('No reply required at 8 under the paired law. The widened pair at 8 requests an occupied cell.')
    print('Fencing later entries without bounding the physical tail can strand the crossing.')
if __name__=='__main__': main()
