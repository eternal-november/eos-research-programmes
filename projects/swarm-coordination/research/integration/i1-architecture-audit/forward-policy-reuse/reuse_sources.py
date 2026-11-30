"""The old controller choices survive compatible amendments, not arbitrary ones."""
from dataclasses import replace
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sys
import policy_certificate as C
from forward_reuse import transport

def rejected(fn):
    try:fn()
    except C.Rejected as e:return str(e)
    raise AssertionError("unexpected proof reuse")

def warehouse():
    import route
    import round_trip as rt
    import two_relays as rr
    import consume_warehouse as wh
    with patch.object(route,'readout',rt.predict),patch.object(rr,'offer',rt.quote):
        k,interface=route.bind(5,False)
        worlds=rt.family(True,False,False)
        root=lambda a:frozenset(route.State(1,x) for x in a)
        old=root(worlds)
        p=C.mint(k,old);C.verify(k,old,p)
        portable=tuple(replace(w,link=replace(w.link,offset=3100))
                   for w in worlds if w.link.offset==-900)
        rejected_variant=tuple(replace(w,link=replace(w.link,separate=False)) for w in portable)
        def lift(s):
            return replace(s,world=replace(s.world,link=replace(s.world.link,offset=-900,separate=True)))
        here=root(portable)
        new=transport(k,here,old,p,lift)
        assert C.verify(k,here,new)>1
        assert rejected(lambda:transport(k,root(rejected_variant),old,p,lift))=="new visible or physical outcome lacks old witness"
        touches=C.enforce(k,new)
        with patch.object(wh,'bind',lambda cap,local:(k,interface)),TemporaryDirectory() as d:
            for j,(w,v) in enumerate(product(portable,(False,True))):
                r=Path(d)/str(j);r.mkdir()
                assert rr.trial(r,w,portable,5,False,v)==4
        assert touches==set(new)
    print("A renamed local clock origin preserves the entire charged warehouse policy at its existing budget.")

def brakes():
    import shape_bind as s
    import verify_cut as vc
    import edge
    pairs={}
    for force in (False,True):
        k=s.bind(True)
        worlds=s.family(force=force)
        b=lambda r:frozenset(s.Node(w) for w in r)
        old=b(worlds)
        C.verify(k,old,(p:=C.mint(k,old)))
        subset=tuple(w for w in worlds if w.minus is None)
        c=transport(k,b(subset),old,p,lambda x:x)
        assert C.verify(k,b(subset),c)>1
        assert sum(1 for x in c if len(x)>1)
        # Erasing an unavailable archive term is not a renaming.
        if force:
            affected=b(tuple(replace(w,capture_ok=False) for w in subset))
            lift=lambda x:replace(x,world=replace(x.world,capture_ok=True))
            assert rejected(lambda:transport(k,affected,old,p,lift))=="new visible or physical outcome lacks old witness"
        pairs[force]=c,subset
    # Install the already checked instruction on each reachable belief.
    # A new search may tie-break differently on the narrower support.
    original=edge.bind
    def inst(b):
        k=original(b); orig=k.make
        def m(mode,grade):
            fn=orig(mode,grade)
            def run(B):
                a=fn(B)
                matches=[c for c,_ in pairs.values() if B in c]
                assert len(matches)==1
                carried=matches[0][B].action
                assert carried in a
                return (carried,)+tuple(x for x in a if x!=carried)
            return run
        k.make=m
        return k
    with patch.object(edge,'bind',inst),patch.object(vc,'family',lambda force:pairs[force][1]):
        vc.main()
    print("A true refinement retains the original brake instruction choices; changing the capture law does not.")
if __name__=="__main__":
    if sys.argv[1]=="warehouse":warehouse()
    else:brakes()
