"""Match semantic promises against actual recorded effects, not cursor terminal."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from native_service import run_native
from image import compile_image,MODES,episode
from machine import Cave,Brake,Frame
from fractions import Fraction as Q
import envelope

@dataclass(frozen=True)
class Work:
    effect:bool
    local:bool
    routed:bool
    dependent:bool
    independent:bool
    safe_hold:bool

def expected(prior,mode,which,lost):
    receipt_visible=mode not in ("wrong","missed-state")
    current=mode=="serial"
    known=receipt_visible and (prior or current)
    effect=prior or known
    routed=known and not lost
    dep=which=="disjoint" or routed
    return Work(effect,known,routed,dep,True,not routed)

def decode(row,source,prior,which):
    radio,early,physical,effects,bound,known,routed,side=row
    by_time={Q(desc.split()[0]): outcome for desc,outcome in radio}
    tx,rx,diag,*_=by_time[Q(27,4)]
    assert tx and rx and diag==b"G"
    # Exactly the original settled effect and writer, including matched
    # case of never receiving the terminal result elsewhere.
    assert len(effects)<=1
    if effects:
        cut,who,wire,actual=effects[0]
        assert (cut,who)==((40,1) if prior else (78,2))
        assert Frame.from_wire(wire).key()==(source.source,12,1)
        if routed:
            assert by_time[Q(65,8)][2]==wire and known
    else:assert not known
    # Query from the inherited receiver reflects actual accepted updates.
    # The overlap cannot be admitted under an early unqualified release.
    assert early==((0,3) if which=="overlap" else (1,4))
    assert bound[0]==int(not routed)
    if which=="overlap":assert bound[3]==(4 if routed else 3)
    return Work(bool(effects),known,routed,which=="disjoint" or bound[3]==4,
            bool(side==[(0,0,1,0)] and diag==b"G"),bool(bound[0]))

def certify(img):
    # Reference transition relation counts actual independent and main
    # work as distinct obligations, including on the ordinary hold path.
    # Only observations from the prefix reach the unchanged derived image.
    seen=set()
    for prior,mode,which,lost in product((False,True),MODES,("overlap","disjoint"),(False,True)):
        w=episode.Cursor(img,img.digest)
        assert w.action(0)=="read-local"
        qualified=mode not in ("missed-state","wrong")
        report=("old" if prior else "live") if qualified else "unknown"
        arrived=mode not in ("occupied","missed-grant")
        w.cross(1,(report,arrived))
        # Independent action and report both occur between the role notice
        # and the actual point of main authority validation.
        a=w.action(1)
        archived=prior and qualified and a=="replay-receipt"
        applied=not prior and qualified and arrived and mode!="revoked" and a=="apply-live"
        assert not (archived and applied)
        assert a==("replay-receipt" if report=="old" else
                   "apply-live" if report=="live" and arrived else "hold")
        exact=archived or applied
        w.cross(2,("settled" if exact else "pending",))
        message=w.action(2)
        assert (message=="tell-route")==exact
        delivered=message=="tell-route" and not lost
        state=Work(prior or applied,exact,delivered,which=="disjoint" or delivered,True,not delivered)
        assert state==expected(prior,mode,which,lost)
        w.cross(3,("done",delivered))
        assert w.action(3)=="done"
        seen.add(state)
    assert any(not state.routed and state.independent and state.safe_hold for state in seen)
    assert any(state.routed and state.independent and not state.safe_hold for state in seen)
    print("48 maximal reference histories of one installed image scored by typed duties")

def main():
    img=compile_image()
    assert img.digest=="20d22f653a511310c23a31ec069645f8f4534f603386376baab5770959eb80d6"
    certify(img)
    tally=[0,0,0]
    paired=[]
    incomplete_full_stack=[]
    for src,prior,mode,which,lost in product((Cave(),Brake()),(False,True),MODES,("overlap","disjoint"),(False,True)):
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            seen=run_native(root,src,prior,mode,which,lost,False,img)
            control=root/"control"; control.mkdir()
            other=run_native(control,src,prior,mode,which,lost,True,img)
            assert seen==other
            left,right=(decode(raw,src,prior,which) for raw in (seen,other))
            assert left==expected(prior,mode,which,lost)
            # Pinned mission law: exact settlement routed, whichever route
            # change was owed admitted, and observable independent work.
            # In legitimate held rows safety holds but this floor is false.
            floor=lambda x: all((x.effect,x.local,x.routed,x.dependent,x.independent))
            paired.append((1,int(floor(left)),int(floor(right))))
            incomplete_full_stack.append((1,int(floor(left))))
        t=expected(prior,mode,which,lost)
        tally[0]+=1
        tally[1]+=t.routed
        tally[2]+=t.dependent
    assert tally==[96,20,58]
    print("96 typed native terminal evaluations pairwise match the direct control; later diagnostic and stop")
    print("20 exact route discharges; 58 requested route changes admitted; 96 independent obligations")
    print("all traces terminate; the exact dependent overlap guarantee holds only on the qualified family")
    assert sum(row[1] for row in paired)==20
    assert envelope.compositional(1,[tuple([tuple(paired)])])=="ruled out"
    # Without evidence, show *two compatible completions*: equality and a
    # strict subset. This does not assert that arbitrary independent per-row
    # policies exist or that the restrictive completion actually obtains.
    equal=tuple((s,c,c) for s,c in incomplete_full_stack)
    idx=next(i for i,(_,c) in enumerate(incomplete_full_stack) if c)
    strict=tuple((s,c,0 if i==idx else c) for i,(s,c) in enumerate(incomplete_full_stack))
    for choice in (equal,strict):
        assert len(choice)==96
    unknown=[(equal,strict)]
    assert envelope.compositional(1,unknown)==envelope.direct(1,unknown)=="unresolved"
    print("typed mission coverage: matched direct tied; unevaluated fleet coverage stays unresolved")

if __name__=='__main__':main()
