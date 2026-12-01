"""A final claim can be true in its epoch without closing the duty."""
from itertools import permutations

def run(trace,scope):
    generation=1;closed=set();all_closed=False;effects=[];receipt=None;new_pending=False
    for a in trace:
        if a=="read":
            closed.add(generation)
            receipt=(generation,not effects)
            if scope=="duty":all_closed=True
        elif a=="advance":
            generation=2
        elif a=="submit":
            if generation not in closed and not all_closed:new_pending=True
        elif a=="bind":
            if new_pending and generation not in closed and not all_closed:
                effects.append("original");new_pending=False
        elif a=="retry" and receipt is not None and receipt[1]:
            if scope=="duty" or scope=="cached":effects.append("alternate")
            elif receipt[0]==generation and generation in closed:
                # The check must itself hold exclusivity through the new
                # effect, not merely read a current generation and release.
                all_closed=True;effects.append("alternate")
    return effects

def check():
    events=("read","advance","submit","bind","retry")
    traces=tuple(t for t in permutations(events)
                 if t.index("advance")<t.index("submit")<t.index("bind")
                 and t.index("read")<t.index("retry"))
    bad=[]
    for t in traces:
        if len(run(t,"cached"))>1:bad.append(t)
        assert len(run(t,"duty"))<=1 and len(run(t,"scoped-live"))<=1
    assert ("read","advance","submit","retry","bind") in bad
    print(len(traces),"causal sequences;",len(bad),"generation-local proofs admit a duplicate if scope is unqualified")
if __name__=="__main__":check()
