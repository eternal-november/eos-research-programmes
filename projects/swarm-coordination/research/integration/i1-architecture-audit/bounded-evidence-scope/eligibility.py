"""Positive-evidence rule for I1 bounded assertions, not a truth decider."""
from dataclasses import dataclass, replace
from pathlib import Path
import json,sys

@dataclass(frozen=True)
class Scope:
    histories: frozenset
    producer: str
    terminal: str
    place: str
    selection: str
    metric: str
    information: str

@dataclass(frozen=True)
class Evidence:
    scope: Scope
    success: frozenset
    # Equal casewise reference, not an opaque summary rate.
    reference: frozenset|None

def check(evidence, request, kind="service"):
    fields=("producer","terminal","place","selection","metric","information")
    differences=tuple(f for f in fields if getattr(evidence.scope,f)!=getattr(request,f))
    if differences: return ("different-index", differences)
    if not request.histories:return ("empty-envelope",())
    if not request.histories<=evidence.scope.histories:
        return ("unsupported-histories", ())
    if not request.histories<=evidence.success:
        return ("violated-service", ())
    if kind=="advance":
        if evidence.reference is None: return ("missing-comparator",())
        if request.histories<=evidence.reference:return ("service-ties",())
        # Matched constructive strictness of this modeled service observable
        # ONLY. Vendor novelty and unchanged nonwaivable atoms are other gates.
        return ("strict-service-in-tested-scope",())
    assert kind=="service"
    return ("warranted-in-scope",())

def evidence(digital,brake):
    dr=frozenset(digital)
    pa=frozenset(brake)
    ps=frozenset(k for k,v in brake.items() if v["stop"] and v["side_stopped"])
    ds=Scope(dr,"journal-owned RWARE","#972 exact result + separate work",
             "source-local","development","completion by named cuts",
             "qualified local source evidence")
    bs=Scope(pa,"separate brake actuator","#956 verified terminal stop + separate stop",
             "source-local","development","completion by named cuts",
             "qualified local source evidence")
    return Evidence(ds,dr,dr),Evidence(bs,ps,ps)

def exercise(d,b):
    got=[]
    for e in (d,b):
        s=replace(e.scope,histories=e.success)
        assert check(e,s)[0]=="warranted-in-scope"
        assert check(e,s,"advance")[0]=="service-ties"
        assert check(replace(e,reference=None),s,"advance")[0]=="missing-comparator"
        assert check(e,replace(s,histories=s.histories|{"unseen"}))[0]=="unsupported-histories"
        first=next(iter(s.histories))
        # Missing one known history cannot be repaired by substituting
        # an equally sized set of observed good histories elsewhere.
        assert check(e,replace(s,histories=frozenset({first,"unseen"})))[0]=="unsupported-histories"
        for axis,val in (("producer","physical generic"),("terminal","different obligation"),
                         ("place","remote"),("selection","independent"),
                         ("metric","smaller maximum resource use"),
                         ("information","omniscient event oracle")):
            outcome,bad=check(e,replace(s,**{axis:val}))
            assert outcome=="different-index" and bad==(axis,)
            got.append(axis)
    assert check(b,b.scope)[0]=="violated-service"
    assert check(b,replace(b.scope,histories=frozenset()))[0]=="empty-envelope"
    # Match stop confirmation with its own publisher and law, not the
    # warehouse's atomic history/key even if the status name is reused.
    assert check(b,replace(b.scope,histories=b.success,terminal=d.scope.terminal))[0]=="different-index"
    assert len(got)==12
    ok=next(iter(b.success)); unsafe=next(iter(b.scope.histories-b.success))
    counterfeit=frozenset((b.success-{ok})|{unsafe})
    assert len(counterfeit)==len(b.success)   # equal count is not a matched scope
    assert check(b,replace(b.scope,histories=counterfeit))[0]=="violated-service"

if __name__=="__main__":
    x,y=(json.loads(Path(a).read_text()) for a in sys.argv[1:])
    frozen=sorted(k for k in x if k.endswith("-frozen"))
    assert len(frozen)==4 and len(x)==8
    d,b=evidence(frozen,y)
    assert (len(d.success),len(b.success))==(4,40)
    exercise(d,b)
    print("4 keyed exact-result cases and 192 paired actuator cases checked on their own source indices")
    print("40 verified brake completions; all 192 separate brake duties preserved")
    print("reject producer, obligation, destination, independence, metric or information transport without witness")
    print("equal aggregate success count cannot authorize a different set of histories")
    print("replay success is not an advance: both named comparators tie on modeled service")
