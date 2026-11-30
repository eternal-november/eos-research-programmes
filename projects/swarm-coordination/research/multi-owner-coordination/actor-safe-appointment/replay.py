"""Exact actor-specific audit fibres and shared collateral controls."""
from itertools import product
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json

OWNERS=("A","B")

def eligible(scope,acts):
    """An authorised role at the decision cut is necessary, not sufficient."""
    assert scope in OWNERS
    pre_permission,pre_available,pre_acted,post_permission,post_available,post_acted=acts
    # A retains an independently named old reporting obligation. B can
    # acquire only the later administrative power, not the old liability.
    bad=set()
    if pre_permission and pre_available and not pre_acted:bad.add("A")
    if post_permission and post_available and not post_acted:bad.add(scope)
    return frozenset(bad)

def support(records):
    fibres=defaultdict(list)
    for r,possible in records:fibres[r].append(possible)
    return {r:frozenset.intersection(*sets) for r,sets in fibres.items()}

def choices(qual,cap,step):
    active=tuple(sorted(qual))
    for counts in product(range(cap*step+1),repeat=len(active)):
        if sum(counts)<=cap*step:
            yield dict(zip(active,(F(x,step) for x in counts)))

def margin(terms,menu):
    return min(sum(p*menu[r].get(actor,0) for r,p in law.items())-gain
               for actor,gain,law in terms)

def solve(terms,sup,cap,step=1):
    keys=tuple(sorted(sup))
    return max(margin(terms,dict(zip(keys,z))) for z in
               product(*(choices(sup[k],cap[k],step) for k in keys)))

def upper(terms,sup,cap,certificate):
    assert sum(certificate)==1 and min(certificate)>=0
    value=-sum(lam*gain for lam,(_,gain,_) in zip(certificate,terms))
    for r in sup:
        w=[sum(lam*law.get(r,0) for lam,(owner,_,law) in zip(certificate,terms) if owner==i)
                    for i in sup[r]]
        value+=cap[r]*max([0]+w)
    return value

def main():
    # All three miss cases publish the same coarse current role and MISS,
    # although the protected innocent differs. The already performed
    # unrelated motion is the same in all supported rows.
    all_rows=[(a,b) for a,b in product((0,1),repeat=2)]
    ds=[eligible("B",(1,a,0,1,b,0)) for a,b in all_rows]
    coarse=[("B:miss",d) for d in ds]
    assert support(coarse)=={"B:miss":frozenset()}
    coarse_high=[("B:miss",d) for d in ds if d]
    # Every row now has some genuine default; still no actor is safe to fine.
    assert support(coarse_high)=={"B:miss":frozenset()}
    assert eligible("A",(1,1,0,1,1,0))=={"A"}
    assert eligible("B",(1,1,0,1,1,0))==set(OWNERS)
    assert eligible("B",(1,1,1,1,0,0))==set()
    # Exact audit fibres model consented, separate duty-specific evidence;
    # no probability is inferred from the number of admitted rows.
    full=support(zip(("none","b","a","both"),ds))
    assert full["both"]==set(OWNERS)
    terms=[("A",F(1),{"both":F(1)}),("B",F(1),{"both":F(1)})]
    # Each term is a continuation incentive in a different known game
    # history where the other owner's earlier default is already fixed.
    sup={"both":full["both"]}
    cap={"both":3}
    assert solve(terms,sup,cap,1)==0
    assert solve(terms,sup,cap,2)==F(1,2)
    assert upper(terms,sup,cap,(F(1,2),F(1,2)))==F(1,2)
    # If one can separately verify the records of chargeable defaults:
    # random A-vs-B allocation is innocuous only on the *certain both* arm.
    assert margin(terms,{"both":{"A":F(3,2),"B":F(3,2)}})==F(1,2)
    # Families over known-audit observations with variable information
    # correlation: same actor-level chance of a qualifying report, but
    # different competition for the single bounded deduction provision.
    independent={"a":frozenset("A"),"b":frozenset("B"),"none":frozenset()}
    competing={"both":frozenset(OWNERS),"none":frozenset()}
    cases=0
    for a,b,cap_value,denom in product(range(0,4),range(0,4),range(1,6),range(1,4)):
        ta=[("A",F(a),{"a":F(1,denom),"none":F(denom-1,denom)}),
            ("B",F(b),{"b":F(1,denom),"none":F(denom-1,denom)})]
        tb=[("A",F(a),{"both":F(1,denom),"none":F(denom-1,denom)}),
            ("B",F(b),{"both":F(1,denom),"none":F(denom-1,denom)})]
        independent_cap={r:cap_value for r in independent}
        competing_cap={r:cap_value for r in competing}
        sep=solve(ta,independent,independent_cap)
        assert sep==F(cap_value,denom)-max(a,b)
        bnd=min(upper(tb,competing,competing_cap,x)
                for x in ((1,0),(0,1),(F(1,2),F(1,2))))
        share=solve(tb,competing,competing_cap,2)
        assert share==bnd
        assert share<=sep
        cases+=1
    native=json.loads(Path(__file__).with_name("native-appointment.json").read_text())["cases"]
    a,b=sorted((x for x in native if x["operative"] and x["clear"] and x["delegation"]
          and x["disclosure"] and not x["sibling"]),key=lambda x:x["named_edge"])
    assert a["native_source"]==b["native_source"]
    assert a["rescue"] and not b["rescue"]
    # Native files supply lawful feasibility only, not strategic behavior.
    liability=[eligible("B",(1,1,1,1,int(x["rescue"]),0)) for x in (a,b)]
    assert liability==[{"B"},set()]
    assert support([("same-visible-bay",x) for x in liability])["same-visible-bay"]==set()
    print("Archived equal plant state does not establish B was lawfully able to grant.")
    print("Coarse current holder plus definite default does not identify a chargeable actor.")
    print("Cap 3 and gain 1 each: strict feasibility fails under integer splitting, succeeds with half credits.")
    print(f"{cases} exact finite menus match the weighted upper-bound certificate.")
if __name__=="__main__":main()
