"""Transport a selected policy only along a qualified forward simulation."""
from types import MappingProxyType
from collections import defaultdict
from policy_certificate import Entry,Rejected,actual,tree

def transport(k,new_root,old_root,prior,lift):
    """Check chosen-action simulation over actual revised reachable support.

    Assumes the original certificate has already been verified, and that
    matching observations and terminal success are interpreted under the
    same named protected duties. Does not establish converse reachability.
    """
    out={}
    paired={}
    def check(b,A):
        if b in out:
            if paired[b]!=A:raise Rejected("not a single transported policy")
            return
        if A not in prior or not frozenset(lift(s) for s in b)<=A:
            raise Rejected("unmatched old belief")
        e=prior[A]
        paired[b]=A
        if e.action=="done":
            if any(s.work!=7 or s.stopped for s in b):
                raise Rejected("terminal obligation not preserved")
            out[b]=Entry("done",(),())
            return
        cut=next(iter(b)).phase
        if any(s.phase!=cut or s.stopped for s in b) or cut>k.CUT or e.action not in k.menu(cut):
            raise Rejected("old instruction not currently admitted")
        edges,kids=actual(k,b,e.action)
        old_edges=e.bags[0].rows  # certified complete lineage bag
        if any((lift(src),v,lift(dst)) not in old_edges for src,v,dst in edges):
            raise Rejected("new visible or physical outcome lacks old witness")
        old_groups=defaultdict(set)
        for src,v,dst in old_edges:old_groups[v].add(dst)
        new_groups=defaultdict(set)
        for src,v,dst in edges:new_groups[v].add(dst)
        out[b]=Entry(e.action,tree(edges),tuple(kids))
        for v,group in new_groups.items():
            check(frozenset(group),frozenset(old_groups[v]))
    check(new_root,old_root)
    return MappingProxyType(out)
