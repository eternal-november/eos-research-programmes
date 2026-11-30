"""Exact selected-action successor certificate, separate from policy synthesis."""
from dataclasses import dataclass
from collections import defaultdict
from types import MappingProxyType
from copy import copy
import factors as F

class Rejected(ValueError):
    pass

@dataclass(frozen=True)
class Entry:
    action:object
    bags:tuple
    children:tuple

def actual(k,belief,action):
    out=defaultdict(set)
    edges=set()
    for s in belief:
        owned=k.transitions(s,action,"qualified")
        if not owned:raise Rejected("no legal successor")
        for dst in owned:
            v=k.view(dst,"local")
            if dst.phase!=s.phase+1:raise Rejected("nonadvancing cut")
            out[v].add(dst)
            edges.add((s,v,dst))
    return edges,frozenset(frozenset(c) for c in out.values())

def tree(edges):
    n=("source","view","successor")
    return (F.project(n,edges,("source","view","successor")),
            F.project(n,edges,("view","successor")))

def mint(k,start):
    """Emit the selected policy and independently enumerate primitive edges."""
    choice=k.make("local","qualified")
    entries={}
    def visit(b):
        if b in entries:return
        picked=choice(b)
        if not picked:raise Rejected("no robust policy")
        a=picked[0]
        if a=="done":
            entries[b]=Entry(a,(),())
            return
        edges,kids=actual(k,b,a)
        entries[b]=Entry(a,tree(edges),tuple(kids))
        for c in kids:visit(c)
    visit(start)
    return MappingProxyType(entries)

def verify(k,start,certificate):
    reachable=set()
    def visit(b):
        if b in reachable:return
        reachable.add(b)
        if b not in certificate:raise Rejected("omitted cell")
        cert=certificate[b]
        cut=next(iter(b)).phase
        if any(s.phase!=cut or s.stopped for s in b):raise Rejected("unsafe or inconsistent cut")
        finished=all(s.work==7 for s in b)
        if finished:
            if cert.action!="done" or cert.bags or cert.children:raise Rejected("wrong terminal action")
            return
        if cert.action=="done" or cut>k.CUT or cert.action not in k.menu(cut):
            raise Rejected("unpaid or illegal terminal")
        edges,kids=actual(k,b,cert.action)
        if len(cert.bags)!=2:raise Rejected("invalid cover shape")
        t=F.Tree(cert.bags,[(0,1)])
        if not t.qualify(("source","view","successor"),edges):
            raise Rejected("lost or invented source edges")
        if frozenset(cert.children)!=kids:
            raise Rejected("lost or invented child cell")
        for c in kids:visit(c)
    visit(start)
    if reachable!=set(certificate):raise Rejected("unreachable proof appendix")
    return len(reachable)

def enforce(k,certified):
    """Check consumed commands without replacing the planner or exposing truth."""
    orig=k.make
    touches=set()
    def wrapped(mode,grade,*args,**kw):
        fn=orig(mode,grade,*args,**kw)
        def audited(b):
            option=fn(b)
            if not option or b not in certified or option[0]!=certified[b].action:
                raise Rejected("act outside the checked policy")
            touches.add(b)
            return option
        return audited
    k.make=wrapped
    return touches
