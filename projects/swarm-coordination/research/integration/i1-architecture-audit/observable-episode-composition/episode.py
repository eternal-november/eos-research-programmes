"""Finite proof composition at an observable handoff, then erase proof-side state."""
from dataclasses import dataclass
from types import MappingProxyType
import hashlib, json
from collections import defaultdict

class Reject(ValueError):
    pass
def require(ok,why):
    if not ok:raise Reject(why)

def key(x):
    # Pinned observations use None, bool/int, str and tuples only.
    # True and 1 must never alias. The check and dispatch share this schema.
    if x is None:return ["none"]
    if type(x) in (int,bool,str):return [type(x).__name__,x]
    if type(x) is tuple:return ["tuple",*[key(y) for y in x]]
    raise Reject("unsupported observation")
def enc(x):return json.dumps(x,separators=(",",":"),ensure_ascii=True)
def obs(x):return enc(key(x))

@dataclass(frozen=True)
class Step:
    cut:int
    action:object
    next:tuple
@dataclass(frozen=True)
class Image:
    scope:str
    nodes:tuple
    digest:str

def serialized(scope,nodes):
    return enc([scope,[(z.cut,z.action,z.next) for z in nodes]]).encode()
def image(scope,nodes):
    nodes=tuple(nodes)
    require(type(scope) is str and scope,"missing source scope")
    return Image(scope,nodes,hashlib.sha256(serialized(scope,nodes)).hexdigest())

# Proof plane, never supplied to the dispatcher.
def cells(k,B,a):
    out=defaultdict(set)
    for s in B:
        ds=k.transitions(s,a,"qualified")
        require(ds,"action not total")
        for t in ds:
            require(t.phase==s.phase+1,"cut did not advance")
            out[obs(k.view(t,"local"))].add(t)
    return {v:frozenset(q) for v,q in out.items()}

def close(k,start,prefix,cut,suffixes,validate,scope):
    """Each suffix certifies its own history cell and unchanged scoring law.
    Prefix can branch before the cut but may not pick a private supplier.
    The suffix collection can be independently supplied, order is immaterial.
    """
    require(type(cut) is int,"untyped cut")
    demand=set(); consumed=set(); stack=set()
    nodes=[]; by={}
    def walk(B,tail=None):
        phase=next(iter(B)).phase
        require(all(s.phase==phase and not s.stopped for s in B),"unsafe cell")
        if tail is None and phase==cut:
            demand.add(B)
            require(B in suffixes,"no suffix for exact reachable cell")
            tail=suffixes[B]
            validate(k,B,tail)
        u=(B,id(tail))
        require(u not in stack,"cycle")
        if u in by:return by[u]
        stack.add(u)
        if tail is None:
            require(phase<cut and B in prefix,"missing prefix action")
            a=prefix[B];consumed.add(B)
        else:
            require(B in tail,"suffix omits cell")
            a=tail[B].action
        i=len(nodes)
        nodes.append(None);by[u]=i
        finished=all(s.work==7 for s in B)
        if a=="done":
            require(tail is not None and finished,"terminal debt remains")
            nxt=()
        else:
            require(not finished and phase<=k.CUT and a in k.menu(phase),"inadmissible action")
            nxt=tuple((v,walk(dst,tail)) for v,dst in sorted(cells(k,B,a).items()))
        nodes[i]=Step(phase,a,nxt)
        stack.remove(u)
        return i
    require(walk(start)==0,"wrong root")
    require(demand==set(suffixes) and consumed==set(prefix),"unused certificate")
    return image(scope,nodes)

def split(k,root,cut,mint):
    """Select candidate prefix; mint each suffix on its own assigned cell."""
    choose=k.make("local","qualified")
    prefix={}; frontier=set()
    def visit(b):
        phase=next(iter(b)).phase
        if phase==cut:frontier.add(b);return
        require(phase<cut and choose(b),"unserved prefix")
        if b in prefix:return
        a=choose(b)[0]
        require(a!="done","premature boundary")
        prefix[b]=a
        for q in cells(k,b,a).values():visit(q)
    visit(root)
    return prefix,{b:mint(k,b) for b in frontier}

class Cursor:
    """No truth states, plant access, branch callbacks or online model search."""
    @classmethod
    def load(cls,blob,expected_digest):
        require(hashlib.sha256(blob).hexdigest()==expected_digest,"wrong certified image")
        scope,rows=json.loads(blob)
        p=image(scope,[Step(c,a,tuple(tuple(y) for y in e)) for c,a,e in rows])
        return cls(p,expected_digest)
    def __init__(self,p,expected_digest):
        require(image(p.scope,p.nodes).digest==p.digest==expected_digest,"wrong certified image")
        self._nodes=p.nodes; self._i=0; self._outstanding=False
    def action(self,phase):
        z=self._nodes[self._i]
        require(type(phase) is int and z.cut==phase,"stale or premature cut")
        require(not self._outstanding,"already dispatched at this cut")
        self._outstanding=z.action!="done"
        return z.action
    def cross(self,phase,receipt):
        require(self._outstanding,"no pending command")
        z=self._nodes[self._i]
        require(type(phase) is int and phase==z.cut+1,"outcome from wrong cut")
        v=obs(receipt)
        target=dict(z.next).get(v)
        require(target is not None,"unqualified observation for current cut")
        self._i=target;self._outstanding=False
