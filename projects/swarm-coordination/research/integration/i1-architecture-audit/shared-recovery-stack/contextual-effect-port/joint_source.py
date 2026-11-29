"""Finite admission-reflection certificate for one shared native assembly.

Implements hypothesis (A), not a new solver. Actual raw joint graphs on
both sides must come from qualified generators, not the consumer's
proposed product. The output does not certify probabilistic coupling,
actual effect laws or invisible witnesses outside the declared carrier.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import prod

@dataclass(frozen=True)
class Block:
    raw: tuple
    profile: object

@dataclass(frozen=True)
class QualifiedJoint:
    boundaries: frozenset
    source_fibres: tuple
    target_fibres: tuple

class JointFailure(ValueError):pass

def index(component):
    return {b.raw:b.profile for b in component}

def interface(owners, graph, label):
    keys=[index(t) for t in owners]
    if any(not k or len(k)!=len(src) for k,src in zip(keys,owners)):
        raise JointFailure((label,'malformed-independent-carrier'))
    local_fibres=[]
    for k in keys:
        cell=defaultdict(list)
        for w,p in k.items():cell[p].append(w)
        local_fibres.append(cell)
    admitted=defaultdict(set)
    for raw in graph:
        if len(raw)!=len(keys) or not all(w in d for w,d in zip(raw,keys)):
            raise JointFailure((label,'out-of-domain-native-graph',raw))
        p=tuple(d[w] for w,d in zip(raw,keys))
        admitted[p].add(raw)
    if not admitted:
        raise JointFailure((label,'missing-nonempty-assembly'))
    for p,seen in admitted.items():
        components=tuple(d[x] for d,x in zip(local_fibres,p))
        expected=prod(map(len,components))
        if expected!=len(seen):
            # Construct a missing witness only for the rejected profile;
            # the passing case never enumerates the full Cartesian carrier.
            absent=next(w for w in product(*components) if w not in seen)
            raise JointFailure((label,'hidden-joint-constraint',p,
                                next(iter(seen)),absent))
    return keys,frozenset(admitted),tuple(frozenset(k.values()) for k in keys)

def verify(before,after,old_graph,new_graph,native_maps,expected_boundary):
    if not before or not len(before)==len(after)==len(native_maps):
        raise JointFailure(('scope','wrong-arity'))
    old,src,old_images=interface(before,old_graph,'source')
    new,dst,new_images=interface(after,new_graph,'replacement')
    for i,(u,v,r) in enumerate(zip(old,new,native_maps)):
        if set(r)!=set(u):
            raise JointFailure(('undefined-native-map',i))
        for w,target in r.items():
            if target not in v or u[w]!=v[target]:
                raise JointFailure(('primitive-boundary-reflection',i,w,target))
    if old_images!=new_images:
        raise JointFailure(('unattained-local-profile',old_images,new_images))
    if src!=dst or src!=frozenset(expected_boundary):
        raise JointFailure(('mismatched-shared-admission',src,dst,frozenset(expected_boundary)))
    return QualifiedJoint(src,old_images,new_images)
