"""Executable Set specialization of primitive test reflection and attainment.

The left carrier comes from independently traversed raw source semantics;
it must not be an exporter-provided list of successes. Tests are indexed
by the consumer. Equal visible values alone do not authorize a lift.
"""
from dataclasses import dataclass
from types import MappingProxyType

class QualificationError(ValueError):pass

@dataclass(frozen=True)
class Reflection:
    source: object
    target: object
    tested: tuple
    target_profiles: frozenset
    source_to_target: object

def qualify(source_id,target_id,raw,exported,project,tests):
    """Check (T) every declared primitive test, (C) each residual class.

    raw and exported are *independent registered carriers*, not controller
    observations. The unary signature is the incident-test profile of the
    exported witness (tests with additional ports are specialized to their
    declared context arguments before this function).
    """
    if not raw or not exported or not tests:
        raise QualificationError('nonempty authoritative raw and exported support required')
    names=tuple(tests)
    left,right=tuple(x[0] for x in tests.values()),tuple(x[1] for x in tests.values())
    out={w:tuple(test(z) for test in right) for w,z in exported.items()}
    image=set()
    projection={}
    for w,z in raw.items():
        w1=project.get(w)
        if w1 not in out:
            raise QualificationError(('undefined-native-comparison',w))
        expect=tuple(test(z) for test in left)
        if expect!=out[w1]:
            i=next(i for i,(a,b) in enumerate(zip(expect,out[w1])) if a!=b)
            raise QualificationError(('primitive-test-not-reflected',names[i],w,w1))
        projection[w]=w1
        image.add(expect)
    if image!=set(out.values()):
        raise QualificationError(('unattained-target-profile',set(out.values())-image))
    return Reflection(source_id,target_id,names,frozenset(image),MappingProxyType(projection))

class RegisteredCover:
    """The obligation list is supplied independently of a source export."""
    def __init__(self,required,registry,deadline):
        self.names=tuple(required)
        self.registry=MappingProxyType(dict(registry))
        self.deadline=deadline
        if not self.names or len(set(self.names))!=len(self.names) or not set(self.registry)<=set(self.names):
            raise QualificationError('declare distinct native context obligations')

    def assemble(self,ports,schema):
        from future_cover import JointCover
        if not set(ports)<=set(self.names):
            raise QualificationError('unregistered export')
        # A missing or not-yet-qualified port is missing native coverage.
        return JointCover(self.names,{name:p for name,p in ports.items()
                                   if isinstance(p,QualifiedCatalogue)
                                   and p.interface==name
                                   and p.artifact is self.registry.get(name)
                                   and p.planner.ctx.schema==schema
                                   and p.planner.ctx.deadline==self.deadline})

class QualifiedCatalogue:
    def __init__(self,registered_artifact,interface,context):
        from catalogue import Catalogue
        self.interface=interface
        self.artifact=registered_artifact
        self.planner=Catalogue(context)

    def joined(self,belief):
        a=self.artifact
        if a.interface!=self.interface or not belief or not belief<=a.complete_states:
            return frozenset()
        c=self.planner.ctx
        if not a.accepts(c.source,c.schema,c.grade,c.deadline):
            return frozenset()
        return self.planner.joined(belief)
