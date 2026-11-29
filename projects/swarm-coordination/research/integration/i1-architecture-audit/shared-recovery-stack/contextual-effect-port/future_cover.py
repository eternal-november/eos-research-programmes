"""Reuse #980's compatible policy join across a declared context horizon.

A missing source proof is not an empty-world assumption. Registered
contexts use the same declared observation-history keys. Source completeness
and qualification of those keys are obligations of the adapter.
"""
from catalogue import join

class JointCover:
    def __init__(self, names, sources):
        self.names=tuple(names)
        self.sources=dict(sources)
        assert len(set(self.names))==len(self.names) and set(self.sources)<=set(self.names)
    def joined(self,belief):
        if not self.names or not belief or set(self.names)!=set(self.sources):
            return frozenset()
        policies=frozenset((frozenset(),))
        for n in self.names:
            policies=join(policies,self.sources[n].joined(belief))
            if not policies:break
        return policies
