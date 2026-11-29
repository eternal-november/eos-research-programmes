"""Consume one effect of a previously certified observation-indexed policy."""
from dataclasses import dataclass
from catalogue import rekey
from residual import carry_into_catalogue,suffix
from runtime import ContextualPort,Plan

@dataclass(frozen=True)
class Executed:
    context: object
    full_policy: frozenset
    action: object
    cut: int

class CausalPort(ContextualPort):
    def __init__(self,source):
        self.source=source

    def plan(self,ctx,cut):
        # Existing #980 checker; not a new selector. Stable tie break only
        # among already certified complete maps.
        if not ctx.belief:return None
        family=ctx.catalogue.joined(ctx.belief)
        if not family:return None
        p=min(family,key=lambda f:repr(sorted(f,key=repr)))
        return Plan(ctx,p,cut)

    def rebind(self,prepared,now,cut):
        if not now.belief:
            return None,('no-current-source-cover',)
        if prepared is None:
            return self.plan(now,cut),('no-executed-prefix',)
        if prepared.cut+1!=cut:
            return self.plan(now,cut),('nonadjacent-effect-cut',)
        offered=prepared.full_policy
        if prepared.context.schema!=now.schema:
            # Only a qualified pure observation projection may transport a
            # fine policy. Otherwise try a fresh catalogue under the new law.
            projection=now.pure_projection(prepared.context)
            offered=None if projection is None else rekey(offered,projection)
            if offered is None:
                return self.plan(now,cut),('view-change-invalidates-branches',)
        branch=suffix(offered,((prepared.action,now.view),))
        carried=carry_into_catalogue(branch,now.catalogue,now.belief)
        if carried is None:
            return self.plan(now,cut),('residual-not-admitted',)
        return Plan(now,carried,cut),None

    def commit(self,ctx,policy,cut):
        root=dict(policy)[()]
        if root=='done':return None
        # No suffix is available at the consuming adapter. It accepts a
        # single root justified at this cut, not a script of future effects.
        if not self.source.execute_one(ctx,root,cut):return None
        return Executed(ctx,policy,root,cut)
