"""Consume one effect of a previously certified observation-indexed policy."""
from dataclasses import dataclass,replace
from catalogue import rekey
from residual import carry_into_catalogue,suffix
from runtime import ContextualPort,Plan
from source_qualification import RegisteredCover

@dataclass(frozen=True)
class Executed:
    context: object
    full_policy: frozenset
    action: object
    cut: int

class CausalPort(ContextualPort):
    def __init__(self,source,required_contexts,approved_sources,model,initial,deadline):
        self.source=source
        self.registry=RegisteredCover(required_contexts,approved_sources,deadline)
        assert any(x is model for x in approved_sources.values())
        # Current executable supports one validated native transition law.
        # A different law needs an actual qualified state comparison, not a
        # similarly named view, to join this live belief update.
        assert all(x.model_id==model.model_id for x in approved_sources.values())
        assert initial and initial<=model.complete_states
        self.model=model
        self.frontier=frozenset(initial)

    def current_context(self,cut):
        seen=self.source.context(cut)
        # A supplier exports a qualified observation and its actual stamp,
        # never a guessed hidden-world list. Unseen worlds survive until
        # excluded by the certified view on the current frontier.
        b=frozenset(s for s in self.frontier
                    if self.model.observe(s,seen.schema)==seen.view)
        return replace(seen,belief=b)

    def plan(self,ctx,cut):
        # Existing #980 checker; not a new selector. Stable tie break only
        # among already certified complete maps.
        if not ctx.belief:return None
        family=self.registry.assemble(ctx.ports,ctx.schema).joined(ctx.belief)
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
        carried=carry_into_catalogue(branch,self.registry.assemble(now.ports,now.schema),now.belief)
        if carried is None:
            return self.plan(now,cut),('residual-not-admitted',)
        return Plan(now,carried,cut),None

    def commit(self,ctx,policy,cut):
        root=dict(policy)[()]
        if root=='done':return None
        # No suffix is available at the consuming adapter. It accepts a
        # single root justified at this cut, not a script of future effects.
        raw=tuple(self.model.successor(s,root) for s in ctx.belief)
        if not raw or not all(raw):return None
        if not self.source.execute_one(ctx,root,cut):return None
        self.frontier=frozenset(n for r in raw for n in r)
        return Executed(ctx,policy,root,cut)
