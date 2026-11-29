"""Installed contextual admission: effect adapters, not callers, own the cut.

This module introduces no competing planner or recertification rule. It
connects the existing selector and live-amendment checker to the command
entrypoint. Old reports are never used as fresh effects or proof of debt.
"""
from dataclasses import dataclass
from typing import Callable
from stack import select,certifies
from types import MappingProxyType as frozen

@dataclass(frozen=True)
class Context:
    # The source exports a *qualified* revision and typed offers under it.
    # Its snapshot need not equal the physical state; source-qualified rows
    # cover every compatible history, and consuming source guards still apply.
    revision: object
    old: object
    side_due: int
    offers: dict
    rows: dict
    required: frozenset
    bindings: dict

def export(revision,duty,cut,side_due,support,tables,row,bindings):
    """Build both old checkers' inputs from the same indexed source cover.

    Every action must account for every history in this declared support.
    An unproved or unavailable result is a negative row, not a deletion.
    Completeness relative to the real source is still an adapter proof.
    """
    assert set(tables)==set(bindings)
    covers={tuple(xs) for xs in tables.values()}
    if not support or any(c!=tuple(support) for c in covers):
        raise ValueError('action omits or misindexes declared history support')
    offers={a:tuple(xs.values()) for a,xs in tables.items()}
    rows={a:{h:row(o.safe and o.at>=cut,frozenset(
           ([duty.subject] if certifies(duty,o.proof,o.at) else [])+
           (['side'] if o.side_at is not None and o.side_at<=side_due else [])))
           for h,o in xs.items()} for a,xs in tables.items()}
    return Context(revision,duty,side_due,frozen(offers),
                   frozen({a:frozen(xs) for a,xs in rows.items()}),
                   frozenset((duty.subject,'side')),frozen(dict(bindings)))

@dataclass(frozen=True)
class Plan:
    ctx: Context
    action: object
    cut: int

class ContextualPort:
    def __init__(self, source, delta: Callable, *, same_histories: Callable):
        self.source = source
        self.delta = delta
        self.same_histories = same_histories

    @staticmethod
    def plan(ctx, cut):
        a = select(ctx.old,cut,ctx.side_due,ctx.offers)
        return None if a is None else Plan(ctx,a,cut)

    def carry(self, prepared, current, cut):
        if prepared is None:return False,('no-prepared-plan',)
        old=prepared.ctx
        if (old.old,old.side_due,old.required,prepared.cut) != (current.old,current.side_due,current.required,cut):
            return False,('changed-contract-or-cut',)
        before=old.rows[prepared.action]
        after=current.rows.get(prepared.action,{})
        survivors=self.same_histories(old,current)
        meaning_same=old.bindings[prepared.action]==current.bindings.get(prepared.action)
        clean={h for h in survivors & after.keys() if meaning_same and h in before and before[h]==after[h]}
        failed=self.delta(before,after,clean,current.required)
        return failed is None,failed

    def rebind(self, prepared, now, cut):
        survives,why=self.carry(prepared,now,cut)
        return (Plan(now,prepared.action,cut) if survives else self.plan(now,cut)),why

    def current_context(self, cut):
        return self.source.context(cut)

    def commit(self, now, action, cut):
        return self.source.execute(now,action,cut)

    def run(self, prepared, cut):
        # The physical adapter owns serialization through the first
        # consequential issue; no user-supplied selected action reaches it.
        with self.source.effect_boundary():
            now=self.current_context(cut)
            choice,why=self.rebind(prepared,now,cut)
            if choice is None:
                return self.source.independent(now,cut),None,why
            assert choice.ctx is now
            return self.commit(now,choice.action,cut),choice.action,why
