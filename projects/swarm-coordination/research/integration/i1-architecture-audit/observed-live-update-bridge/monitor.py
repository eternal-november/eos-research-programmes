"""Persistent, named old-duty credits; a controller switch is not a credit."""
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True)
class Duties:
    old: str="owed"
    side: str="owed"

    def at_cut(self,old_credits,side_credits,now,deadline):
        def advance(state,credits):
            if state=="failed":return state
            if credits>1 or (credits and state=="paid"):return "failed"
            if credits:return "paid" if now<=deadline else "failed"
            if state=="owed" and now>=deadline:return "failed"
            return state
        return Duties(advance(self.old,old_credits),advance(self.side,side_credits))

    @property
    def done(self):return (self.old,self.side)==("paid","paid")
