"""A bounded environment-first bridge on exact sets of possible source states."""
from __future__ import annotations
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from typing import Hashable, Iterable, Protocol

@dataclass(frozen=True)
class Atom:
    plant: Hashable
    allowed: bool=False
    switched: bool=False

@dataclass(frozen=True)
class Move:
    effect: Hashable
    switch: bool=False

@dataclass(frozen=True)
class Edge:
    post: Hashable
    old: bool
    new: bool

class Rules(Protocol):
    def moves(self, plant: Hashable) -> Iterable[Move]: ...
    def inputs(self, plant: Hashable) -> Iterable[tuple[Hashable,Hashable]]: ...
    def condition(self, plant: Hashable) -> bool: ...
    def end(self, plant: Hashable) -> bool: ...
    def edge(self, plant: Hashable, move: Move) -> Iterable[Edge]: ...

class Bridge:
    def __init__(self, rules: Rules):
        self.r=rules
        self.memo={}
        self.policy={}

    def observations(self, support):
        # The observed label is the only result that splits a local cell.
        bins=defaultdict(set)
        for a in support:
            for label, plant in self.r.inputs(a.plant):
                bins[label].add(Atom(plant,a.allowed,a.switched))
        return {label:frozenset(value) for label,value in bins.items()}

    @lru_cache(None)
    def advance(self, observed, move):
        posts=set()
        for atom in observed:
            edges=tuple(self.r.edge(atom.plant,move))
            if not edges:return None
            for e in edges:
                # The switching bit is caller-visible and shared across the cell.
                allowed=(self.r.condition(atom.plant) or atom.allowed) and e.new
                s=move.switch
                if not ((e.old or e.new) and (not s or e.new) and
                        (atom.switched or not s or allowed) and
                        (not atom.switched or s) and (e.old or s)):
                    return None
                posts.add(Atom(e.post,allowed,s))
        return frozenset(posts)

    def rank(self,support,horizon):
        key=(support,horizon)
        if key in self.memo:return self.memo[key]
        value=self.compute(support,horizon)
        self.memo[key]=value
        return value

    def compute(self,support,horizon):
        if not support:raise ValueError("empty support is not a certified history")
        if all(a.switched and self.r.end(a.plant) for a in support):return 0
        if not horizon:return None
        branches=self.observations(support)
        if not branches or any(not tuple(self.r.inputs(a.plant)) for a in support):
            # Stuck actual histories do not pay obligations by vacuity.
            return None
        worst=0
        all_choices={}
        for label,cell in branches.items():
            candidates=set.intersection(*(set(self.r.moves(a.plant)) for a in cell))
            best=None
            for m in sorted(candidates,key=repr):
                p=self.advance(cell,m)
                if p:
                    q=self.rank(p,horizon-1)
                    if q is not None and (best is None or q<best[0]):
                        best=(q,m,p)
            if best is None:return None
            rank,m,p=best
            worst=max(worst,1+rank)
            all_choices[label]=(m,p)
        self.policy[support,horizon]=all_choices
        return worst

    def choose(self,support,horizon,observed_label):
        return self.policy[support,horizon][observed_label]
