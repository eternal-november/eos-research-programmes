"""Source-independent shape of an admitted finite snapshot."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping

@dataclass(frozen=True)
class RequestEvidence:
    kind: str
    source: str
    occurrence: int
    delivered_at: Fraction

@dataclass(frozen=True)
class HeldRoute:
    source: str
    occurrence: int
    route: str
    delivered_at: Fraction
    valid_through: Fraction

@dataclass(frozen=True)
class MissionProfile:
    name: str
    required_kind: str
    required_source: str
    authority_source: str
    routes: tuple[str,...]
