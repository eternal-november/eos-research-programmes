"""Exact finite sponsor/old-holder/entrant comparison; no empirical behavior claim."""
from dataclasses import dataclass
from itertools import product

@dataclass(frozen=True)
class World:
    old_fee:int
    old_remaining_effort:int
    new_effort:int

def term(w):
    # Not equal: a tie is not strict participation on either decision.
    buyout=max(0,w.old_fee-w.old_remaining_effort)+1
    next_fee=w.new_effort+1
    return buyout,next_fee,max(w.old_fee,buyout+next_fee)

def exhaustive(w,cap):
    # Enumerate all allowed terms. Closure versus exercise is genuinely a
    # choice by the older holder, not a capability given to the sponsor.
    return any(b>max(0,w.old_fee-w.old_remaining_effort) and f>w.new_effort
               and w.old_fee<=cap and b+f<=cap for b,f in product(range(cap+1),repeat=2))

n=0
for f,old,new,cap in product(range(1,7),range(7),range(7),range(1,16)):
    w=World(f,old,new)
    assert exhaustive(w,cap)==(cap>=term(w)[2])
    n+=1
assert term(World(4,3,3))==(2,4,6)
assert term(World(4,0,3))==(5,4,9)
print(n,'finite exact voluntary-term comparisons; reserved minima 6 and 9')
