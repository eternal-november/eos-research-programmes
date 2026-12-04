# Authorized reconfiguration and execution

Derive component capabilities under changed wiring, then synthesize
arrangement and execution choices together from the actual initial
world. The [written proof](Arrangement_And_Execution.tex) gives the
original-law preservation result and a precise static-choice criterion.

A layout supplies named changes to the wiring of one guarded causal
network. It does not provide a closed replacement plant or new entry
conditions. An authorized move pays its cost, runs its specified
physical ticks under the departure wiring, then commits the new wiring
without resetting component state, stored signals, pending reports or
elapsed time. No decision is granted between these ticks. Actual
deliveries mature by the supplied physical clock and reach the
controller at the next authorized callback.

[Source typing](source.mjs) keeps native grants, movement, report
timing and the task separate. [Lowering](lowering.mjs) reuses the
guarded feedback interpretation and existing finite synthesis on the
derived problem. It carries private evidence of any violated authored
constraint inside motion. [Original-law checking and execution](original.mjs)
use the same emitted code without the generated world. The comparator
can force one fixed arrangement action at a cut across all histories
while still optimizing later controller choices under the exact same
law.

The same authored bounded-response doctrine as [timed races](../temporal-obligations/)
now also applies to the original clocked motion primitives and actual ordered
callback deliveries. The compiler carries pending duties through commit;
its independent native checker scans the complete tape without the search
monitor. This grants no new observations, timestamps, or decisions. The
[consolidation audit and proof](Native_Temporal_Consolidation.tex) specifies
the shared law, discrete-state interpretation, and limits.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/authorized-reconfiguration/check.mjs

Structural tests compare adaptive and uniform feasible moves over
parameterized durations and joint laws. A layout that scores perfectly
when preinstalled cannot be assumed to have the same value after an
actual move. The old image fails when the move disturbs retained
evidence, when a lease is violated and then restored inside motion,
or when the cost is unaffordable. A report due during motion is retained
without becoming a new grant or rescuing an earlier decision.

Scope: exact finite support and finite physical-tick horizons,
uninterruptible supplied motion, declared shared storage and deterministic
topology commit, one controller with an authored sequence and choices.
This is not automatic layout discovery, continuous motion validation,
a routing algorithm, arbitrary asynchronous reconfiguration, a
general temporal-language compiler, or a faster optimization algorithm.
