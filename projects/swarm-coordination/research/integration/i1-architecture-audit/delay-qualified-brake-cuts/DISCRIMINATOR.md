# Delayed source read: preserve which decision can use which observation

With v=2, k=1, 5 cuts and exactly one exclusively addressed brake,
a source sample taken after action at cut t arrives before action
t+1+d. The controller sees only due historical speed snapshots, plus
current effect lease and its own issued actions. Exhaustive causal
belief solver checks all 6 omission schedules with actual gap, not
only projected terminal output.

At d=1, exact min cap 4 (already general lower bound #1062) with a
special-case predictor, direct optimum ties, 6 source arms. At d=2,
exact min cap 12 at the same 5-cut guarantee, 6 source arms. The
first three commands cannot depend on effects. None can be idle:
the eraser can remove a later nonidle slot and leave <4 effective
slots. By sign symmetry call first target A. Triple AAA clips
on three successes, then one loss at cut 3 prevents a stop.
Prefixes ABA and ABB force cut 3 to target the one unserved body
if first outcome is success (witness loss at cut 4). Under that
forced action, erasure at cut 2 vs 3 (zero-based) lands in the
same public view at cut 4, but leaves opposite targets needed then.
Thus AAB is the only viable 3-cut prefix, up to swap. When first
A succeeds, the same late-erasure witness forces B at cut 3,
and loss at cut 2 then requires B at cut 4. That trace attains
g=12. AAB then B at cut 3 always; at cut 4 choose A iff either of
the first two A commands was erased, B otherwise. This stops all
six histories and attains cap, with source evidence delivered by
fixture staging. In d=1 predictor the generic predictive policy is
not proved beyond this parameter pair; counterexample v=3,k=2,
erasures (0,4) gives gap 8 vs optimal 6. Do not generalize it.

Direct finite H/G frontiers only (no unseen-horizon monotonicity):
d=2 H=5,6,7,8 at caps 12,8,6,6. d=3 H=5 impossible, H>=6 measured
through 8 needs8. Must distinguish sound modelled delay cells from
qualified transport latency or continuous physical gap. Native
source v=2 is explicitly fixture initialization, original source
actuation/rebind and observers used, every coordinator reply lost.
The historical sample is used only as a timed observation;
launching an effect still requires the current separate lease.
Prepare verified formal note and independent projection-vs-future
oracle controls; never claim all delays or independent I1.
