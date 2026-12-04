# Temporal obligations at native cuts

A supplied world and target can have relevant physical events between
controller invocations. A specification can refer to those events without
making them controller observations. The
[written proof](Temporal_Obligations_At_Native_Cuts.tex) explains the
restriction/gluing law, what history cannot be dropped, and what carries to
the original executable.

Every occurrence matching a trigger creates an obligation for a later
matching response in a closed physical-time window. Declared affine
halfspaces must hold from after the trigger through just before its
response, including intermediate resets. One response can discharge
multiple eligible duties. Equal timestamps do not erase the native order.
A terminal cannot close with pending duties; a proof chunk cannot pretend
to be a terminal.

The [source and trace interpretation](native-tape.mjs) takes an existing
single-recipient guarded race, or an existing addressed race plus the
supplied lower handler. Legacy native settlement and invariants are still
checked as conjuncts of the same specification. No other world description,
language or solver is required.

- [Residual generation](residual.mjs) carries obligations across physical
  cuts. A synthetic interior proof cut creates no event, timer, or wake.
- [Synthesis](synthesis.mjs) uses the existing observation-based knowledge
  game over native states paired with residuals. The emitted controller
  uses only original reports and clock stamps its target delivers.
- [Original verification and run](original.mjs) traverse original laws with
  the same emitted controller and check temporal clauses by directly
  quantifying over actual occurrences in complete traces, not by trusting
  the generated residual. There is also a direct policy-tree comparator.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/temporal-obligations/check.mjs

Conformance checks exact deadlines and subdivisions across two native
profiles. Changing actual response timing with unchanged exposed decision
reports makes a valid old image fail the original requirements; a fresh
image can meet them. Merging two truthful timestamped report cuts makes the
same complete specification infeasible in the declared profile. A hidden
same-time reset violates interval safety even if another primitive
restores it before any report.

Scope: finitely branching bounded physical time, exact rational
constant-velocity flows and affine interval safety, supplied tie orders,
original authority and true terminal closure. Exhaustion, unsupported
interpretation, failed candidate certification, and exact infeasibility
are distinct. No general nonlinear or unbounded temporal synthesis,
stochastic verdict, speed claim, full Temporal Type Theory, or hardware
assurance is claimed.
