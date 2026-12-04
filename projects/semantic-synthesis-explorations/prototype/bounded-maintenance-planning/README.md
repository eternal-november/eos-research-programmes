# Bounded maintenance planning

Given local plant dynamics and a **fixed** service route, synthesize when
one operator should inspect, repair, wait, and advance. Joining components
uses common physical time: unattended modes evolve while the only
operator is busy. This is not route optimization or plant discovery.

The [interconnection and transport proof](Physical_Time_Maintenance_Composition.tex)
states when the local laws give a valid timed product, when conditional
stochastic extensions would be valid, and why individually feasible
repairs need not admit one safe portfolio schedule. Sure safety and
physical settlement are distinct from any probability floor.

## Source and execution

[product.mjs](product.mjs) accepts a `bounded-maintenance/v1` source:

- `components`: named local finite-mode constant-velocity laws, affine
  invariants, urgent affine guards and owned resets, qualified report
  ownership/delay, and state-dependent inspect/repair commit cases.
  Inspection can change physical state in addition to producing evidence.
- `initial`: authored whole joint entry states. Independent marginal
  lists are not a joint support.
- `route`: the fixed sequence of stations and finite positive supports
  for travel durations on its successive legs. Service and travel occupy
  one shared slot until commit.
- `target`: addressed actions, actual report grants, a delivered clock
  policy, and admitted tie priorities. Undelivered evidence, internal
  guard state and exact physical time are not silently exposed.
- `mission`: a physical deadline and terminal constraints. The lower
  host starts without a service action and accepts finish only on a
  provider-addressed report after settlement.

The compiler lazily derives the product and reuses the timed race and
partial-observation reachability engine. A command's actual address is
not renamed to a command per hidden joint mode. Commit looks up the
newly reached local law even if an autonomous transition intervened
during service. [direct.mjs](direct.mjs) independently checks the
same emitted image on the original local laws and runs the verified
program. Its exhaustive causal-policy search is a separate comparator.

## Checks and limits

Run `node check.mjs`. Conformance compares two- and three-component
families with distinct entry supports and travel durations, actual
unattended guard effects during travel or an occupied repair, and
different policies after different delivered inspection results. The
same sure-safety requirement is checked when a locally successful
repair makes the original portfolio fail. Both engines also reject
the simultaneous-urgency and late/merged-report variants where no
authorized policy works.

Scope: exact finite support, bounded physical time, disjoint local
owned affine dynamics, one serialized operator and no overlapping
service or travel. Stochastic and explicitly shared-law interconnection
are semantic conditions in the written proof, not executable support
for arbitrary coupled dynamics. No time grid, scheduling/routing
speed claim, physical driver certification, unmodeled clock jitter,
or conversion of safety to expected performance.
