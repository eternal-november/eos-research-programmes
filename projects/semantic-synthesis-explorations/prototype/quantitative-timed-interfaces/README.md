# Quantitative timed interfaces

Derive a reusable interface from a supplied lower executable, guarded
physical plant, addressed target, and joint stochastic laws. Then compile
upper programs for independent assertions using the interface alone. The
lower program, plant, and split are supplied, not synthesized or discovered.

The [lumpability and repeated-use proof](Quantitative_Timed_Interfaces.tex)
states the exact condition on every input-conditioned joint next-cut law.
Holding the complete isolated one-call law fixed does not generally preserve
what one can achieve across calls. The earlier actual report can matter to a
later cancellation even when every isolated invocation has the same timing
and outcome distribution.

## Boundary and acceptance

A source for [boundary.mjs](boundary.mjs) has
`format: "quantitative-timed-interface-source/v1"`, the supplied `native`,
`lower` and `chance` fields of a joint stochastic interruptible system, and
`retained` native coordinate indices for terminal assertions. Optional
`transient` indices select which of those coordinates matter during the
execution. Optional `modeMap` supplies retained phases; all native modes in
one phase must agree on the retained flow. These are proof coordinates, not
new sensors. Actual grant, command address, reported view, absolute time,
timer and pending actuator, queue and ownership cuts are preserved.

`deriveQuantitativeBoundary` consumes the independently checked timed support
boundary, then derives weighted rows from the original stochastic law.
Partition refinement checks equality of mass on each joint timed
effect/successor **for every actual input**. The support-only equality can
merge states this stronger check distinguishes. `checkQuantitativeBoundary`
reconstructs the offered class rows from original probabilities and checks
both the support and weighted evidence, without rerunning weighted
minimization. No state is given a lucky continuation and no row is rescaled to
remove a loss.

In [client.mjs](client.mjs), `compileQuantitativeClient(boundary, request)`
takes only the boundary and a request with `invariant` (transient
coordinates), `modes` and `predicates` (terminal phases and coordinates), and a
rational probability `floor`. It computes weighted beliefs using only actual
delivered observations. `checkQuantitativeAssembly` checks the proposed code
and the same code's original-law safety and probability without trusting a
solver score. `runQuantitativeAssembly` checks before dispatch and runs the
same program using the original native host. `recheckQuantitativeOriginal`
can test a stale proposed image against genuinely changed native laws.

## Verification and scope

Run `node check.mjs`. Structural conformance covers two and three sequential
uses with retained hidden state, actual pre-fire cancellations, matched
isolated timed laws under both fixed interventions, two independent upper
assertions, exact direct-native solver agreement, malformed weight and
information evidence, and stale code directly rejected by revised original
probabilities. All positive adaptive paths are rechecked with no mass lost.

The profile uses finite exact support, a bounded physical horizon, two
addressed serialized handlers, one shared timer and one irreversible
actuator slot, and the existing 128-node original fixed-image probability
certificate budget. It neither supports arbitrary overlapping calls nor
changes the physical clock or the observation interface. A negative result
is scoped to the presented exact profile. An unsupported or conservative
analysis that cannot certify a controller does not prove native
nonexistence. The proof is written; checks do not certify real hardware.
