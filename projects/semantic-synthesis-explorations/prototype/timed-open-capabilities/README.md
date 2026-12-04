# Timed open control capabilities

Can a lower controller be compiled once, then used by independently compiled
upper controllers when they act **before** the lower operation returns? This
package factors a controller over a **supplied** plant and target. It does not
synthesize the plant, learn its dynamics, or assume an atomic call.

The [timed substitution proof](Timed_Open_Substitution.tex) identifies the
comparison needed for reuse: actual input authority, address, physical
trajectory, pending effects, report delivery and local clock observations.
An equal-return boundary can be wrong even if the return time is unchanged.
A timer that can be cancelled is not a cancellable actuation after submission.

## Interfaces

- The native presentation is the guarded continuous race interpreter with an
  addressed host for two roles. Its exact clock, first-hit roots, operation
  commit guards, latency supports, and allowed tie orders are supplied laws.
  One timed boundary separately declares admissible behavior on retained
  coordinates and the same client ports. It can admit more than one lower
  program.
- `synthesizeTimedProvider(source)` finds one lower handler program for all
  client inputs in the declared menus. It consumes checked rational flow
  reducts and an exact original-law primitive comparison. The lower program
  sees only its own addressed reports and stamps.
- `compileTimedClient(boundary, request)` takes the boundary and the upper
  client's affine invariant and deadline assertion. It has no access to a
  lower executable or its hidden state. It treats all allowed lower behavior
  and physical choices as adverse.
- `certifyTimedProvider`, `checkTimedProvider` and `checkTimedClient` replay
  executable code and rederive its closure, without invoking either
  synthesizer. `checkTimedAssembly` additionally checks the same selected
  programs together on the supplied original plant and target.
  `runTimedAssembly` checks before dispatch and executes one admitted native
  schedule. `checkOriginalTimedAssembly` tests two programs directly against
  original laws even if a reuse certificate is stale.

The pure input API is in [capability.mjs](capability.mjs), with types checked in
[race.mjs](race.mjs). A source has `format: "timed-open-source/v1"`, a
`native` presentation, a `boundary` presentation and `retained` native coordinate indices
in boundary order. Both presentations have
`format: "timed-open-boundary/v1"`, a `race` in the authored interruptible
affine schema, distinct operation `addresses`, and a `host` with `provider`
and `client`. Each host role declares its `clock` (exact, none, or positive
rational bucket), start menu and menu for every report it owns. The underlying
race's clock field is none; the addressed host supplies the stamps. A request
has the familiar `invariant` and `goal` fields, over retained coordinates,
with the same inclusive physical deadline as the interface.

## Scope and checks

Run `node check.mjs`. Structural conformance covers timed client decisions,
separate code and proof reuse, changed private flow and a different replacement
provider program, rejected mutations, missed timing, and cancellation at an
actual fire/delivery tie. The exact model branches all admitted timing supports.
It does not turn branch counts into a wall-clock deadline.

A failed provider search is scoped to the presented timed profile and comparison.
A client can fail against the permissive boundary and still work with a more
helpful provider. A rejected proof, out-of-profile declaration, native failure
trace and exhausted analysis are separate. The proof is written; the checks
are executable, not hardware assurance or a proof-assistant result. Clock jitter
outside authored support, more than two handlers, multiple slots, independently
timed context composition, and live replacement are not implemented.
