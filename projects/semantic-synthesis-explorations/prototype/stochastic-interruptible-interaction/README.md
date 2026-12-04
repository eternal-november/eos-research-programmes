# Joint stochastic interruptible interaction

Can genuinely timed evidence determine whether to cancel a live timer before
its operation becomes irrevocable? This package synthesizes an addressed upper
program over a supplied guarded affine plant, target, lower executable, and
joint stochastic laws. Time advances in the original guarded flow. The program
only branches on reports and clock stamps the actual target delivers.

The [joint kernel transport proof](Coupled_Timed_Kernels.tex) explains why equal
timing and fixed-command success marginals do not determine the achievable
adaptive floor. It also distinguishes exact causal transport from conservative
positive installation, which cannot reflect a negative.

## Source and pipeline

In [law.mjs](law.mjs), a `joint-stochastic-interruptible-v1` source contains:

- `native`: the addressed guarded affine race and supplied target. One authored
  tie priority order is required. All ambiguous native primitives outside the
  stated guard lotteries leave analysis unresolved.
- `lower`: the fixed executable for the provider role, in the native
  `addressed-timed-handler/v1` format.
- `chance.initial`: exact rational masses indexed by native entry atoms.
  `chance.rows` contains `{mode, atoms}` rows conditional on the source mode.
  Each atom is `{to, delivery, p}`. The delivery is either null or an addressed
  report label and its delay from the guard hit. The row covers exactly the
  actual urgent guard choices, with uniquely identified successor/queue
  outcomes and total mass one. Zero mass must be explicit; a reachable
  ambiguous guard without a law is not a uniform draw.
- `mission`: a separate deadline completion predicate, with `modes`,
  `predicates` and the exact rational probability `floor`. All positive
  branches must remain safe and settle through the native deadline. A settled
  mission miss contributes zero without being deleted from the law.

The native race first derives the true imminent physical event and all its
possible native outcomes. A joint row then chooses a physical successor
together with its queued delivery. The hidden successor survives to later
guards and commands; it is not resampled on delivery. The target retains
distinct timer, cancellation, submitted command, commit, and addressed-delivery
cuts even when their timestamps coincide.

In [synthesis.mjs](synthesis.mjs), `compileStochasticRace(job)` computes exact
joint posteriors at real upper invocations, synthesizes one safe image and
checks it natively. `certifyStochasticRace(job, program)` accepts a proposed
image without synthesizing it. `checkStochasticRace(job, artifact)` replays the
same image on the original support and uses the original-law Bellman
certificate. `runStochasticRace` checks before dispatch and then either samples
the original rational law exactly or follows explicit positive-atom indices
for conformance. Returned traces are reference-host diagnostics, not
observations available to the image.

## Scope and conformance

Run `node check.mjs`. The checks vary rational continuous guards and hidden
transition reliabilities. They compare the same actual report-time and
fixed-option outcome distributions under a changed coupling, evaluate all
432 candidate policies under the original laws, and replay 48 positive
adaptive paths. They also check loss of the clock, actual delivery after
irrevocable submission, complete mass accounting, and a continuous invariant
violation followed by a reset to a safe endpoint.

This is exact finite support with a bounded physical horizon and serialized
zero-duration addressed handlers. The native quantitative certificate backend
currently has a 128-node reachable graph budget. Unweighted ambiguity, missing
law, and exhausted checks are unresolved; they are not exact no-policy claims.
No time grid, arbitrary schedulers, continuous probability distributions,
hardware assurance, model learning or planning-speed result is claimed.
