# Derived timed open interfaces

Given a supplied plant, its addressed target, and a fixed lower controller,
derive the timed interaction available to independently compiled upper
controllers. The split and retained coordinates are explicit inputs. The
plant, target, lower program, and factorization are not synthesized here.

The [derivation and limits proof](Deriving_A_Timed_Open_Interface.tex) separates
three questions: what the fixed lower component can actually do, which client
programs are admitted for a base assertion, and what can be represented in a
particular interface language. A weakest sufficient assumption exists over
sets of clients for fixed lower code; a coarsest usable observation interface
need not exist. An exact quotient for a fixed timed signature is a different
claim.

## Pipeline

- `deriveTimedBoundary(source)` interprets the supplied native guards,
  continuous flows, timer and actuation slots, possible latency choices and
  actual callback grants. It fixes the lower program and leaves every
  authorized upper choice open, including ones that can fail. It computes an
  exact colored transition quotient, retaining timed trajectories and
  distinguishing delivery, attempted action, cancellation and commitment.
  This does not construct or require a second authored plant description.
- `checkDerivedBoundary(source, artifact)` checks symbolic affine flow
  projection and the quotient fibre map against rederived original support.
  It does not run partition refinement or synthesize a program.
- `derivePermissiveDiscipline(boundary, baseRequest)` separately derives the
  greatest live permission policy through the finite horizon, for the chosen
  assertion. It forbids an unsafe choice without pretending its actuator
  grant was absent. It is not an unauthorized runtime filter.
- `compileDerivedClient(boundary, request)` takes only the derived boundary
  and upper assertion. It uses actual delivered report/stamp keys, not the
  full timed proof state. Distinct upper programs can share an unchanged
  boundary.
- `checkDerivedAssembly(source, boundaryArtifact, client)` independently
  checks the boundary, upper instructions and exact original-law assembly.
  `recheckOriginalAssembly` checks the candidate against revised original
  laws without trusting its old boundary.

In [residual.mjs](residual.mjs), a source has `format: "derive-timed-boundary/v1"`,
the supplied `native` addressed guarded race, a `lower` handler image in
the native executable format, and `retained` indices specifying the upper
assertion's coordinate order. The derived boundary is portable plain data.
In [client.mjs](client.mjs), a request specifies an affine `invariant` and
`goal` (modes and predicates) through the same physical deadline. Refusal,
absence of a policy in the presented residual, and an unsupported or
budget-limited analysis are distinct.

Run `node check.mjs`. Structural conformance compares quotient and unmerged
original support, two independent upper assertions, all 768 candidate
selections in the tested local decision families, hidden commit enablement,
and timing and observation changes. No planning-speed result is claimed. The
derivation first enumerates original support; a smaller exported graph does
not make that enumeration cheaper.

Scope: exact finite support, guarded constant-velocity affine flow, bounded
physical time, two addressed zero-duration handlers, one shared timer and
one irrevocable actuation slot, and at most eight native continuous
coordinates in the symbolic flow checker. No arbitrary clocks or timing
jitter, automatic choice of boundary signature, or invariance under
replacement of the lower program without a new comparison is inferred.
The proof is written and the checker is executable; neither establishes
hardware correspondence.
