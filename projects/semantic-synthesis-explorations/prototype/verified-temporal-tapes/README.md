# Verified ordered temporal tapes

An optional mandatory Lean gate for two existing original native
consumers: the bounded single/addressed timed race, and paid
clocked reconfiguration with temporal clauses. The standard
entry points retain their previous behavior.

[Proof and scope](Verified_Temporal_Tapes.tex). The executable
validator `TemporalTape.lean` independently decodes exact
rational cuts and authored selectors/halfspaces. Its streaming
fold is proved equivalent to a direct per-occurrence suffix
judgment, from any incoming residual and for prefix or complete
checking. The wire-acceptance theorem is for the kernel's typed
interpretation of the supplied original tape. It is not a proof
of the JavaScript native model, capture/serialization, joint
score, or physical model.

With a trusted Lean 4.28 toolchain on the host:

    node check.mjs check race ORIGINAL.json ARTIFACT.json
    node check.mjs run arrangement ORIGINAL.json ARTIFACT.json

`emit-wire` in place of `check` emits the exact original captured
request for independent checking. It cannot be presented back as
permission to run. The dispatch entry point `runWithTemporalKernel`
in `gate.mjs` requires a matched Lean result and never falls back.
The tested environment lacked local Lean: the Lean compiler and
exact gate requests ran through AXLE; absent-compiler refusal
ran locally. The combined native launcher success remains to be
run on a machine with a local Lean toolchain. The hosted check accepted
the exact CLI wires for both timed race profiles and the authored clocked
reconfiguration path (512 original terminals, two distinct tapes).
It rejected reordering a same-time commit/delivery, shortening a response
window, changing an unsafe left limit with unchanged post-state, a zero
denominator, and an explicitly incomplete tape.

The supported span is affine (a clocked hold for reconfiguration).
Non-affine spans with interior extrema need separate evidence.
The theorem does not establish inductive recurrent closure.
