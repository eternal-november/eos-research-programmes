# Guarded causal feedback

Derive executable dynamics from separately supplied finite laws wired
through initialized delay registers. The [written proof](Guarded_Feedback_Transport.tex)
states the order and rebracketing law, its authority and correlation
premises, and when memory, timing, or observations cannot be erased.

A native round selects one authorized command, samples a supplied whole
joint atom, computes the current directed readouts from the common old
state, then commits local updates and next register values together.
Registers read old values (including supplied initial values), and break
true feedback cycles. Combinational input dependencies are tracked at
individual readout ports. An unqualified zero-delay cycle, unbound or
ambiguous wire, or missing initialization does not imply no policy.

[Source typing](source.mjs) checks the finite carriers, component terms,
joint initial state and chance, and directed wire and target interfaces.
[Lowering](lowering.mjs) derives a complete finite Markov table, not a
supplied closed-plant table. [Synthesis](synthesis.mjs) feeds it to the
existing weighted build and acceptance stack. [The independent original
interpreter](original.mjs) uses the authored equations, not the table,
to check the same emitted controller and run it on original-law
reference executions. It also supplies a direct causal policy-tree
comparator. Only the stated target may turn a current raw readout into
a delivered observation. Suppression and postponement are different.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/guarded-causal-feedback/check.mjs

The checks compare two valid lowering orders and every joint native row
in the finite structural test families. A same-typed feedback rewire
preserves decision-report distributions but reverses which action
satisfies the score. The unchanged native gate detects the stale image.
Fresh joint samples preserve their dependence, and a late or independent
readout cannot recover an unchanged score merely from its marginal.
Initial register contents, cycles, bad bindings and unsupported analyses
are tested separately.

Scope: one native tick per completed authorized command, local finite
deterministic equations conditioned on a supplied shared draw, exact
finite weights, explicit joint initialization, one fixed native
procedure with choices, and safety at its actual command cuts. There
is no asynchronous or wall-clock claim, no opaque equation solver,
no inferred plant, no physical device validation and no performance
claim against the direct augmented-product baseline.
