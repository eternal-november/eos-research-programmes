# Fixed connected continuous laws

Can independently supplied laws determine an executable continuous
plant when the connection itself changes how the components evolve?
[The written proof](Fixed_Connected_Continuous_Laws.tex) gives the
scope of exact local projection, connected consistency and uniqueness,
physical trajectory lifting, observation charts, and downstream sound
but conservative synthesis.

This provisional presentation distinguishes differential state and its
rate from ports, private algebraic variables, possible outputs, held
inputs and joint disturbances. Components present rational affine
relations. Fixed connections impose equality or oriented balance on
typed ports. A reusable local projection retains the port and state
coordinates; it hides only private algebraic coordinates. A caller
can derive this projection from the component declarations alone,
and use it in another fixed connection. All required original
constraint laws must still be checked. Wired existence and uniqueness
are different: harmless hidden algebraic freedom is admitted, but a
freedom that changes the derivative or a requested view is reported.

[The interpreter](relation.mjs) checks totality over all differential
coordinate values and the declared joint disturbance hull in each
mode. From separately typed equations it derives one held affine law
when the retained output is uniquely determined. The independent
baseline uses the original uneliminated equations in a whole
fraction-free integer solve, not the component projections or the
emitted flow. It is sufficient for this mathematical fragment;
the point is reusable checked component presentation and timed
realization, not numerical speed or a new planner.

[The realization](realization.mjs) uses the existing sampled-affine
and held-stochastic interpreters. An actual sampled algebraic report
is compiled by an invertible state-coordinate chart; there is still
no observation until the native target completes a hold and delivers
its declared quantized coordinates. Reports must be a common affine
function of state over all admitted modes and disturbances in this
profile. A disturbance- or mode-dependent pointwise output needs
an interpreted native sampling discipline, not a guessed report.
Original path and goal halfspaces are transported by the same chart.
Discrete lotteries keep their authored joint report/effect/physical
mode. The original-law gate rebuilds timed analysis independently of
the proposed lowered law, then checks and installs the same image.
An individual held direction c has exact whole-window support when
the interpreted matrix satisfies (A^T)^2 c = 0: the analyzer integrates
the rational affine support envelope for the declared arbitrary measurable
disturbance. Both the support and weighted paths use it. An explicit
analysis precision order remains a cap; other directions use the
Taylor enclosure with supplied tuning or leave an analysis obligation.
Precision can be omitted when all actually used directional queries
qualify; the grid, target hold windows, source laws and checks are still
required. Exact directional support does not make the initial-cell
enclosure, joint successor boxes or synthesis exact, and is not an
ordered event or hardware certificate.

A missing law, inconsistent scope, ambiguous required result,
unsupported sampling chart, stale artifact and a conservative
non-certification have different outcomes. A separate narrow
negative proof checks concrete original polynomial trajectories
for every legal mandatory first command when the held dynamics
are nilpotent affine. Not every absence of an emitted controller
gets such an obstruction.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/connected-continuous-laws/check.mjs

Structural conformance covers multiple sizes of coefficients,
unchanged local laws reused across changed fixed wiring, a second
decision using a truly delivered algebraic read, and the same
world construction consumed by both sure and weighted held synthesis.
It checks shared disturbance support, a changed compiled directive,
native rejection of an old directive, ambiguity and unsupported
reports, false projection and obstruction evidence, and original-law
runner dispatch. These are modeled laws and reference-host checks, not
hardware validation. There is no arbitrary DAE solver, automatic plant
discovery, controller-driven rewiring, or mandatory choice of language.
