# Unbounded recurrent maintenance

This layer synthesizes an observation-based operator for separately authored
local guarded flows, one physical resource, and a supplied cyclic route. It
does not design a route, infer a plant, or accept a finite number of successful
laps as evidence of correctness. See [the written proof](Unbounded_Recurrent_Maintenance.tex)
for the time-translation law, finite presentation, liveness game, native
certificate, stochastic extension, and obstructions.

The source separates four things:

- Local dynamics and operation cases. These reuse the bounded-maintenance
  halfspace, affine-reset and local-ownership semantics. The cyclic variant
  supplies every movement leg including return. Only authored finite delay
  supports are used. Between events all components evolve for the same
  elapsed physical time.
- Actual operator authority. Entry and addressed deliveries offer literal
  action tuples such as a wait, dispatch, timer arm or cancel. Provider-only
  deliveries are not operator inputs. A cancel removes a timer, not an
  irrevocable command. The target publishes either no clock or a genuine
  periodic bucket of its clock, not the solver's time or phase variables.
- A qualifying post-commit condition and infinite recurrence for every
  component, optionally with a maximum physical service gap and entry age.
  The checker does not reset these obligations on every tour.
- Exact reachability-presentation bounds (time quantum, local coordinate
  lattices and boxes). These are checked when a native transition yields a
  cut; they do not round time, add a clock wake, or forbid native outcomes
  outside the presentation. Whole affine flow segments are checked before
  accepting their endpoints.

[synthesis.mjs](synthesis.mjs) exports compileRecurrent, checkRecurrent
and installRecurrent. The compiler uses the guarded physical race already
used by bounded maintenance; it discovers native event successors, retains
private modes, report and timer residuals and physical debt, and runs an
imperfect-information Büchi fixed point. The emitted image consumes only
actual observations. A separate original-law evaluator computes absolute
first hits and applies the authored local rules without product modes or
the knowledge game. It checks reachable safety and deadline closure plus
descending ranks for omitted duties and time progress. Weighted backward
evaluation over the non-discharge edges gives the original image's exact
worst physical time to the first and between later qualifying repairs, even
when no maximum gap was authored. Installation binds
the source and executable, then checks those ranks before exposing the
indefinite reference driver. The driver's per-event choice is a test harness
for native adverse choices, not a signal given to the emitted controller.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/recurring-maintenance-synthesis/check.mjs

Conformance checks recurrent structural families with private initial modes,
cyclic resource interference, a coarse clock, and adverse travel durations.
They contrast an admissible recurring image with a safe moving image that
never discharges the duties, a repair queue whose strict physical workload
does not fit, changed availability of the same report, and late native
failure after an observationally identical first tour. They also exercise
timer fire, cancellation on an actual delivery, and a later delivery that
cannot stop a committed repair. Bounded driver observations are diagnostics;
the original-law fixed-image ranks certify every future cut.

The executable decision is exact when the reachable comparison closes within
the stated exact profile and computational budget. Off-lattice successors,
absolute-clock targets and exhausted budgets are unresolved, not no-policy
proofs. The checker does not verify hardware, claim proof-assistant
verification, or implement the paper's probabilistic extension.
