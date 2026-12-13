# Semantic Synthesis research continuation, December 12–13, 2026

This archive follows the [December 10–12 collection](../dec10-12/README.md). It collects written mathematics and separate reviews about realizing interpreted specifications: where typed obligations come from, when a method applies, what must stay coupled, and what evidence can actually be returned. It is not a new contract, implementation, or general solution.

## How to read the results

- The [typed-decomposition guide](reading-guides/typed-decomposition-guide.md) connects formation, joint feasibility, method choice and selective reuse. Read the cross-source audit alongside the synthesis.
- [Overlapping requirements to controllers and prepared proofs](overlapping-obligations/from-overlapping-requirements-to-controllers-and-prepared-proofs.tex) separates world boundaries, original controller choices and authorized proof preparation; the end-to-end result assumes finite partially observed dynamics and declared records.
- The [method-change guide](reading-guides/controller-requirement-changes-guide.md) distinguishes retaining an old controller, retaining the entire accepted family and retaining the proof. Its method conclusions have the stated record and problem-class hypotheses.
- The [recurrence guide](reading-guides/which-recurring-requirements-need-a-joint-controller-decision.md) separates physical progress from truthful receipts, and distinguishes a guarantee from the initial law from a guarantee after each supported prefix.

A linked audit is written review, not a blanket pass or a Lean verification. Some audits identify material scope corrections and contain separate reviewer contributions. The index does not infer independent review or mathematical novelty from proximity to a reviewed result.

## Forming obligations, information and handoffs

- [Shared Decisions under Unresolved Readings of Realization Declarations](formation-and-information/shared-decisions-under-unresolved-readings-of-realization-declarations.tex) — No separate review identified in this archive.
- [Causal Comparison and Demand Relative Disclosure in Realization](formation-and-information/causal-comparison-and-demand-relative-disclosure-in-realization.tex) · [Audit 1](formation-and-information/proof-audit-of-causal-comparison-and-disclosure.tex) · [Audit 2](formation-and-information/independent-review-of-causal-comparison-and-demand-relative-disclosure.tex)
- [When Learning Can Be Separated from Control](formation-and-information/when-learning-can-be-separated-from-control.tex) · [Audit 1](formation-and-information/independent-audit-of-exact-posterior-decoding.tex) · [Audit 2](formation-and-information/independent-proof-audit-of-learning-and-control-separation.tex)
- [Continuous posterior decoding at one fixed prior](formation-and-information/continuous-posterior-decoding-at-one-fixed-prior.tex) — Follow-up to the posterior-decoding audit; no separate review established.
- [Exact posterior rules without total algorithms](formation-and-information/exact-posterior-rules-without-total-algorithms.tex) — Follow-up to the posterior-decoding audit; no separate review established.
- [How often must action return to observation](formation-and-information/how-often-must-action-return-to-observation.tex) · [Written review](formation-and-information/independent-proof-audit-of-returns-to-observation.tex)
- [Deriving a Handoff from Interleaved Decisions](formation-and-information/deriving-a-handoff-from-interleaved-decisions.tex) · [Written review](formation-and-information/independent-audit-of-deriving-a-handoff-from-interleaved-decisions.tex)
- [Constructing earlier grants from later branches](formation-and-information/constructing-earlier-grants-from-later-branches.tex) · [Written review](formation-and-information/independent-audit-of-constructing-earlier-grants-from-later-branches.tex)
- [Choosing a Handoff for Safety, Cost and Native Proof Counts](formation-and-information/choosing-a-handoff-for-safety-cost-and-native-proof-counts.tex) · [Written review](formation-and-information/independent-audit-of-handoff-selection-and-native-proof-counts.tex)
- [Can a Handoff Survive New Evidence?](formation-and-information/can-a-handoff-survive-new-evidence.tex) · [Written review](formation-and-information/independent-audit-of-handoff-survival-under-new-evidence.tex)
- [Which actions must be chosen for what they reveal](formation-and-information/which-actions-must-be-chosen-for-what-they-reveal.tex) · [Written review](formation-and-information/review-of-moving-observations-and-a-corrected-calibration-test.tex)
- [Which controller problems should an elaborator form](formation-and-information/which-controller-problems-should-an-elaborator-form.tex) · [Written review](formation-and-information/independent-review-of-recurring-controller-problems-and-private-replies.tex)

## Overlapping specifications and joint realization

- [Which postconditions have to be solved together?](overlapping-obligations/which-postconditions-have-to-be-solved-together.tex) · [Written review](overlapping-obligations/independent-audit-of-which-postconditions-must-be-solved-together.tex)
- [What must a realization tell its proof?](overlapping-obligations/what-must-a-realization-tell-its-proof.tex) · [Written review](overlapping-obligations/independent-proof-audit-of-what-must-a-realization-tell-its-proof.tex)
- [When can local choices realize a joint obligation?](overlapping-obligations/when-can-local-choices-realize-a-joint-obligation.tex) · [Written review](overlapping-obligations/independent-proof-audit-when-can-local-choices-realize-a-joint-obligation.tex)
- [When a different decomposition can avoid a joint decision](overlapping-obligations/when-a-different-decomposition-can-avoid-a-joint-decision.tex) · [Written review](overlapping-obligations/independent-review-of-when-a-different-decomposition-can-avoid-a-joint-decision.tex)
- [Which local proofs can one controller realize](overlapping-obligations/which-local-proofs-can-one-controller-realize.tex) · [Written review](overlapping-obligations/independent-review-of-which-local-proofs-can-one-controller-realize.tex)
- [From overlapping requirements to controllers and prepared proofs](overlapping-obligations/from-overlapping-requirements-to-controllers-and-prepared-proofs.tex) · [Written review](overlapping-obligations/independent-review-of-overlapping-requirements-and-prepared-proofs.tex)
- [One obligation, several private readers](overlapping-obligations/one-obligation-several-private-readers.tex) · [Written review](overlapping-obligations/independent-review-of-one-obligation-several-private-readers.tex)
- [The Exact Cost of Forming a Cut Problem and Returning Its Proof](overlapping-obligations/the-exact-cost-of-forming-a-cut-problem-and-returning-its-proof.tex) · [Written review](overlapping-obligations/independent-audit-the-exact-cost-of-forming-a-cut-problem-and-returning-its-proof.tex)

## Named methods and the conditions that license them

- [When a Riccati Solution Is Not a Feedback Law](named-synthesis-methods/when-a-riccati-solution-is-not-a-feedback-law.tex) · [Written review](named-synthesis-methods/proof-audit-when-a-riccati-solution-is-not-a-feedback-law.tex)
- [When a Lyapunov Proof Combines Switches That Cannot Coexist](named-synthesis-methods/when-a-lyapunov-proof-combines-switches-that-cannot-coexist.tex) · [Written review](named-synthesis-methods/common-switches-independent-columns-and-the-proof-actually-returned-independent-audit.tex)
- [When One Stochastic Riccati Calculation Can Replace Robust Bellman Recursion](named-synthesis-methods/when-one-stochastic-riccati-calculation-can-replace-robust-bellman-recursion.tex) · [Written review](named-synthesis-methods/independent-proof-audit-one-stochastic-riccati-law-versus-robust-bellman-recursion.tex)
- [How many stochastic Riccati laws are enough?](named-synthesis-methods/how-many-stochastic-riccati-laws-are-enough.tex) · [Written review](named-synthesis-methods/independent-proof-audit-how-many-stochastic-riccati-laws-are-enough.tex)
- [Which method can be promised before the active spaces are known?](named-synthesis-methods/which-method-can-be-promised-before-the-active-spaces-are-known.tex) · [Written review](named-synthesis-methods/independent-audit-of-method-selection-over-hidden-complex-subspaces.tex)
- [One hidden parameter, many decisions: when stochastic Riccati calculations suffice](named-synthesis-methods/one-hidden-parameter-many-decisions-when-stochastic-riccati-calculations-suffice.tex) · [Written review](named-synthesis-methods/independent-review-of-one-hidden-parameter-many-decisions.tex)
- [Which controller pieces should stay open for a synthesis method](named-synthesis-methods/which-controller-pieces-should-stay-open-for-a-synthesis-method.tex) · [Written review](named-synthesis-methods/independent-review-of-method-ready-controller-sketches.tex)
- [Sequence form and occupancy measures on the same controller sketch](named-synthesis-methods/sequence-form-and-occupancy-measures-on-the-same-controller-sketch.tex) · [Written review](named-synthesis-methods/independent-review-of-sequence-form-and-occupancy-on-the-same-sketch.tex)
- [Which parts of a specification can a controller method discharge together](named-synthesis-methods/which-parts-of-a-specification-can-a-controller-method-discharge-together.tex) · [Written review](named-synthesis-methods/independent-review-of-specification-clauses-and-method-portfolios.tex)
- [When proving a finite controller choice needs infinitely many continuous comparisons](named-synthesis-methods/when-proving-a-finite-controller-choice-needs-infinitely-many-continuous-comparisons.tex) · [Written review](named-synthesis-methods/independent-review-fixed-laws-for-continuous-controller-comparisons.tex)
- [What a threshold lets the synthesis method forget](named-synthesis-methods/what-a-threshold-lets-the-synthesis-method-forget.tex) · [Written review](named-synthesis-methods/independent-review-of-the-threshold-study-and-the-finite-mixed-record-criterion.tex)

## Retaining decisions, witnesses and proofs through revision

- [When a common decision and a supporting price preserve different proofs](retention-and-proof/when-a-common-decision-and-a-supporting-price-preserve-different-proofs.tex) · [Written review](retention-and-proof/independent-audit-of-common-decisions-supporting-prices-and-original-multipliers.tex)
- [When a Bellman Value Has No Bellman Proof](retention-and-proof/when-a-bellman-value-has-no-bellman-proof.tex) · [Written review](retention-and-proof/independent-proof-audit-of-when-a-bellman-value-has-no-bellman-proof.tex)
- [Which problem and which proof can be kept when new choices arrive](retention-and-proof/which-problem-and-which-proof-can-be-kept-when-new-choices-arrive.tex) · [Written review](retention-and-proof/independent-audit-of-named-matching-choices-and-proofs-under-new-input.tex)
- [Which comparison transported the proof?](retention-and-proof/which-comparison-transported-the-proof.tex) · [Written review](retention-and-proof/independent-proof-audit-of-which-comparison-transported-the-proof.tex)
- [Can a finite invariant certify the optimal controller](retention-and-proof/can-a-finite-invariant-certify-the-optimal-controller.tex) · [Written review](retention-and-proof/independent-review-can-a-finite-invariant-certify-the-optimal-controller.tex)
- [Which old solutions can a changed problem still use?](retention-and-proof/which-old-solutions-can-a-changed-problem-still-use.tex) · [Written review](retention-and-proof/independent-proof-audit-of-selective-reuse-of-decisions-and-named-descent-proofs.tex)
- [Which named choices survive one changed edge](retention-and-proof/which-named-choices-survive-one-changed-edge.tex) — Author-checked follow-up; the later type-change audit does not independently certify every claim here.
- [Deciding when a tight bound admits a finite invariant](retention-and-proof/deciding-when-a-tight-bound-admits-a-finite-invariant.tex) — Author-checked extension; the earlier finite-invariant audit does not review this extension.
- [When a controller can be reused after a change of observations](retention-and-proof/when-a-controller-can-be-reused-after-a-change-of-observations.tex) · [Written review](retention-and-proof/independent-review-of-controller-reuse-after-observation-changes.tex)
- [What can be kept when a controller problem changes type](retention-and-proof/what-can-be-kept-when-a-controller-problem-changes-type.tex) · [Written review](retention-and-proof/independent-review-of-what-survives-a-change-of-controller-type.tex)
- [When to reopen the proof rather than the controller](retention-and-proof/when-to-reopen-the-proof-rather-than-the-controller.tex) · [Written review](retention-and-proof/independent-review-of-when-to-reopen-the-proof-rather-than-the-controller.tex)
- [Who can prepare a revised proof?](retention-and-proof/who-can-prepare-a-revised-proof.tex) · [Written review](retention-and-proof/independent-review-of-who-can-prepare-a-revised-proof.tex)
- [Which controller pieces can stay fixed across revisions](retention-and-proof/which-controller-pieces-can-stay-fixed-across-revisions.tex) · [Written review](retention-and-proof/independent-review-of-which-controller-pieces-can-stay-fixed-across-revisions.tex)
- [Which controller choices can stay fixed before the requirements are known](retention-and-proof/which-controller-choices-can-stay-fixed-before-the-requirements-are-known.tex) · [Written review](retention-and-proof/independent-review-of-controller-choices-before-disclosure.tex)

## Recurrence, disclosure and proof memory

- [One controller for all future returns](recurrence-and-disclosure/one-controller-for-all-future-returns.tex) · [Written review](recurrence-and-disclosure/independent-review-of-one-controller-for-all-future-returns.tex)
- [When can the readers forget their past](recurrence-and-disclosure/when-can-the-readers-forget-their-past.tex) · [Written review](recurrence-and-disclosure/independent-review-of-repeated-progress-without-a-physical-reset.tex)
- [Which recurring requirements need a joint proof](recurrence-and-disclosure/which-recurring-requirements-need-a-joint-proof.tex) · [Written review](recurrence-and-disclosure/independent-review-of-which-recurring-requirements-need-a-joint-proof.tex)
- [How often must a controller change what can be proved?](recurrence-and-disclosure/how-often-must-a-controller-change-what-can-be-proved.tex) · [Written review](recurrence-and-disclosure/independent-review-of-hard-budgets-for-recurring-evidence.tex)
- [Which recurring proofs can share a controller](recurrence-and-disclosure/which-recurring-proofs-can-share-a-controller.tex) · [Written review](recurrence-and-disclosure/independent-review-of-shared-recurring-proofs-and-open-controller-choices.tex)
- [Which recurring decisions can use one retained table](recurrence-and-disclosure/which-recurring-decisions-can-use-one-retained-table.tex) · [Written review](recurrence-and-disclosure/independent-review-of-retained-decisions-and-the-cost-of-remembering-paid-cycles.tex)

## Synthesis and reading guides

- [What an elaborator has to keep: open questions, warranted moves and revision](reading-guides/what-an-elaborator-has-to-keep-open-questions-warranted-moves-and-revision.tex) · [Written review](reading-guides/independent-audit-of-what-an-elaborator-has-to-keep.tex)
- [What can be solved separately, returned and kept? A guide to typed decomposition](reading-guides/what-can-be-solved-separately-returned-and-kept-a-guide-to-typed-decomposition.tex) · [Written review](reading-guides/cross-source-audit-of-the-guide-to-typed-decomposition.tex)
- [Which recurring requirements need a joint controller decision](reading-guides/which-recurring-requirements-need-a-joint-controller-decision.md) — Reading guide, not another independently reviewed study.
- [What to reopen when a controller requirement changes](reading-guides/what-to-reopen-when-a-controller-requirement-changes.tex) — Reading guide, not another independently reviewed study.

## Open questions carried forward

- Which typed obligations must stay joint because of the interpreted specification, and which only because of the selected representation or method? The exact families give tests, not a general criterion.
- When early choices alter later information, what witness and observation must survive the cut? Reusing a decision and reusing its proof remain distinct.
- What allows a method-ready residual obligation to be recognized from the original declarations without presupposing a split or enumerating completed controllers?
