# Formal-check scope

The exact Lean mathematical supporting cores in the earlier table below preserve their independently checked declarations (terminal newline normalization only). They were accepted in historical independent strict uncached Lean 4.28.0 checks with literal imports, no permitted sorries or independent statement axioms, and no failed declarations, errors or warnings. Standard Lean/Mathlib axioms are used where applicable. **This is not a fresh proof-assistant check of the repository introduction or formal verification of an entire written manuscript.**

Every file imports Mathlib. To recheck it, use a Lean 4.28.0 project with compatible Mathlib and invoke `lake env lean <file>` from that project. The exact external Mathlib lockfile beyond the historical checking environment is not supplied; no repository-local clean build was run.

| File | Checked declaration occurrences | Representative declaration | Scope |
| --- | ---: | --- | --- |
| [TestingRectangles.lean](TestingRectangles.lean) | 14 | [`covering_iff`](TestingRectangles.lean#L134) | Testing matrix polarity, covering and saturation. |
| [PrincipalNormalization.lean](PrincipalNormalization.lean) | 13 | [`generator_criterion`](PrincipalNormalization.lean#L147) | Reachability, normalization, splitting and terminality. |
| [NativeRetractComparison.lean](NativeRetractComparison.lean) | 24 | [`supported_lift`](NativeRetractComparison.lean#L42) | Supported homs and retract realization. |
| [FiniteConflictTransfer.lean](FiniteConflictTransfer.lean) | 9 | [`convex_finite_test`](FiniteConflictTransfer.lean#L107) | Finite transfer/compact convex obstruction at a supplied width. |
| [ConflictDependencyRank.lean](ConflictDependencyRank.lean) | 6 | [`rank`](ConflictDependencyRank.lean#L59) | Dependence rank, not the whole incidence-tree theorem. |
| [GeneratedFiniteFormation.lean](GeneratedFiniteFormation.lean) | 62 | [`proper_face_extra_row`](GeneratedFiniteFormation.lean#L63) | Actual difference reflection, gluing and repair rank. |
| [PairedFeatureEvaluation.lean](PairedFeatureEvaluation.lean) | 31 | [`toll_identity`](PairedFeatureEvaluation.lean#L43) | Finite paired-feature square identity and witness/gap. |
| [OccurrenceGradeRecovery.lean](OccurrenceGradeRecovery.lean) | 60 | [`fit_reuse_iff_rowSpan`](OccurrenceGradeRecovery.lean#L302) | Finite count, linear and conic grade recovery. |
| [OrderedChoiceExactness.lean](OrderedChoiceExactness.lean) | 75 | [`ideal_shared_choice_iff_diagonal_joins`](OrderedChoiceExactness.lean#L1292) | Ideal, shared-argument and ordered transport. |
| [ConditionalSlackCompletion.lean](ConditionalSlackCompletion.lean) | 60 | [`common_completed_factorization`](ConditionalSlackCompletion.lean#L134) | Common conditional slack algebra, face projection, selector and diagonal rank. |
| [FiniteEvaluationGrades.lean](FiniteEvaluationGrades.lean) | 55 | [`summary_preserves_iff_kernel`](FiniteEvaluationGrades.lean#L722) | Finite law/probe/coupling and contextual equality/order. |
| [NonthinComparison.lean](NonthinComparison.lean) | 38 | [`relative_factor_connected_iff`](NonthinComparison.lean#L317) | Factorization components, actual relative lifts and coinitiality. |
| [QuantaloidCutCoherence.lean](QuantaloidCutCoherence.lean) | 72 | [`pull_exact_iff`](QuantaloidCutCoherence.lean#L171) | Inverse cuts, coherence, typed composition and recognition obstruction. |
| [WitnessEnrichedComparison.lean](WitnessEnrichedComparison.lean) | 43 | [`filter_exact_iff`](WitnessEnrichedComparison.lean#L172) | Weight/threshold, refinement/distribution and comparison maps. |
| [StaticCutIntegration.lean](StaticCutIntegration.lean) | 47 | [`joint_rank_invariance`](StaticCutIntegration.lean#L227) | Cut invariance, price rank, original additive proofs, quadratic gap. |
| [RelativeTheoryCombination.lean](RelativeTheoryCombination.lean) | 37 | [`double_coset_exact`](RelativeTheoryCombination.lean#L339) | Shared interface, finite marker tests and equivariant evidence. |
| [FiniteDenominatorChart.lean](FiniteDenominatorChart.lean) | 9 | [`extend_iff`](FiniteDenominatorChart.lean#L24) | Regular denominator and finite linear extension; not the whole SOS theorem. |
| **Total** | **655** | | Not distinct research theorems. |

The exact mathematical statements are the declarations in the source files. Separate incomplete statement templates are not included. The whole incidence-tree theorem, algebraic degree/computability theorems, source qualification, joint convex/polytopal master, actual higher coherence and variational/SOS conductor theorem are separately written proofs. Consult the [result index](../RESULTS.md).

## Typed-decomposition extension

The [typed-decomposition subdirectory](typed-decomposition/README.md) contains seventeen additional independently rechecked source files, with 793 named declaration occurrences (714 in the second synthesis chapter's sixteen packages and 79 in the integrated relative theorem). The earlier table's total above is unchanged. Some additional sources have harmless linter warnings; no failed declarations or proof holes were reported in their independent historical verification. No new repository-local build is claimed.
