# Supporting Lean check scope — typed decomposition

Each file is the proved source separately accepted by an independent strict fresh check against historical formal-statement targets, using Lean 4.28.0 and literal `import Mathlib`. No permitted proof holes, added statement axioms, or `bv_decide` axioms were allowed. There were no failed declarations or errors; some sources emitted harmless unused-variable or similar linter warnings. The original source text is retained with terminal-LF normalization only. These published files contain the proved statements and proofs, not the intentionally incomplete statement templates used during verification.

The counts are named theorem/lemma declaration occurrences in each independent source, not a count of wholly mechanized manuscripts. Historical reviews of the written packages are distinct from these supporting core checks. No new repository-local clean build was run. Recheck each file in a Lean 4.28.0 project with compatible Mathlib via `lake env lean <file>`; the historical environment's full Mathlib lockfile is not supplied.

| Key | Proved Lean source | Count | Example declaration | Written result |
| --- | --- | ---: | --- | --- |
| R1 | [R01_Intrinsic_Source_Factors.lean](R01_Intrinsic_Source_Factors.lean) | 19 | `complement_right` | [Manuscript](../../typed-decomposition/R01_Intrinsic_Source_Factors.tex) |
| R2 | [R02_Intrinsic_Objective_Grouping.lean](R02_Intrinsic_Objective_Grouping.lean) | 40 | `mem_lower` | [Manuscript](../../typed-decomposition/R02_Intrinsic_Objective_Grouping.tex) |
| R3 | [R03_Finite_Native_Recognition.lean](R03_Finite_Native_Recognition.lean) | 42 | `row_in_diagram` | [Manuscript](../../typed-decomposition/R03_Finite_Native_Recognition.tex) |
| R4 | [R04_Typed_Quotient_Interpretations.lean](R04_Typed_Quotient_Interpretations.lean) | 49 | `disjoint_mem` | [Manuscript](../../typed-decomposition/R04_Typed_Quotient_Interpretations.tex) |
| R5 | [R05_Weighted_Native_Recognition.lean](R05_Weighted_Native_Recognition.lean) | 33 | `dia_mono` | [Manuscript](../../typed-decomposition/R05_Weighted_Native_Recognition.tex) |
| R6 | [R06_Cross_Interpretation_Interfaces.lean](R06_Cross_Interpretation_Interfaces.lean) | 33 | `path_difference` | [Manuscript](../../typed-decomposition/R06_Cross_Interpretation_Interfaces.tex) |
| R7 | [R07_Presented_Character_Factors.lean](R07_Presented_Character_Factors.lean) | 29 | `char_separates` | [Manuscript](../../typed-decomposition/R07_Presented_Character_Factors.tex) |
| R8 | [R08_Symbolic_Decomposition_Obstructions.lean](R08_Symbolic_Decomposition_Obstructions.lean) | 41 | `ideal_ann_kills` | [Manuscript](../../typed-decomposition/R08_Symbolic_Decomposition_Obstructions.tex) |
| R9 | [R09_Semialgebraic_Factors.lean](R09_Semialgebraic_Factors.lean) | 47 | `patch_empty` | [Manuscript](../../typed-decomposition/R09_Semialgebraic_Factors.tex) |
| R10 | [R10_Semialgebraic_Coupling.lean](R10_Semialgebraic_Coupling.lean) | 56 | `rowQ_eq_iff` | [Manuscript](../../typed-decomposition/R10_Semialgebraic_Coupling.tex) |
| R11 | [R11_Presentation_Relative_Recognition.lean](R11_Presentation_Relative_Recognition.lean) | 49 | `normalized_equation` | [Manuscript](../../typed-decomposition/R11_Presentation_Relative_Recognition.tex) |
| R12 | [R12_Graded_Descent.lean](R12_Graded_Descent.lean) | 57 | `equal_on_equal_quotient` | [Manuscript](../../typed-decomposition/R12_Graded_Descent.tex) |
| R13 | [R13_Fixed_Vocabulary_Profile.lean](R13_Fixed_Vocabulary_Profile.lean) | 50 | `realized_free` | [Manuscript](../../typed-decomposition/R13_Fixed_Vocabulary_Profile.tex) |
| R14 | [R14_Vocabulary_Stability.lean](R14_Vocabulary_Stability.lean) | 69 | `left_mul_subset_sum` | [Manuscript](../../typed-decomposition/R14_Vocabulary_Stability.tex) |
| R15 | [R15_Effective_Recursive_Recognition.lean](R15_Effective_Recursive_Recognition.lean) | 53 | `exact_unique` | [Manuscript](../../typed-decomposition/R15_Effective_Recursive_Recognition.tex) |
| R16 | [R16_Optimality_Abstraction.lean](R16_Optimality_Abstraction.lean) | 47 | `canonical_shift_le` | [Manuscript](../../typed-decomposition/R16_Optimality_Abstraction.tex) |
| R17 | [R17_Relative_Fundamental_Typed_Decomposition.lean](R17_Relative_Fundamental_Typed_Decomposition.lean) | 79 | `exact_bipolar` | [Manuscript](../../typed-decomposition/R17_Relative_Fundamental_Typed_Decomposition.tex) |
| **Total R1–R16** | | **714** | | [Synthesis chapter](../../typed-decomposition/Overview_II.tex) |
| **R17** | | **79** | | [Structural relative theorem](../../typed-decomposition/R17_Relative_Fundamental_Typed_Decomposition.tex) |
| **Total** | | **793** | | Separate checked mathematical cores. |

R16 has 47 proved theorem declarations. Its first independent statement target contained 46 explicit proof holes and one complete target theorem; a further all-47-hole check against the unchanged proved source also passed. The number 47 counts declarations, not proof holes.

For exact limits of machine coverage versus complete written-only arguments see the [R1–R16 chapter](../../typed-decomposition/Overview_II.tex) and the formal-status section of [R17](../../typed-decomposition/R17_Relative_Fundamental_Typed_Decomposition.tex). Theorems on actual native recognition, ideal and character classifications, semialgebraic minimization and charts, natural diagram extensions, regular tree automata and grid undecidability, and complete vocabulary saturation are qualified by the written proofs; not every detail is mechanized in the corresponding Lean file.
