# Lean 4 verified formalization: demand-relative polar sufficiency and exact minimum mark budget

**Kernel-verified Lean 4 formalization · 25 theorems; no unproved candidate declarations.** This is the bilinear mathematical core of [Demand-relative linear charts and native comparison requirements](../native-mathematics/demand-relative-linear-charts-and-native-comparison-requirements.tex), theorem `t:budget` equations (4)-(6) (first two equalities) and corollary `c:extremal`. It includes complete characterization of sufficient and inclusion-minimal refinement pairs, the exact attained finite-dimensional mark budget, all positive integral-weight minimizers, and the canonical least and greatest optimizing residual subspaces. Verified by AXLE `verify_proof` in Lean 4.36.0 + Mathlib. The proof file below has no `sorry`, no custom axioms, and no special trust options.

### Exact scope and theorem correspondence

- `Sufficient` is the actual zero rectangle for the supplied curried bilinear obstruction β : K →ₗ[k] V →ₗ[k] Z. `matrixImage β L` is the span of every scalar-component functional ℓ ∘ β(x) for x∈L, precisely the manuscript’s matrix-space image \(\mathscr M L\), not an unconstrained predicate or stipulated rank law.

- `rightPolar_eq_coannihilator` and `sufficient_iff_matrix` verify the nontrivial scalar-component separation equivalence in (4). `maximal_iff_mutual_polar` verifies (5), in the reversed order of residual freedom (a maximal sufficient residual pair means an inclusion-minimal added-mark type). These assertions hold without finite-dimensionality, using field linear dual separation.

- `rightPolar_codim` and `markCost_polar` verify the exact coannihilator dimension loss. `minimizer_iff`, `exact_minimum_budget`, `weighted_shrink_identity`, `rankMin_iff_maximum_shrink` and `exact_minimum_shrink_formula` establish the first two equalities of (6) in attained least/greatest-value form, and the complete optimizer-pair characterization. All dimensions are finite for the optimization assertions; no assumptions about existence of a feasible pair are inserted.

- `matrixImage_sup`, `matrixImage_inf_le`, `rankCost_submodular`, `rankMin_closed_sup_inf` and `canonical_extreme_minimizers` prove the optimal-subspace lattice and existence of its least and greatest members. `rightPolar_antitone` proves their partner order reversal. The weighted version in this file is for natural-number weights, with the anchor weight positive where an exact partner equality is concluded; in particular unit weights are fully covered.

**Not formalized in this  the source argument that a specific tensor-reading torsor produces β and that its vanishing is equivalent to full graph invariance (theorem `t:literal`); the imported Fortin–Reutenauer free-skew-field/noncommutative-rank equality (last equality of (6)); and nonintegral real weights. These are separate obligations. No proof of them is asserted by the present verification.


The final source is in [Integrated.lean](Integrated.lean) and its separate [signature verification target](Statement.lean.txt). This page records historical component scope only; no new kernel replay is claimed.
