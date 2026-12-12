# Lean proof: canonical native joint readout partitions and actual finite-law evidence

# Scope and exact checked result

This is a Lean 4 proof of the full-support principal structural partition mathematics in [Least additional native joint readouts for finite-law demands](../native-mathematics/least-additional-native-joint-readouts-for-finite-law-demands.tex), notably the full-support theorem and baseline, plus the nonzero-grade comparison and protected dimension consequences. This is a private static mathematical artifact, not an implementation of a synthesis or optimization procedure.

**AXLE verify_proof PASS:** 79 theorem declarations and 29 definitions/abbreviations; exact signatures and definitions checked together, no failed declarations, no errors or warnings, no allowed sorries or extra axioms. The candidate contains no placeholders. The independently supplied formal contract repeats the definitions verbatim and the theorem signatures with `sorry` only as verification targets. A separate `#print axioms` pass for all 79 theorems reports only the standard axioms (propext, Classical.choice, Quot.sound, as used).

## Mathematical contents and boundaries

- Arbitrary additive abelian demand values: anchored interaction, intrinsic equality of row/column difference profiles, actual quotient labels, invariance under marginal potentials; explicit row plus column plus joint label representation iff the row/column label maps refine the canonical pair. Both directions, not merely a sufficient criterion. Protected old labels give the coordinatewise simultaneous refinement. Quotient surjectivity, uniqueness of the canonical structural grade and exact factor maps for surjective labelings.

- Finite actual real signed tables with vector-valued real-module demands: linear row/column sums, joint coarse-table aggregation, actual elementary 2×2 switches and signed adequacy iff the same structural refinement. Marginal potentials and actual joint-table formula. No finite-dimensionality assumption on the demand codomain is needed in this verified fragment.

- Actual nonnegative finite-law fibre with prescribed marginals, conditional on a strictly positive base table (entire Cartesian support). Positive normalized marginals themselves furnish this through the product law, proved in Lean. A genuinely positive perturbation in every signed zero-marginal direction is constructed; equality of arbitrary linear readouts on the actual fibre iff containment of their actual restricted kernels. This proves exact demand sufficiency, the joint-law and equal-information grades, not equality only at one table. Normalization comes from the prescribed normalized marginals, not an extra predicate on every table.

- Surjective coarse label maps lift *every* coarse zero-marginal signed table via native section representatives. The checked linear equivalence from fine zero-marginal tables to free nonanchor interior entries proves dimension (p−1)(q−1). Actual difference span equals signed image under the positive-base premise. Thus the canonical pair attains minimal class counts and minimal actual independent dimension. When the weaker pair has two distinct actual labels in each axis, comparison of actual grades is iff structural refinement (switch obstruction in both directions). Empty unused label slots are not counted as actual classes: dimension/minimality assertions expressly require surjectivity.

- A separately fixed old readout value requires a strictly positive base in that restricted fibre. The actual span of new table differences is the image of the old restricted kernel. If the old linear readout factors through the new one, exact rank-nullity gives new independent dimension = original new dimension minus old dimension. This covers the source's full-support protected dimension formula when the old/new label maps factor accordingly, via the separately checked coarse composition and dimension laws. The positivity assumption is explicit, not inferred from positivity in the larger fibre.

Not formalized: sparse-support active graph determination/Gale test, sparse cycle/demand-colouring and universal support boundary, mixed-cancellation or rank-three nonprincipality theorems, literal one-hot/pairwise law corollary, unrestricted mark rank minimum and quantitative overhead example. No claim of those source results being checked here. This proof establishes the full-support mathematics and native evidence comparison only.


The final source is in [Integrated.lean](Integrated.lean) and its separate [signature verification target](Statement.lean.txt). This page records historical component scope only; no new kernel replay is claimed.
