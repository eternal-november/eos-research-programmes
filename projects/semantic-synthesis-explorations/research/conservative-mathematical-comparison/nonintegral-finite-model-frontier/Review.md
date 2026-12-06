# Review and formal scope

Native Comparison Languages and the Nonintegral Finite-Model Frontier: Exact Reflection, Regular Certificates and Return Matrices

Independent mathematical review was completed at the declared static mathematical scope. The supporting formal core contains 40 named theorem/lemma declarations (occurrences), independently checked in Lean 4.28.0. This historical check is not a new repository-local build or complete manuscript mechanization.

# Independent review — Native Comparison Languages and the Nonintegral Finite-Model Frontier

**PASS at the declared mathematical scope.** [Reviewed manuscript](../nonintegral-finite-model-frontier/Manuscript.tex). All 40 displayed Lean declarations passed a fresh, strict, uncached AXLE verification. The broader written proofs also stand. One wording clarification affects the quotient universal property: the factorization is through **test-reflecting** quotients, not merely test-preserving maps; preservation alone follows from monotonicity and is too weak.

The universal quotient is coarsest among exact test-reflecting quotients, not merely monotone/test-preserving quotients. Keep regular-language criterion separate from existence of some finite native model.

The manuscript's private research links are replaced by repository-relative references where available. The proof source is provided independently of the statement template; a Statement.lean.txt is a historical verification target with deliberate proof holes, not a buildable or accepted formal file.
