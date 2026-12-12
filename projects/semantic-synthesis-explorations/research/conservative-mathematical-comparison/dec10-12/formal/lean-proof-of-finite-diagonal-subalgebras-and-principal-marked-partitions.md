# Lean proof of finite diagonal subalgebras and principal marked partitions

**Verified Lean 4 proof: 15 complete theorem declarations, 4 definitions including the explicit quotient-function linear equivalence.** The finite labelled diagonal subalgebra lemma in [Comparison of formed native mathematical problems under higher laws](../native-mathematics/comparison-of-formed-marked-direct-decomposition-problems-under-changing-formal-representation-laws.tex) is formalized over *any field* and every finite labelled index type. This proves the nontrivial direction by normalized pairwise separators multiplied through a finite induction, then proves arbitrary compatible function membership by finite class-indicator interpolation. It includes literal subset indicator membership, the principal and uniquely finest admissible partition, the quotient-function linear equivalence on actual labels, and exact rank-nullity of a linear obstruction map whose kernel is already the specified unital subalgebra. No finite-field cardinality bound or existence of a single fully separating function is assumed. The kernel-is-subalgebra property for the particular higher-law problem is an independent mathematical hypothesis, not formalized here.

## Lean source — complete checked proof




The candidate was verified against the separately specified theorem signatures below. All allowed-proof override lists were empty; the checker and explicit axiom queries succeeded. The only axioms reported are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The receipt contains the actual verification identifiers.




This block is the specification passed to `verify_proof`; its `sorry` placeholders are required for the checker target and are not part of the complete candidate. The target leaves the explicit equivalence as a witness, and separately pins both its forward and inverse class-evaluation laws.



The final source is in [Integrated.lean](Integrated.lean) and its separate [signature verification target](Statement.lean.txt). This page records historical component scope only; no new kernel replay is claimed.
