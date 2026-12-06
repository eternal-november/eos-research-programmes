# Review and formal scope

Recognition and Relative Tractability of Affine Submodular Decomposition

Independent mathematical review was completed at the declared static mathematical scope. The supporting formal core contains 70 named theorem/lemma declarations (occurrences), independently checked in Lean 4.28.0. This historical check is not a new repository-local build or complete manuscript mechanization.

Independent mathematical audit of the [affine–submodular recognition and tractability manuscript](../affine-submodular-recognition/Manuscript.tex). **Disposition: accept the relative recognition, certificate complexity, original witness reconstruction, and moment-degree results. Narrow one materially encoding-dependent sparse-size claim before publication or merge.** The sparse sign-monomial grade has an explicit counterexample below.

# Recognition and exact tractability

**Material encoding correction:** the exponential sparse SoS monomial-size corollary applies specifically to the ordinary 0/1 Boolean-variable or twin-complement grammar of Atserias–Hakoniemi, not the displayed sign-monomial grammar. The affine substitution preserves the degree lower bound but not sparse monomial count. The sign encoding has polynomial-size high-degree sparse equality telescoping certificates. Moment degree and full explicit matrix dimension bounds remain valid; arbitrary global consequences and bounded-local gates with unbounded transitive supports are not covered.

The manuscript's private research links are replaced by repository-relative references where available. The proof source is provided independently of the statement template; a Statement.lean.txt is a historical verification target with deliberate proof holes, not a buildable or accepted formal file.
