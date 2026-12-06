# Review and formal scope

Joint Witness Compatibility and Minimum Exact Observations

Independent mathematical review was completed at the declared static mathematical scope. The supporting formal core contains 47 named theorem/lemma declarations (occurrences), independently checked in Lean 4.28.0. This historical check is not a new repository-local build or complete manuscript mechanization.

Independent targeted written audit of the complete manuscript and its unchanged exact Lean source. Main theorems pass, with minor scope clarifications only. All 47 theorem declarations passed fresh strict AXLE verification (uncached).

**One important wording correction:** the relative observation projection preserves joins and is a join-semilattice quotient, not necessarily a lattice-congruence quotient preserving meets. The actual relative lattice has its own repaired meet. The H-presentation's trimmed carrier must still be tested against the originally requested profile.

The relative observation projection preserves joins and is a join-semilattice quotient; it does not generally preserve meets as a lattice congruence. The relative lattice is separately constructed.

The manuscript's private research links are replaced by repository-relative references where available. The proof source is provided independently of the statement template; a Statement.lean.txt is a historical verification target with deliberate proof holes, not a buildable or accepted formal file.
