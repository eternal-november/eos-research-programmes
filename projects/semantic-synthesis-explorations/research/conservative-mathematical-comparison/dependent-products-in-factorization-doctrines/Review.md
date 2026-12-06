# Mathematical review — Dependent Products in Exact Higher Factorization Doctrines

[Manuscript](Manuscript.tex)

## Disposition

Independent mathematical review passed at the declared scope. The exact companion Lean source has 56 named theorem declarations; the earlier independent audit and a fresh extraction recheck accepted the source with no failed declarations or errors. The fresh check reported no warnings.

For reproducibility, [Statement.lean.txt](Statement.lean.txt) records the original statement-only verification input. Its deliberate `sorry` placeholders are not claimed proofs and the file is not importable Lean. [Proof.lean](Proof.lean) is the checked candidate. The strict extraction recheck used Lean 4.28.0 with no definitional-equality relaxation, statement axioms, bit-vector fallback, ignored imports, or permitted sorries.

## Material scope and audit qualifications

In full-inclusion case, actual global retract coverage is sufficient for slice retract coverage: if a:c→ud and i:c→ue,r:ue→c with ri=id, the actual arrow ar:ue→ud is native by full faithfulness, and i,r define a retraction over ud (with coherent original ri homotopy). Slice coverage is still exact necessary criterion and can hold without global coverage. For nonfull comparison or mere object counts global informal 'coverage' is insufficient. See Bunge–Niefield Def 4.2/Thm 4.5; ordinary strict product over simplicial presheaves is not derived Π without additional hypotheses.

The broad claims in the written manuscript were reviewed as mathematical proofs. The standalone Lean source, where provided, verifies its stated mathematical core; it does not constitute a complete mechanization of every categorical or infinitary statement. The note concerns abstract mathematical structures, not an implemented control or decision system.
