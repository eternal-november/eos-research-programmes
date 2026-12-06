# Mathematical review — Conservative Mathematical Pasting with Unchosen Higher Witnesses

[Manuscript](Manuscript.tex)

## Disposition

Independent mathematical review passed at the declared scope. The exact companion Lean source has 65 named theorem declarations; the earlier independent audit and a fresh extraction recheck accepted the source with no failed declarations or errors. The fresh check reported no warnings.

For reproducibility, [Statement.lean.txt](Statement.lean.txt) records the original statement-only verification input. Its deliberate `sorry` placeholders are not claimed proofs and the file is not importable Lean. [Proof.lean](Proof.lean) is the checked candidate. The strict extraction recheck used Lean 4.28.0 with no definitional-equality relaxation, statement axioms, bit-vector fallback, ignored imports, or permitted sorries.

## Material scope and audit qualifications

No central correction. Old monicity is weaker than retaining whole old dependent fibre. Equality of cofibration with monomorphism is for the declared injective small-index model; projective model needs actual relative cofibrancy. Moduli classify conservative embeddings with prescribed composite equivalence.

The broad claims in the written manuscript were reviewed as mathematical proofs. The standalone Lean source, where provided, verifies its stated mathematical core; it does not constitute a complete mechanization of every categorical or infinitary statement. The note concerns abstract mathematical structures, not an implemented control or decision system.
