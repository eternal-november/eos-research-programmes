# Mathematical review — Exact Nonposetal Higher Mathematical Comparisons

[Manuscript](Manuscript.tex)

## Disposition

Independent mathematical review passed at the declared scope. The exact companion Lean source has 75 named theorem declarations; the earlier independent audit and a fresh extraction recheck accepted the source with no failed declarations or errors. The fresh check reported no warnings.

For reproducibility, [Statement.lean.txt](Statement.lean.txt) records the original statement-only verification input. Its deliberate `sorry` placeholders are not claimed proofs and the file is not importable Lean. [Proof.lean](Proof.lean) is the checked candidate. The strict extraction recheck used Lean 4.28.0 with no definitional-equality relaxation, statement axioms, bit-vector fallback, ignored imports, or permitted sorries.

## Material scope and audit qualifications

Rezk's direct representable pullback test is Prop 4.2, used in proof of Prop 4.1. Exactness is for CULF comparisons with complete Segal source over given base; coherent labels not literal fixed model equality.

The broad claims in the written manuscript were reviewed as mathematical proofs. The standalone Lean source, where provided, verifies its stated mathematical core; it does not constitute a complete mechanization of every categorical or infinitary statement. The note concerns abstract mathematical structures, not an implemented control or decision system.
