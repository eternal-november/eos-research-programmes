**Independent review passed.** 62 semiring/proof declarations and14 measure declarations replayed strictly, uncached, without errors or warnings. Four scalar recognition boundaries, actual versus observed measurable equality, and proof-sensitive span distinctions were checked. No substantive mathematical correction.

# TeX audit

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,hyperref}
\title{Independent resource-grade recognition audit\\Four scalar boundaries, measurable equality, and actual proof records}
\date{7 December 2026}\author{}
\begin{document}\maketitle
\section{Verdict and independent checks}
The \textit{resource-law and joint-proof recognition manuscript} passes independent mathematical review. No substantive mathematical correction was required. Two small precision edits were requested and patched: distinguish CR Theorem 3.6 from its DCR extension Theorem 3.11 in the Di Liberti et al.\ citation, and spell out cumulative finite-union approximation in the essential-union proof. Neither changes a theorem.

Both exact proof sources were independently replayed with a fresh inert comment applied to source and skeleton, in Lean 4.28.0, with all relaxations disabled. The \textit{62-declaration semiring/proof core} passed uncached:
\[
\texttt{[historical check receipt omitted]}.
\]
The \textit{14-declaration measure supplement} passed uncached:
\[
\texttt{[historical check receipt omitted]}.
\]
Both had zero failed declarations, errors or warnings. There were no permitted sorries or extra statement axioms; definitional-equality relaxation and bv-decide were disabled. The source's distinction between checked core and written Stone/quantale/category/measure-algebra consequences is accurate.

\section{Scalar classification audit}
The manuscript correctly separates four questions. A normalized copy-natural row is an orthogonal partition of unity by elements of the Boolean center. It is a literal function-valued row for every input exactly when this center is trivial. A nontrivial central part is a genuine context-dependent deterministic choice. The finite Stone representation is sound: clopen partitions select a unique output at each ultrafilter, and the same ultrafilter is retained by composition. The text correctly declines to extend this point representation automatically to arbitrary infinite quantale partitions.

The deterministic marginal independence proof removes the entire/no-zero-divisors assumption without smuggling it back into the argument. In a zerosumfree semiring, multiplying a zero total by a selected central marginal yields termwise zero, forcing the joint coefficients to equal the product. Conversely the normalized table with a cancelling lower row has a deterministic first marginal and a nonproduct joint. Zero divisors do not affect the converse.

The common-witness condition is genuinely weaker than zerosumfreeness. After localizing at a proposed nonzero central pattern \(e\), every inadmissible coefficient occurs in some zero-sum nonselected cell. If no supported common witness existed, every localized coefficient would be additively invertible, so their sum \(e\) would be an additive unit. This contradicts exactly the absence of a nonzero central ring component. The three-outcome missing-corner example is a real absent point, not a zero-weight point silently treated as present. Weights \(1,e,-e\) give the asserted deterministic marginals and nonzero proposed corner grade.

The binary-test boundary is distinct again. Singleton and pair grouping yield \(d+dc=0\) and \(dc+dc=0\) for an off-diagonal overlap \(d=ab\). Adding the first equality to itself and applying the second gives \(d+d=0\), without cancellation. Conversely \((1,e,e)\) passes every binary grouping on a characteristic-two central component while having a nonzero off-diagonal product. Ternary grouping isolates that pair directly. The complete binary-pass classification follows by finite common Boolean refinement and parity within each nonzero characteristic-two component.

The examples strictly separate the implications. The square-zero semiring \(\mathbb N\oplus\mathbb Z\epsilon\) is a valid subsemiring of the dual-number ring, with additive units but no nonzero central ring component; its only idempotents are zero and one. The integers pass binary detection but fail common-witness existence. Characteristic two also fails binary detection. These boundaries concern different consumers, not one hierarchy of all equality notions.

\section{Measurable and proof-sensitive audit}
Events assigned probability zero or one form a sigma-algebra. Binary tests on a supplied family therefore determine the entire observed product law on the generated sigma-algebra. The null/conull rectangle proof establishes uniqueness of coupling with every other observed marginal, but not uniqueness of actual points without an appropriate countable separating family.

The uncountable singleton-probe example is valid despite separating every pair of actual points. The generated countable/cocountable sigma-algebra omits the actual joint diagonal: shared and independent couplings agree on the coarse product but disagree on that Borel diagonal. The countable-family theorem instead uses a probability-one intersection of the full-probability sides. That intersection has an actual member and is one observation-equivalence class; it becomes a singleton only with the extra separation premise. The rowwise Dirac representative map is Borel by kernel evaluation.

The essential-union proof is sound with cumulative finite unions. Their measures approach the finite-union supremum, so their countable union realizes its measure-algebra supremum. Any extra positive measure from another discrepancy event would already appear for a sufficiently large finite cumulative union. This essential union need not equal the actual uncountable union. Observed essential-null disagreement can coexist with actual measurable disagreement of full mass.

For proof spans, the canonical relative diagonal is invertible exactly when the input leg is monic. Actual discard-naturality requires that leg itself invertible. The relation-image version weakens these to functionality and totality of the image relation, leaving witness multiplicity unconstrained. The infinite-apex example correctly distinguishes an unrelated apex bijection from invertibility of the specified diagonal.

Preserving complete marginal proof records by specified isomorphisms forces an actual isomorphism of witness carriers over the common input. Ordinary probabilistic coupling does not provide this. The multiset-weight criterion is exact for weight-preserving permutation classes; individually protected names and higher proof identities still require their own records.

\section{Primary prior-art check and integration}
The primary \href{https://arxiv.org/pdf/2211.02507}{Fritz et al.\ paper, October 2025}, Lemma 2.10 and Proposition 2.12, explicitly assumes an entire commutative semiring for pure determinism and the positivity/zerosumfree equivalence. The manuscript's Boolean-center analysis and entire-free DMI proof therefore address a real extension of that stated baseline, without claiming priority for central-idempotent algebra. \href{https://arxiv.org/pdf/2204.07003}{Moss--Perrone Example 3.9} is exactly the nonsober countable/cocountable law; the source properly attributes it and distinguishes its relative-observation interpretation on an original standard-Borel carrier. In \href{https://arxiv.org/pdf/2011.06644}{Di Liberti et al.}, the exact CR statement is Theorem 3.6 and DCR extension Theorem 3.11.

The companion \textit{native joint-law recognition theorem} constructs entire law fibres and all-coupling witness composition without an independence convention. The present resource theorem supplies additional equations needed to justify replacing that fibre by a unique joint, a point-valued operation, or an identity-preserving proof map. Its semiring and readout interfaces are explicit assumptions, not an inferred native grammar. Together the results specify which consumer allows a quotient and which extra observation rejects it. They do not infer unknown correlations from monoidal syntax.
\section{Supplement: exact conditional coupling ambiguity}
The all-coupling doctrine has a sharp positive boundary as well as a no-go theorem. Let \(X,Y,Z\) be standard Borel, and let \(\alpha\) on \(X\times Y\) and \(\beta\) on \(Y\times Z\) have common \(Y\)-marginal \(\nu\). Choose regular conditional laws \(a_y\) on \(X\), \(b_y\) on \(Z\). They are defined up to \(\nu\)-null sets, which is exactly the appropriate equality stratum here.

For measurable endpoint events \(A\subseteq X,C\subseteq Z\), put \(u(y)=a_y(A)\), \(v(y)=b_y(C)\). Among all actual joint laws \(\lambda\) with \(\lambda_{XY}=\alpha,\lambda_{YZ}=\beta\), the exact attained range of the external rectangle probability is
\[
 \left[
 \int\max(0,u+v-1)\,d\nu,\quad
 \int\min(u,v)\,d\nu
 \right].                                                    \tag{9}
\]
Consequently the following are equivalent:
\begin{enumerate}
\item The complete triple-law gluing fibre is a singleton.
\item Its endpoint all-coupling composite is a singleton.
\item For \(\nu\)-almost every \(y\), at least one of \(a_y,b_y\) is Dirac.
\end{enumerate}
The Dirac side may vary with \(y\). This is stronger and more precise than requiring one whole input coupling to be globally deterministic. In this exact case, choosing the Markov conditional product is harmless because it is the sole compatible joint law. Outside it, the marginals do not authorize that selection.

For (9), a conditional joint of the two indicator variables has four weights
\[
 t,\quad u-t,\quad v-t,\quad1-u-v+t.
\]
Nonnegativity is equivalent to
\(\max(0,u+v-1)\le t\le\min(u,v)\). Conversely, for either measurable endpoint choice of \(t(y)\), distribute those four weights using products of the normalized restrictions of \(a_y\) to \(A,A^c\) and \(b_y\) to \(C,C^c\). All factors are measurable kernels; when a normalizing probability is zero, the corresponding joint cell has zero weight and any fixed probability may replace the undefined factor. This constructs the extremal conditional couplings. Integrating gives actual full joint laws with the required pair marginals. Convex mixtures give every intermediate value. The ordinary Fréchet bounds are classical; the protected conditional gluing interface is what is relevant here.

If one conditional marginal is Dirac, every conditional coupling is its product with the other marginal, so condition 3 forces unique triple gluing. The joint disintegration's conditional marginal equalities hold simultaneously outside one null set because the spaces are standard Borel. Conversely, take countable separating measurable probe families in \(X\) and \(Z\). A probability is non-Dirac iff some member of its corresponding family has probability strictly between zero and one. If both conditionals are non-Dirac on a set of positive \(\nu\)-measure, countability supplies one fixed pair \(A,C\) for which \(0<u,v<1\) holds on a positive-measure subset. There
\[
 uv<\min(u,v),\qquad \max(0,u+v-1)<uv .
\]
The extremal law from (9) therefore has an external rectangle probability strictly different from the Markov value \(\int uv\,d\nu\). Thus even endpoint uniqueness fails. This proves the full equivalence without assuming independence.

Nine strict supplementary declarations verify the exact four-cell interval, feasibility of both endpoints and the product, strict product-interiority iff both binary marginals are nondegenerate, and the singleton interval criterion. Request
\[
 \texttt{[historical check receipt omitted]}
\]
passed uncached without errors or warnings. Disintegration, the measurable restricted-kernel construction, and the countable-probe assembly are written proofs.

\end{document}
```

# Nine-declaration conditional gluing supplement

```lean
import Mathlib
namespace ConditionalFrechet
def FourCells (a b t : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ a-t ∧ 0 ≤ b-t ∧ 0 ≤ 1-a-b+t
theorem four_cells_iff (a b t : ℝ) :
    FourCells a b t ↔ max 0 (a+b-1) ≤ t ∧ t ≤ min a b := by
  simp only [FourCells,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨⟨h0,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h0,h3⟩,h1,h2⟩
    exact ⟨h0,by linarith,by linarith,by linarith⟩
theorem product_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (a*b) := by
  refine ⟨mul_nonneg ha0 hb0,?_,?_,?_⟩
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg hb0 (sub_nonneg.mpr ha1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
theorem lower_le_upper {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : max 0 (a+b-1) ≤ min a b :=
  le_trans ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).1
    ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).2
theorem lower_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (max 0 (a+b-1)) :=
  (four_cells_iff _ _ _).2 ⟨le_rfl,lower_le_upper ha0 ha1 hb0 hb1⟩
theorem upper_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (min a b) :=
  (four_cells_iff _ _ _).2 ⟨lower_le_upper ha0 ha1 hb0 hb1,le_rfl⟩
theorem upper_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a*b < min a b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨h1,h2⟩
    have ha : 0 < a := lt_of_le_of_ne ha0 (by intro h; rw [←h] at h1; norm_num at h1)
    have hb : 0 < b := lt_of_le_of_ne hb0 (by intro h; rw [←h] at h2; norm_num at h2)
    exact ⟨ha,by nlinarith,hb,by nlinarith⟩
  · rintro ⟨ha,ha',hb,hb'⟩
    exact ⟨by nlinarith [mul_pos ha (sub_pos.mpr hb')],
      by nlinarith [mul_pos hb (sub_pos.mpr ha')]⟩
theorem lower_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) < a*b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨h0,h1⟩
    have ha : 0 < a := lt_of_le_of_ne ha0 (by intro h; rw [←h] at h0; norm_num at h0)
    have hb : 0 < b := lt_of_le_of_ne hb0 (by intro h; rw [←h] at h0; norm_num at h0)
    refine ⟨ha,lt_of_le_of_ne ha1 ?_,hb,lt_of_le_of_ne hb1 ?_⟩
    · intro h; rw [h] at h1; linarith
    · intro h; rw [h] at h1; linarith
  · rintro ⟨ha,ha',hb,hb'⟩
    exact ⟨mul_pos ha hb,by nlinarith [mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb')]⟩
theorem collapsed_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) = min a b ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  constructor
  · intro he
    by_contra hn
    push_neg at hn
    have hint := (upper_strict ha0 ha1 hb0 hb1).2
      ⟨lt_of_le_of_ne ha0 (Ne.symm hn.1),
       lt_of_le_of_ne ha1 hn.2.1,
       lt_of_le_of_ne hb0 (Ne.symm hn.2.2.1),
       lt_of_le_of_ne hb1 hn.2.2.2⟩
    have hl := ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).1
    rw [he] at hl
    linarith
  · rintro (rfl|rfl|rfl|rfl) <;> simp_all
theorem unique_cells_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∀ t, FourCells a b t → t=a*b) ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  constructor
  · intro h
    apply (collapsed_iff_boundary ha0 ha1 hb0 hb1).1
    rw [h _ (lower_cells ha0 ha1 hb0 hb1),h _ (upper_cells ha0 ha1 hb0 hb1)]
  · intro h t ht
    have he := (collapsed_iff_boundary ha0 ha1 hb0 hb1).2 h
    have hp := (four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)
    have ht' := (four_cells_iff a b t).1 ht
    linarith
end ConditionalFrechet

```

# Exact statement skeleton

```lean
import Mathlib
namespace ConditionalFrechet
def FourCells (a b t : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ a-t ∧ 0 ≤ b-t ∧ 0 ≤ 1-a-b+t
theorem four_cells_iff (a b t : ℝ) :
    FourCells a b t ↔ max 0 (a+b-1) ≤ t ∧ t ≤ min a b := by
  sorry

theorem product_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (a*b) := by
  sorry

theorem lower_le_upper {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : max 0 (a+b-1) ≤ min a b := by
  sorry

theorem lower_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (max 0 (a+b-1)) := by
  sorry

theorem upper_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (min a b) := by
  sorry

theorem upper_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a*b < min a b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  sorry

theorem lower_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) < a*b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  sorry

theorem collapsed_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) = min a b ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  sorry

theorem unique_cells_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∀ t, FourCells a b t → t=a*b) ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  sorry

end ConditionalFrechet

```
