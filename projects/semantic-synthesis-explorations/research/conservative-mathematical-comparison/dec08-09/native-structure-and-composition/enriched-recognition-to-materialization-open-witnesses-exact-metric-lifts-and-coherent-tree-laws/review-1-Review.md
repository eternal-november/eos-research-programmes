**Independent verification passed.** 22 supplied declarations replayed fresh (18 new, 4 reused); two scope corrections accepted by author. 17 new checked probability/topology declarations establish exact quasi-open and contextual-open support tests.

# TeX audit and supplement

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{theorem}{Theorem}
\newtheorem{corollary}[theorem]{Corollary}
\title{Independent enriched bridge audit and exact probability-visible openness}
\date{7 December 2026}\author{}
\begin{document}\maketitle
\section{Verdict}
The \textit{enriched recognition-to-materialization theorem} passes independent written review after two scope qualifications, accepted and patched by the author. Fresh strict Lean 4.28 replay of all 22 declarations (18 new and 4 explicitly reused), with an inert distinct verification comment, passes cleanly and uncached:
\[
\texttt{[historical check receipt omitted]}.
\]
The arbitrary-tree topological assembly proof correctly uses finite ancestor-closed node sets and extension of actual partial records, not an unsupported arbitrary inverse-limit theorem. The metric proof propagates one common radius, with intermediate radius required for open sup-ball assertions, and exact attainment/equidistance are separately pinned in metric quotient recognition. The arbitrary-tree probability construction correctly retains the prescribed conditional-product policy rather than inferring independence. Its actual-carrier trace-measure construction is valid even when the global relation is not ambient product-measurable: every measurable event is determined by countably many coordinates, their ancestor closure is countable, and every compatible assignment on that closure extends literally. Null-separator and disjointization arguments are sufficient for trace additivity and parameter-measurable kernel construction.

The two required qualifications were:
\begin{enumerate}
\item Rootward versus outward edges: pruning over \emph{all} neighbors needs sound/back in both directed orientations. Semantic open projections and the outward relative lift give raw openness of the parent projection only; to supply the other direction by the same argument requires its own open back-map. The main theorem assumes both support operators preserve opens, so the patch identifies the precise sufficient local condition.
\item Full support of local fibre kernels without openness does not ensure positive global witness cylinders. Take a root with trivial data, a child \(x\) uniformly distributed on \([0,1]\), and child of this child \(y\in\{0,1\}\) with \(y=1\) iff \(x=0\). Every local kernel has full support on its actual nonempty fibre, every partial record extends, yet the nonempty relative open cylinder \(y=1\) has zero mass. Its projection to the earlier coordinate is the singleton zero and not open. The patch adds open relative lifts and Borel opens for the full-support conclusion.
\end{enumerate}
The following strengthens the latter correction to an exact theorem and identifies what openness buys compared with a weaker baseline.

\section{Full-support transport: quasi-open versus contextually open}
Let \(p:X\to Y\) be a continuous surjection, with nonempty second-countable metrizable spaces equipped with their Borel sigma-algebras and standard-Borel carriers. Let \(K_y\) be a Borel probability kernel on \(X\) concentrated on \(p^{-1}(y)\), with full support on that fibre: each open \(U\subseteq X\) that hits the fibre has \(K_y(U)>0\). Fibres are measurable and closed under these hypotheses. For any Borel probability \(\mu\) on \(Y\), define its lift
\(\nu_\mu(A)=\int_Y K_y(A)\,d\mu(y)\).
It projects to \(\mu\) and is an actual law on \(X\). Full support on a space means positive measure for every nonempty open subset of that space, not positive mass on every point. In this section quasi-open denotes the precise property that the image of each nonempty open subset has nonempty interior.

\begin{theorem}[Exact probability-visible support criterion]
For every open \(U\subseteq X\), \(p(U)\) is Borel and
\[
             \nu_\mu(U)>0\quad\Longleftrightarrow\quad\mu(p(U))>0. \tag{1}
\]
Consequently:
\begin{enumerate}
\item Lifting *every* full-support probability law on \(Y\) gives a full-support law on \(X\) iff \(p\) is quasi-open.
\item Lifting every full-support law on every nonempty Borel subspace \(Z\subseteq Y\) gives full support on the actual restriction \(p^{-1}(Z)\) iff \(p\) is open. The kernel here is restricted to identical fibres, not replaced by a different witness policy.
\end{enumerate}
\end{theorem}
\begin{proof}
Concentration and fibre full support say exactly
\(\{y:K_y(U)>0\}=p(U)\); this proves measurability of the image. A nonnegative measurable function has strictly positive integral iff its positivity set has positive measure (partition by positive reciprocal-integer thresholds). This proves (1). To establish necessity at the first level, a Borel set \(H\subseteq Y\) has positive mass under every full-support probability iff it has nonempty interior. One direction is monotonicity. For the converse, if its interior is empty, \(Y\setminus H\) is dense. A second-countable space has a countable dense subset in every dense subspace: choose one point in that subspace for each basis open it meets. Enumerate this subset as a sequence \((y_n)\), repeating points if finite. The probability \(\sum_{n\ge0}2^{-n-1}\delta_{y_n}\) has full support and assigns \(H\) zero mass. Apply this to \(H=p(U)\) to prove the first equivalence.

If \(p\) is open, each restricted map \(p_Z:p^{-1}(Z)\to Z\) is open, since the relative image of \(U\cap p^{-1}Z\) is \(p(U)\cap Z\). Thus all restrictions pass the first test. Conversely, choose an open \(U\) and \(y\in H=p(U)\) not in its interior. Put \(Z=(Y\setminus H)\cup\{y\}\), a nonempty Borel subspace. Its restricted nonempty open \(U\cap p^{-1}Z\) has image exactly \(\{y\}\). This singleton has empty interior in \(Z\): any ambient open \(W\) with \(W\cap Z=\{y\}\) would satisfy \(y\in W\subseteq H\). The first test gives a concrete atomic full-support parameter law on \(Z\) whose lifted law assigns the restricted witness open zero mass. All original fibres remain intact. Thus an arbitrary Borel context restriction detects every failure of openness.
\end{proof}

The second countability is used in the necessity proof to build actual probability witnesses, not in (1) or quasi-open sufficiency. The result quantifies over all full-support base laws; for one fixed law, (1), not quasi-openness, is the exact test. It does not infer the existence of the supplied kernel from a generic Borel equivalence. A stronger, relevant prior is \href{https://repovs.splet.arnes.si/files/2022/09/ReSeSc97.pdf}{Repov\v{s}, Semenov, \v{S}\v{c}epin, On exact Milyutin mappings (1997)}, proving that every continuous open surjection between Polish spaces has a continuous exact fibre probability family. Also \href{https://arxiv.org/abs/0801.1721}{Valov (2008)} on probability measure functors and open maps. A weakly continuous full-support fibre family itself forces openness by positivity of evaluation on opens (Portmanteau). The supplement's distinct contribution is robust support transport for a \emph{supplied merely Borel} family, sharp quasi-open boundary before context changes, and exact contextual failure probes. It claims no novelty for exact Milyutin families.

\section{Connection to arbitrary-tree enriched materialization}
For a fixed parameter \(b\) and prescribed actual root in the audited theorem, consider any finite ancestor-closed subtree. Add one leaf at a time. The partial witness carrier before extension and that after extension are finite product subspaces with actual relation constraints. If the spaces are second countable and the probes Borel, these finite carriers have Borel opens. The leaf-forgetting map is an open surjection by the audited pullback argument; the supplied child kernel gives a full-support fibre law for that map, since the remaining coordinates are fixed along each fibre. Starting at the fixed root law on its singleton partial space, apply (1) and openness inductively. Every finite partial joint law then has full support on its actual partial solution set.

Every nonempty basic open of the whole actual solution fibre depends on finitely many coordinates. Enlarge to their finite ancestor closure and apply the finite result: the projected event is nonempty relatively open and extends to the full tree, so its trace law is positive. This works for arbitrary small trees despite possible nonmeasurability of the global ambient solution set. It establishes positivity on measurable basic open cylinders, not a Radon extension to every open of an uncountable product. It also does not recover an unknown joint law from its marginals. The contextual support theorem says precisely why replacing open by arbitrary single-point back lifting can fail even with local full-fibre support, and why universal context robustness requires the stronger openness pin. This is a mathematical proof, not a claim of runtime efficiency or physical sampling policy.

\section{Verification of the supplement}
17 new declarations pass strict uncached request
\[
\texttt{[historical check receipt omitted]}.
\]
No errors, warnings, sorries or axioms beyond the allowed standard Lean ones. These verify actual weighted Dirac probability construction (including normalized geometric mass), positivity on opens, null avoidance of measurable empty-interior sets in second-countable spaces, exact universal positivity test, Mathlib kernel bind positivity iff image positivity and measurability, quasi-open iff full-support transport for every full-support probability, and exact relative-interior criterion over all subspace contexts with explicit singleton boundary probe. The Borel-subspace kernel restriction and tree-based induction are written mathematical consequences of these checked interfaces.
\end{document}
```

# Lean proof source

```lean
import Mathlib
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProbabilisticOpenAudit

section Atomic
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def FullSupport (μ : Measure X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U

noncomputable def weight (n : ℕ) : ENNReal := (2:ENNReal)⁻¹ * (2:ENNReal)⁻¹ ^ n

theorem weight_positive (n : ℕ) : 0 < weight n := by
  unfold weight
  have h2 : (2:ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  exact ENNReal.mul_pos h2 (ENNReal.pow_ne_zero h2 n)

theorem weight_tsum : (∑' n : ℕ, weight n) = 1 := by
  unfold weight
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

noncomputable def atomicLaw (a : ℕ → X) : Measure X :=
  Measure.sum fun n => weight n • Measure.dirac (a n)

omit [TopologicalSpace X] in
theorem atomic_univ (a : ℕ → X) : atomicLaw a univ = 1 := by
  rw [atomicLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  exact weight_tsum

theorem atomic_fullSupport [OpensMeasurableSpace X] (a : ℕ → X)
    (hd : Dense (range a)) : FullSupport (atomicLaw a) := by
  intro U ho hne
  obtain ⟨z,hz,⟨n,rfl⟩⟩ := dense_iff_inter_open.mp hd U ho hne
  rw [atomicLaw,Measure.sum_apply _ ho.measurableSet]
  apply lt_of_lt_of_le (b := (weight n • Measure.dirac (a n) : Measure X) U) _ (ENNReal.le_tsum n)
  rw [Measure.smul_apply,Measure.dirac_apply_of_mem hz,smul_eq_mul,mul_one]
  exact weight_positive n

omit [TopologicalSpace X] in
theorem atomic_avoids [MeasurableSingletonClass X] (a : ℕ → X) (A : Set X)
    (hm : MeasurableSet A) (ha : ∀ n, a n ∉ A) : atomicLaw a A = 0 := by
  rw [atomicLaw,Measure.sum_apply _ hm,ENNReal.tsum_eq_zero]
  intro n
  rw [Measure.smul_apply,Measure.dirac_apply]
  simp [Set.indicator_of_notMem (ha n)]

theorem interior_positive_universal (A : Set X) (hA : (interior A).Nonempty)
    (μ : Measure X) (hμ : FullSupport μ) : 0 < μ A :=
  lt_of_lt_of_le (hμ _ isOpen_interior hA) (measure_mono interior_subset)

theorem empty_interior_has_avoiding_law
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]
    [Nonempty X] (A : Set X) (hA : MeasurableSet A) (he : interior A = ∅) :
    ∃ μ : Measure X, μ univ = 1 ∧ FullSupport μ ∧ μ A = 0 := by
  have hd : Dense Aᶜ := interior_eq_empty_iff_dense_compl.mp he
  obtain ⟨t,ht,htc,htd⟩ := hd.exists_countable_dense_subset
  obtain ⟨a,ha⟩ := htc.exists_eq_range htd.nonempty
  have hda : Dense (range a) := ha ▸ htd
  refine ⟨atomicLaw a,atomic_univ a,atomic_fullSupport a hda,atomic_avoids a A hA ?_⟩
  intro n
  have hm : a n ∈ t := ha.symm ▸ mem_range_self n
  exact ht hm

theorem universal_positive_iff_interior
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]
    [Nonempty X] (A : Set X) (hA : MeasurableSet A) :
    (interior A).Nonempty ↔ ∀ μ : Measure X, μ univ = 1 → FullSupport μ → 0 < μ A := by
  constructor
  · intro h μ hprob hfull
    exact interior_positive_universal A h μ hfull
  · intro h
    by_contra hn
    obtain ⟨μ,hp,hf,hz⟩ := empty_interior_has_avoiding_law A hA (not_nonempty_iff_eq_empty.mp hn)
    simpa [hz] using h μ hp hf
end Atomic

section Kernels
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X]
  (p : X → Y) (K : Kernel Y X)

def HitsExactly : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ y, 0 < K y U ↔ y ∈ p '' U

omit [TopologicalSpace Y] [OpensMeasurableSpace X] in
theorem image_is_support (h : HitsExactly p K) (U : Set X) (ho : IsOpen U) :
    Function.support (fun y => K y U) = p '' U := by
  ext y
  exact (pos_iff_ne_zero.symm).trans (h U ho y)

omit [TopologicalSpace Y] in
theorem kernel_open_image_measurable (h : HitsExactly p K) (U : Set X) (ho : IsOpen U) :
    MeasurableSet (p '' U) := by
  rw [← image_is_support p K h U ho]
  exact measurableSet_support (K.measurable_coe ho.measurableSet)

omit [TopologicalSpace Y] in
theorem bind_positive_iff_image (h : HitsExactly p K) (μ : Measure Y)
    (U : Set X) (ho : IsOpen U) :
    0 < (μ.bind K) U ↔ 0 < μ (p '' U) := by
  rw [Measure.bind_apply ho.measurableSet K.measurable.aemeasurable,
    lintegral_pos_iff_support (K.measurable_coe ho.measurableSet),
    image_is_support p K h U ho]

def QuasiOpen : Prop := ∀ U : Set X, IsOpen U → U.Nonempty → (interior (p '' U)).Nonempty

theorem quasiOpen_transport (h : HitsExactly p K) (hq : QuasiOpen p)
    (μ : Measure Y) (hμ : FullSupport μ) : FullSupport (μ.bind K) := by
  intro U ho hn
  exact (bind_positive_iff_image p K h μ U ho).mpr
    (interior_positive_universal _ (hq U ho hn) μ hμ)

theorem universal_fullSupport_transport_iff [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] [SecondCountableTopology Y] [Nonempty Y]
    (h : HitsExactly p K) :
    QuasiOpen p ↔
      ∀ μ : Measure Y, μ univ = 1 → FullSupport μ → FullSupport (μ.bind K) := by
  constructor
  · intro hq μ hprob hf
    exact quasiOpen_transport p K h hq μ hf
  · intro htr U ho hn
    apply (universal_positive_iff_interior _ (kernel_open_image_measurable p K h U ho)).mpr
    intro μ hp hf
    exact (bind_positive_iff_image p K h μ U ho).mp (htr μ hp hf U ho hn)
end Kernels

section Relative
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def RelativeInteriorHit (H Z : Set Y) : Prop :=
  ∃ W : Set Y, IsOpen W ∧ (W ∩ Z).Nonempty ∧ W ∩ Z ⊆ H

theorem relative_open_image_hits (p : X → Y) (hp : IsOpenMap p) (U : Set X)
    (ho : IsOpen U) (Z : Set Y) (h : (p '' U ∩ Z).Nonempty) :
    RelativeInteriorHit (p '' U) Z := ⟨p '' U,hp U ho,h,inter_subset_left⟩

omit [TopologicalSpace Y] in
theorem boundary_context_inter (H : Set Y) {y : Y} (hy : y ∈ H) :
    H ∩ (Hᶜ ∪ {y}) = {y} := by
  ext z
  simp only [mem_inter_iff,mem_union,mem_compl_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hz, hn | he⟩
    · exact (hn hz).elim
    · exact he
  · rintro rfl
    exact ⟨hy,Or.inr rfl⟩

theorem boundary_context_no_interior (H : Set Y) {y : Y}
    (hb : y ∉ interior H) :
    ¬ RelativeInteriorHit H (Hᶜ ∪ {y}) := by
  rintro ⟨W,ho,⟨z,hW,hZ⟩,hsub⟩
  have hzH : z ∈ H := hsub ⟨hW,hZ⟩
  have hzy : z = y := by
    rcases hZ with hzout | hz
    · exact (hzout hzH).elim
    · exact hz
  have hWH : W ⊆ H := by
    intro w hw
    by_contra hn
    exact hn (hsub ⟨hw,Or.inl hn⟩)
  exact hb (interior_maximal hWH ho (hzy ▸ hW))

theorem open_iff_all_relative_hits (p : X → Y) :
    IsOpenMap p ↔ ∀ (U : Set X) (Z : Set Y), IsOpen U →
      (p '' U ∩ Z).Nonempty → RelativeInteriorHit (p '' U) Z := by
  constructor
  · intro hp U Z ho hn
    exact relative_open_image_hits p hp U ho Z hn
  · intro h U ho
    apply interior_eq_iff_isOpen.mp
    apply le_antisymm interior_subset
    intro y hy
    by_contra hn
    have hne : (p '' U ∩ ((p '' U)ᶜ ∪ {y})).Nonempty := by
      rw [boundary_context_inter _ hy]
      exact singleton_nonempty _
    exact (boundary_context_no_interior _ hn) (h U _ ho hne)
end Relative
end ProbabilisticOpenAudit
```

# Exact statement skeleton

```lean
import Mathlib
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProbabilisticOpenAudit

section Atomic
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def FullSupport (μ : Measure X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U

noncomputable def weight (n : ℕ) : ENNReal := (2:ENNReal)⁻¹ * (2:ENNReal)⁻¹ ^ n

theorem weight_positive (n : ℕ) : 0 < weight n := by sorry

theorem weight_tsum : (∑' n : ℕ, weight n) = 1 := by sorry

noncomputable def atomicLaw (a : ℕ → X) : Measure X :=
  Measure.sum fun n => weight n • Measure.dirac (a n)

omit [TopologicalSpace X] in
theorem atomic_univ (a : ℕ → X) : atomicLaw a univ = 1 := by sorry

theorem atomic_fullSupport [OpensMeasurableSpace X] (a : ℕ → X)
    (hd : Dense (range a)) : FullSupport (atomicLaw a) := by sorry

omit [TopologicalSpace X] in
theorem atomic_avoids [MeasurableSingletonClass X] (a : ℕ → X) (A : Set X)
    (hm : MeasurableSet A) (ha : ∀ n, a n ∉ A) : atomicLaw a A = 0 := by sorry

theorem interior_positive_universal (A : Set X) (hA : (interior A).Nonempty)
    (μ : Measure X) (hμ : FullSupport μ) : 0 < μ A := by sorry

theorem empty_interior_has_avoiding_law
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]
    [Nonempty X] (A : Set X) (hA : MeasurableSet A) (he : interior A = ∅) :
    ∃ μ : Measure X, μ univ = 1 ∧ FullSupport μ ∧ μ A = 0 := by sorry

theorem universal_positive_iff_interior
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] [SecondCountableTopology X]
    [Nonempty X] (A : Set X) (hA : MeasurableSet A) :
    (interior A).Nonempty ↔ ∀ μ : Measure X, μ univ = 1 → FullSupport μ → 0 < μ A := by sorry

end Atomic

section Kernels
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X]
  (p : X → Y) (K : Kernel Y X)

def HitsExactly : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ y, 0 < K y U ↔ y ∈ p '' U

omit [TopologicalSpace Y] [OpensMeasurableSpace X] in
theorem image_is_support (h : HitsExactly p K) (U : Set X) (ho : IsOpen U) :
    Function.support (fun y => K y U) = p '' U := by sorry

omit [TopologicalSpace Y] in
theorem kernel_open_image_measurable (h : HitsExactly p K) (U : Set X) (ho : IsOpen U) :
    MeasurableSet (p '' U) := by sorry

omit [TopologicalSpace Y] in
theorem bind_positive_iff_image (h : HitsExactly p K) (μ : Measure Y)
    (U : Set X) (ho : IsOpen U) :
    0 < (μ.bind K) U ↔ 0 < μ (p '' U) := by sorry

def QuasiOpen : Prop := ∀ U : Set X, IsOpen U → U.Nonempty → (interior (p '' U)).Nonempty

theorem quasiOpen_transport (h : HitsExactly p K) (hq : QuasiOpen p)
    (μ : Measure Y) (hμ : FullSupport μ) : FullSupport (μ.bind K) := by sorry

theorem universal_fullSupport_transport_iff [OpensMeasurableSpace Y]
    [MeasurableSingletonClass Y] [SecondCountableTopology Y] [Nonempty Y]
    (h : HitsExactly p K) :
    QuasiOpen p ↔
      ∀ μ : Measure Y, μ univ = 1 → FullSupport μ → FullSupport (μ.bind K) := by sorry

end Kernels

section Relative
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def RelativeInteriorHit (H Z : Set Y) : Prop :=
  ∃ W : Set Y, IsOpen W ∧ (W ∩ Z).Nonempty ∧ W ∩ Z ⊆ H

theorem relative_open_image_hits (p : X → Y) (hp : IsOpenMap p) (U : Set X)
    (ho : IsOpen U) (Z : Set Y) (h : (p '' U ∩ Z).Nonempty) :
    RelativeInteriorHit (p '' U) Z := by sorry

omit [TopologicalSpace Y] in
theorem boundary_context_inter (H : Set Y) {y : Y} (hy : y ∈ H) :
    H ∩ (Hᶜ ∪ {y}) = {y} := by sorry

theorem boundary_context_no_interior (H : Set Y) {y : Y}
    (hb : y ∉ interior H) :
    ¬ RelativeInteriorHit H (Hᶜ ∪ {y}) := by sorry

theorem open_iff_all_relative_hits (p : X → Y) :
    IsOpenMap p ↔ ∀ (U : Set X) (Z : Set Y), IsOpen U →
      (p '' U ∩ Z).Nonempty → RelativeInteriorHit (p '' U) Z := by sorry

end Relative
end ProbabilisticOpenAudit
```
