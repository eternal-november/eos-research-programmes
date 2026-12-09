**Independent audit passes.** All five original supplementary theorems pass fresh strict replay. Also five strengthened statements pass: compactness and Hausdorff separation of the law-label space can be dropped entirely; compactness of the actual-choice space and joint closedness suffice.

Reviewed audit: [internal manuscript reference]

# TeX proof

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\begin{document}
\section*{Independent replay and strengthened compact law-transport theorem}
All five declarations in the compact mixed law/transport supplement pass an independent fresh strict replay (Lean 4.28.0, request \texttt{[historical check receipt omitted]}, uncached; zero warnings, errors or failed declarations). The written projection, finite-fiber exclusion, uniform neighborhood proof and signed-cylinder specialization are mathematically sound. The two boundary examples distinguish loss of compactness of actual choices from loss of joint closedness even when each fixed-law fiber is closed.

\paragraph{Strengthening.} Neither compactness nor Hausdorff separation is required of the law-label space $A$. If $X$ is compact and $A,X$ are arbitrary topological spaces, then the projection $\pi_A:A\times X\to A$ is a closed map. Proof: if $F\subseteq A\times X$ is closed and $a\notin\pi_A F$, the open complement contains $\{a\}\times X$. For each $x\in X$ there is a product neighborhood $U_x\times V_x$ of $(a,x)$ disjoint from $F$. Finitely many $V_x$ cover $X$ by compactness; the intersection of their corresponding $U_x$ is a neighborhood of $a$ whose full product with $X$ is disjoint from $F$. This proves closedness without any separation property of $A$.

Consequently, for an arbitrary indexed family of closed $C_i\subseteq A\times X$, its feasible law projection $\pi_A(\bigcap_i C_i)$ is closed. Any rejected law $a$ has some finite constraint family with empty fiber by compactness of $X$. Its projected finite relation is closed by the same projection lemma, so its complement is an open law neighborhood uniformly excluded by the same finite constraint family. The finite signed-cylinder specialization is unchanged whenever the law topology is inherited from a truth-coordinate product. Actual choice compactness and joint closedness still have to be checked; this argument does not restore downward closure or classify a noncompact law-dependent representation automatically.

All five statements under this weaker law-space hypothesis have themselves been formally checked by replacing the compact-domain/Hausdorff-codomain projection lemma with Mathlib's closed-map projection theorem for a compact fiber. Strict Lean 4.28.0 request \texttt{[historical check receipt omitted]}, uncached, zero warnings or errors. The general compact-fiber projection principle is classical; the gain is that the law space need not inherit compactness directly from the prior syntactic theory theorem before the transport exclusion principle applies.
\end{document}
```

# Strengthened Lean source

```lean
import Mathlib
namespace MixedLawTransportGeneral
universe u v w
variable {L : Type u} {X : Type v} {I : Type w}
variable [TopologicalSpace L] [TopologicalSpace X]
variable [CompactSpace X]

def Feasible (C : I → Set (L × X)) : Set L :=
  {l | ∃ x, ∀ i, (l, x) ∈ C i}

omit [TopologicalSpace L] [TopologicalSpace X] [CompactSpace X] in
theorem feasible_projection (C : I → Set (L × X)) :
    Feasible C = Prod.fst '' (⋂ i, C i) := by
  ext l
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(l, x), Set.mem_iInter.mpr hx, rfl⟩
  · rintro ⟨⟨k, x⟩, hx, rfl⟩
    exact ⟨x, Set.mem_iInter.mp hx⟩

theorem feasible_closed (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) : IsClosed (Feasible C) := by
  rw [feasible_projection]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter hc)

omit [CompactSpace X] in
theorem fiber_closed (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (i : I) :
    IsClosed {x : X | (l, x) ∈ C i} := by
  exact (hc i).preimage (continuous_const.prodMk continuous_id)

theorem finite_fiber_exclusion (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (hn : l ∉ Feasible C) :
    ∃ F : Finset I, ¬ ∃ x : X, ∀ i ∈ F, (l, x) ∈ C i := by
  classical
  by_contra h
  have hall : ∀ F : Finset I, ∃ x : X, ∀ i ∈ F, (l, x) ∈ C i := by
    intro F
    by_contra hb
    exact h ⟨F, hb⟩
  have hfin : ∀ F : Finset I,
      (Set.univ ∩ ⋂ i ∈ F, {x : X | (l, x) ∈ C i}).Nonempty := by
    intro F
    obtain ⟨x, hx⟩ := hall F
    exact ⟨x, Set.mem_univ _, by simpa using hx⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.inter_iInter_nonempty
    (fun i => {x : X | (l, x) ∈ C i}) (fiber_closed C hc l) hfin
  exact hn ⟨x, by simpa using hx⟩

theorem uniform_open_finite_exclusion (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (hn : l ∉ Feasible C) :
    ∃ (F : Finset I) (U : Set L), IsOpen U ∧ l ∈ U ∧
      ∀ k ∈ U, ¬ ∃ x : X, ∀ i ∈ F, (k, x) ∈ C i := by
  classical
  obtain ⟨F, hF⟩ := finite_fiber_exclusion C hc l hn
  let K : Set (L × X) := ⋂ i ∈ F, C i
  have hK : IsClosed K := isClosed_iInter fun i =>
    isClosed_iInter fun _ => hc i
  let U : Set L := (Prod.fst '' K)ᶜ
  have hu : IsOpen U :=
    (isClosedMap_fst_of_compactSpace _ hK).isOpen_compl
  have hl : l ∈ U := by
    rintro ⟨⟨k, x⟩, hx, hkl⟩
    have heq : k = l := hkl
    subst k
    exact hF ⟨x, by simpa [K] using hx⟩
  refine ⟨F, U, hu, hl, ?_⟩
  intro k hk hbad
  obtain ⟨x, hx⟩ := hbad
  exact hk ⟨(k, x), by simpa [K] using hx, rfl⟩
end MixedLawTransportGeneral

```

# Exact formal skeleton

```lean
import Mathlib
namespace MixedLawTransportGeneral
universe u v w
variable {L : Type u} {X : Type v} {I : Type w}
variable [TopologicalSpace L] [TopologicalSpace X]
variable [CompactSpace X]

def Feasible (C : I → Set (L × X)) : Set L :=
  {l | ∃ x, ∀ i, (l, x) ∈ C i}

omit [TopologicalSpace L] [TopologicalSpace X] [CompactSpace X] in
theorem feasible_projection (C : I → Set (L × X)) :
    Feasible C = Prod.fst '' (⋂ i, C i) := by
  sorry

theorem feasible_closed (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) : IsClosed (Feasible C) := by
  sorry

omit [CompactSpace X] in
theorem fiber_closed (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (i : I) :
    IsClosed {x : X | (l, x) ∈ C i} := by
  sorry

theorem finite_fiber_exclusion (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (hn : l ∉ Feasible C) :
    ∃ F : Finset I, ¬ ∃ x : X, ∀ i ∈ F, (l, x) ∈ C i := by
  sorry

theorem uniform_open_finite_exclusion (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (hn : l ∉ Feasible C) :
    ∃ (F : Finset I) (U : Set L), IsOpen U ∧ l ∈ U ∧
      ∀ k ∈ U, ¬ ∃ x : X, ∀ i ∈ F, (k, x) ∈ C i := by
  sorry

end MixedLawTransportGeneral

```
