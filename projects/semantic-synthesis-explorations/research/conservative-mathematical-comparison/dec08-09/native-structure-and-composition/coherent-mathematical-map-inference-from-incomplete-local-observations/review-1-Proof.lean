import Mathlib
namespace MixedLawTransport
universe u v w
variable {L : Type u} {X : Type v} {I : Type w}
variable [TopologicalSpace L] [TopologicalSpace X]
variable [CompactSpace L] [CompactSpace X] [T2Space L]

def Feasible (C : I → Set (L × X)) : Set L :=
  {l | ∃ x, ∀ i, (l, x) ∈ C i}

omit [TopologicalSpace L] [TopologicalSpace X] [CompactSpace L] [CompactSpace X] [T2Space L] in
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
  exact ((isClosed_iInter hc).isCompact.image continuous_fst).isClosed

omit [CompactSpace L] [CompactSpace X] [T2Space L] in
theorem fiber_closed (C : I → Set (L × X))
    (hc : ∀ i, IsClosed (C i)) (l : L) (i : I) :
    IsClosed {x : X | (l, x) ∈ C i} := by
  exact (hc i).preimage (continuous_const.prodMk continuous_id)

omit [CompactSpace L] [T2Space L] in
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
    (hK.isCompact.image continuous_fst).isClosed.isOpen_compl
  have hl : l ∈ U := by
    rintro ⟨⟨k, x⟩, hx, hkl⟩
    have heq : k = l := hkl
    subst k
    exact hF ⟨x, by simpa [K] using hx⟩
  refine ⟨F, U, hu, hl, ?_⟩
  intro k hk hbad
  obtain ⟨x, hx⟩ := hbad
  exact hk ⟨(k, x), by simpa [K] using hx, rfl⟩
end MixedLawTransport
