import Mathlib

namespace DemandPolar

noncomputable section
open Module

variable {k K V Z : Type*} [Field k]
  [AddCommGroup K] [Module k K]
  [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

variable (β : K →ₗ[k] V →ₗ[k] Z)

def Sufficient (L : Submodule k K) (M : Submodule k V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ M, β x y = 0

def leftPolar (M : Submodule k V) : Submodule k K :=
  ⨅ y : M, LinearMap.ker (β.flip y)

def rightPolar (L : Submodule k K) : Submodule k V :=
  ⨅ x : L, LinearMap.ker (β x)

theorem mem_leftPolar (M : Submodule k V) (x : K) :
    x ∈ leftPolar β M ↔ ∀ y ∈ M, β x y = 0 := by
  simp only [leftPolar, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
  exact Iff.intro (fun h y hy => h ⟨y, hy⟩) (fun h y => h y y.property)

theorem mem_rightPolar (L : Submodule k K) (y : V) :
    y ∈ rightPolar β L ↔ ∀ x ∈ L, β x y = 0 := by
  simp only [rightPolar, Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.intro (fun h x hx => h ⟨x, hx⟩) (fun h x => h x x.property)

theorem sufficient_iff_left (L : Submodule k K) (M : Submodule k V) :
    Sufficient β L M ↔ L ≤ leftPolar β M := by
  constructor
  · intro h x hx
    exact (mem_leftPolar β M x).2 (h x hx)
  · intro h x hx
    exact (mem_leftPolar β M x).1 (h hx)

theorem sufficient_iff_right (L : Submodule k K) (M : Submodule k V) :
    Sufficient β L M ↔ M ≤ rightPolar β L := by
  constructor
  · intro h y hy
    exact (mem_rightPolar β L y).2 (fun x hx => h x hx y hy)
  · intro h x hx y hy
    exact (mem_rightPolar β L y).1 (h hy) x hx

def MaximalPair (L : Submodule k K) (M : Submodule k V) : Prop :=
  Sufficient β L M ∧ ∀ L' M', L ≤ L' → M ≤ M' →
    Sufficient β L' M' → L' = L ∧ M' = M

theorem maximal_iff_mutual_polar (L : Submodule k K) (M : Submodule k V) :
    MaximalPair β L M ↔ L = leftPolar β M ∧ M = rightPolar β L := by
  constructor
  · rintro ⟨h, hmax⟩
    have hL := (sufficient_iff_left β L M).1 h
    have hM := (sufficient_iff_right β L M).1 h
    exact ⟨(hmax (leftPolar β M) M hL le_rfl
      ((sufficient_iff_left β _ _).2 le_rfl)).1.symm,
      (hmax L (rightPolar β L) le_rfl hM
      ((sufficient_iff_right β _ _).2 le_rfl)).2.symm⟩
  · rintro ⟨hl, hm⟩
    refine ⟨(sufficient_iff_left β L M).2 hl.le, ?_⟩
    intro L' M' hL hM hS
    have h1 : L' ≤ L := by
      rw [hl]
      intro x hx
      exact (mem_leftPolar β M x).2 (fun y hy => hS x hx y (hM hy))
    have h2 : M' ≤ M := by
      rw [hm]
      intro y hy
      exact (mem_rightPolar β L y).2 (fun x hx => hS x (hL hx) y hy)
    exact ⟨le_antisymm h1 hL, le_antisymm h2 hM⟩

def matrixImage (L : Submodule k K) : Submodule k (Dual k V) :=
  Submodule.span k {f | ∃ x ∈ L, ∃ ℓ : Dual k Z, f = ℓ.comp (β x)}

theorem scalarComponent_mem (L : Submodule k K) (x : K) (hx : x ∈ L) (ℓ : Dual k Z) :
    ℓ.comp (β x) ∈ matrixImage β L :=
  Submodule.subset_span ⟨x, hx, ℓ, rfl⟩

theorem rightPolar_eq_coannihilator (L : Submodule k K) :
    rightPolar β L = (matrixImage β L).dualCoannihilator := by
  ext y
  rw [mem_rightPolar, Submodule.mem_dualCoannihilator]
  constructor
  · intro h
    have hle : matrixImage β L ≤ LinearMap.ker (Dual.eval k V y) := by
      apply Submodule.span_le.mpr
      rintro f ⟨x, hx, ℓ, rfl⟩
      apply LinearMap.mem_ker.mpr
      change ℓ (β x y) = 0
      simp [h x hx]
    intro f hf
    exact LinearMap.mem_ker.mp (hle hf)
  · intro h x hx
    apply (Module.forall_dual_apply_eq_zero_iff k (β x y)).mp
    intro ℓ
    exact h (ℓ.comp (β x)) (scalarComponent_mem β L x hx ℓ)

theorem sufficient_iff_matrix (L : Submodule k K) (M : Submodule k V) :
    Sufficient β L M ↔ matrixImage β L ≤ M.dualAnnihilator := by
  rw [sufficient_iff_right, rightPolar_eq_coannihilator]
  constructor
  · intro h f hf
    exact (Submodule.mem_dualAnnihilator f).2 (fun y hy =>
      (Submodule.mem_dualCoannihilator y).1 (h hy) f hf)
  · intro h y hy
    exact (Submodule.mem_dualCoannihilator y).2 (fun f hf =>
      (Submodule.mem_dualAnnihilator f).1 (h hf) y hy)


theorem matrixImage_mono {L L' : Submodule k K} (h : L ≤ L') :
    matrixImage β L ≤ matrixImage β L' := by
  apply Submodule.span_mono
  rintro f ⟨x, hx, ℓ, rfl⟩
  exact ⟨x, h hx, ℓ, rfl⟩

theorem matrixImage_sup (L L' : Submodule k K) :
    matrixImage β (L ⊔ L') = matrixImage β L ⊔ matrixImage β L' := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨x, hx, ℓ, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.comp_add]
    apply Submodule.add_mem
    · exact (show matrixImage β L ≤ matrixImage β L ⊔ matrixImage β L' from le_sup_left) (scalarComponent_mem β L a ha ℓ)
    · exact (show matrixImage β L' ≤ matrixImage β L ⊔ matrixImage β L' from le_sup_right) (scalarComponent_mem β L' b hb ℓ)
  · exact sup_le (matrixImage_mono β le_sup_left) (matrixImage_mono β le_sup_right)

theorem matrixImage_inf_le (L L' : Submodule k K) :
    matrixImage β (L ⊓ L') ≤ matrixImage β L ⊓ matrixImage β L' :=
  le_inf (matrixImage_mono β inf_le_left) (matrixImage_mono β inf_le_right)

section finite

variable [FiniteDimensional k K] [FiniteDimensional k V]

def markCost (u v : ℕ) (L : Submodule k K) (M : Submodule k V) : ℕ :=
  u * (finrank k K - finrank k L) + v * (finrank k V - finrank k M)

def rankCost (u v : ℕ) (L : Submodule k K) : ℕ :=
  u * (finrank k K - finrank k L) + v * finrank k (matrixImage β L)

omit [FiniteDimensional k K] in
theorem rightPolar_codim (L : Submodule k K) :
    finrank k V - finrank k (rightPolar β L) = finrank k (matrixImage β L) := by
  rw [rightPolar_eq_coannihilator]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (matrixImage β L)
  omega

theorem markCost_polar (u v : ℕ) (L : Submodule k K) :
    markCost u v L (rightPolar β L) = rankCost β u v L := by
  rw [markCost, rankCost, rightPolar_codim]

theorem rankCost_le_markCost (u v : ℕ) (L : Submodule k K) (M : Submodule k V)
    (h : Sufficient β L M) : rankCost β u v L ≤ markCost u v L M := by
  rw [← markCost_polar]
  unfold markCost
  have hle := Submodule.finrank_mono ((sufficient_iff_right β L M).1 h)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left v (Nat.sub_le_sub_left hle _)) _

theorem rankCost_eq_markCost_iff (u v : ℕ) (hv : 0 < v)
    (L : Submodule k K) (M : Submodule k V) (h : Sufficient β L M) :
    rankCost β u v L = markCost u v L M ↔ M = rightPolar β L := by
  constructor
  · intro he
    rw [← markCost_polar] at he
    unfold markCost at he
    have hco := Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel he)
    apply Submodule.eq_of_le_of_finrank_le ((sufficient_iff_right β L M).1 h)
    have h1 := Submodule.finrank_le M
    have h2 := Submodule.finrank_le (rightPolar β L)
    omega
  · intro hm
    rw [hm, markCost_polar]

def IsRankMin (u v : ℕ) (L : Submodule k K) : Prop :=
  ∀ L' : Submodule k K, rankCost β u v L ≤ rankCost β u v L'

def IsRefinementMin (u v : ℕ) (L : Submodule k K) (M : Submodule k V) : Prop :=
  Sufficient β L M ∧ ∀ L' M', Sufficient β L' M' →
    markCost u v L M ≤ markCost u v L' M'

omit [FiniteDimensional k K] [FiniteDimensional k V] in
theorem exists_rankMin (u v : ℕ) :
    ∃ L : Submodule k K, IsRankMin β u v L := by
  classical
  have h : ∃ n : ℕ, ∃ L : Submodule k K, rankCost β u v L = n :=
    ⟨_, ⊥, rfl⟩
  obtain ⟨L, hL⟩ := Nat.find_spec h
  refine ⟨L, fun L' => ?_⟩
  rw [hL]
  exact Nat.find_min' h ⟨L', rfl⟩

theorem minimizer_iff (u v : ℕ) (hv : 0 < v)
    (L : Submodule k K) (M : Submodule k V) :
    IsRefinementMin β u v L M ↔ IsRankMin β u v L ∧ M = rightPolar β L := by
  constructor
  · rintro ⟨hS, hmin⟩
    have hp : Sufficient β L (rightPolar β L) :=
      (sufficient_iff_right β L _).2 le_rfl
    have h1 := hmin L (rightPolar β L) hp
    rw [markCost_polar] at h1
    have heq := le_antisymm (rankCost_le_markCost β u v L M hS) h1
    have hm := (rankCost_eq_markCost_iff β u v hv L M hS).1 heq
    refine ⟨fun L' => ?_, hm⟩
    have h' := hmin L' (rightPolar β L') ((sufficient_iff_right β L' _).2 le_rfl)
    simpa only [markCost_polar, ← heq] using h'
  · rintro ⟨hmin, rfl⟩
    refine ⟨(sufficient_iff_right β L _).2 le_rfl, ?_⟩
    intro L' M' h'
    rw [markCost_polar]
    exact le_trans (hmin L') (rankCost_le_markCost β u v L' M' h')

/-- Equality of exact optimum values, with an actually attaining refinement. -/
theorem exact_minimum_budget (u v : ℕ) (hv : 0 < v) :
    ∃ L : Submodule k K,
      IsLeast (Set.range (rankCost β u v)) (rankCost β u v L) ∧
      IsLeast {n : ℕ | ∃ L' : Submodule k K, ∃ M' : Submodule k V,
        Sufficient β L' M' ∧ markCost u v L' M' = n} (rankCost β u v L) ∧
      IsRefinementMin β u v L (rightPolar β L) := by
  obtain ⟨L, hL⟩ := exists_rankMin β u v
  refine ⟨L, ⟨⟨L, rfl⟩, ?_⟩, ⟨⟨L, rightPolar β L, ?_, markCost_polar β u v L⟩, ?_⟩,
    (minimizer_iff β u v hv L _).2 ⟨hL, rfl⟩⟩
  · rintro n ⟨L', rfl⟩
    exact hL L'
  · exact (sufficient_iff_right β L _).2 le_rfl
  · rintro n ⟨L', M', h', rfl⟩
    exact le_trans (hL L') (rankCost_le_markCost β u v L' M' h')


omit [FiniteDimensional k K] [FiniteDimensional k V] in
theorem rightPolar_antitone {L L' : Submodule k K} (h : L ≤ L') :
    rightPolar β L' ≤ rightPolar β L := by
  intro y hy
  apply (mem_rightPolar β L y).2
  intro x hx
  exact (mem_rightPolar β L' y).1 hy x (h hx)

theorem rankCost_submodular (u v : ℕ) (L L' : Submodule k K) :
    rankCost β u v (L ⊔ L') + rankCost β u v (L ⊓ L') ≤
    rankCost β u v L + rankCost β u v L' := by
  have hK := Submodule.finrank_sup_add_finrank_inf_eq L L'
  have hL := Submodule.finrank_le L
  have hL' := Submodule.finrank_le L'
  have hs := Submodule.finrank_le (L ⊔ L')
  have hi := Submodule.finrank_le (L ⊓ L')
  have hcodim :
      (finrank k K - finrank k ↥(L ⊔ L')) + (finrank k K - finrank k ↥(L ⊓ L')) =
      (finrank k K - finrank k L) + (finrank k K - finrank k L') := by omega
  have hI := Submodule.finrank_sup_add_finrank_inf_eq (matrixImage β L) (matrixImage β L')
  have hIl := Submodule.finrank_mono (matrixImage_inf_le β L L')
  have hR :
      finrank k (matrixImage β (L ⊔ L')) + finrank k (matrixImage β (L ⊓ L')) ≤
      finrank k (matrixImage β L) + finrank k (matrixImage β L') := by
    rw [matrixImage_sup]
    omega
  have hMul := Nat.add_le_add_left (Nat.mul_le_mul_left v hR)
    (u * ((finrank k K - finrank k L) + (finrank k K - finrank k L')))
  calc
    rankCost β u v (L ⊔ L') + rankCost β u v (L ⊓ L') =
        u * ((finrank k K - finrank k ↥(L ⊔ L')) + (finrank k K - finrank k ↥(L ⊓ L'))) +
        v * (finrank k (matrixImage β (L ⊔ L')) + finrank k (matrixImage β (L ⊓ L'))) := by
      simp only [rankCost, Nat.mul_add]
      omega
    _ ≤ u * ((finrank k K - finrank k L) + (finrank k K - finrank k L')) +
        v * (finrank k (matrixImage β L) + finrank k (matrixImage β L')) := by
      rw [hcodim]
      exact hMul
    _ = rankCost β u v L + rankCost β u v L' := by
      simp only [rankCost, Nat.mul_add]
      omega

theorem rankMin_closed_sup_inf (u v : ℕ) (L L' : Submodule k K)
    (hL : IsRankMin β u v L) (hL' : IsRankMin β u v L') :
    IsRankMin β u v (L ⊔ L') ∧ IsRankMin β u v (L ⊓ L') := by
  have hEq := le_antisymm (hL L') (hL' L)
  have hs := hL (L ⊔ L')
  have hi := hL (L ⊓ L')
  have hsm := rankCost_submodular β u v L L'
  have hsEq : rankCost β u v (L ⊔ L') = rankCost β u v L := by omega
  have hiEq : rankCost β u v (L ⊓ L') = rankCost β u v L := by omega
  exact ⟨fun T => hsEq ▸ hL T, fun T => hiEq ▸ hL T⟩

/-- The minimum rank-cost family has canonical bottom and top members. -/
theorem canonical_extreme_minimizers (u v : ℕ) :
    ∃ Lmin Lmax : Submodule k K,
      IsLeast {L | IsRankMin β u v L} Lmin ∧
      IsGreatest {L | IsRankMin β u v L} Lmax := by
  classical
  obtain ⟨L0, h0⟩ := exists_rankMin β u v
  have hLower : ∃ n : ℕ, ∃ L : Submodule k K,
      IsRankMin β u v L ∧ finrank k L = n := ⟨_, L0, h0, rfl⟩
  have hUpper : ∃ n : ℕ, ∃ L : Submodule k K,
      IsRankMin β u v L ∧ finrank k K - finrank k L = n := ⟨_, L0, h0, rfl⟩
  obtain ⟨Lmin, hmin, hfmin⟩ := Nat.find_spec hLower
  obtain ⟨Lmax, hmax, hfmax⟩ := Nat.find_spec hUpper
  refine ⟨Lmin, Lmax, ⟨hmin, ?_⟩, ⟨hmax, ?_⟩⟩
  · intro L hL
    have hmeet := (rankMin_closed_sup_inf β u v Lmin L hmin hL).2
    have hd : finrank k Lmin ≤ finrank k ↥(Lmin ⊓ L) := by
      rw [hfmin]
      exact Nat.find_min' hLower ⟨Lmin ⊓ L, hmeet, rfl⟩
    have heq : Lmin ⊓ L = Lmin := Submodule.eq_of_le_of_finrank_le inf_le_left hd
    rw [← heq]
    exact inf_le_right
  · intro L hL
    have hjoin := (rankMin_closed_sup_inf β u v Lmax L hmax hL).1
    have hd : finrank k K - finrank k Lmax ≤ finrank k K - finrank k ↥(Lmax ⊔ L) := by
      rw [hfmax]
      exact Nat.find_min' hUpper ⟨Lmax ⊔ L, hjoin, rfl⟩
    have h1 := Submodule.finrank_le Lmax
    have h2 := Submodule.finrank_le (Lmax ⊔ L)
    have heq : Lmax = Lmax ⊔ L := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    rw [heq]
    exact le_sup_right

def weightedShrink (u v : ℕ) (L : Submodule k K) : ℤ :=
  (u : ℤ) * (finrank k L : ℤ) - (v : ℤ) * (finrank k (matrixImage β L) : ℤ)

omit [FiniteDimensional k V] in
theorem weighted_shrink_identity (u v : ℕ) (L : Submodule k K) :
    (rankCost β u v L : ℤ) =
      (u : ℤ) * (finrank k K : ℤ) - weightedShrink β u v L := by
  simp only [rankCost, weightedShrink, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Submodule.finrank_le L)]
  ring

theorem rankMin_iff_maximum_shrink (u v : ℕ) (L : Submodule k K) :
    IsRankMin β u v L ↔ IsGreatest (Set.range (weightedShrink β u v)) (weightedShrink β u v L) := by
  constructor
  · intro h
    refine ⟨⟨L, rfl⟩, ?_⟩
    rintro z ⟨L', rfl⟩
    have hle : (rankCost β u v L : ℤ) ≤ (rankCost β u v L' : ℤ) := by
      exact_mod_cast h L'
    rw [weighted_shrink_identity, weighted_shrink_identity] at hle
    omega
  · rintro ⟨_, h⟩ L'
    have hs : weightedShrink β u v L' ≤ weightedShrink β u v L := h ⟨L', rfl⟩
    have hle : (rankCost β u v L : ℤ) ≤ (rankCost β u v L' : ℤ) := by
      rw [weighted_shrink_identity, weighted_shrink_identity]
      omega
    exact_mod_cast hle

theorem exact_minimum_shrink_formula (u v : ℕ) (hv : 0 < v) :
    ∃ L : Submodule k K,
      IsGreatest (Set.range (weightedShrink β u v)) (weightedShrink β u v L) ∧
      IsRefinementMin β u v L (rightPolar β L) ∧
      (markCost u v L (rightPolar β L) : ℤ) =
        (u : ℤ) * (finrank k K : ℤ) - weightedShrink β u v L := by
  obtain ⟨L, hL⟩ := exists_rankMin β u v
  refine ⟨L, (rankMin_iff_maximum_shrink β u v L).1 hL,
    (minimizer_iff β u v hv L _).2 ⟨hL, rfl⟩, ?_⟩
  rw [markCost_polar, weighted_shrink_identity]

end finite

end
end DemandPolar

namespace DemandGauge

noncomputable section
open Module

variable {k X Z : Type*} [Field k]
  [AddCommGroup X] [Module k X]
  [AddCommGroup Z] [Module k Z]

def Allowed (A K : Submodule k X) (D : X →ₗ[k] X) : Prop :=
  (∀ a ∈ A, D a = 0) ∧ (∀ x, D x ∈ K)

def Gauge (A K : Submodule k X) (g : X ≃ₗ[k] X) : Prop :=
  (∀ a ∈ A, g a = a) ∧ (∀ x, g x - x ∈ K)

def derivative (B : X →ₗ[k] X →ₗ[k] Z) :
    (X →ₗ[k] X) →ₗ[k] (X →ₗ[k] X →ₗ[k] Z) where
  toFun D := B.comp D + (B.flip.comp D).flip
  map_add' D E := by
    ext x y
    simp [LinearMap.comp_apply, LinearMap.flip_apply, map_add]
    abel
  map_smul' c D := by
    ext x y
    simp [LinearMap.comp_apply, LinearMap.flip_apply, map_smul]

theorem derivative_apply (B : X →ₗ[k] X →ₗ[k] Z)
    (D : X →ₗ[k] X) (x y : X) :
    derivative B D x y = B (D x) y + B x (D y) := rfl

def rankOne : X →ₗ[k] Dual k X →ₗ[k] (X →ₗ[k] X) :=
  (LinearMap.smulRightₗ (R := k) (M := X) (M₂ := X)).flip

theorem rankOne_apply (v : X) (l : Dual k X) (x : X) :
    rankOne v l x = l x • v := rfl

def obstruction (B : X →ₗ[k] X →ₗ[k] Z) :
    X →ₗ[k] Dual k X →ₗ[k] (X →ₗ[k] X →ₗ[k] Z) :=
  rankOne.compr₂ (derivative B)

theorem obstruction_apply (B : X →ₗ[k] X →ₗ[k] Z)
    (v : X) (l : Dual k X) (x y : X) :
    obstruction B v l x y = l x • B v y + l y • B x v := by
  change derivative B (rankOne v l) x y = _
  rw [derivative_apply, rankOne_apply, rankOne_apply]
  simp

theorem rankOne_allowed (A K : Submodule k X) (v : X) (hv : v ∈ K)
    (l : Dual k X) (hl : l ∈ A.dualAnnihilator) :
    Allowed A K (rankOne v l) := by
  constructor
  · intro a ha
    rw [rankOne_apply, (Submodule.mem_dualAnnihilator l).1 hl a ha, zero_smul]
  · intro x
    rw [rankOne_apply]
    exact K.smul_mem (l x) hv

theorem allowed_comp (A K : Submodule k X) (D E : X →ₗ[k] X)
    (hD : Allowed A K D) (hE : Allowed A K E) :
    Allowed A K (D.comp E) := by
  constructor
  · intro a ha
    simp [LinearMap.comp_apply, hE.1 a ha]
  · intro x
    exact hD.2 (E x)

theorem gauge_diff_allowed (A K : Submodule k X) (g : X ≃ₗ[k] X)
    (hg : Gauge A K g) :
    Allowed A K (g.toLinearMap - LinearMap.id) := by
  constructor
  · intro a ha
    change g a - a = 0
    exact sub_eq_zero.mpr (hg.1 a ha)
  · exact hg.2

theorem allowed_rankOne_span [FiniteDimensional k X] (A K : Submodule k X)
    (D : X →ₗ[k] X) (hD : Allowed A K D) :
    ∃ (v : Fin (finrank k K) → X) (l : Fin (finrank k K) → Dual k X),
      (∀ i, v i ∈ K) ∧ (∀ i, l i ∈ A.dualAnnihilator) ∧
      D = ∑ i, rankOne (v i) (l i) := by
  classical
  let b := Module.finBasis k K
  let D' : X →ₗ[k] K := D.codRestrict K hD.2
  let v : Fin (finrank k K) → X := fun i => b i
  let l : Fin (finrank k K) → Dual k X := fun i => (b.coord i).comp D'
  refine ⟨v, l, fun i => (b i).property, ?_, ?_⟩
  · intro i
    apply (Submodule.mem_dualAnnihilator (l i)).2
    intro a ha
    have h0 : D' a = 0 := Subtype.ext (hD.1 a ha)
    change b.coord i (D' a) = 0
    simp [h0]
  · ext x
    rw [LinearMap.sum_apply]
    simp only [rankOne_apply, v, l, LinearMap.comp_apply, Module.Basis.coord_apply]
    change (D' x : X) = ∑ i, (b.repr (D' x)) i • (b i : X)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, LinearMap.codRestrict_apply] using
      congrArg K.subtype (b.sum_repr (D' x)).symm

theorem sufficient_iff_all_derivatives [FiniteDimensional k X]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) :
    DemandPolar.Sufficient (obstruction B) K A.dualAnnihilator ↔
      ∀ D : X →ₗ[k] X, Allowed A K D → derivative B D = 0 := by
  constructor
  · intro h D hD
    obtain ⟨v, l, hv, hl, hd⟩ := allowed_rankOne_span A K D hD
    rw [hd, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    exact h (v i) (hv i) (l i) (hl i)
  · intro h v hv l hl
    exact h (rankOne v l) (rankOne_allowed A K v hv l hl)


def Invariant (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) : Prop :=
  ∀ g : X ≃ₗ[k] X, Gauge A K g → ∀ x y, B (g x) (g y) = B x y

theorem directional_eval_zero (B : X →ₗ[k] X →ₗ[k] Z)
    (D : X →ₗ[k] X) (h : derivative B D = 0) (x y : X) :
    B (D x) y + B x (D y) = 0 := by
  rw [← derivative_apply, h]
  rfl

theorem invariant_of_derivatives [CharZero k] (B : X →ₗ[k] X →ₗ[k] Z)
    (A K : Submodule k X)
    (h : ∀ D : X →ₗ[k] X, Allowed A K D → derivative B D = 0) :
    Invariant B A K := by
  intro g hg x y
  let D : X →ₗ[k] X := g.toLinearMap - LinearMap.id
  have hD : Allowed A K D := gauge_diff_allowed A K g hg
  have h0 := directional_eval_zero B D (h D hD)
  have hDD : Allowed A K (D.comp D) := allowed_comp A K D D hD hD
  have h00 := directional_eval_zero B (D.comp D) (h (D.comp D) hDD) x y
  change B (D (D x)) y + B x (D (D y)) = 0 at h00
  have hprod : B (D x) (D y) = 0 := by
    have htwo : B (D x) (D y) + B (D x) (D y) = 0 := calc
      _ = (B (D (D x)) y + B (D x) (D y)) +
          (B (D x) (D y) + B x (D (D y))) -
          (B (D (D x)) y + B x (D (D y))) := by abel
      _ = 0 := by rw [h0 (D x) y, h0 x (D y), h00]; simp
    have hs : (2 : k) • B (D x) (D y) = 0 := by simpa [two_smul] using htwo
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hgx : g x = x + D x := by
    change g x = x + (g x - x)
    abel
  have hgy : g y = y + D y := by
    change g y = y + (g y - y)
    abel
  rw [hgx, hgy]
  simp only [map_add, LinearMap.add_apply, hprod, add_zero]
  calc
    _ = B x y + (B (D x) y + B x (D y)) := by abel
    _ = B x y := by rw [h0 x y, add_zero]

def shearMap (t : k) (v : X) (l : Dual k X) : X →ₗ[k] X :=
  LinearMap.id + t • rankOne v l

theorem shearMap_apply (t : k) (v : X) (l : Dual k X) (x : X) :
    shearMap t v l x = x + (t * l x) • v := by
  simp only [shearMap, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    rankOne_apply, smul_smul]

theorem shearMap_injective (t : k) (v : X) (l : Dual k X)
    (ht : 1 + t * l v ≠ 0) : Function.Injective (shearMap t v l) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rw [shearMap_apply] at hx
  have h := congrArg (fun z : X => l z) hx
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at h
  have hmul : (1 + t * l v) * l x = 0 := by
    linear_combination h
  have hzx : l x = 0 := (mul_eq_zero.mp hmul).resolve_left ht
  simpa [hzx] using hx

def shear [FiniteDimensional k X] (t : k) (v : X) (l : Dual k X)
    (ht : 1 + t * l v ≠ 0) : X ≃ₗ[k] X :=
  LinearEquiv.ofBijective (shearMap t v l)
    ⟨shearMap_injective t v l ht, LinearMap.injective_iff_surjective.mp
       (shearMap_injective t v l ht)⟩

theorem shear_apply [FiniteDimensional k X] (t : k) (v : X) (l : Dual k X)
    (ht : 1 + t * l v ≠ 0) (x : X) :
    shear t v l ht x = x + (t * l x) • v := by
  change shearMap t v l x = _
  exact shearMap_apply t v l x

theorem shear_gauge [FiniteDimensional k X] (A K : Submodule k X)
    (t : k) (v : X) (hv : v ∈ K) (l : Dual k X) (hl : l ∈ A.dualAnnihilator)
    (ht : 1 + t * l v ≠ 0) : Gauge A K (shear t v l ht) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp [shear_apply, (Submodule.mem_dualAnnihilator l).1 hl a ha]
  · intro x
    rw [shear_apply, add_sub_cancel_left]
    exact K.smul_mem _ hv

theorem opposite_admissible_scalars [Infinite k] (c : k) :
    ∃ t : k, t ≠ 0 ∧ 1 + t * c ≠ 0 ∧ 1 + (-t) * c ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, c⁻¹, -c⁻¹} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  refine ⟨t, ht.1, ?_, ?_⟩
  · intro h
    have hc : c ≠ 0 := by intro hc; simp [hc] at h
    have htc : t * c = -1 := by linear_combination h
    have hte : t = -c⁻¹ := calc
      t = (t*c) * c⁻¹ := by field_simp
      _ = -c⁻¹ := by rw [htc]; ring
    exact ht.2.2 hte
  · intro h
    have hc : c ≠ 0 := by intro hc; simp [hc] at h
    have htc : t * c = 1 := by linear_combination -h
    have hte : t = c⁻¹ := calc
      t = (t*c) * c⁻¹ := by field_simp
      _ = c⁻¹ := by rw [htc, one_mul]
    exact ht.2.1 hte


theorem shear_pair_difference (B : X →ₗ[k] X →ₗ[k] Z)
    (t : k) (v : X) (l : Dual k X) (x y : X) :
    B (x + (t * l x) • v) (y + (t * l y) • v) -
      B (x + ((-t) * l x) • v) (y + ((-t) * l y) • v) =
    (2 * t) • obstruction B v l x y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, obstruction_apply]
  module

theorem sufficient_of_invariant [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X)
    (h : Invariant B A K) :
    DemandPolar.Sufficient (obstruction B) K A.dualAnnihilator := by
  intro v hv l hl
  obtain ⟨t, ht, hp, hn⟩ := opposite_admissible_scalars (l v)
  have hpos := h (shear t v l hp) (shear_gauge A K t v hv l hl hp)
  have hneg := h (shear (-t) v l hn) (shear_gauge A K (-t) v hv l hl hn)
  ext x y
  have h1 := hpos x y
  have h2 := hneg x y
  rw [shear_apply, shear_apply] at h1 h2
  have hs := shear_pair_difference B t v l x y
  rw [h1, h2, sub_self] at hs
  have hnonzero : (2 : k) * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hzero := (smul_eq_zero.mp hs.symm).resolve_left hnonzero
  exact hzero

theorem invariant_iff_bilinear_polar [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) :
    Invariant B A K ↔ DemandPolar.Sufficient (obstruction B) K A.dualAnnihilator := by
  constructor
  · exact sufficient_of_invariant B A K
  · intro h
    exact invariant_of_derivatives B A K ((sufficient_iff_all_derivatives B A K).1 h)

theorem refined_invariant_iff_polar [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (L : Submodule k X) (M : Submodule k (Dual k X)) :
    Invariant B M.dualCoannihilator L ↔ DemandPolar.Sufficient (obstruction B) L M := by
  rw [invariant_iff_bilinear_polar, Subspace.dualCoannihilator_dualAnnihilator_eq]


section Readings

variable {U C W : Type*}
  [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C]
  [AddCommGroup W] [Module k W]

def Admitted (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W) (φ : U ≃ₗ[k] X) : Prop :=
  (∀ c, φ (iU c) = iX c) ∧ ∀ u, pX (φ u) = pU u

theorem admitted_iff_relative_gauge
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ : U ≃ₗ[k] X) (h₀ : Admitted iU iX pU pX φ₀) :
    Admitted iU iX pU pX φ ↔
      Gauge (LinearMap.range iX) (LinearMap.ker pX) (φ₀.symm.trans φ) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      change φ (φ₀.symm (iX c)) = iX c
      calc
        _ = φ (φ₀.symm (φ₀ (iU c))) := by rw [h₀.1 c]
        _ = iX c := by rw [φ₀.symm_apply_apply, h.1 c]
    · intro x
      apply LinearMap.mem_ker.mpr
      change pX (φ (φ₀.symm x) - x) = 0
      rw [map_sub, h.2 (φ₀.symm x)]
      have hrew := h₀.2 (φ₀.symm x)
      rw [φ₀.apply_symm_apply] at hrew
      rw [← hrew, sub_self]
  · intro h
    refine ⟨?_, ?_⟩
    · intro c
      have hh := h.1 (iX c) (LinearMap.mem_range_self iX c)
      change φ (φ₀.symm (iX c)) = iX c at hh
      rw [← h₀.1 c, φ₀.symm_apply_apply] at hh
      rw [h₀.1 c] at hh
      exact hh
    · intro u
      have hh := LinearMap.mem_ker.mp (h.2 (φ₀ u))
      change pX (φ (φ₀.symm (φ₀ u)) - φ₀ u) = 0 at hh
      rw [φ₀.symm_apply_apply, map_sub] at hh
      exact (sub_eq_zero.mp hh).trans (h₀.2 u)

def LiteralAgreement (B : X →ₗ[k] X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) : Prop :=
  ∀ φ : U ≃ₗ[k] X, Admitted iU iX pU pX φ →
    ∀ x y : U, B (φ x) (φ y) = B (φ₀ x) (φ₀ y)

theorem literal_agreement_iff_invariant
    (B : X →ₗ[k] X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : Admitted iU iX pU pX φ₀) :
    LiteralAgreement B iU iX pU pX φ₀ ↔
      Invariant B (LinearMap.range iX) (LinearMap.ker pX) := by
  constructor
  · intro h g hg x y
    let φ := φ₀.trans g
    have hcomp : φ₀.symm.trans φ = g := by
      ext z
      simp [φ, LinearEquiv.trans_apply]
    have hφ : Admitted iU iX pU pX φ :=
      (admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).2 (hcomp ▸ hg)
    have hh := h φ hφ (φ₀.symm x) (φ₀.symm y)
    simpa [φ, LinearEquiv.trans_apply] using hh
  · intro h φ hφ x y
    have hg := (admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).1 hφ
    have hh := h (φ₀.symm.trans φ) hg (φ₀ x) (φ₀ y)
    simpa [LinearEquiv.trans_apply] using hh

theorem literal_agreement_iff_source_polar [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : Admitted iU iX pU pX φ₀) :
    LiteralAgreement B iU iX pU pX φ₀ ↔
      DemandPolar.Sufficient (obstruction B) (LinearMap.ker pX)
        (LinearMap.range iX).dualAnnihilator := by
  rw [literal_agreement_iff_invariant B iU iX pU pX φ₀ h₀,
    invariant_iff_bilinear_polar]

end Readings


section StructuralRefinement

def residualObstruction (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) :
    K →ₗ[k] A.dualAnnihilator →ₗ[k] (X →ₗ[k] X →ₗ[k] Z) :=
  LinearMap.mk₂ k (fun v l => obstruction B (v : X) (l : Dual k X))
    (by intros; simp [map_add, LinearMap.add_apply])
    (by intros; simp [map_smul, LinearMap.smul_apply])
    (by intros; simp)
    (by intros; simp)

theorem residualObstruction_apply (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X)
    (v : K) (l : A.dualAnnihilator) :
    residualObstruction B A K v l = obstruction B (v : X) (l : Dual k X) := rfl

def refinedAnchor (A : Submodule k X) (M : Submodule k A.dualAnnihilator) :
    Submodule k X :=
  (M.map A.dualAnnihilator.subtype).dualCoannihilator

def refinedKernel (K : Submodule k X) (L : Submodule k K) : Submodule k X :=
  L.map K.subtype

theorem anchor_le_refinement (A : Submodule k X) (M : Submodule k A.dualAnnihilator) :
    A ≤ refinedAnchor A M := by
  intro x hx
  apply (Submodule.mem_dualCoannihilator x).2
  intro l hl
  have hl' := Submodule.map_subtype_le A.dualAnnihilator M hl
  exact (Submodule.mem_dualAnnihilator l).1 hl' x hx

theorem kernel_refinement_le (K : Submodule k X) (L : Submodule k K) :
    refinedKernel K L ≤ K := Submodule.map_subtype_le K L

theorem residual_sufficient_iff_refined_invariance [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X)
    (L : Submodule k K) (M : Submodule k A.dualAnnihilator) :
    DemandPolar.Sufficient (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) L M ↔
      Invariant B (refinedAnchor A M) (refinedKernel K L) := by
  rw [refinedAnchor, refinedKernel, refined_invariant_iff_polar]
  constructor
  · intro h v hv l hl
    obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨l', hl', rfl⟩ := Submodule.mem_map.mp hl
    exact h v' hv' l' hl'
  · intro h v hv l hl
    exact h (v : X) (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
      (l : Dual k X) (Submodule.mem_map.mpr ⟨l, hl, rfl⟩)

theorem structural_refinement_bijection [FiniteDimensional k X]
    (A K A' K' : Submodule k X) (ha : A ≤ A') (hk : K' ≤ K) :
    ∃! p : Submodule k K × Submodule k A.dualAnnihilator,
      refinedAnchor A p.2 = A' ∧ refinedKernel K p.1 = K' := by
  let L := K'.comap K.subtype
  let M := A'.dualAnnihilator.comap A.dualAnnihilator.subtype
  have hL : L.map K.subtype = K' := by
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_subtype]
    exact hk
  have hM : M.map A.dualAnnihilator.subtype = A'.dualAnnihilator := by
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_subtype]
    exact Submodule.dualAnnihilator_anti ha
  have ha' : refinedAnchor A M = A' := by
    rw [refinedAnchor, hM, Subspace.dualAnnihilator_dualCoannihilator_eq]
  refine ⟨(L, M), ⟨ha', hL⟩, ?_⟩
  intro p hp
  apply Prod.ext
  · apply Submodule.map_injective_of_injective (Submodule.subtype_injective K)
    exact hp.2.trans hL.symm
  · apply Submodule.map_injective_of_injective (Submodule.subtype_injective A.dualAnnihilator)
    have heq := congrArg (fun S : Submodule k X => S.dualAnnihilator) hp.1
    rw [refinedAnchor, Subspace.dualCoannihilator_dualAnnihilator_eq] at heq
    exact heq.trans hM.symm

def nativeMarkCost (u v : ℕ) (A K A' K' : Submodule k X) : ℕ :=
  u * (finrank k K - finrank k K') + v * (finrank k A' - finrank k A)

theorem nativeMarkCost_eq_residual [FiniteDimensional k X]
    (u v : ℕ) (A K : Submodule k X)
    (L : Submodule k K) (M : Submodule k A.dualAnnihilator) :
    nativeMarkCost u v A K (refinedAnchor A M) (refinedKernel K L) =
      DemandPolar.markCost (K := ↥K) (V := ↥(A.dualAnnihilator)) u v L M := by
  have hL := (Submodule.equivMapOfInjective K.subtype (Submodule.subtype_injective K) L).finrank_eq
  have hM := (Submodule.equivMapOfInjective A.dualAnnihilator.subtype
      (Submodule.subtype_injective A.dualAnnihilator) M).finrank_eq
  have hA := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have hA' := Subspace.finrank_add_finrank_dualCoannihilator_eq (M.map A.dualAnnihilator.subtype)
  have hdim : finrank k (refinedAnchor A M) - finrank k A =
      finrank k A.dualAnnihilator - finrank k M := by
    unfold refinedAnchor
    omega
  unfold nativeMarkCost DemandPolar.markCost
  rw [refinedKernel, ← hL, hdim]



theorem native_minimal_of_residual_minimal [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) (u v : ℕ)
    (L : Submodule k K) (M : Submodule k A.dualAnnihilator)
    (hmin : DemandPolar.IsRefinementMin (K := ↥K) (V := ↥(A.dualAnnihilator))
        (residualObstruction B A K) u v L M) :
    ∀ A' K' : Submodule k X, A ≤ A' → K' ≤ K → Invariant B A' K' →
      nativeMarkCost u v A K (refinedAnchor A M) (refinedKernel K L) ≤
        nativeMarkCost u v A K A' K' := by
  intro A' K' ha hk hi
  obtain ⟨p, hp, _⟩ := structural_refinement_bijection A K A' K' ha hk
  have hS : DemandPolar.Sufficient (K := ↥K) (V := ↥(A.dualAnnihilator))
      (residualObstruction B A K) p.1 p.2 :=
    (residual_sufficient_iff_refined_invariance B A K p.1 p.2).2 (by
      rw [hp.1, hp.2]
      exact hi)
  have hcomp : nativeMarkCost u v A K A' K' =
      DemandPolar.markCost (K := ↥K) (V := ↥(A.dualAnnihilator)) u v p.1 p.2 := by
    have h := nativeMarkCost_eq_residual u v A K p.1 p.2
    rw [hp.1, hp.2] at h
    exact h
  calc
    _ = DemandPolar.markCost (K := ↥K) (V := ↥(A.dualAnnihilator)) u v L M :=
        nativeMarkCost_eq_residual u v A K L M
    _ ≤ DemandPolar.markCost (K := ↥K) (V := ↥(A.dualAnnihilator)) u v p.1 p.2 :=
        hmin.2 p.1 p.2 hS
    _ = _ := hcomp.symm


theorem exists_actual_residual_optimum [FiniteDimensional k X]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) (u v : ℕ) (hv : 0 < v) :
    ∃ (L : Submodule k K) (M : Submodule k A.dualAnnihilator),
      DemandPolar.IsRefinementMin (K := ↥K) (V := ↥(A.dualAnnihilator))
        (residualObstruction B A K) u v L M := by
  have h := DemandPolar.exact_minimum_budget (k := k) (K := ↥K)
    (V := ↥(A.dualAnnihilator)) (Z := X →ₗ[k] X →ₗ[k] Z) (residualObstruction B A K) u v hv
  obtain ⟨L, _, _, hmin⟩ := h
  exact ⟨L, _, hmin⟩

theorem native_optimum_rank_profile [FiniteDimensional k X]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) (u v : ℕ) (hv : 0 < v)
    (L : Submodule k K) (M : Submodule k A.dualAnnihilator)
    (hmin : DemandPolar.IsRefinementMin (K := ↥K) (V := ↥(A.dualAnnihilator))
        (residualObstruction B A K) u v L M) :
    DemandPolar.IsRankMin (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) u v L ∧
    M = DemandPolar.rightPolar (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) L ∧
    nativeMarkCost u v A K (refinedAnchor A M) (refinedKernel K L) =
      DemandPolar.rankCost (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) u v L := by
  have hchar := (DemandPolar.minimizer_iff (k := k) (K := ↥K)
    (V := ↥(A.dualAnnihilator)) (Z := X →ₗ[k] X →ₗ[k] Z)
    (residualObstruction B A K) u v hv L M).1 hmin
  refine ⟨hchar.1, hchar.2, ?_⟩
  have heq := (DemandPolar.rankCost_eq_markCost_iff (k := k) (K := ↥K)
    (V := ↥(A.dualAnnihilator)) (Z := X →ₗ[k] X →ₗ[k] Z)
    (residualObstruction B A K) u v hv L M hmin.1).2 hchar.2
  exact (nativeMarkCost_eq_residual u v A K L M).trans heq.symm

theorem exact_native_minimum_mark_budget [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (A K : Submodule k X) (u v : ℕ) (hv : 0 < v) :
    ∃ (L : Submodule k K) (M : Submodule k A.dualAnnihilator),
      M = DemandPolar.rightPolar (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) L ∧
      Invariant B (refinedAnchor A M) (refinedKernel K L) ∧
      DemandPolar.IsRankMin (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) u v L ∧
      nativeMarkCost u v A K (refinedAnchor A M) (refinedKernel K L) =
        DemandPolar.rankCost (K := ↥K) (V := ↥(A.dualAnnihilator)) (residualObstruction B A K) u v L ∧
      ∀ A' K' : Submodule k X, A ≤ A' → K' ≤ K → Invariant B A' K' →
        nativeMarkCost u v A K (refinedAnchor A M) (refinedKernel K L) ≤
          nativeMarkCost u v A K A' K' := by
  obtain ⟨L, M, hmin⟩ := exists_actual_residual_optimum B A K u v hv
  obtain ⟨hRank, hM, hcost⟩ := native_optimum_rank_profile B A K u v hv L M hmin
  have hi := (residual_sufficient_iff_refined_invariance B A K L M).1 hmin.1
  exact ⟨L, M, hM, hi, hRank, hcost, native_minimal_of_residual_minimal B A K u v L M hmin⟩

end StructuralRefinement


section RealizingDeclarations

variable {U C W : Type*}
  [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C]
  [AddCommGroup W] [Module k W]

def refinementSourceAnchor (φ₀ : U ≃ₗ[k] X) (A' : Submodule k X) : A' →ₗ[k] U :=
  φ₀.symm.toLinearMap.comp A'.subtype

def refinementSourceReadout (φ₀ : U ≃ₗ[k] X) (K' : Submodule k X) :
    U →ₗ[k] (X ⧸ K') :=
  K'.mkQ.comp φ₀.toLinearMap

theorem canonical_refinement_consistent (φ₀ : U ≃ₗ[k] X) (A' K' : Submodule k X) :
    Admitted (refinementSourceAnchor φ₀ A') A'.subtype
      (refinementSourceReadout φ₀ K') K'.mkQ φ₀ := by
  constructor
  · intro a
    change φ₀ (φ₀.symm (a : X)) = a
    simp
  · intro x
    rfl

theorem canonical_refinement_agreement_iff (B : X →ₗ[k] X →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A' K' : Submodule k X) :
    LiteralAgreement B (refinementSourceAnchor φ₀ A') A'.subtype
      (refinementSourceReadout φ₀ K') K'.mkQ φ₀ ↔ Invariant B A' K' := by
  rw [literal_agreement_iff_invariant B (refinementSourceAnchor φ₀ A') A'.subtype
    (refinementSourceReadout φ₀ K') K'.mkQ φ₀ (canonical_refinement_consistent φ₀ A' K'),
    Submodule.range_subtype, Submodule.ker_mkQ]

theorem chosen_refinement_implies_old_reading
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ : U ≃ₗ[k] X) (h₀ : Admitted iU iX pU pX φ₀)
    (A' K' : Submodule k X) (ha : LinearMap.range iX ≤ A') (hk : K' ≤ LinearMap.ker pX)
    (h : Admitted (refinementSourceAnchor φ₀ A') A'.subtype
      (refinementSourceReadout φ₀ K') K'.mkQ φ) :
    Admitted iU iX pU pX φ := by
  apply (admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).2
  have hg := (admitted_iff_relative_gauge
    (refinementSourceAnchor φ₀ A') A'.subtype (refinementSourceReadout φ₀ K')
    K'.mkQ φ₀ φ (canonical_refinement_consistent φ₀ A' K')).1 h
  rw [Submodule.range_subtype, Submodule.ker_mkQ] at hg
  exact ⟨fun x hx => hg.1 x (ha hx), fun x => hk (hg.2 x)⟩

theorem chosen_refinement_polar_exact [FiniteDimensional k X] [CharZero k]
    (B : X →ₗ[k] X →ₗ[k] Z) (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X)
    (L : Submodule k K) (M : Submodule k A.dualAnnihilator) :
    LiteralAgreement B (refinementSourceAnchor φ₀ (refinedAnchor A M))
      (refinedAnchor A M).subtype (refinementSourceReadout φ₀ (refinedKernel K L))
      (refinedKernel K L).mkQ φ₀ ↔
    DemandPolar.Sufficient (K := ↥K) (V := ↥(A.dualAnnihilator))
      (residualObstruction B A K) L M := by
  rw [canonical_refinement_agreement_iff]
  exact (residual_sufficient_iff_refined_invariance B A K L M).symm

end RealizingDeclarations

end
end DemandGauge


namespace NativeDiagonal

variable {k ι : Type*} [Field k]

def Agreement (B : Subalgebra k (ι → k)) (i j : ι) : Prop :=
  ∀ b : ι → k, b ∈ B → b i = b j

theorem agreement_refl (B : Subalgebra k (ι → k)) (i : ι) :
    Agreement B i i := by
  intro b hb
  rfl

theorem agreement_symm (B : Subalgebra k (ι → k)) {i j : ι}
    (h : Agreement B i j) : Agreement B j i := by
  intro b hb
  exact (h b hb).symm

theorem agreement_trans (B : Subalgebra k (ι → k)) {i j m : ι}
    (h : Agreement B i j) (h' : Agreement B j m) : Agreement B i m := by
  intro b hb
  exact (h b hb).trans (h' b hb)

noncomputable def indicator (S : Set ι) : ι → k := by
  classical
  exact fun j => if j ∈ S then 1 else 0

section FiniteLabels
variable [Fintype ι]

theorem class_indicator_mem (B : Subalgebra k (ι → k)) (i : ι) :
    indicator (k := k) {j | Agreement B i j} ∈ B := by
  classical
  have hc : ∀ s : Finset ι, ∃ g : ι → k, g ∈ B ∧ g i = 1 ∧
      ∀ j ∈ s, ¬ Agreement B i j → g j = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, B.one_mem, rfl, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨g, hg, hgi, hgs⟩ := ih
      by_cases hr : Agreement B i j
      · refine ⟨g, hg, hgi, ?_⟩
        intro l hl hnl
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact (hnl hr).elim
        · exact hgs l hl' hnl
      · unfold Agreement at hr
        push Not at hr
        obtain ⟨b, hb, hbij⟩ := hr
        let h : ι → k := (b i - b j)⁻¹ • (b - algebraMap k (ι → k) (b j))
        have hh : h ∈ B := B.smul_mem (B.sub_mem hb (B.algebraMap_mem (b j))) _
        have hhi : h i = 1 := by
          simp [h, sub_ne_zero.mpr hbij]
        have hhj : h j = 0 := by
          simp [h]
        refine ⟨g * h, B.mul_mem hg hh, ?_, ?_⟩
        · simp [Pi.mul_apply, hgi, hhi]
        · intro l hl hnl
          rcases Finset.mem_insert.mp hl with rfl | hl'
          · simp [Pi.mul_apply, hhj]
          · simp [Pi.mul_apply, hgs l hl' hnl]
  obtain ⟨g, hg, hgi, hgs⟩ := hc Finset.univ
  have heq : g = indicator (k := k) {j | Agreement B i j} := by
    funext j
    by_cases hr : Agreement B i j
    · have hgj : g j = 1 := (hr g hg).symm.trans hgi
      simp [indicator, hr, hgj]
    · have hgj := hgs j (Finset.mem_univ j) hr
      simp [indicator, hr, hgj]
  simpa [← heq] using hg


/-- The algebra is exactly the functions constant on observational classes. -/
theorem mem_iff_class_constant (B : Subalgebra k (ι → k)) (f : ι → k) :
    f ∈ B ↔ ∀ i j, Agreement B i j → f i = f j := by
  classical
  constructor
  · intro hf i j hij
    exact hij f hf
  · intro hf
    have hc : ∀ s : Finset ι, ∃ g : ι → k, g ∈ B ∧ ∀ j ∈ s, g j = f j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨0, B.zero_mem, by simp⟩
      | @insert i s hi ih =>
        obtain ⟨g, hg, hgs⟩ := ih
        let h := indicator (k := k) {j | Agreement B i j}
        have hh : h ∈ B := class_indicator_mem B i
        refine ⟨g + (f i - g i) • h, B.add_mem hg (B.smul_mem hh _), ?_⟩
        intro j hj
        change g j + (f i - g i) * h j = f j
        by_cases hr : Agreement B i j
        · have hgj : g j = g i := (hr g hg).symm
          have hfj : f j = f i := (hf i j hr).symm
          simp [h, indicator, hr, hgj, hfj]
        · have hjs : j ∈ s := by
            rcases Finset.mem_insert.mp hj with rfl | hm
            · exact (hr (agreement_refl B j)).elim
            · exact hm
          simp [h, indicator, hr, hgs j hjs]
    obtain ⟨g, hg, hgs⟩ := hc Finset.univ
    have heq : g = f := funext (fun j => hgs j (Finset.mem_univ j))
    simpa [← heq] using hg

/-- Literal group indicator membership is exactly saturation by the agreement classes. -/
theorem indicator_mem_iff_saturated (B : Subalgebra k (ι → k)) (S : Set ι) :
    indicator (k := k) S ∈ B ↔
      ∀ i j, Agreement B i j → (i ∈ S ↔ j ∈ S) := by
  classical
  rw [mem_iff_class_constant]
  constructor
  · intro h i j hij
    have heq := h i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [indicator]
  · intro h i j hij
    have heq := h i j hij
    simp [indicator, heq]

/-- An equivalence partition is admissible iff it coarsens agreement. -/
theorem admissible_partition_iff_coarser (B : Subalgebra k (ι → k)) (P : Setoid ι) :
    (∀ i, indicator (k := k) {j | P.r i j} ∈ B) ↔
      ∀ i j, Agreement B i j → P.r i j := by
  classical
  constructor
  · intro hp i j hij
    have h := (indicator_mem_iff_saturated B {x | P.r i x}).mp (hp i)
    exact (h i j hij).mp (P.refl i)
  · intro hp i
    apply (indicator_mem_iff_saturated B _).mpr
    intro x y hxy
    have h := hp x y hxy
    change P.r i x ↔ P.r i y
    exact ⟨fun hix => P.trans hix h, fun hiy => P.trans hiy (P.symm h)⟩

def agreementSetoid (B : Subalgebra k (ι → k)) : Setoid ι where
  r := Agreement B
  iseqv := ⟨agreement_refl B, agreement_symm B, agreement_trans B⟩

/-- Agreement is the unique finest admissible equivalence partition. -/
theorem principal_admissible_partition (B : Subalgebra k (ι → k)) :
    (∀ i, indicator (k := k) {j | (agreementSetoid B).r i j} ∈ B) ∧
    ∀ P : Setoid ι,
      (∀ i, indicator (k := k) {j | P.r i j} ∈ B) →
      ∀ i j, (agreementSetoid B).r i j → P.r i j := by
  constructor
  · exact class_indicator_mem B
  · intro P hp
    exact (admissible_partition_iff_coarser B P).mp hp


/-- No other admissible equivalence partition can also be strictly finest. -/
theorem unique_finest_partition (B : Subalgebra k (ι → k)) (P : Setoid ι)
    (hadm : ∀ i, indicator (k := k) {j | P.r i j} ∈ B)
    (hfin : ∀ Q : Setoid ι, (∀ i, indicator (k := k) {j | Q.r i j} ∈ B) →
      ∀ i j, P.r i j → Q.r i j) :
    P = agreementSetoid B := by
  apply Setoid.ext
  intro i j
  constructor
  · exact hfin (agreementSetoid B) (principal_admissible_partition B).1 i j
  · exact (admissible_partition_iff_coarser B P).mp hadm i j


end FiniteLabels

/-- The algebra as a vector space is the function space on its actual agreement classes. -/
noncomputable def blockFunctionEquiv [Fintype ι] (B : Subalgebra k (ι → k)) :
    B ≃ₗ[k] (Quotient (agreementSetoid B) → k) where
  toFun b := Quotient.lift (fun i => (b : ι → k) i)
    (fun i j h => h b b.property)
  invFun g := ⟨fun i => g (Quotient.mk _ i), (mem_iff_class_constant B _).mpr
    (fun _ _ h => congrArg g (Quotient.sound h))⟩
  left_inv := by
    intro b
    apply Subtype.ext
    rfl
  right_inv := by
    intro g
    funext q
    induction q using Quotient.ind
    rfl
  map_add' := by
    intro b c
    funext q
    induction q using Quotient.ind
    rfl
  map_smul' := by
    intro a b
    funext q
    induction q using Quotient.ind
    rfl

variable [Fintype ι]

/-- The dimension of the algebra is exactly the number of agreement classes. -/
theorem finrank_eq_class_count (B : Subalgebra k (ι → k))
    [Fintype (Quotient (agreementSetoid B))] :
    Module.finrank k B = Fintype.card (Quotient (agreementSetoid B)) := by
  rw [(blockFunctionEquiv B).finrank_eq]
  simp


theorem blockFunctionEquiv_apply (B : Subalgebra k (ι → k)) (b : B) (i : ι) :
    blockFunctionEquiv B b (Quotient.mk _ i) = (b : ι → k) i := by
  rfl

theorem blockFunctionEquiv_symm_apply (B : Subalgebra k (ι → k))
    (g : Quotient (agreementSetoid B) → k) (i : ι) :
    ((blockFunctionEquiv B).symm g : ι → k) i = g (Quotient.mk _ i) := by
  rfl

/-- If an independently derived linear relation map has this subalgebra as kernel,
its image rank is exactly the number of labels minus the number of classes. -/
theorem range_rank_add_class_count (B : Subalgebra k (ι → k))
    {W : Type*} [AddCommGroup W] [Module k W]
    (d : (ι → k) →ₗ[k] W) (h : LinearMap.ker d = B.toSubmodule)
    [Fintype (Quotient (agreementSetoid B))] :
    Module.finrank k (LinearMap.range d) +
      Fintype.card (Quotient (agreementSetoid B)) = Fintype.card ι := by
  have hd := LinearMap.finrank_range_add_finrank_ker d
  rw [h] at hd
  change Module.finrank k (LinearMap.range d) + Module.finrank k B =
    Module.finrank k (ι → k) at hd
  rw [finrank_eq_class_count B] at hd
  simpa using hd


theorem finrank_eq_natCard_class_count (B : Subalgebra k (ι → k)) :
    Module.finrank k B = Nat.card (Quotient (agreementSetoid B)) := by
  classical
  let _ : Fintype (Quotient (agreementSetoid B)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact finrank_eq_class_count B

theorem range_rank_eq_labels_sub_classes (B : Subalgebra k (ι → k))
    {W : Type*} [AddCommGroup W] [Module k W]
    (d : (ι → k) →ₗ[k] W) (h : LinearMap.ker d = B.toSubmodule) :
    Module.finrank k (LinearMap.range d) =
      Fintype.card ι - Nat.card (Quotient (agreementSetoid B)) := by
  classical
  let _ : Fintype (Quotient (agreementSetoid B)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hd := range_rank_add_class_count B d h
  omega

end NativeDiagonal

namespace NativeIdempotents

open scoped BigOperators
open NativeDiagonal
variable {k ι E : Type*} [fk : Field k] [Fintype ι] [Ring E] [ak : Algebra k E]
variable (e : ι → E)
variable (he : ∀ i, e i * e i = e i)
variable (ho : ∀ i j, i ≠ j → e i * e j = 0)
variable (hu : ∑ i, e i = 1)

/-- The literal coefficient-sum algebra map associated with a complete orthogonal family. -/
noncomputable def coefficientMap : (ι → k) →ₐ[k] E where
  toFun f := ∑ i, f i • e i
  map_zero' := by simp
  map_one' := by simpa using hu
  map_add' f g := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    classical
    change ∑ i, (f i * g i) • e i =
      (∑ i, f i • e i) * (∑ j, g j • e j)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, he i]
    · intro j hj hij
      rw [smul_mul_smul_comm, ho i j hij.symm, smul_zero]
    · intro h
      exact (h hi).elim
  commutes' a := by
    change ∑ i, a • e i = algebraMap k E a
    rw [← Finset.smul_sum, hu, Algebra.smul_def, mul_one]

theorem coefficientMap_apply (f : ι → k) :
    coefficientMap e he ho hu f = ∑ i, f i • e i := by
  rfl


theorem coefficientMap_mul_label (f : ι → k) (i : ι) :
    coefficientMap e he ho hu f * e i = f i • e i := by
  classical
  rw [coefficientMap_apply, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, he i]
  · intro j hj hji
    rw [smul_mul_assoc, ho j i hji, smul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Nonzero actual labels make the coefficient-sum map injective. -/
theorem coefficientMap_injective (hn : ∀ i, e i ≠ 0) :
    Function.Injective (coefficientMap (k := k) e he ho hu) := by
  intro f g h
  funext i
  have h' := congrArg (fun x : E => x * e i) h
  rw [coefficientMap_mul_label, coefficientMap_mul_label] at h'
  exact (smul_left_injective k (hn i)) h'

/-- The actual sum of the labeled idempotents in a subset. -/
noncomputable def groupedSum (S : Set ι) : E := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), e i

theorem coefficientMap_indicator (S : Set ι) :
    coefficientMap e he ho hu (indicator (k := k) S) = groupedSum e S := by
  classical
  rw [coefficientMap_apply, groupedSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i ∈ S <;> simp [indicator, h]

include fk ak he ho hu in
theorem groupedSum_idempotent (S : Set ι) :
    groupedSum e S * groupedSum e S = groupedSum e S := by
  classical
  rw [← coefficientMap_indicator (k := k) e he ho hu]
  rw [← map_mul]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [indicator, hi]

include fk ak he ho hu in
theorem groupedSum_orthogonal (S T : Set ι) (hst : Disjoint S T) :
    groupedSum e S * groupedSum e T = 0 := by
  classical
  rw [← coefficientMap_indicator (k := k) e he ho hu S, ← coefficientMap_indicator (k := k) e he ho hu T, ← map_mul, ← map_zero (coefficientMap (k := k) e he ho hu)]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · have ht : i ∉ T := fun ht => Set.disjoint_left.mp hst hi ht
    simp [indicator, hi, ht]
  · simp [indicator, hi]

variable {H : Type*} [Ring H] [Algebra k H]

/-- Coefficients whose actual literal diagonal sum lies in the admissible image. -/
noncomputable def liftableCoefficients (r : H →ₐ[k] E) (A : Subalgebra k H) :
    Subalgebra k (ι → k) :=
  (A.map r).comap (coefficientMap e he ho hu)

theorem coefficient_lift_iff (r : H →ₐ[k] E) (A : Subalgebra k H) (f : ι → k) :
    (∃ x ∈ A, r x = ∑ i, f i • e i) ↔
    f ∈ liftableCoefficients e he ho hu r A := by
  rw [liftableCoefficients, Subalgebra.mem_comap, Subalgebra.mem_map, coefficientMap_apply]

theorem literal_coefficient_lift_iff_agreement (r : H →ₐ[k] E) (A : Subalgebra k H)
    (f : ι → k) :
    (∃ x ∈ A, r x = ∑ i, f i • e i) ↔
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → f i = f j := by
  rw [coefficient_lift_iff, mem_iff_class_constant]

/-- Exact membership of the actual grouped idempotent in the admissible image. -/
theorem grouped_lift_iff_saturated (r : H →ₐ[k] E) (A : Subalgebra k H) (S : Set ι) :
    (∃ x ∈ A, r x = groupedSum e S) ↔
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → (i ∈ S ↔ j ∈ S) := by
  rw [← coefficientMap_indicator (k := k) e he ho hu, coefficientMap_apply, coefficient_lift_iff,
      indicator_mem_iff_saturated]

/-- The grouped projection is in the actual image iff its subset is saturated. -/
theorem grouped_mem_image_iff_saturated (r : H →ₐ[k] E) (A : Subalgebra k H) (S : Set ι) :
    groupedSum e S ∈ A.map r ↔
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → (i ∈ S ↔ j ∈ S) := by
  rw [Subalgebra.mem_map, grouped_lift_iff_saturated]

theorem partition_lift_iff_coarsens (r : H →ₐ[k] E) (A : Subalgebra k H) (P : Setoid ι) :
    (∀ i, ∃ x ∈ A, r x = groupedSum e {j | P.r i j}) ↔
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → P.r i j := by
  have h : (∀ i, ∃ x ∈ A, r x = groupedSum e {j | P.r i j}) ↔
      (∀ i, indicator (k := k) {j | P.r i j} ∈ liftableCoefficients e he ho hu r A) := by
    constructor <;> intro hh i
    · apply (coefficient_lift_iff e he ho hu r A _).mp
      rw [← coefficientMap_apply e he ho hu, coefficientMap_indicator]
      exact hh i
    · have h' := (coefficient_lift_iff e he ho hu r A _).mpr (hh i)
      rw [← coefficientMap_apply e he ho hu, coefficientMap_indicator] at h'
      exact h'
  rw [h, admissible_partition_iff_coarser]


/-- Lift a single idempotent through a specified square-zero kernel, inside the
actual admissible high-law subalgebra. This proves literal element lifting,
not arbitrary simultaneous lifting by itself. -/
theorem square_zero_idempotent_lift (r : H →ₐ[k] E) (A : Subalgebra k H)
    (hsq : ∀ z : H, r z = 0 → z * z = 0) (a : E) (hai : a * a = a)
    (ha : ∃ x ∈ A, r x = a) :
    ∃ y ∈ A, r y = a ∧ y * y = y := by
  obtain ⟨x, hx, hr⟩ := ha
  let d := x * x - x
  have hd : d ∈ A := A.sub_mem (A.mul_mem hx hx) hx
  have hrd : r d = 0 := by
    simp [d, hr, hai]
  have hdd : d * d = 0 := hsq d hrd
  let y := x + (1 - (x+x)) * d
  refine ⟨y, A.add_mem hx (A.mul_mem (A.sub_mem A.one_mem (A.add_mem hx hx)) hd), ?_, ?_⟩
  · simp [y, hr, hrd]
  · have hpoly : y * y - y = (4 * d - 3) * (d * d) := by
      dsimp [y, d]
      noncomm_ring
    rw [hdd, mul_zero] at hpoly
    exact sub_eq_zero.mp hpoly

/-- The grouped idempotent itself, not only some element with the same
image, has an admissible idempotent lift in the square-zero case. -/
theorem grouped_idempotent_lift_iff_saturated (r : H →ₐ[k] E) (A : Subalgebra k H)
    (hsq : ∀ z : H, r z = 0 → z * z = 0) (S : Set ι) :
    (∃ x ∈ A, r x = groupedSum e S ∧ x * x = x) ↔
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → (i ∈ S ↔ j ∈ S) := by
  rw [← grouped_lift_iff_saturated]
  constructor
  · rintro ⟨x, hx, hxr, hxi⟩
    exact ⟨x, hx, hxr⟩
  · exact square_zero_idempotent_lift r A hsq _ (groupedSum_idempotent (k := k) e he ho hu S)

/-- The admissible image gives the uniquely finest partition at individual
grouped-projector membership grade. -/
theorem principal_image_partition (r : H →ₐ[k] E) (A : Subalgebra k H) :
    (∀ i, ∃ x ∈ A, r x =
      groupedSum e {j | Agreement (liftableCoefficients e he ho hu r A) i j}) ∧
    ∀ P : Setoid ι, (∀ i, ∃ x ∈ A, r x = groupedSum e {j | P.r i j}) →
      ∀ i j, Agreement (liftableCoefficients e he ho hu r A) i j → P.r i j := by
  constructor
  · exact (partition_lift_iff_coarsens e he ho hu r A
      (agreementSetoid (liftableCoefficients e he ho hu r A))).mpr (fun _ _ h => h)
  · intro P hp
    exact (partition_lift_iff_coarsens e he ho hu r A P).mp hp


/-- Square-zero repair within an actual specified idempotent corner. -/
theorem square_zero_corner_lift (r : H →ₐ[k] E) (A : Subalgebra k H)
    (hsq : ∀ z : H, r z = 0 → z * z = 0) (q : H) (hqA : q ∈ A)
    (hqi : q * q = q) (a : E) (hai : a * a = a)
    (hqla : r q * a = a) (hqra : a * r q = a)
    (ha : ∃ x ∈ A, r x = a) :
    ∃ y ∈ A, r y = a ∧ y * y = y ∧ q * y = y ∧ y * q = y := by
  obtain ⟨x,hx,hxr⟩ := ha
  let w := q * x * q
  have hw : w ∈ A := A.mul_mem (A.mul_mem hqA hx) hqA
  have hrw : r w = a := by simp [w, hxr, hqla, hqra]
  have hqw : q * w = w := by
    dsimp [w]
    calc
      q * (q * x * q) = (q*q)*x*q := by noncomm_ring
      _ = q*x*q := by rw [hqi]
  have hwq : w * q = w := by
    dsimp [w]
    calc
      q*x*q*q = q*x*(q*q) := by noncomm_ring
      _ = q*x*q := by rw [hqi]
  let d := w*w-w
  have hd : d ∈ A := A.sub_mem (A.mul_mem hw hw) hw
  have hrd : r d = 0 := by simp [d, hrw, hai]
  have hdd : d*d = 0 := hsq d hrd
  have hqd : q*d=d := by
    dsimp [d]
    rw [mul_sub, ← mul_assoc, hqw]
  have hdq : d*q=d := by
    dsimp [d]
    rw [sub_mul, mul_assoc, hwq]
  let y := w + (1-(w+w))*d
  refine ⟨y, A.add_mem hw (A.mul_mem (A.sub_mem A.one_mem (A.add_mem hw hw)) hd), ?_, ?_, ?_, ?_⟩
  · simp [y, hrw, hrd]
  · have hpoly : y*y-y = (4*d-3)*(d*d) := by
      dsimp [y,d]
      noncomm_ring
    rw [hdd, mul_zero] at hpoly
    exact sub_eq_zero.mp hpoly
  · calc
      q*y = q*w + q*d - (q*w+q*w)*d := by dsimp [y]; noncomm_ring
      _ = w+d-(w+w)*d := by rw [hqw,hqd]
      _ = y := by dsimp [y]; noncomm_ring
  · calc
      y*q = w*q + d*q - (w+w)*(d*q) := by dsimp [y]; noncomm_ring
      _ = w+d-(w+w)*d := by rw [hwq,hdq]
      _ = y := by dsimp [y]; noncomm_ring


section SumLaws
variable {R : Type*} [Ring R] (f : ι → R) (s : Finset ι)
variable (hi : ∀ i ∈ s, f i * f i = f i)
variable (ho' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0)

omit [Fintype ι] in
include hi ho' in
theorem partial_sum_mul_member (i : ι) (his : i ∈ s) :
    (∑ j ∈ s, f j) * f i = f i := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · exact hi i his
  · intro j hjs hji
    exact ho' j hjs i his hji
  · intro h
    exact (h his).elim

omit [Fintype ι] in
include hi ho' in
theorem member_mul_partial_sum (i : ι) (his : i ∈ s) :
    f i * (∑ j ∈ s, f j) = f i := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact hi i his
  · intro j hjs hji
    exact ho' i his j hjs hji.symm
  · intro h
    exact (h his).elim

omit [Fintype ι] in
include hi ho' in
theorem partial_sum_idempotent :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i his
  exact partial_sum_mul_member f s hi ho' i his

end SumLaws

include he ho hu in
/-- Complete finite systems lift simultaneously across a square-zero kernel,
provided that each specified actual lower label occurs in the admissible image. -/
theorem square_zero_complete_system_lift (r : H →ₐ[k] E) (A : Subalgebra k H)
    (hsq : ∀ z : H, r z = 0 → z * z = 0) (hmem : ∀ i, ∃ x ∈ A, r x = e i) :
    ∃ x : ι → H,
      (∀ i, x i ∈ A ∧ r (x i) = e i ∧ x i * x i = x i) ∧
      (∀ i j, i ≠ j → x i * x j = 0) ∧
      ∑ i, x i = 1 := by
  classical
  have hpartial : ∀ s : Finset ι, ∃ x : ι → H,
      (∀ i ∈ s, x i ∈ A ∧ r (x i) = e i ∧ x i * x i = x i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i * x j = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨x,hx,hxo⟩ := ih
      let p := ∑ i ∈ s, x i
      have hpA : p ∈ A := A.sum_mem (fun i hi => (hx i hi).1)
      have hpi : p*p=p := partial_sum_idempotent x s (fun i hi => (hx i hi).2.2) hxo
      let q := 1 - p
      have hqA : q ∈ A := A.sub_mem A.one_mem hpA
      have hqi : q*q=q := by
        calc
          q*q = 1 - p - p + p*p := by dsimp [q]; noncomm_ring
          _ = q := by rw [hpi]; dsimp [q]; noncomm_ring
      have hqr : r q = 1 - ∑ i ∈ s, e i := by
        dsimp [q,p]
        rw [map_sub,map_one,map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        exact (hx i hi).2.1
      have hqleft : r q * e a = e a := by
        rw [hqr, sub_mul, one_mul, Finset.sum_mul]
        have hz : ∑ i ∈ s, e i * e a = 0 := Finset.sum_eq_zero (fun i hi => ho i a (fun h => ha (h ▸ hi)))
        rw [hz,sub_zero]
      have hqright : e a * r q = e a := by
        rw [hqr, mul_sub, mul_one, Finset.mul_sum]
        have hz : ∑ i ∈ s, e a * e i = 0 := Finset.sum_eq_zero
          (fun i hi => ho a i (fun h => ha (h.symm ▸ hi)))
        rw [hz,sub_zero]
      obtain ⟨y,hyA,hyr,hyi,hqy,hyq⟩ :=
        square_zero_corner_lift r A hsq q hqA hqi (e a) (he a) hqleft hqright (hmem a)
      have hxq : ∀ i ∈ s, x i * q = 0 := by
        intro i hi
        dsimp [q]
        rw [mul_sub, mul_one, member_mul_partial_sum x s (fun j hj => (hx j hj).2.2) hxo i hi]
        exact sub_self _
      have hqx : ∀ i ∈ s, q * x i = 0 := by
        intro i hi
        dsimp [q]
        rw [sub_mul, one_mul, partial_sum_mul_member x s (fun j hj => (hx j hj).2.2) hxo i hi]
        exact sub_self _
      refine ⟨Function.update x a y, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using And.intro hyA (And.intro hyr hyi)
        · have hia : i ≠ a := fun h => ha (h ▸ hi')
          simpa [Function.update_of_ne hia] using hx i hi'
      · intro i his j hjs hij
        rcases Finset.mem_insert.mp his with rfl | hi
        · have hja : j ≠ i := hij.symm
          have hjs' : j ∈ s := by
            rcases Finset.mem_insert.mp hjs with h | h
            · exact (hja h).elim
            · exact h
          simp only [Function.update_self, Function.update_of_ne hja]
          calc
            y * x j = (y*q) * x j := by rw [hyq]
            _ = y * (q*x j) := mul_assoc _ _ _
            _ = 0 := by rw [hqx j hjs', mul_zero]
        · rcases Finset.mem_insert.mp hjs with rfl | hj
          · simp only [Function.update_of_ne hij, Function.update_self]
            calc
              x i * y = x i * (q*y) := by rw [hqy]
              _ = (x i*q) * y := (mul_assoc _ _ _).symm
              _ = 0 := by rw [hxq i hi, zero_mul]
          · have hia : i ≠ a := fun h => ha (h ▸ hi)
            have hja : j ≠ a := fun h => ha (h ▸ hj)
            simpa [Function.update_of_ne hia, Function.update_of_ne hja] using hxo i hi j hj hij
  obtain ⟨x,hx,hxo⟩ := hpartial Finset.univ
  have hAll : ∀ i, x i ∈ A ∧ r (x i) = e i ∧ x i * x i = x i := fun i => hx i (Finset.mem_univ i)
  have hOrth : ∀ i j, i ≠ j → x i * x j = 0 := fun i j h =>
    hxo i (Finset.mem_univ i) j (Finset.mem_univ j) h
  refine ⟨x,hAll,hOrth,?_⟩
  let p := ∑ i, x i
  have hp : p*p=p := partial_sum_idempotent x Finset.univ (fun i _ => (hAll i).2.2)
      (fun i _ j _ hij => hOrth i j hij)
  have hrp : r p = 1 := by
    dsimp [p]
    rw [map_sum, ← hu]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hAll i).2.1
  have hq : r (1-p) = 0 := by simp [hrp]
  have hsq' := hsq (1-p) hq
  have hid : (1-p)*(1-p)=1-p := by
    calc
      (1-p)*(1-p) = 1-p-p+p*p := by noncomm_ring
      _ = 1-p := by rw [hp]; noncomm_ring
  rw [hid] at hsq'
  exact (sub_eq_zero.mp hsq').symm


section GroupPartition
variable {J : Type*} [Fintype J]

include fk ak he ho hu in
theorem grouped_partition_complete (C : J → Set ι)
    (hpart : ∀ i, ∃! j, i ∈ C j) :
    ∑ j, groupedSum e (C j) = 1 := by
  classical
  let φ := coefficientMap (k := k) e he ho hu
  have h : ∑ j, groupedSum e (C j) = ∑ j, φ (indicator (k := k) (C j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (coefficientMap_indicator e he ho hu (C j)).symm
  rw [h, ← map_sum, ← map_one φ]
  congr 1
  funext i
  rw [Finset.sum_apply]
  change ∑ j, indicator (k := k) (C j) i = 1
  obtain ⟨a, ha, hunique⟩ := hpart i
  rw [Finset.sum_eq_single a]
  · simp [indicator, ha]
  · intro b hb hba
    have hnot : i ∉ C b := fun hb => hba (hunique b hb)
    simp [indicator, hnot]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- Precisely the saturated blocks admit one actual complete orthogonal lift
under the stipulated square-zero reduction hypothesis. -/
theorem square_zero_grouped_system_iff (r : H →ₐ[k] E) (A : Subalgebra k H)
    (hsq : ∀ z : H, r z = 0 → z * z = 0)
    (C : J → Set ι) (hpart : ∀ i, ∃! j, i ∈ C j) :
    (∃ x : J → H, (∀ j, x j ∈ A ∧ r (x j) = groupedSum e (C j) ∧ x j * x j = x j) ∧
      (∀ i j, i ≠ j → x i * x j = 0) ∧ ∑ j, x j = 1) ↔
      ∀ j i i', Agreement (liftableCoefficients e he ho hu r A) i i' →
        (i ∈ C j ↔ i' ∈ C j) := by
  constructor
  · rintro ⟨x,hx,_,_⟩ j
    exact (grouped_lift_iff_saturated e he ho hu r A (C j)).mp ⟨x j,(hx j).1,(hx j).2.1⟩
  · intro h
    have hIdem : ∀ j, groupedSum e (C j) * groupedSum e (C j) = groupedSum e (C j) :=
      fun j => groupedSum_idempotent (k := k) e he ho hu (C j)
    have hOrth : ∀ i j, i ≠ j → groupedSum e (C i) * groupedSum e (C j) = 0 := by
      intro i j hij
      apply groupedSum_orthogonal (k := k) e he ho hu
      rw [Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨a,_,ha⟩ := hpart v
      exact hij ((ha i hvi).trans (ha j hvj).symm)
    have hUnit : ∑ j, groupedSum e (C j) = 1 :=
      grouped_partition_complete (k := k) e he ho hu C hpart
    have hMem : ∀ j, ∃ x ∈ A, r x = groupedSum e (C j) :=
      fun j => (grouped_lift_iff_saturated e he ho hu r A (C j)).mpr (h j)
    exact square_zero_complete_system_lift (fun j => groupedSum e (C j)) hIdem hOrth hUnit r A hsq hMem

end GroupPartition


section QuotientReduction
variable (I : Ideal H) [I.IsTwoSided]

/-- The abstract square-zero hypothesis holds for an actual quotient by a
specified square-zero two-sided ideal. -/
theorem square_zero_kernel_of_quotient (hI : I * I = ⊥) :
    ∀ z : H, (Ideal.Quotient.mkₐ k I) z = 0 → z*z=0 := by
  intro z hz
  have hzI : z ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hzz : z*z ∈ I*I := Ideal.mul_mem_mul hzI hzI
  rw [hI, Ideal.mem_bot] at hzz
  exact hzz

/-- Every actual complete orthogonal system modulo a square-zero ideal
lifts to one complete orthogonal system in the ring. -/
theorem square_zero_quotient_complete_lift (hI : I*I=⊥)
    (q : ι → H ⧸ I) (qi : ∀ i, q i * q i = q i)
    (qo : ∀ i j, i ≠ j → q i*q j=0) (qu : ∑ i, q i = 1) :
    ∃ x : ι → H, (∀ i, (Ideal.Quotient.mkₐ k I) (x i)=q i ∧ x i*x i=x i) ∧
      (∀ i j, i ≠ j → x i*x j=0) ∧ ∑ i, x i=1 := by
  have hm : ∀ i, ∃ x ∈ (⊤ : Subalgebra k H), (Ideal.Quotient.mkₐ k I) x = q i := by
    intro i
    obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective k I (q i)
    exact ⟨x, by simp, hx⟩
  obtain ⟨x,hx,hxo,hxu⟩ :=
    square_zero_complete_system_lift q qi qo qu (Ideal.Quotient.mkₐ k I) ⊤
      (square_zero_kernel_of_quotient I hI) hm
  exact ⟨x,fun i => (hx i).2,hxo,hxu⟩

/-- The same actual grouping criterion for a quotient with a specified
admissible high-law subalgebra, not assumed surjective onto the full quotient. -/
theorem square_zero_quotient_grouped_system_iff (hI : I*I=⊥)
    (q : ι → H ⧸ I) (qi : ∀ i, q i * q i = q i)
    (qo : ∀ i j, i ≠ j → q i*q j=0) (qu : ∑ i, q i = 1)
    (A : Subalgebra k H) {J : Type*} [Fintype J]
    (C : J → Set ι) (hpart : ∀ i, ∃! j, i ∈ C j) :
    (∃ x : J → H,
      (∀ j, x j ∈ A ∧ (Ideal.Quotient.mkₐ k I) (x j) = groupedSum q (C j) ∧ x j*x j=x j) ∧
      (∀ i j, i ≠ j → x i*x j=0) ∧ ∑ j, x j=1) ↔
      ∀ j i i', Agreement (liftableCoefficients q qi qo qu (Ideal.Quotient.mkₐ k I) A) i i' →
      (i ∈ C j ↔ i' ∈ C j) :=
  square_zero_grouped_system_iff q qi qo qu (Ideal.Quotient.mkₐ k I) A
    (square_zero_kernel_of_quotient I hI) C hpart

end QuotientReduction

end NativeIdempotents

namespace DependentPSD

noncomputable section
open Matrix

variable {m p q : Type*} [Fintype m] [Fintype p] [Fintype q]

theorem zero_diagonal_zero_column {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (j : n) (hj : M j j = 0) :
    ∀ i, M i j = 0 := by
  classical
  let x : n → ℝ := Pi.single j 1
  have hx : star x ⬝ᵥ (M *ᵥ x) = 0 := by
    simp [x, single_dotProduct, Matrix.col_apply, hj]
  have hk := hM.dotProduct_mulVec_zero_iff.mp hx
  change M *ᵥ Pi.single j 1 = 0 at hk
  rw [Matrix.mulVec_single_one] at hk
  intro i
  exact congrFun hk i

theorem posSemidef_block_zero_iff (C : Matrix p p ℝ) (D : Matrix p q ℝ) :
    (Matrix.fromBlocks C D Dᵀ (0 : Matrix q q ℝ)).PosSemidef ↔
      C.PosSemidef ∧ D = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h' := h.submatrix (Sum.inl : p → p ⊕ q)
      exact h'
    · ext i j
      exact zero_diagonal_zero_column _ h (Sum.inr j) (by rfl) (Sum.inl i)
  · rintro ⟨h, rfl⟩
    classical
    have hp := h.conjTranspose_mul_mul_same
      (Matrix.fromCols (1 : Matrix p p ℝ) (0 : Matrix p q ℝ))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols] at hp
    simpa using hp

def blockA (B : Matrix m p ℝ) : Matrix m (p ⊕ q) ℝ :=
  Matrix.fromCols B (0 : Matrix m q ℝ)

def blockQ (b : Matrix p q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks 0 (-b) (-bᵀ) 0

def nativeMultiplier (A : Matrix m (p ⊕ q) ℝ)
    (Q : Matrix (p ⊕ q) (p ⊕ q) ℝ) (X : Matrix m (p ⊕ q) ℝ) :
      Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Q + Aᵀ * X + Xᵀ * A

theorem multiplier_block_identity (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    nativeMultiplier (blockA B) (blockQ b) (Matrix.fromCols Y Z) =
      Matrix.fromBlocks (Bᵀ * Y + Yᵀ * B) (Bᵀ * Z - b)
        (Bᵀ * Z - b)ᵀ (0 : Matrix q q ℝ) := by
  simp [nativeMultiplier, blockA, blockQ, Matrix.transpose_fromCols,
    Matrix.fromBlocks_add, Matrix.transpose_mul, sub_eq_add_neg, add_comm]
  ext i j
  cases i <;> cases j <;> simp [add_comm]

def Feasible (B : Matrix m p ℝ) (b : Matrix p q ℝ) (X : Matrix m (p ⊕ q) ℝ) : Prop :=
  (nativeMultiplier (blockA B) (blockQ b) X).PosSemidef

def Affine (B : Matrix m p ℝ) (b : Matrix p q ℝ) (Z : Matrix m q ℝ) : Prop :=
  Bᵀ * Z = b

def Homogeneous (B : Matrix m p ℝ) (Y : Matrix m p ℝ) : Prop :=
  (Bᵀ * Y + Yᵀ * B).PosSemidef

theorem affine_embedding_iff (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    Feasible B b (Matrix.fromCols Y Z) ↔ Homogeneous B Y ∧ Affine B b Z := by
  rw [Feasible, multiplier_block_identity, posSemidef_block_zero_iff]
  exact and_congr_right fun _ => sub_eq_zero


def leftCoeff (X : Matrix m (p ⊕ q) ℝ) : Matrix m p ℝ :=
  X.submatrix id Sum.inl

def rightCoeff (X : Matrix m (p ⊕ q) ℝ) : Matrix m q ℝ :=
  X.submatrix id Sum.inr

theorem leftCoeff_fromCols (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    leftCoeff (Matrix.fromCols Y Z) = Y := by
  ext i j
  rfl

theorem rightCoeff_fromCols (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    rightCoeff (Matrix.fromCols Y Z) = Z := by
  ext i j
  rfl

theorem fromCols_split (X : Matrix m (p ⊕ q) ℝ) :
    Matrix.fromCols (leftCoeff X) (rightCoeff X) = X := by
  ext i j
  cases j <;> rfl

theorem affine_exact_for_literal_X (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (X : Matrix m (p ⊕ q) ℝ) :
    Feasible B b X ↔ Homogeneous B (leftCoeff X) ∧ Affine B b (rightCoeff X) := by
  conv_lhs => rw [← fromCols_split X]
  exact affine_embedding_iff B b (leftCoeff X) (rightCoeff X)

theorem homogeneous_zero (B : Matrix m p ℝ) :
    Homogeneous B (0 : Matrix m p ℝ) := by
  simp [Homogeneous, Matrix.PosSemidef.zero]

def liftAffine (Z : Matrix m q ℝ) : Matrix m (p ⊕ q) ℝ :=
  Matrix.fromCols (0 : Matrix m p ℝ) Z

theorem liftAffine_feasible (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Z : Matrix m q ℝ) (hz : Affine B b Z) :
    Feasible B b (liftAffine (p := p) Z) :=
  (affine_embedding_iff B b 0 Z).2 ⟨homogeneous_zero B, hz⟩

theorem liftAffine_right_inverse (Z : Matrix m q ℝ) :
    rightCoeff (liftAffine (p := p) Z) = Z :=
  rightCoeff_fromCols 0 Z

theorem affine_of_feasible (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (X : Matrix m (p ⊕ q) ℝ) (h : Feasible B b X) :
    Affine B b (rightCoeff X) :=
  ((affine_exact_for_literal_X B b X).1 h).2

theorem feasible_iff_affine_nonempty (B : Matrix m p ℝ) (b : Matrix p q ℝ) :
    (∃ X : Matrix m (p ⊕ q) ℝ, Feasible B b X) ↔
      ∃ Z : Matrix m q ℝ, Affine B b Z := by
  constructor
  · rintro ⟨X, h⟩
    exact ⟨rightCoeff X, affine_of_feasible B b X h⟩
  · rintro ⟨Z, h⟩
    exact ⟨liftAffine Z, liftAffine_feasible B b Z h⟩

theorem zero_ambient_from_affine (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Z : Matrix m q ℝ) (h : Affine B b Z) :
    nativeMultiplier (blockA B) (blockQ b) (liftAffine (p := p) Z) = 0 := by
  change Bᵀ * Z = b at h
  rw [liftAffine, multiplier_block_identity, h, sub_self]
  simp [Matrix.fromBlocks_zero]

theorem blockA_kernel (B : Matrix m p ℝ) (x : p ⊕ q → ℝ) :
    blockA (q := q) B *ᵥ x = 0 ↔ B *ᵥ (x ∘ Sum.inl) = 0 := by
  simp [blockA, Matrix.fromCols_mulVec]

theorem quadratic_restriction_zero_of_affine (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Z : Matrix m q ℝ) (hz : Affine B b Z)
    (x : p ⊕ q → ℝ) (hx : blockA (q := q) B *ᵥ x = 0) :
    x ⬝ᵥ (blockQ b *ᵥ x) = 0 := by
  have hzero := congrArg (fun M : Matrix (p ⊕ q) (p ⊕ q) ℝ => x ⬝ᵥ (M *ᵥ x))
    (zero_ambient_from_affine B b Z hz)
  simp only [nativeMultiplier, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    hx, Matrix.mulVec_zero, dotProduct_zero, add_zero, Matrix.zero_mulVec] at hzero
  rw [Matrix.dotProduct_mulVec x (blockA B)ᵀ, Matrix.vecMul_transpose, hx, zero_dotProduct,
    add_zero] at hzero
  exact hzero

/-- The squared Frobenius norm in the actual entries. -/
def frobSq {i j : Type*} [Fintype i] [Fintype j] (M : Matrix i j ℝ) : ℝ :=
  ∑ a, ∑ b, (M a b)^2

theorem frobSq_nonneg {i j : Type*} [Fintype i] [Fintype j] (M : Matrix i j ℝ) :
    0 ≤ frobSq M := by
  unfold frobSq
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem frobSq_eq_zero_iff {i j : Type*} [Fintype i] [Fintype j] (M : Matrix i j ℝ) :
    frobSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => sq_nonneg (M u v)))).1 h a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun v (_ : v ∈ Finset.univ) =>
      sq_nonneg (M a v))).1 ha b (Finset.mem_univ b)
    change M a b = 0
    nlinarith
  · intro h
    simp [h, frobSq]

theorem frobSq_fromCols (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    frobSq (Matrix.fromCols Y Z) = frobSq Y + frobSq Z := by
  simp only [frobSq, Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Finset.sum_add_distrib]

theorem frobSq_split (X : Matrix m (p ⊕ q) ℝ) :
    frobSq X = frobSq (leftCoeff X) + frobSq (rightCoeff X) := by
  conv_lhs => rw [← fromCols_split X]
  exact frobSq_fromCols (leftCoeff X) (rightCoeff X)

theorem frobSq_liftAffine (Z : Matrix m q ℝ) :
    frobSq (liftAffine (p := p) Z) = frobSq Z := by
  rw [liftAffine, frobSq_fromCols, (frobSq_eq_zero_iff (0 : Matrix m p ℝ)).2 rfl, zero_add]

theorem frobSq_rightCoeff_le (X : Matrix m (p ⊕ q) ℝ) :
    frobSq (rightCoeff X) ≤ frobSq X := by
  rw [frobSq_split]
  exact le_add_of_nonneg_left (frobSq_nonneg _)

def fibNormValues (B : Matrix m p ℝ) (b : Matrix p q ℝ) : Set ℝ :=
  {r | ∃ X : Matrix m (p ⊕ q) ℝ, Feasible B b X ∧ frobSq X = r}

def affineNormValues (B : Matrix m p ℝ) (b : Matrix p q ℝ) : Set ℝ :=
  {r | ∃ Z : Matrix m q ℝ, Affine B b Z ∧ frobSq Z = r}

theorem minimum_sqnorm_iff (B : Matrix m p ℝ) (b : Matrix p q ℝ) (r : ℝ) :
    IsLeast (fibNormValues B b) r ↔ IsLeast (affineNormValues B b) r := by
  constructor
  · rintro ⟨⟨X, hX, hXr⟩, hleast⟩
    have hZ := affine_of_feasible B b X hX
    have hlt : frobSq (rightCoeff X) ≤ r := hXr ▸ frobSq_rightCoeff_le X
    have hgt : r ≤ frobSq (rightCoeff X) :=
      hleast ⟨liftAffine (p := p) (rightCoeff X), liftAffine_feasible B b _ hZ,
        frobSq_liftAffine (rightCoeff X)⟩
    refine ⟨⟨rightCoeff X, hZ, le_antisymm hlt hgt⟩, ?_⟩
    rintro s ⟨Z, hZ, rfl⟩
    exact hleast ⟨liftAffine (p := p) Z, liftAffine_feasible B b Z hZ, frobSq_liftAffine Z⟩
  · rintro ⟨⟨Z, hZ, hZr⟩, hleast⟩
    refine ⟨⟨liftAffine (p := p) Z, liftAffine_feasible B b Z hZ,
      (frobSq_liftAffine (p := p) Z).trans hZr⟩, ?_⟩
    rintro s ⟨X, hX, rfl⟩
    exact le_trans (hleast ⟨rightCoeff X, affine_of_feasible B b X hX, rfl⟩)
      (frobSq_rightCoeff_le X)

theorem minimum_literal_tuple_iff (B : Matrix m p ℝ) (b : Matrix p q ℝ)
    (Y : Matrix m p ℝ) (Z : Matrix m q ℝ) :
    (Feasible B b (Matrix.fromCols Y Z) ∧
      IsLeast (fibNormValues B b) (frobSq (Matrix.fromCols Y Z))) ↔
    (Y = 0 ∧ Affine B b Z ∧ IsLeast (affineNormValues B b) (frobSq Z)) := by
  constructor
  · rintro ⟨hF, hmin⟩
    have hZ := ((affine_embedding_iff B b Y Z).1 hF).2
    have hn := hmin.2 ⟨liftAffine (p := p) Z, liftAffine_feasible B b Z hZ,
      frobSq_liftAffine Z⟩
    rw [frobSq_fromCols] at hn
    have hy : frobSq Y = 0 := by linarith [frobSq_nonneg Y]
    have hy' := (frobSq_eq_zero_iff Y).1 hy
    rw [frobSq_fromCols, hy, zero_add] at hmin
    exact ⟨hy', hZ, (minimum_sqnorm_iff B b _).1 hmin⟩
  · rintro ⟨rfl, hZ, hmin⟩
    refine ⟨liftAffine_feasible B b Z hZ, ?_⟩
    change IsLeast (fibNormValues B b) (frobSq (liftAffine (p := p) Z))
    rw [frobSq_liftAffine]
    exact (minimum_sqnorm_iff B b _).2 hmin


section Refinement

open Filter Topology

variable {T E F : Type*} [TopologicalSpace T] [TopologicalSpace E] [TopologicalSpace F]

/-- An actual value survives one Glaeser refinement if it belongs to the
    current fibre and all its neighborhoods meet every sufficiently nearby fibre. -/
def glaeser (H : T → Set E) (s : T) : Set E :=
  {x | x ∈ H s ∧ ∀ U : Set E, U ∈ 𝓝 x →
    ∀ᶠ t in 𝓝 s, ∃ y ∈ H t, y ∈ U}

def glaeserIter (j : ℕ) (H : T → Set E) : T → Set E :=
  match j with
  | 0 => H
  | n + 1 => glaeser (glaeserIter n H)

theorem glaeser_prod (H : T → Set E) (J : T → Set F) (s : T) :
    glaeser (fun t => H t ×ˢ J t) s = glaeser H s ×ˢ glaeser J s := by
  ext z
  rcases z with ⟨x, y⟩
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0.1, ?_⟩, ⟨h0.2, ?_⟩⟩
    · intro U hU
      exact (h (Prod.fst ⁻¹' U) (continuous_fst.continuousAt.preimage_mem_nhds hU)).mono
        (fun _ ⟨v, hv, hU'⟩ => ⟨v.1, hv.1, hU'⟩)
    · intro U hU
      exact (h (Prod.snd ⁻¹' U) (continuous_snd.continuousAt.preimage_mem_nhds hU)).mono
        (fun _ ⟨v, hv, hU'⟩ => ⟨v.2, hv.2, hU'⟩)
  · rintro ⟨⟨hx0, hx⟩, ⟨hy0, hy⟩⟩
    refine ⟨⟨hx0, hy0⟩, ?_⟩
    intro W hW
    obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hW
    exact ((hx U hU).and (hy V hV)).mono (fun _ ⟨⟨a, ha, hUa⟩, ⟨b, hb, hVb⟩⟩ =>
      ⟨(a,b), ⟨ha,hb⟩, hsub ⟨hUa,hVb⟩⟩)

theorem glaeser_iter_prod (j : ℕ) (H : T → Set E) (J : T → Set F) :
    glaeserIter j (fun t => H t ×ˢ J t) =
      fun t => glaeserIter j H t ×ˢ glaeserIter j J t := by
  induction j with
  | zero => rfl
  | succ n ih =>
    simp only [glaeserIter, ih]
    funext s
    exact glaeser_prod _ _ s

theorem glaeser_preimage_homeomorph (e : E ≃ₜ F) (J : T → Set F) (s : T) :
    glaeser (fun t => e ⁻¹' J t) s = e ⁻¹' glaeser J s := by
  ext x
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro V hV
    exact (h (e ⁻¹' V) (e.continuous.continuousAt.preimage_mem_nhds hV)).mono
      (fun _ ⟨z, hz, hV'⟩ => ⟨e z, hz, hV'⟩)
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro U hU
    have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
      apply e.symm.continuous.continuousAt.preimage_mem_nhds
      simpa using hU
    exact (h (e.symm ⁻¹' U) hU').mono (fun _ ⟨z, hz, hzU⟩ =>
      ⟨e.symm z, by simpa using hz, hzU⟩)

theorem glaeser_iter_preimage_homeomorph (j : ℕ) (e : E ≃ₜ F) (J : T → Set F) :
    glaeserIter j (fun t => e ⁻¹' J t) = fun t => e ⁻¹' glaeserIter j J t := by
  induction j with
  | zero => rfl
  | succ n ih =>
    simp only [glaeserIter, ih]
    funext t
    exact glaeser_preimage_homeomorph e _ t

theorem common_value_survives (H : T → Set E) (x : E) (hx : ∀ t, x ∈ H t) (j : ℕ) :
    ∀ t, x ∈ glaeserIter j H t := by
  induction j with
  | zero => exact hx
  | succ n ih =>
    intro t
    refine ⟨ih t, ?_⟩
    intro U hU
    exact Filter.Eventually.of_forall (fun s => ⟨x, ih s, mem_of_mem_nhds hU⟩)

theorem glaeser_iff_metric {V : Type*} [MetricSpace V] (H : T → Set V) (s : T) (x : V) :
    x ∈ glaeser H s ↔ x ∈ H s ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s,
        (H t).Nonempty ∧ Metric.infDist x (H t) < ε := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro ε hε
    exact (h (Metric.ball x ε) (Metric.ball_mem_nhds x hε)).mono
      (fun t ⟨y, hy, hyε⟩ =>
        ⟨⟨y,hy⟩, (Metric.infDist_lt_iff ⟨y,hy⟩).2 ⟨y,hy, by
          simpa [dist_comm] using (Metric.mem_ball.mp hyε)⟩⟩)
  · rintro ⟨h0,h⟩
    refine ⟨h0, ?_⟩
    intro U hU
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    exact (h ε hε).mono (fun t ⟨hne, hdist⟩ => by
      obtain ⟨y,hy,hd⟩ := (Metric.infDist_lt_iff hne).mp hdist
      exact ⟨y,hy,hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hd))⟩)

end Refinement


section MatrixTopology

open Filter Topology

theorem continuous_leftCoeff :
    Continuous (fun X : Matrix m (p ⊕ q) ℝ => leftCoeff X) := by
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem i (Sum.inl j)

theorem continuous_rightCoeff :
    Continuous (fun X : Matrix m (p ⊕ q) ℝ => rightCoeff X) := by
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem i (Sum.inr j)

theorem continuous_liftAffine :
    Continuous (fun Z : Matrix m q ℝ => liftAffine (p := p) Z) := by
  apply continuous_matrix
  intro i j
  cases j with
  | inl j =>
    change Continuous (fun _ : Matrix m q ℝ => (0 : ℝ))
    exact continuous_const
  | inr j =>
    exact continuous_id.matrix_elem i j

def coefficientSplitHomeomorph :
    Matrix m (p ⊕ q) ℝ ≃ₜ (Matrix m p ℝ × Matrix m q ℝ) where
  toEquiv := {
    toFun := fun X => (leftCoeff X, rightCoeff X)
    invFun := fun P => Matrix.fromCols P.1 P.2
    left_inv := fromCols_split
    right_inv := fun P => Prod.ext (leftCoeff_fromCols P.1 P.2) (rightCoeff_fromCols P.1 P.2)
  }
  continuous_toFun := continuous_leftCoeff.prodMk continuous_rightCoeff
  continuous_invFun := by
    apply continuous_matrix
    intro i j
    cases j with
    | inl j => exact continuous_fst.matrix_elem i j
    | inr j => exact continuous_snd.matrix_elem i j

variable {T : Type*} [TopologicalSpace T]

def certificateFibres (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) :
    T → Set (Matrix m (p ⊕ q) ℝ) :=
  fun t => {X | Feasible (B t) (b t) X}

def affineFibres (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) :
    T → Set (Matrix m q ℝ) :=
  fun t => {Z | Affine (B t) (b t) Z}

def homogeneousFibres (B : T → Matrix m p ℝ) : T → Set (Matrix m p ℝ) :=
  fun t => {Y | Homogeneous (B t) Y}

theorem certificateFibres_split (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) :
    certificateFibres B b =
      fun t => coefficientSplitHomeomorph ⁻¹' (homogeneousFibres B t ×ˢ affineFibres B b t) := by
  funext t
  ext X
  exact affine_exact_for_literal_X (B t) (b t) X

theorem refined_affine_fibre_exact (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T) :
    glaeserIter j (certificateFibres B b) s =
      coefficientSplitHomeomorph ⁻¹' (glaeserIter j (homogeneousFibres B) s ×ˢ
        glaeserIter j (affineFibres B b) s) := by
  rw [certificateFibres_split, glaeser_iter_preimage_homeomorph, glaeser_iter_prod]

theorem refined_affine_literal_exact (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T)
    (X : Matrix m (p ⊕ q) ℝ) :
    X ∈ glaeserIter j (certificateFibres B b) s ↔
      leftCoeff X ∈ glaeserIter j (homogeneousFibres B) s ∧
      rightCoeff X ∈ glaeserIter j (affineFibres B b) s := by
  rw [refined_affine_fibre_exact]
  rfl

theorem zero_homogeneous_survives (j : ℕ) (B : T → Matrix m p ℝ) (s : T) :
    (0 : Matrix m p ℝ) ∈ glaeserIter j (homogeneousFibres B) s :=
  common_value_survives (homogeneousFibres B) 0 (fun t => homogeneous_zero (B t)) j s

theorem refined_liftAffine (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T)
    (Z : Matrix m q ℝ) (h : Z ∈ glaeserIter j (affineFibres B b) s) :
    liftAffine (p := p) Z ∈ glaeserIter j (certificateFibres B b) s := by
  apply (refined_affine_literal_exact j B b s _).2
  rw [liftAffine, leftCoeff_fromCols, rightCoeff_fromCols]
  exact ⟨zero_homogeneous_survives j B s, h⟩

theorem refined_project_affine (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T)
    (X : Matrix m (p ⊕ q) ℝ) (h : X ∈ glaeserIter j (certificateFibres B b) s) :
    rightCoeff X ∈ glaeserIter j (affineFibres B b) s :=
  ((refined_affine_literal_exact j B b s X).1 h).2

theorem refined_nonempty_iff_affine (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T) :
    (glaeserIter j (certificateFibres B b) s).Nonempty ↔
      (glaeserIter j (affineFibres B b) s).Nonempty := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨rightCoeff X, refined_project_affine j B b s X h⟩
  · rintro ⟨Z,h⟩
    exact ⟨liftAffine Z, refined_liftAffine j B b s Z h⟩

theorem continuous_literal_iff_affine (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) :
    (∃ X : T → Matrix m (p ⊕ q) ℝ, Continuous X ∧ ∀ t, Feasible (B t) (b t) (X t)) ↔
      ∃ Z : T → Matrix m q ℝ, Continuous Z ∧ ∀ t, Affine (B t) (b t) (Z t) := by
  constructor
  · rintro ⟨X,hX,hF⟩
    refine ⟨fun t => rightCoeff (X t), continuous_rightCoeff.comp hX, ?_⟩
    intro t
    exact affine_of_feasible (B t) (b t) (X t) (hF t)
  · rintro ⟨Z,hZ,hA⟩
    refine ⟨fun t => liftAffine (p := p) (Z t), continuous_liftAffine.comp hZ, ?_⟩
    intro t
    exact liftAffine_feasible (B t) (b t) (Z t) (hA t)

end MatrixTopology


section FrobeniusGrade

open scoped ENNReal

def frobNorm {i j : Type*} [Fintype i] [Fintype j] (M : Matrix i j ℝ) : ℝ :=
  Real.sqrt (frobSq M)

theorem frobNorm_liftAffine (Z : Matrix m q ℝ) :
    frobNorm (liftAffine (p := p) Z) = frobNorm Z := by
  rw [frobNorm, frobSq_liftAffine, frobNorm]

theorem frobNorm_rightCoeff_le (X : Matrix m (p ⊕ q) ℝ) :
    frobNorm (rightCoeff X) ≤ frobNorm X :=
  Real.sqrt_le_sqrt (frobSq_rightCoeff_le X)

/-- Infimum of actual Frobenius norms, with infinity assigned to the empty fibre. -/
def fibreDistance {i j : Type*} [Fintype i] [Fintype j] (S : Set (Matrix i j ℝ)) : ℝ≥0∞ :=
  sInf ((fun M => ENNReal.ofReal (frobNorm M)) '' S)

theorem fibreDistance_empty {i j : Type*} [Fintype i] [Fintype j] :
    fibreDistance (∅ : Set (Matrix i j ℝ)) = ⊤ := by simp [fibreDistance]

variable {T : Type*} [TopologicalSpace T]

theorem refined_frobenius_distance_exact (j : ℕ)
    (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T) :
    fibreDistance (glaeserIter j (certificateFibres B b) s) =
      fibreDistance (glaeserIter j (affineFibres B b) s) := by
  unfold fibreDistance
  apply le_antisymm
  · apply le_sInf
    rintro r ⟨Z,hZ,rfl⟩
    apply sInf_le
    exact ⟨liftAffine (p := p) Z, refined_liftAffine j B b s Z hZ, congrArg ENNReal.ofReal (frobNorm_liftAffine (p := p) Z)⟩
  · apply le_sInf
    rintro r ⟨X,hX,rfl⟩
    have h := sInf_le (a := ENNReal.ofReal (frobNorm (rightCoeff X)))
      (s := (fun Z : Matrix m q ℝ => ENNReal.ofReal (frobNorm Z)) '' glaeserIter j (affineFibres B b) s)
      ⟨rightCoeff X, refined_project_affine j B b s X hX, rfl⟩
    exact le_trans h (ENNReal.ofReal_le_ofReal (frobNorm_rightCoeff_le X))

end FrobeniusGrade

theorem affine_one_column_iff (B : Matrix m p ℝ) (b : p → ℝ) (z : m → ℝ) :
    Affine B (Matrix.replicateCol Unit b) (Matrix.replicateCol Unit z) ↔ Bᵀ *ᵥ z = b := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun X : Matrix p Unit ℝ => X i ()) h
    simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct] at hi ⊢
    exact hi
  · intro h
    change Bᵀ * Matrix.replicateCol Unit z = Matrix.replicateCol Unit b
    ext i j
    have hi := congrFun h i
    simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct] at hi ⊢
    exact hi


section FrobeniusMetric

open Filter Topology
open scoped ENNReal Matrix.Norms.Frobenius

theorem frobNorm_eq_norm {i j : Type*} [Fintype i] [Fintype j] (X : Matrix i j ℝ) :
    frobNorm X = ‖X‖ := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, frobSq]
  simp [Real.norm_eq_abs, sq_abs]

theorem fibreDistance_eq_extended_metric {i j : Type*} [Fintype i] [Fintype j]
    (S : Set (Matrix i j ℝ)) :
    fibreDistance S = Metric.infEDist 0 S := by
  rw [fibreDistance, sInf_image, Metric.infEDist]
  simp only [edist_dist, dist_zero_left, frobNorm_eq_norm]

theorem glaeser_iff_extended_limit {T V : Type*} [TopologicalSpace T] [PseudoEMetricSpace V]
    (H : T → Set V) (s : T) (x : V) :
    x ∈ glaeser H s ↔ x ∈ H s ∧
      Tendsto (fun t => Metric.infEDist x (H t)) (𝓝 s) (𝓝 0) := by
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0, ENNReal.tendsto_nhds_zero.2 ?_⟩
    intro ε hε
    exact (h (Metric.eball x ε) (Metric.eball_mem_nhds x hε)).mono
      (fun t ⟨y,hy,hyε⟩ => le_of_lt
        ((Metric.infEDist_lt_iff).2 ⟨y,hy, by
          simpa [edist_comm] using Metric.mem_eball.mp hyε⟩))
  · rintro ⟨h0,h⟩
    refine ⟨h0,?_⟩
    intro U hU
    obtain ⟨ε,hε,hball⟩ := EMetric.mem_nhds_iff.mp hU
    obtain ⟨r,hr,hre⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    exact (ENNReal.tendsto_nhds_zero.mp h r hr).mono (fun t ht => by
      obtain ⟨y,hy,hd⟩ := (Metric.infEDist_lt_iff).1 (lt_of_le_of_lt ht hre)
      exact ⟨y,hy,hball (Metric.mem_eball.mpr (by simpa [edist_comm] using hd))⟩)

theorem refined_native_metric_distance_exact {T : Type*} [TopologicalSpace T]
    (j : ℕ) (B : T → Matrix m p ℝ) (b : T → Matrix p q ℝ) (s : T) :
    Metric.infEDist 0 (glaeserIter j (certificateFibres B b) s) =
      Metric.infEDist 0 (glaeserIter j (affineFibres B b) s) := by
  rw [← fibreDistance_eq_extended_metric, ← fibreDistance_eq_extended_metric]
  exact refined_frobenius_distance_exact j B b s

end FrobeniusMetric

end
end DependentPSD


namespace DeferredMarks
open scoped BigOperators

section LinearDemand
variable {k K Z : Type*} [Field k] [AddCommGroup K] [Module k K]
    [AddCommGroup Z] [Module k Z]

/-- Actual covector support determined by a supplied linear coefficient demand. -/
def support (D : K →ₗ[k] Z) : Submodule k (Module.Dual k K) :=
  D.dualMap.range

/-- Equality of all the named readout evaluations, without choosing coordinates. -/
def ReadoutEqual (M : Submodule k (Module.Dual k K)) (x y : K) : Prop :=
  ∀ m ∈ M, m x = m y

/-- Literal linear-demand equality on every readout fibre. -/
def Sufficient (D : K →ₗ[k] Z) (M : Submodule k (Module.Dual k K)) : Prop :=
  ∀ x y : K, ReadoutEqual M x y → D x = D y

theorem support_eq_ker_ann (D : K →ₗ[k] Z) :
    support D = D.ker.dualAnnihilator := by
  exact LinearMap.range_dualMap_eq_dualAnnihilator_ker D

theorem readoutEqual_iff_difference (M : Submodule k (Module.Dual k K)) (x y : K) :
    ReadoutEqual M x y ↔ x-y ∈ M.dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator]
  unfold ReadoutEqual
  simp only [map_sub, sub_eq_zero]

theorem sufficient_iff_kernel (D : K →ₗ[k] Z) (M : Submodule k (Module.Dual k K)) :
    Sufficient D M ↔ M.dualCoannihilator ≤ D.ker := by
  constructor
  · intro h z hz
    have h0 : ReadoutEqual M z 0 := by
      rw [readoutEqual_iff_difference, sub_zero]
      exact hz
    have hh := h z 0 h0
    simpa using hh
  · intro h x y hxy
    have hz := h ((readoutEqual_iff_difference M x y).mp hxy)
    simpa [map_sub, sub_eq_zero] using hz

variable [FiniteDimensional k K]

/-- Sufficiency for all readout fibres is equivalent to retaining the actual
dual support. This is also the derivative-kernel criterion whenever supplied
coefficient derivative maps have already been justified. -/
theorem sufficient_iff_support_le (D : K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) :
    Sufficient D M ↔ support D ≤ M := by
  rw [sufficient_iff_kernel, support_eq_ker_ann]
  constructor
  · intro h
    have h' := Submodule.dualAnnihilator_anti h
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h'
    exact h'
  · intro h
    have h' := Submodule.dualCoannihilator_anti h
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at h'
    exact h'

theorem support_is_least (D : K →ₗ[k] Z) :
    Sufficient D (support D) ∧
      ∀ M, Sufficient D M → support D ≤ M := by
  constructor
  · exact (sufficient_iff_support_le D _).mpr le_rfl
  · intro M h
    exact (sufficient_iff_support_le D M).mp h

end LinearDemand


section Family
variable {k K Z B : Type*} [Field k] [AddCommGroup K] [Module k K]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k K]

def fixedSupport (D : B → K →ₗ[k] Z) : Submodule k (Module.Dual k K) :=
  ⨆ b, support (D b)

/-- Exactly the fixed readouts containing every contingent support suffice. -/
theorem uniform_sufficient_iff_fixedSupport_le (D : B → K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) :
    (∀ b, Sufficient (D b) M) ↔ fixedSupport D ≤ M := by
  unfold fixedSupport
  constructor
  · intro h
    exact iSup_le (fun b => (sufficient_iff_support_le (D b) M).mp (h b))
  · intro h b
    exact (sufficient_iff_support_le (D b) M).mpr ((le_iSup (fun b => support (D b)) b).trans h)

theorem fixedSupport_least (D : B → K →ₗ[k] Z) :
    (∀ b, Sufficient (D b) (fixedSupport D)) ∧
      ∀ M, (∀ b, Sufficient (D b) M) → fixedSupport D ≤ M := by
  constructor
  · exact (uniform_sufficient_iff_fixedSupport_le D _).mpr le_rfl
  · intro M h
    exact (uniform_sufficient_iff_fixedSupport_le D M).mp h

/-- The common invisible space is the intersection of every actual kernel. -/
theorem fixedSupport_eq_ann_iInf (D : B → K →ₗ[k] Z) :
    fixedSupport D = (⨅ b, (D b).ker).dualAnnihilator := by
  have h : (fixedSupport D).dualCoannihilator ≤ ⨅ b, (D b).ker := by
    apply le_iInf
    intro b
    have hb : support (D b) ≤ fixedSupport D := le_iSup (fun b => support (D b)) b
    have ha := Submodule.dualCoannihilator_anti hb
    rw [support_eq_ker_ann, Subspace.dualAnnihilator_dualCoannihilator_eq] at ha
    exact ha
  apply le_antisymm
  · unfold fixedSupport
    apply iSup_le
    intro b
    rw [support_eq_ker_ann]
    exact Submodule.dualAnnihilator_anti (iInf_le (fun b => (D b).ker) b)
  · have ha := Submodule.dualAnnihilator_anti h
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
    exact ha

theorem fixed_budget_iff (D : B → K →ₗ[k] Z) (c : ℕ) :
    (∃ M : Submodule k (Module.Dual k K),
      (∀ b, Sufficient (D b) M) ∧ Module.finrank k M ≤ c) ↔
      Module.finrank k (fixedSupport D) ≤ c := by
  constructor
  · rintro ⟨M,hM,hc⟩
    exact (Submodule.finrank_mono ((uniform_sufficient_iff_fixedSupport_le D M).mp hM)).trans hc
  · intro hc
    exact ⟨fixedSupport D,(fixedSupport_least D).1,hc⟩

theorem contingent_budget_iff (D : B → K →ₗ[k] Z) (c : ℕ) :
    (∀ b, ∃ M : Submodule k (Module.Dual k K),
      Sufficient (D b) M ∧ Module.finrank k M ≤ c) ↔
      ∀ b, Module.finrank k (support (D b)) ≤ c := by
  constructor
  · intro h b
    obtain ⟨M,hM,hc⟩ := h b
    exact (Submodule.finrank_mono ((sufficient_iff_support_le (D b) M).mp hM)).trans hc
  · intro h b
    exact ⟨support (D b),(support_is_least (D b)).1,h b⟩

/-- This maximum is an attained dimension, even for an infinite nonempty
parameter family; no regularity in the parameter is assumed. -/
noncomputable def contingentRank (D : B → K →ₗ[k] Z) : ℕ :=
  sSup (Set.range (fun b => Module.finrank k (support (D b))))

theorem rank_set_bounded (D : B → K →ₗ[k] Z) :
    BddAbove (Set.range (fun b => Module.finrank k (support (D b)))) := by
  refine ⟨Module.finrank k (Module.Dual k K),?_⟩
  rintro _ ⟨b,rfl⟩
  exact Submodule.finrank_le (support (D b))

theorem rank_le_contingentRank (D : B → K →ₗ[k] Z) (b : B) :
    Module.finrank k (support (D b)) ≤ contingentRank D := by
  exact le_csSup (rank_set_bounded D) ⟨b,rfl⟩

variable [Nonempty B]

theorem contingentRank_attained (D : B → K →ₗ[k] Z) :
    ∃ b, Module.finrank k (support (D b)) = contingentRank D := by
  classical
  have hn : (Set.range (fun b : B => Module.finrank k (support (D b)))).Nonempty := by
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    exact ⟨_,⟨b,rfl⟩⟩
  exact Nat.sSup_mem hn (rank_set_bounded D)

theorem contingent_budget_iff_max (D : B → K →ₗ[k] Z) (c : ℕ) :
    (∀ b, ∃ M : Submodule k (Module.Dual k K),
      Sufficient (D b) M ∧ Module.finrank k M ≤ c) ↔
      contingentRank D ≤ c := by
  rw [contingent_budget_iff]
  constructor
  · intro h
    obtain ⟨b,hb⟩ := contingentRank_attained D
    rw [← hb]
    exact h b
  · intro h b
    exact (rank_le_contingentRank D b).trans h

theorem contingentRank_le_fixed (D : B → K →ₗ[k] Z) :
    contingentRank D ≤ Module.finrank k (fixedSupport D) := by
  obtain ⟨b,hb⟩ := contingentRank_attained D
  rw [← hb]
  exact Submodule.finrank_mono (le_iSup (fun t => support (D t)) b)

/-- Equality of optimal costs is exact dominance by one actual contingent support. -/
theorem max_eq_fixed_iff_dominating_parameter (D : B → K →ₗ[k] Z) :
    contingentRank D = Module.finrank k (fixedSupport D) ↔
    ∃ b, ∀ b', support (D b') ≤ support (D b) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := contingentRank_attained D
    have hEq : support (D b) = fixedSupport D :=
      Submodule.eq_of_le_of_finrank_le (le_iSup (fun t => support (D t)) b) (by rw [hb,h])
    refine ⟨b,?_⟩
    intro b'
    rw [hEq]
    exact le_iSup (fun t => support (D t)) b'
  · rintro ⟨b,hb⟩
    have hEq : fixedSupport D = support (D b) :=
      le_antisymm (iSup_le hb) (le_iSup (fun t => support (D t)) b)
    apply le_antisymm (contingentRank_le_fixed D)
    rw [hEq]
    exact rank_le_contingentRank D b

end Family


section DimensionGeometry
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Exact loss of dimensions when an existing readout is quotiented out. -/
theorem quotient_image_rank_add_intersection (S M : Submodule k V) :
    Module.finrank k (S.map M.mkQ) + Module.finrank k (S ⊓ M : Submodule k V) =
      Module.finrank k S := by
  have h := LinearMap.finrank_range_add_finrank_ker (M.mkQ.comp S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, Submodule.ker_mkQ] at h
  have hk : Module.finrank k (M.comap S.subtype) =
      Module.finrank k (S ⊓ M : Submodule k V) := by
    rw [← Submodule.finrank_map_subtype_eq S (M.comap S.subtype),
      Submodule.map_comap_subtype]
  rw [hk] at h
  exact h

theorem relative_dimension_formula (S M : Submodule k V) :
    Module.finrank k (S ⊔ M : Submodule k V) - Module.finrank k M =
      Module.finrank k S - Module.finrank k (S ⊓ M : Submodule k V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S M
  omega

theorem relative_dimension_eq_quotient_image (S M : Submodule k V) :
    Module.finrank k (S ⊔ M : Submodule k V) - Module.finrank k M =
      Module.finrank k (S.map M.mkQ) := by
  rw [relative_dimension_formula]
  have h := quotient_image_rank_add_intersection S M
  omega

/-- The least possible additional dimension among all joint readout extensions. -/
theorem relative_budget_iff_join (S M : Submodule k V) (c : ℕ) :
    (∃ T : Submodule k V, S ≤ T ∧ M ≤ T ∧
      Module.finrank k T - Module.finrank k M ≤ c) ↔
      Module.finrank k (S ⊔ M : Submodule k V) - Module.finrank k M ≤ c := by
  constructor
  · rintro ⟨T,hS,hM,hc⟩
    have h := Submodule.finrank_mono (sup_le hS hM)
    omega
  · intro h
    exact ⟨S ⊔ M,le_sup_left,le_sup_right,h⟩

theorem relative_budget_iff_intersection (S M : Submodule k V) (c : ℕ) :
    (∃ T : Submodule k V, S ≤ T ∧ M ≤ T ∧
      Module.finrank k T - Module.finrank k M ≤ c) ↔
      Module.finrank k S ≤ Module.finrank k (S ⊓ M : Submodule k V) + c := by
  rw [relative_budget_iff_join,relative_dimension_formula]
  omega

end DimensionGeometry

section Mixed
variable {k K Z B : Type*} [Field k] [AddCommGroup K] [Module k K]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k K]

noncomputable def lateCost (D : K →ₗ[k] Z) (M : Submodule k (Module.Dual k K)) : ℕ :=
  Module.finrank k (support D ⊔ M : Submodule k (Module.Dual k K)) - Module.finrank k M

theorem lateCost_quotient_rank (D : K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) :
    lateCost D M = Module.finrank k (M.mkQ.comp D.dualMap).range := by
  unfold lateCost
  rw [relative_dimension_eq_quotient_image, LinearMap.range_comp]
  rfl

theorem lateCost_intersection (D : K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) :
    lateCost D M = Module.finrank k (support D) -
      Module.finrank k (support D ⊓ M : Submodule k (Module.Dual k K)) := by
  exact relative_dimension_formula (support D) M

theorem lateCost_attained (D : K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) :
    M ≤ support D ⊔ M ∧ Sufficient D (support D ⊔ M) ∧
    Module.finrank k (support D ⊔ M : Submodule k (Module.Dual k K)) -
      Module.finrank k M = lateCost D M ∧
    ∀ T, M ≤ T → Sufficient D T → lateCost D M ≤ Module.finrank k T - Module.finrank k M := by
  refine ⟨le_sup_right,(sufficient_iff_support_le D _).mpr le_sup_left,rfl,?_⟩
  intro T hM hT
  have h := Submodule.finrank_mono (sup_le ((sufficient_iff_support_le D T).mp hT) hM)
  unfold lateCost
  omega

/-- Exact mixed early/readout bound for all actual parameters, with additional
readouts allowed to vary with the parameter but not with old mark values. -/
theorem mixed_budget_iff_quotient_rank (D : B → K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) (c : ℕ) :
    (∀ b, ∃ T : Submodule k (Module.Dual k K), M ≤ T ∧ Sufficient (D b) T ∧
      Module.finrank k T - Module.finrank k M ≤ c) ↔
      ∀ b, Module.finrank k (M.mkQ.comp (D b).dualMap).range ≤ c := by
  constructor
  · intro h b
    obtain ⟨T,hM,hT,hc⟩ := h b
    rw [← lateCost_quotient_rank]
    exact ((lateCost_attained (D b) M).2.2.2 T hM hT).trans hc
  · intro h b
    obtain ⟨hM,hS,hcost,_⟩ := lateCost_attained (D b) M
    refine ⟨support (D b) ⊔ M,hM,hS,?_⟩
    rw [hcost,lateCost_quotient_rank]
    exact h b

theorem mixed_budget_iff_intersection (D : B → K →ₗ[k] Z)
    (M : Submodule k (Module.Dual k K)) (c : ℕ) :
    (∀ b, ∃ T : Submodule k (Module.Dual k K), M ≤ T ∧ Sufficient (D b) T ∧
      Module.finrank k T - Module.finrank k M ≤ c) ↔
      ∀ b, Module.finrank k (support (D b)) ≤
        Module.finrank k (support (D b) ⊓ M : Submodule k (Module.Dual k K)) + c := by
  rw [mixed_budget_iff_quotient_rank]
  constructor <;> intro h b
  · have hb := h b
    rw [← lateCost_quotient_rank,lateCost_intersection] at hb
    omega
  · rw [← lateCost_quotient_rank,lateCost_intersection]
    have hb := h b
    omega

end Mixed


section FiniteTests
variable {k V C B I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup C] [Module k C]

/-- If the actual family of native linear maps lies in the span of a chosen
test family, then those same tests determine the full support. No polynomial
interpolation premise is built into this statement. -/
theorem range_join_eq_test_family (A : B → C →ₗ[k] V) (t : I → B)
    (h : ∀ b, A b ∈ Submodule.span k (Set.range (fun i => A (t i)))) :
    (⨆ b, (A b).range) = ⨆ i, (A (t i)).range := by
  let U : Submodule k V := ⨆ i, (A (t i)).range
  let W : Submodule k (C →ₗ[k] V) := {
    carrier := {f | ∀ x, f x ∈ U}
    zero_mem' := by intro x; exact U.zero_mem
    add_mem' := by
      intro f g hf hg x
      exact U.add_mem (hf x) (hg x)
    smul_mem' := by
      intro a f hf x
      exact U.smul_mem a (hf x) }
  have hs : Submodule.span k (Set.range (fun i => A (t i))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩ x
    exact (le_iSup (fun i => (A (t i)).range) i) ⟨x,rfl⟩
  have hsub : ∀ b, (A b).range ≤ U := by
    intro b v hv
    obtain ⟨x,rfl⟩ := hv
    exact hs (h b) x
  apply le_antisymm (iSup_le hsub)
  apply iSup_le
  intro i
  exact le_iSup (fun b => (A b).range) (t i)

variable [FiniteDimensional k V]

theorem finrank_finset_sup_bound (S : I → Submodule k V) (s : Finset I) :
    Module.finrank k (s.sup S : Submodule k V) ≤ ∑ i ∈ s, Module.finrank k (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_bound [Fintype I] (S : I → Submodule k V) :
    Module.finrank k (⨆ i, S i : Submodule k V) ≤ ∑ i, Module.finrank k (S i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact finrank_finset_sup_bound S Finset.univ

/-- A finite common linear test family gives the exact support span and the
h-times-rank upper bound used by the evaluation-degree argument. -/
theorem fixed_rank_bound_of_test_span [Fintype I]
    (A : B → C →ₗ[k] V) (t : I → B)
    (h : ∀ b, A b ∈ Submodule.span k (Set.range (fun i => A (t i))))
    (r : ℕ) (hr : ∀ b, Module.finrank k (A b).range ≤ r) :
    Module.finrank k (⨆ b, (A b).range : Submodule k V) ≤
      min (Module.finrank k V) (Fintype.card I * r) := by
  apply le_min (Submodule.finrank_le _)
  rw [range_join_eq_test_family A t h]
  have hh := finrank_iSup_bound (fun i => (A (t i)).range)
  apply hh.trans
  calc
    (∑ i, Module.finrank k (A (t i)).range) ≤ ∑ _i : I, r :=
      Finset.sum_le_sum (fun i _ => hr (t i))
    _ = Fintype.card I * r := by simp

end FiniteTests


section ValueFibres
variable {k K C L Z : Type*} [Field k] [AddCommGroup K] [Module k K]
  [AddCommGroup C] [Module k C] [AddCommGroup L] [Module k L]

/-- Equality on all translations by a direction, on the entire original carrier. -/
def TranslationInvisible (q : K → Z) (v : K) : Prop :=
  ∀ x, q (x+v) = q x

/-- The analogue on an actual affine fibre of the earlier readout. -/
def FibreInvisible (q : K → Z) (N : Submodule k K) (x₀ : K) (v : N) : Prop :=
  ∀ x : K, x-x₀ ∈ N → q (x+(v : K)) = q x

/-- Representatives of the same actual earlier readout value determine the
same affine fibre, hence the same translation-equality predicate. -/
theorem fibreInvisible_congr (q : K → Z) (N : Submodule k K) (x₀ x₁ : K)
    (h : x₁-x₀ ∈ N) (v : N) :
    FibreInvisible q N x₀ v ↔ FibreInvisible q N x₁ v := by
  have hf : ∀ x : K, x-x₀ ∈ N ↔ x-x₁ ∈ N := by
    intro x
    constructor
    · intro hx
      have h' : (x-x₀)-(x₁-x₀) ∈ N := N.sub_mem hx h
      convert h' using 1
      abel
    · intro hx
      have h' : (x-x₁)+(x₁-x₀) ∈ N := N.add_mem hx h
      convert h' using 1
      abel
  constructor
  · intro hx x hm
    exact hx x ((hf x).mpr hm)
  · intro hx x hm
    exact hx x ((hf x).mp hm)

/-- A direction is invisible globally exactly when it is invisible on every
actual affine fibre (using all representatives of earlier values). -/
theorem all_fibreInvisible_iff (q : K → Z) (N : Submodule k K) (v : N) :
    (∀ x₀, FibreInvisible q N x₀ v) ↔ TranslationInvisible q (v : K) := by
  constructor
  · intro h x
    exact h x x (by simp)
  · intro h x₀ x _
    exact h x

/-- Native coefficient kernels on actual value-conditioned fibres. The
mathematical theorem relating a particular coefficient map to translation
invisibility is supplied as hD; it is not presumed of arbitrary maps. -/
theorem local_kernel_agrees_on_equal_value
    (q : K → Z) (M : Submodule k (Module.Dual k K))
    (D : K → M.dualCoannihilator →ₗ[k] L)
    (hD : ∀ x₀ v, D x₀ v = 0 ↔ FibreInvisible q M.dualCoannihilator x₀ v)
    (x₀ x₁ : K) (h : ReadoutEqual M x₀ x₁) :
    (D x₀).ker = (D x₁).ker := by
  have h' : x₁-x₀ ∈ M.dualCoannihilator := by
    simpa using M.dualCoannihilator.neg_mem ((readoutEqual_iff_difference M x₀ x₁).mp h)
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,hD,hD]
  exact fibreInvisible_congr q M.dualCoannihilator x₀ x₁ h' v

theorem local_support_agrees_on_equal_value
    (q : K → Z) (M : Submodule k (Module.Dual k K))
    (D : K → M.dualCoannihilator →ₗ[k] L)
    (hD : ∀ x₀ v, D x₀ v = 0 ↔ FibreInvisible q M.dualCoannihilator x₀ v)
    (x₀ x₁ : K) (h : ReadoutEqual M x₀ x₁) :
    support (D x₀) = support (D x₁) := by
  rw [support_eq_ker_ann, support_eq_ker_ann,
    local_kernel_agrees_on_equal_value q M D hD x₀ x₁ h]

/-- Intersection of actual local coefficient kernels on all earlier-value
fibres equals the restriction of the global kernel. -/
theorem local_kernels_intersect_to_global_restriction
    (q : K → Z) (N : Submodule k K) (D : K →ₗ[k] C)
    (Dloc : K → N →ₗ[k] L)
    (hD : ∀ v, D v = 0 ↔ TranslationInvisible q v)
    (hLoc : ∀ x₀ v, Dloc x₀ v = 0 ↔ FibreInvisible q N x₀ v) :
    (⨅ x₀, (Dloc x₀).ker) = (D.comp N.subtype).ker := by
  ext v
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply,Submodule.subtype_apply,
    hD,hLoc]
  exact all_fibreInvisible_iff q N v

variable [FiniteDimensional k K]

/-- The minimum value-independent late support is the sum of all
value-dependent supports, exactly the restricted global covector support. -/
theorem value_support_join_eq_global_restriction
    (q : K → Z) (N : Submodule k K) (D : K →ₗ[k] C)
    (Dloc : K → N →ₗ[k] L)
    (hD : ∀ v, D v = 0 ↔ TranslationInvisible q v)
    (hLoc : ∀ x₀ v, Dloc x₀ v = 0 ↔ FibreInvisible q N x₀ v) :
    fixedSupport Dloc = (support D).map N.subtype.dualMap := by
  rw [fixedSupport_eq_ann_iInf,
    local_kernels_intersect_to_global_restriction q N D Dloc hD hLoc,
    ← support_eq_ker_ann]
  unfold support
  rw [← LinearMap.dualMap_comp_dualMap,LinearMap.range_comp]

end ValueFibres


section FibreSufficiency
variable {k K L C Z : Type*} [Field k] [AddCommGroup K] [Module k K]
  [AddCommGroup L] [Module k L] [AddCommGroup C] [Module k C]

/-- Literal equality of the original demanded map throughout one established
earlier-value affine fibre, at all new readout values. -/
def FibreSufficient (q : K → Z) (N : Submodule k K) (a : K)
    (T : Submodule k (Module.Dual k N)) : Prop :=
  ∀ y z : N, ReadoutEqual T y z → q (a+(y : K)) = q (a+(z : K))

/-- Exact sufficiency from a justified coefficient-kernel interpretation of a
possibly nonlinear demanded graph on an actual affine fibre. -/
theorem fibre_sufficient_iff_kernel
    (q : K → Z) (N : Submodule k K) (a : K)
    (D : N →ₗ[k] L)
    (hD : ∀ v, D v = 0 ↔ FibreInvisible q N a v)
    (T : Submodule k (Module.Dual k N)) :
    FibreSufficient q N a T ↔ T.dualCoannihilator ≤ D.ker := by
  constructor
  · intro hs v hv
    rw [LinearMap.mem_ker,hD]
    intro x hx
    let y : N := ⟨x-a,hx⟩
    have he : ReadoutEqual T (y+v) y := by
      rw [readoutEqual_iff_difference, add_sub_cancel_left]
      exact hv
    have hh := hs (y+v) y he
    change q (a+((y : K)+(v : K))) = q (a+(y : K)) at hh
    have h1 : a+((y : K)+(v : K)) = x+(v : K) := by
      dsimp [y]
      abel
    have h2 : a+(y : K) = x := by
      dsimp [y]
      abel
    rw [h1,h2] at hh
    exact hh
  · intro hs y z he
    let v : N := y-z
    have hv : v ∈ T.dualCoannihilator := (readoutEqual_iff_difference T y z).mp he
    have hv0 : D v = 0 := LinearMap.mem_ker.mp (hs hv)
    have hinv := (hD v).mp hv0
    have hx : (a+(z : K))-a ∈ N := by
      simp
    have hh := hinv (a+(z : K)) hx
    have h1 : a+(z : K)+(v : K) = a+(y : K) := by
      change a+(z : K)+((y : K)-(z : K)) = a+(y : K)
      abel
    rw [h1] at hh
    exact hh

variable [FiniteDimensional k K]

theorem fibre_sufficient_iff_support_le
    (q : K → Z) (N : Submodule k K) (a : K)
    (D : N →ₗ[k] L)
    (hD : ∀ v, D v = 0 ↔ FibreInvisible q N a v)
    (T : Submodule k (Module.Dual k N)) :
    FibreSufficient q N a T ↔ support D ≤ T := by
  rw [fibre_sufficient_iff_kernel q N a D hD T,
    ← sufficient_iff_kernel D T,sufficient_iff_support_le]

/-- When new marks may use the actual old value, pointwise minimum support
dimensions are the exact attained budget. -/
theorem value_contingent_budget_iff
    (q : K → Z) (N : Submodule k K)
    (Dloc : K → N →ₗ[k] L)
    (hLoc : ∀ a v, Dloc a v = 0 ↔ FibreInvisible q N a v)
    (c : ℕ) :
    (∀ a, ∃ T : Submodule k (Module.Dual k N), FibreSufficient q N a T ∧
      Module.finrank k T ≤ c) ↔
      ∀ a, Module.finrank k (support (Dloc a)) ≤ c := by
  constructor
  · intro h a
    obtain ⟨T,hT,hc⟩ := h a
    exact (Submodule.finrank_mono ((fibre_sufficient_iff_support_le q N a
      (Dloc a) (hLoc a) T).mp hT)).trans hc
  · intro h a
    exact ⟨support (Dloc a),(fibre_sufficient_iff_support_le q N a
      (Dloc a) (hLoc a) _).mpr le_rfl,h a⟩

/-- When new marks may not use the actual old value, their exact minimum
support is the restricted global support, even for a nonlinear demanded map
with separately justified global and local translation kernels. -/
theorem value_independent_budget_iff_restriction
    (q : K → Z) (N : Submodule k K) (D : K →ₗ[k] C)
    (Dloc : K → N →ₗ[k] L)
    (hD : ∀ v, D v = 0 ↔ TranslationInvisible q v)
    (hLoc : ∀ a v, Dloc a v = 0 ↔ FibreInvisible q N a v)
    (c : ℕ) :
    (∃ T : Submodule k (Module.Dual k N), (∀ a, FibreSufficient q N a T) ∧
      Module.finrank k T ≤ c) ↔
      Module.finrank k ((support D).map N.subtype.dualMap) ≤ c := by
  rw [← value_support_join_eq_global_restriction q N D Dloc hD hLoc]
  constructor
  · rintro ⟨T,hT,hc⟩
    have hsub : fixedSupport Dloc ≤ T := iSup_le (fun a =>
      (fibre_sufficient_iff_support_le q N a (Dloc a) (hLoc a) T).mp (hT a))
    exact (Submodule.finrank_mono hsub).trans hc
  · intro hc
    refine ⟨fixedSupport Dloc,?_,hc⟩
    intro a
    exact (fibre_sufficient_iff_support_le q N a (Dloc a) (hLoc a) _).mpr
      (le_iSup (fun t => support (Dloc t)) a)

end FibreSufficiency


section ActualStrictGap
variable {k : Type*} [Field k]

/-- Actual two-coordinate fibre demand q(z,(y₁,y₂)) = y₁ + z*y₂. -/
def pairDemand (z : k) : k × k →ₗ[k] k :=
  LinearMap.fst k k k + z • LinearMap.snd k k k

theorem pairDemand_apply (z : k) (y : k × k) :
    pairDemand z y = y.1 + z*y.2 := by
  simp [pairDemand]

theorem pairDemand_surjective (z : k) : Function.Surjective (pairDemand z) := by
  intro a
  exact ⟨(a,0),by simp [pairDemand_apply]⟩

/-- Every actual supplied early value z requires exactly one independently
retained residual covector. -/
theorem pairDemand_contingent_rank (z : k) :
    Module.finrank k (support (pairDemand z)) = 1 := by
  have hker : (pairDemand z).dualMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective (pairDemand_surjective z))
  have h := LinearMap.finrank_range_add_finrank_ker ((pairDemand z).dualMap)
  rw [hker] at h
  rw [finrank_bot,add_zero,Subspace.dual_finrank_eq,Module.finrank_self] at h
  exact h

/-- No nonzero direction is invisible for every value of z. -/
theorem pairDemand_joint_kernel :
    (⨅ z : k, (pairDemand z).ker) = (⊥ : Submodule k (k × k)) := by
  ext y
  rw [Submodule.mem_iInf,Submodule.mem_bot]
  constructor
  · intro h
    have h0 := LinearMap.mem_ker.mp (h 0)
    have h1 := LinearMap.mem_ker.mp (h 1)
    rw [pairDemand_apply,zero_mul,add_zero] at h0
    rw [pairDemand_apply,one_mul,h0,zero_add] at h1
    exact Prod.ext h0 h1
  · intro hy z
    simp [hy]

theorem pairDemand_fixed_rank :
    Module.finrank k (fixedSupport (pairDemand (k := k))) = 2 := by
  rw [fixedSupport_eq_ann_iInf,pairDemand_joint_kernel,Submodule.dualAnnihilator_bot,
    finrank_top,Subspace.dual_finrank_eq,Module.finrank_prod,Module.finrank_self]

/-- Strictly more independent marks are needed when the later type may not
use the actual early coordinate, even for the displayed elementary bilinear
scalar demand. Both budgets are exact, not merely bounds. -/
theorem pairDemand_strict_budget :
    (∀ z : k, ∃ M : Submodule k (Module.Dual k (k × k)),
      Sufficient (pairDemand z) M ∧ Module.finrank k M ≤ 1) ∧
    ¬ (∃ M : Submodule k (Module.Dual k (k × k)),
      (∀ z : k, Sufficient (pairDemand z) M) ∧ Module.finrank k M ≤ 1) := by
  constructor
  · rw [contingent_budget_iff]
    intro z
    rw [pairDemand_contingent_rank]
  · rw [fixed_budget_iff,pairDemand_fixed_rank]
    omega

end ActualStrictGap

end DeferredMarks

namespace LinkedQuadratic

section Readings
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] Module.Dual ℝ V

/-- Actual residual reading law: the invertible comparison fixes anchors
pointwise and its differences lie in the declared readout kernel. -/
def Admitted (H K : Submodule ℝ V) (g : V ≃ₗ[ℝ] V) : Prop :=
  (∀ x ∈ H, g x = x) ∧ ∀ x, g x - x ∈ K

theorem admitted_refl (H K : Submodule ℝ V) :
    Admitted H K (LinearEquiv.refl ℝ V) := by
  constructor
  · intro x hx
    rfl
  · intro x
    simp

/-- The actual rank-one difference family, as a linear map on the supplied
native carrier. -/
def rankOne (v : V) (ell : Module.Dual ℝ V) (t : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + t • ell.smulRight v

theorem rankOne_apply (v : V) (ell : Module.Dual ℝ V) (t : ℝ) (x : V) :
    rankOne v ell t x = x + (t * ell x) • v := by
  simp [rankOne, smul_smul]

theorem rankOne_composition_inverse (v : V) (ell : Module.Dual ℝ V) (t u : ℝ)
    (h : t + u + t*u*ell v = 0) :
    (rankOne v ell t).comp (rankOne v ell u) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change rankOne v ell t (rankOne v ell u x) = x
  rw [rankOne_apply v ell t (rankOne v ell u x),rankOne_apply v ell u x]
  simp only [map_add,map_smul,smul_eq_mul]
  rw [add_assoc, ← add_smul]
  have hz : u*ell x + t*(ell x + (u*ell x)*ell v) = 0 := by
    calc
      _ = (t+u+t*u*ell v)*ell x := by ring
      _ = 0 := by rw [h,zero_mul]
  rw [hz,zero_smul,add_zero]

/-- Except at the one possible scalar determinant root, the rank-one map
is a literal linear equivalence. Its inverse is the explicit rank-one map. -/
noncomputable def rankOneEquiv (v : V) (ell : Module.Dual ℝ V) (t : ℝ)
    (ht : 1+t*ell v ≠ 0) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (rankOne v ell t) (rankOne v ell (-t/(1+t*ell v)))
    (rankOne_composition_inverse v ell t _ (by field_simp; ring))
    (rankOne_composition_inverse v ell _ t (by field_simp; ring))

theorem rankOneEquiv_apply (v : V) (ell : Module.Dual ℝ V) (t : ℝ)
    (ht : 1+t*ell v ≠ 0) (x : V) :
    rankOneEquiv v ell t ht x = x+(t*ell x) • v := by
  exact rankOne_apply v ell t x

theorem rankOneEquiv_admitted (H K : Submodule ℝ V)
    (v : V) (hv : v ∈ K) (ell : Module.Dual ℝ V) (hell : ell ∈ H.dualAnnihilator)
    (t : ℝ) (ht : 1+t*ell v ≠ 0) :
    Admitted H K (rankOneEquiv v ell t ht) := by
  constructor
  · intro x hx
    rw [rankOneEquiv_apply,(Submodule.mem_dualAnnihilator ell).mp hell x hx,
      mul_zero,zero_smul,add_zero]
  · intro x
    rw [rankOneEquiv_apply,add_sub_cancel_left]
    exact K.smul_mem _ hv

theorem separating_covector (H : Submodule ℝ V) (x : V) (hx : x ∉ H) :
    ∃ ell : Module.Dual ℝ V, ell ∈ H.dualAnnihilator ∧ ell x = 1 := by
  classical
  have h : x ∉ H.dualAnnihilator.dualCoannihilator := by
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq]
  rw [Submodule.mem_dualCoannihilator] at h
  push Not at h
  obtain ⟨ell,hell,hn⟩ := h
  refine ⟨(ell x)⁻¹ • ell, H.dualAnnihilator.smul_mem _ hell,?_⟩
  simp [LinearMap.smul_apply,smul_eq_mul,hn]

theorem exists_unanchored (H L : Submodule ℝ V) (h : ¬ L ≤ H) :
    ∃ v : V, v ∈ L ∧ v ∉ H := by
  classical
  by_contra! hn
  exact h (fun x hx => hn x hx)

end Readings


section ScalarLaws

/-- An affine real pencil that is nonnegative in both unbounded directions
outside at most one excluded value has zero slope. -/
theorem affine_nonnegative_off_root (a b d : ℝ)
    (h : ∀ t : ℝ, 1+t*d ≠ 0 → 0 ≤ a+t*b) : b = 0 := by
  classical
  by_contra hb
  let u : ℝ := -(a+|b|+1)/b
  have hu : a+u*b = -|b|-1 := by
    dsimp [u]
    field_simp
    ring
  have hv : a+(u+1)*b = -|b|-1+b := by
    calc
      _ = (a+u*b)+b := by ring
      _ = _ := by rw [hu]
  by_cases hvalid : 1+u*d ≠ 0
  · have hpos := h u hvalid
    linarith [abs_nonneg b]
  · push Not at hvalid
    have hvalid' : 1+(u+1)*d ≠ 0 := by
      intro h'
      have hd : d=0 := by nlinarith
      rw [hd,mul_zero,add_zero] at hvalid
      norm_num at hvalid
    have hpos := h (u+1) hvalid'
    linarith [le_abs_self b]

/-- Exact coefficient comparison for a real quadratic on every admissible
rank-one parameter, allowing the single excluded invertibility root. -/
theorem quadratic_constant_off_root (a b c d z : ℝ)
    (h : ∀ t : ℝ, 1+t*z ≠ 0 → a+t*b+t^2*c=d) :
    a=d ∧ b=0 ∧ c=0 := by
  have hzero := h 0 (by norm_num)
  norm_num at hzero
  refine ⟨hzero,?_,?_⟩ <;> {
    by_cases h₁ : 1+z ≠ 0 ∧ 1-z ≠ 0
    · have hp := h 1 (by simpa using h₁.1)
      have hm := h (-1) (by simpa [sub_eq_add_neg] using h₁.2)
      norm_num at hp hm
      linarith
    · have h₂p : 1+2*z ≠ 0 := by
        intro hz
        apply h₁
        constructor <;> intro hh <;> linarith
      have h₂m : 1-2*z ≠ 0 := by
        intro hz
        apply h₁
        constructor <;> intro hh <;> linarith
      have hp := h 2 h₂p
      have hm := h (-2) (by simpa [sub_eq_add_neg,neg_mul] using h₂m)
      norm_num at hp hm
      linarith
  }

end ScalarLaws


section Forms
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def PSD (M : Form V) : Prop :=
  (∀ x y, M x y = M y x) ∧ ∀ x, 0 ≤ M x x

theorem diagonal_add_smul (M : Form V) (x y : V) (t : ℝ) :
    M (x+t • y) (x+t • y) =
      M x x + t*(M x y+M y x)+t^2*M y y := by
  simp [map_add,map_smul,smul_eq_mul]
  ring

/-- A zero diagonal direction of a symmetric PSD form is in its full
native kernel, not merely invisible on the old restriction. -/
theorem PSD.zero_diagonal_mem_kernel (M : Form V) (hM : PSD M)
    (x : V) (hx : M x x = 0) : x ∈ M.ker := by
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  change M x y = 0
  have h : ∀ t : ℝ, 1+t*0 ≠ 0 → 0 ≤ M y y+t*(M y x+M x y) := by
    intro t _
    have hh := hM.2 (y+t • x)
    rw [diagonal_add_smul,hx,mul_zero,add_zero] at hh
    exact hh
  have hs := affine_nonnegative_off_root (M y y) (M y x+M x y) 0 h
  linarith [hM.1 x y]

section KernelInvariance
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem map_invariant_of_kill_kernel (D : V →ₗ[ℝ] W)
    (H K : Submodule ℝ V) (g : V ≃ₗ[ℝ] V)
    (hg : Admitted H K g) (hK : K ≤ D.ker) (x : V) :
    D (g x) = D x := by
  have hz := LinearMap.mem_ker.mp (hK (hg.2 x))
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

end KernelInvariance

theorem form_invariant_of_kill_kernel (M : Form V) (hM : PSD M)
    (H K : Submodule ℝ V) (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g)
    (hK : K ≤ M.ker) (u v : V) :
    M (g u) (g v) = M u v := by
  have hu := map_invariant_of_kill_kernel M H K g hg hK u
  have hv := map_invariant_of_kill_kernel M H K g hg hK v
  rw [hu,hM.1 u (g v),hv,hM.1 v u]

/-- The stipulated dependent carrier L is compared using the same actual
reading on both occurrences. The protected ambient form M itself is fixed. -/
def CommonAmbient (H K L : Submodule ℝ V) (Q M : Form V) : Prop :=
  PSD M ∧ ∀ g : V ≃ₗ[ℝ] V, Admitted H K g →
    ∀ u ∈ L, ∀ v ∈ L, M (g u) (g v) = Q u v

/-- Exact common ambient record law (th:M): either the entire dependent
carrier is anchored, or the entire shared difference kernel is radical. -/
theorem commonAmbient_iff (H K L : Submodule ℝ V) (Q M : Form V) :
    CommonAmbient H K L Q M ↔ PSD M ∧
      (∀ u ∈ L, ∀ v ∈ L, M u v = Q u v) ∧ (L ≤ H ∨ K ≤ M.ker) := by
  constructor
  · rintro ⟨hM,hCommon⟩
    have hBase : ∀ u ∈ L, ∀ v ∈ L, M u v = Q u v :=
      fun u hu v hv => hCommon (LinearEquiv.refl ℝ V) (admitted_refl H K) u hu v hv
    refine ⟨hM,hBase,?_⟩
    by_cases hLH : L ≤ H
    · exact Or.inl hLH
    · right
      obtain ⟨a,ha,hna⟩ := exists_unanchored H L hLH
      obtain ⟨ell,hell,hea⟩ := separating_covector H a hna
      intro k hk
      have hquad : ∀ t : ℝ, 1+t*ell k ≠ 0 →
          M a a+t*(M a k+M k a)+t^2*M k k=Q a a := by
        intro t ht
        have he := hCommon (rankOneEquiv k ell t ht)
          (rankOneEquiv_admitted H K k hk ell hell t ht) a ha a ha
        rw [rankOneEquiv_apply,hea,mul_one,diagonal_add_smul] at he
        exact he
      have hs := quadratic_constant_off_root
        (M a a) (M a k+M k a) (M k k) (Q a a) (ell k) hquad
      exact PSD.zero_diagonal_mem_kernel M hM k hs.2.2
  · rintro ⟨hM,hBase,h⟩
    refine ⟨hM,?_⟩
    intro g hg u hu v hv
    rcases h with hLH | hK
    · rw [hg.1 u (hLH hu),hg.1 v (hLH hv)]
      exact hBase u hu v hv
    · rw [form_invariant_of_kill_kernel M hM H K g hg hK]
      exact hBase u hu v hv

/-- The source statement with its actual dependent carrier coming from
the supplied linear map A, not an unconnected subspace label. -/
theorem commonAmbient_kernel_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q M : Form V) :
    CommonAmbient H K A.ker Q M ↔ PSD M ∧
      (∀ u v, A u = 0 → A v = 0 → M u v = Q u v) ∧
      (A.ker ≤ H ∨ K ≤ M.ker) := by
  rw [commonAmbient_iff]
  simp only [LinearMap.mem_ker]
  constructor
  · rintro ⟨hM,hEq,hK⟩
    exact ⟨hM,fun u v hu hv => hEq u hu v hv,hK⟩
  · rintro ⟨hM,hEq,hK⟩
    exact ⟨hM,fun u hu v hv => hEq u v hu hv,hK⟩

end Forms


section NativeTransport
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Actual bilinear pullback in the supplied reading, without choosing
an inner product or identifying a dual with its carrier. -/
def pullback (Q : Form V) (g : V ≃ₗ[ℝ] V) : Form V :=
  g.toLinearMap.dualMap.comp (Q.comp g.toLinearMap)

theorem pullback_apply (Q : Form V) (g : V ≃ₗ[ℝ] V) (u v : V) :
    pullback Q g u v = Q (g u) (g v) := by
  rfl

theorem psd_pullback_iff (Q : Form V) (g : V ≃ₗ[ℝ] V) :
    PSD (pullback Q g) ↔ PSD Q := by
  constructor
  · intro h
    constructor
    · intro u v
      simpa [pullback_apply] using h.1 (g.symm u) (g.symm v)
    · intro u
      simpa [pullback_apply] using h.2 (g.symm u)
  · intro h
    constructor
    · intro u v
      exact h.1 (g u) (g v)
    · intro u
      exact h.2 (g u)

/-- The actual earlier map in protected common coordinates. -/
def transportMap (A : V →ₗ[ℝ] W) (g : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] W :=
  A.comp g.symm.toLinearMap

/-- The actual interpreted quadratic form in protected common coordinates. -/
def transportForm (Q : Form V) (g : V ≃ₗ[ℝ] V) : Form V :=
  pullback Q g.symm

theorem transportMap_apply (A : V →ₗ[ℝ] W) (g : V ≃ₗ[ℝ] V) (v : V) :
    transportMap A g v = A (g.symm v) := by
  rfl

theorem transportForm_apply (Q : Form V) (g : V ≃ₗ[ℝ] V) (u v : V) :
    transportForm Q g u v = Q (g.symm u) (g.symm v) := by
  rfl

/-- The dependent actual carrier really is the image of the old kernel
under the same reading. -/
theorem transported_kernel_eq_image (A : V →ₗ[ℝ] W) (g : V ≃ₗ[ℝ] V) :
    (transportMap A g).ker = A.ker.map g.toLinearMap := by
  ext v
  rw [LinearMap.mem_ker,transportMap_apply,Submodule.mem_map]
  constructor
  · intro h
    exact ⟨g.symm v,LinearMap.mem_ker.mpr h,g.apply_symm_apply v⟩
  · rintro ⟨u,hu,hur⟩
    have he : u=g.symm v := by
      rw [← hur]
      exact (g.symm_apply_apply u).symm
    rw [← he]
    exact LinearMap.mem_ker.mp hu

def InterpretedAmbient (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q M : Form V) : Prop :=
  PSD M ∧ ∀ g : V ≃ₗ[ℝ] V, Admitted H K g →
    ∀ u v, transportMap A g u = 0 → transportMap A g v = 0 →
      M u v = transportForm Q g u v

/-- Equality on the actually moving dependent carrier is exactly the
pulled-back comparison law already proved. -/
theorem interpretedAmbient_iff_commonAmbient
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q M : Form V) :
    InterpretedAmbient H K A Q M ↔ CommonAmbient H K A.ker Q M := by
  constructor
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro g hg u hu v hv
    have hu' : transportMap A g (g u) = 0 := by
      simpa [transportMap_apply] using LinearMap.mem_ker.mp hu
    have hv' : transportMap A g (g v) = 0 := by
      simpa [transportMap_apply] using LinearMap.mem_ker.mp hv
    simpa [transportForm_apply] using h g hg (g u) (g v) hu' hv'
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro g hg u v hu hv
    have hu' : g.symm u ∈ A.ker := by
      simpa [transportMap_apply,LinearMap.mem_ker] using hu
    have hv' : g.symm v ∈ A.ker := by
      simpa [transportMap_apply,LinearMap.mem_ker] using hv
    simpa [transportForm_apply] using h g hg (g.symm u) hu' (g.symm v) hv'

/-- Exact theorem for the source's actual interpreted map and restricted form. -/
theorem interpretedAmbient_iff
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q M : Form V) :
    InterpretedAmbient H K A Q M ↔ PSD M ∧
      (∀ u v, A u=0 → A v=0 → M u v=Q u v) ∧
      (A.ker ≤ H ∨ K ≤ M.ker) := by
  rw [interpretedAmbient_iff_commonAmbient,commonAmbient_kernel_iff]

end NativeTransport


section LiteralPencils
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual affine pullback pencil with one protected coefficient map.
The first slot of S is the slot transformed by the shared reading. -/
def pencil (Q S : Form V) (g : V ≃ₗ[ℝ] V) : Form V :=
  Q + S.comp g.toLinearMap + (S.comp g.toLinearMap).flip

theorem pencil_apply (Q S : Form V) (g : V ≃ₗ[ℝ] V) (u v : V) :
    pencil Q S g u v = Q u v + S (g u) v + S (g v) u := by
  rfl

theorem pencil_rankOne_diagonal (Q S : Form V) (k : V) (ell : Module.Dual ℝ V)
    (t : ℝ) (ht : 1+t*ell k ≠ 0) (v : V) :
    pencil Q S (rankOneEquiv k ell t ht) v v =
      pencil Q S (LinearEquiv.refl ℝ V) v v + t*(2*ell v*S k v) := by
  simp only [pencil_apply,rankOneEquiv_apply,LinearEquiv.refl_apply,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem pencil_constant_of_anchored (H K : Submodule ℝ V) (Q S : Form V)
    (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g) (hH : H=⊤) :
    pencil Q S g = pencil Q S (LinearEquiv.refl ℝ V) := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have hu : u ∈ H := by rw [hH]; exact Submodule.mem_top
  have hv : v ∈ H := by rw [hH]; exact Submodule.mem_top
  simp [pencil_apply,hg.1 u hu,hg.1 v hv]

theorem pencil_constant_of_kill_kernel (H K : Submodule ℝ V) (Q S : Form V)
    (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g) (hK : K ≤ S.ker) :
    pencil Q S g = pencil Q S (LinearEquiv.refl ℝ V) := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have hu := map_invariant_of_kill_kernel S H K g hg hK u
  have hv := map_invariant_of_kill_kernel S H K g hg hK v
  simp [pencil_apply,hu,hv]

/-- All readings must have PSD outputs, but these literal outputs are
not required to be the same actual ambient form. -/
def CommonPencil (H K : Submodule ℝ V) (Q S : Form V) : Prop :=
  ∀ g : V ≃ₗ[ℝ] V, Admitted H K g → PSD (pencil Q S g)

/-- Exact common-literal record law for the affine pencil: the shared kernel
must be annihilated by the actual coefficient map unless every direction
is already anchored. -/
theorem commonPencil_iff (H K : Submodule ℝ V) (Q S : Form V) :
    CommonPencil H K Q S ↔
      PSD (pencil Q S (LinearEquiv.refl ℝ V)) ∧ (H=⊤ ∨ K ≤ S.ker) := by
  constructor
  · intro h
    refine ⟨h (LinearEquiv.refl ℝ V) (admitted_refl H K),?_⟩
    by_cases ht : H=⊤
    · exact Or.inl ht
    · right
      have hnt : ¬ (⊤ : Submodule ℝ V) ≤ H :=
        fun hh => ht (le_antisymm le_top hh)
      obtain ⟨a,_,hna⟩ := exists_unanchored H ⊤ hnt
      obtain ⟨ell,hell,hea⟩ := separating_covector H a hna
      intro k hk
      have hp : ∀ v : V, ell v * S k v = 0 := by
        intro v
        have ha : ∀ t : ℝ, 1+t*ell k ≠ 0 →
            0 ≤ pencil Q S (LinearEquiv.refl ℝ V) v v + t*(2*ell v*S k v) := by
          intro t htr
          have he := (h (rankOneEquiv k ell t htr)
            (rankOneEquiv_admitted H K k hk ell hell t htr)).2 v
          rw [pencil_rankOne_diagonal] at he
          exact he
        have hz := affine_nonnegative_off_root
          (pencil Q S (LinearEquiv.refl ℝ V) v v) (2*ell v*S k v) (ell k) ha
        nlinarith
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro v
      change S k v = 0
      have ha0 : S k a=0 := by simpa [hea] using hp a
      by_cases hv : ell v=0
      · have hsum := hp (a+v)
        rw [map_add,hea,hv,add_zero,map_add,ha0,zero_add,one_mul] at hsum
        exact hsum
      · exact (mul_eq_zero.mp (hp v)).resolve_left hv
  · rintro ⟨hBase,h⟩ g hg
    rcases h with hH | hK
    · rw [pencil_constant_of_anchored H K Q S g hg hH]
      exact hBase
    · rw [pencil_constant_of_kill_kernel H K Q S g hg hK]
      exact hBase

end LiteralPencils


section NativeLiteral
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A*X with the native dual retained, not a metric or basis identification. -/
def correction (A : V →ₗ[ℝ] W) (X : V →ₗ[ℝ] Module.Dual ℝ W) : Form V :=
  A.dualMap.comp X

theorem correction_apply (A : V →ₗ[ℝ] W) (X : V →ₗ[ℝ] Module.Dual ℝ W) (u v : V) :
    correction A X u v = X u (A v) := by
  rfl

/-- The actual output form Q_g + A_g*X + X*A_g in common coordinates,
with the same protected literal X at every reading. -/
def literalOutput (A : V →ₗ[ℝ] W) (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W)
    (g : V ≃ₗ[ℝ] V) : Form V :=
  pencil (transportForm Q g) (correction (transportMap A g) X) (LinearEquiv.refl ℝ V)

/-- Pulling the actual output back gives exactly the affine pencil from the
source theorem. This is an identity of bilinear forms. -/
theorem pullback_literalOutput_eq_pencil (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) (g : V ≃ₗ[ℝ] V) :
    pullback (literalOutput A Q X g) g = pencil Q (correction A X) g := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp [pullback_apply,literalOutput,pencil_apply,transportForm_apply,
    correction_apply,transportMap_apply]

/-- Pullback along an actual isomorphism is injective on protected forms. -/
theorem pullback_injective (g : V ≃ₗ[ℝ] V) :
    Function.Injective (fun M : Form V => pullback M g) := by
  intro M N h
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have he := congrArg (fun Q : Form V => Q (g.symm u) (g.symm v)) h
  simpa [pullback_apply] using he

theorem pullback_refl (M : Form V) :
    pullback M (LinearEquiv.refl ℝ V) = M := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rfl

theorem literal_output_is_base_congruence
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W)
    (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g) (hK : K ≤ (correction A X).ker) :
    literalOutput A Q X g = transportForm (pencil Q (correction A X) (LinearEquiv.refl ℝ V)) g := by
  apply pullback_injective g
  change pullback (literalOutput A Q X g) g = _
  rw [pullback_literalOutput_eq_pencil,pencil_constant_of_kill_kernel H K Q (correction A X) g hg hK]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp [pullback_apply,transportForm_apply]

def InterpretedLiteral (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) : Prop :=
  ∀ g : V ≃ₗ[ℝ] V, Admitted H K g → PSD (literalOutput A Q X g)

theorem interpretedLiteral_iff_commonPencil
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W) :
    InterpretedLiteral H K A Q X ↔ CommonPencil H K Q (correction A X) := by
  constructor
  · intro h g hg
    rw [← pullback_literalOutput_eq_pencil]
    exact (psd_pullback_iff _ g).mpr (h g hg)
  · intro h g hg
    apply (psd_pullback_iff _ g).mp
    rw [pullback_literalOutput_eq_pencil]
    exact h g hg

/-- Exact interpreted common literal record criterion (th:X), including
the actual A*X kernel rather than the kernel of X itself. -/
theorem interpretedLiteral_iff
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W) :
    InterpretedLiteral H K A Q X ↔
      PSD (pencil Q (correction A X) (LinearEquiv.refl ℝ V)) ∧
      (H=⊤ ∨ K ≤ (correction A X).ker) := by
  rw [interpretedLiteral_iff_commonPencil,commonPencil_iff]

end NativeLiteral


section Tied
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem pullback_constant_of_anchored (H K : Submodule ℝ V) (M : Form V)
    (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g) (hH : H=⊤) :
    pullback M g = M := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have hu : u ∈ H := by rw [hH]; exact Submodule.mem_top
  have hv : v ∈ H := by rw [hH]; exact Submodule.mem_top
  rw [pullback_apply,hg.1 u hu,hg.1 v hv]

theorem pullback_constant_of_kill_kernel (H K : Submodule ℝ V) (M : Form V)
    (hM : PSD M) (g : V ≃ₗ[ℝ] V) (hg : Admitted H K g) (hK : K ≤ M.ker) :
    pullback M g = M := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [pullback_apply,form_invariant_of_kill_kernel M hM H K g hg hK]

/-- Both actual records must be retained and tied by the form equality. -/
def CommonTied (H K : Submodule ℝ V) (Q S M : Form V) : Prop :=
  PSD M ∧ ∀ g : V ≃ₗ[ℝ] V, Admitted H K g → pullback M g = pencil Q S g

theorem commonTied_implies_commonPencil (H K : Submodule ℝ V) (Q S M : Form V)
    (h : CommonTied H K Q S M) : CommonPencil H K Q S := by
  intro g hg
  rw [← h.2 g hg]
  exact (psd_pullback_iff _ g).mpr h.1

/-- Exact tied common record law: requires both actual annihilation
obligations unless the reading is fully anchored. -/
theorem commonTied_iff (H K : Submodule ℝ V) (Q S M : Form V) :
    CommonTied H K Q S M ↔
      PSD M ∧ M = pencil Q S (LinearEquiv.refl ℝ V) ∧
      (H=⊤ ∨ K ≤ M.ker ∧ K ≤ S.ker) := by
  constructor
  · intro h
    have hM := h.1
    have hBase := h.2 (LinearEquiv.refl ℝ V) (admitted_refl H K)
    rw [pullback_refl] at hBase
    refine ⟨hM,hBase,?_⟩
    by_cases hH : H=⊤
    · exact Or.inl hH
    · right
      have hP := (commonPencil_iff H K Q S).mp
        (commonTied_implies_commonPencil H K Q S M h)
      have hS : K ≤ S.ker := hP.2.resolve_left hH
      refine ⟨?_,hS⟩
      have hCommonM : CommonAmbient H K ⊤ M M := by
        refine ⟨hM,?_⟩
        intro g hg u hu v hv
        have hEq : pullback M g = M := by
          rw [h.2 g hg,pencil_constant_of_kill_kernel H K Q S g hg hS,←hBase]
        have hApp := congrArg (fun B : Form V => B u v) hEq
        simpa [pullback_apply] using hApp
      have hM' := (commonAmbient_iff H K ⊤ M M).mp hCommonM
      have hnt : ¬ (⊤ : Submodule ℝ V) ≤ H :=
        fun hh => hH (le_antisymm le_top hh)
      exact hM'.2.2.resolve_left hnt
  · rintro ⟨hM,hBase,h⟩
    refine ⟨hM,?_⟩
    intro g hg
    rcases h with hH | ⟨hK,hS⟩
    · rw [pullback_constant_of_anchored H K M g hg hH,
        pencil_constant_of_anchored H K Q S g hg hH]
      exact hBase
    · rw [pullback_constant_of_kill_kernel H K M hM g hg hK,
        pencil_constant_of_kill_kernel H K Q S g hg hS]
      exact hBase

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def InterpretedTied (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W)
    (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W) (M : Form V) : Prop :=
  PSD M ∧ ∀ g : V ≃ₗ[ℝ] V, Admitted H K g → M = literalOutput A Q X g

theorem interpretedTied_iff_commonTied (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W)
    (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W) (M : Form V) :
    InterpretedTied H K A Q X M ↔ CommonTied H K Q (correction A X) M := by
  constructor
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro g hg
    rw [h g hg,pullback_literalOutput_eq_pencil]
  · rintro ⟨hM,h⟩
    refine ⟨hM,?_⟩
    intro g hg
    apply pullback_injective g
    change pullback M g = pullback (literalOutput A Q X g) g
    rw [h g hg,pullback_literalOutput_eq_pencil]

theorem interpretedTied_iff (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W)
    (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W) (M : Form V) :
    InterpretedTied H K A Q X M ↔
      PSD M ∧ M = pencil Q (correction A X) (LinearEquiv.refl ℝ V) ∧
      (H=⊤ ∨ K ≤ M.ker ∧ K ≤ (correction A X).ker) := by
  rw [interpretedTied_iff_commonTied,commonTied_iff]

end Tied


section MixedGraph
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]

/-- Actual full linear graph equality using the identical admitted reading law. -/
def InterpretedGraph (H K : Submodule ℝ V) (F : V →ₗ[ℝ] Z) : Prop :=
  ∀ g : V ≃ₗ[ℝ] V, Admitted H K g → transportMap F g = F

theorem interpretedGraph_iff (H K : Submodule ℝ V) (F : V →ₗ[ℝ] Z) :
    InterpretedGraph H K F ↔ H=⊤ ∨ K ≤ F.ker := by
  constructor
  · intro h
    by_cases hH : H=⊤
    · exact Or.inl hH
    · right
      have hnt : ¬ (⊤ : Submodule ℝ V) ≤ H :=
        fun hh => hH (le_antisymm le_top hh)
      obtain ⟨a,_,hna⟩ := exists_unanchored H ⊤ hnt
      obtain ⟨ell,hell,hea⟩ := separating_covector H a hna
      intro k hk
      have ht : ∃ t : ℝ, t≠0 ∧ 1+t*ell k≠0 := by
        by_cases h1 : 1+1*ell k≠0
        · exact ⟨1,by norm_num,h1⟩
        · push Not at h1
          refine ⟨2,by norm_num,?_⟩
          intro h2
          linarith
      obtain ⟨t,ht0,htr⟩ := ht
      let g := rankOneEquiv k ell t htr
      have hg : Admitted H K g := rankOneEquiv_admitted H K k hk ell hell t htr
      have he := congrArg (fun D : V →ₗ[ℝ] Z => D (g a)) (h g hg)
      have ha : F (g a) = F a := by
        simpa [transportMap_apply] using he.symm
      change F (rankOneEquiv k ell t htr a) = F a at ha
      rw [rankOneEquiv_apply,hea,mul_one,map_add,map_smul] at ha
      have hz : t • F k = 0 := by
        have hh : F a + t • F k = F a + 0 := by simpa using ha
        exact add_left_cancel hh
      exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hz).resolve_left ht0)
  · intro h g hg
    apply LinearMap.ext
    intro x
    rw [transportMap_apply]
    rcases h with hH | hK
    · have hx : g.symm x ∈ H := by rw [hH]; exact Submodule.mem_top
      have he := hg.1 (g.symm x) hx
      rw [g.apply_symm_apply] at he
      rw [← he]
    · have he := map_invariant_of_kill_kernel F H K g hg hK (g.symm x)
      simpa using he.symm

/-- In a genuinely common literal graph+quadratic demand, the residual
kernel must lie in the actual intersection of both native kernels. -/
theorem joint_graph_literal_iff (H K : Submodule ℝ V)
    (F : V →ₗ[ℝ] Z) (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) :
    InterpretedGraph H K F ∧ InterpretedLiteral H K A Q X ↔
    PSD (pencil Q (correction A X) (LinearEquiv.refl ℝ V)) ∧
      (H=⊤ ∨ K ≤ (F.ker ⊓ (correction A X).ker : Submodule ℝ V)) := by
  rw [interpretedGraph_iff,interpretedLiteral_iff,le_inf_iff]
  tauto

/-- Tied actual forms add a further independently consumed annihilation
requirement to the same common residual kernel. -/
theorem joint_graph_tied_iff (H K : Submodule ℝ V)
    (F : V →ₗ[ℝ] Z) (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) (M : Form V) :
    InterpretedGraph H K F ∧ InterpretedTied H K A Q X M ↔
    PSD M ∧ M = pencil Q (correction A X) (LinearEquiv.refl ℝ V) ∧
      (H=⊤ ∨ K ≤ (F.ker ⊓ M.ker ⊓ (correction A X).ker : Submodule ℝ V)) := by
  rw [interpretedGraph_iff,interpretedTied_iff,le_inf_iff,le_inf_iff]
  tauto

theorem correction_vanishes_on_dependent_kernel (A : V →ₗ[ℝ] W)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) (u v : V) (hv : A v=0) :
    correction A X u v=0 := by
  rw [correction_apply,hv,map_zero]

/-- Literal proof evidence implies the underlying dependent quadratic truth;
the extra common-record condition is not needed to infer the root truth. -/
theorem interpretedLiteral_implies_root_truth (H K : Submodule ℝ V)
    (A : V →ₗ[ℝ] W) (Q : Form V) (X : V →ₗ[ℝ] Module.Dual ℝ W)
    (h : InterpretedLiteral H K A Q X) :
    ∀ v, A v=0 → 0 ≤ Q v v := by
  intro v hv
  have hbase := (interpretedLiteral_iff H K A Q X).mp h
  have hp := hbase.1.2 v
  rw [pencil_apply,LinearEquiv.refl_apply,correction_vanishes_on_dependent_kernel A X v v hv,
    add_zero,add_zero] at hp
  exact hp

end MixedGraph


section NecessaryExistence
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The excluded rank-one parameter is genuinely singular. -/
theorem rankOne_not_injective_at_root (k : V) (ell : Module.Dual ℝ V) (t : ℝ)
    (h : 1+t*ell k=0) : ¬ Function.Injective (rankOne k ell t) := by
  intro hinj
  have hk : k≠0 := by
    intro hk
    rw [hk,map_zero,mul_zero,add_zero] at h
    norm_num at h
  have he : rankOne k ell t k = rankOne k ell t 0 := by
    rw [rankOne_apply,map_zero]
    calc
      k+(t*ell k) • k = (1+t*ell k) • k := by rw [add_smul,one_smul]
      _ = 0 := by rw [h,zero_smul]
  exact hk (hinj he)

theorem rankOne_bijective_iff (k : V) (ell : Module.Dual ℝ V) (t : ℝ) :
    Function.Bijective (rankOne k ell t) ↔ 1+t*ell k≠0 := by
  constructor
  · intro h hz
    exact rankOne_not_injective_at_root k ell t hz h.1
  · intro ht
    exact (rankOneEquiv k ell t ht).bijective

/-- Necessary obstruction for existence of a common ambient extension:
a shared old direction must have zero restricted form in the unanchored case. -/
theorem commonAmbient_overlap_necessary
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q M : Form V)
    (h : InterpretedAmbient H K A Q M) (hna : ¬ A.ker ≤ H) :
    ∀ u ∈ (A.ker ⊓ K : Submodule ℝ V), ∀ v ∈ A.ker, Q u v=0 := by
  have h' := (interpretedAmbient_iff H K A Q M).mp h
  have hK := h'.2.2.resolve_left hna
  intro u hu v hv
  have huK : u ∈ K := hu.2
  have hM := LinearMap.mem_ker.mp (hK huK)
  have hQ := h'.2.1 u v (LinearMap.mem_ker.mp hu.1) (LinearMap.mem_ker.mp hv)
  rw [hM] at hQ
  simpa using hQ.symm

/-- Necessary half of the two-kernel positivity/existence law. All shared
zero-square directions must be globally radical in Q, not just on the old
dependent subspace. No sufficiency or rank-minimum conclusion is used. -/
theorem literal_nonfullyanchored_necessary
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) (h : InterpretedLiteral H K A Q X) (hH : H≠⊤) :
    (∀ k ∈ K, 0 ≤ Q k k) ∧
    ∀ j ∈ (A.ker ⊓ K : Submodule ℝ V), Q j j=0 → j ∈ Q.ker := by
  let S := correction A X
  let M := pencil Q S (LinearEquiv.refl ℝ V)
  have h' := (interpretedLiteral_iff H K A Q X).mp h
  have hM : PSD M := h'.1
  have hS : K ≤ S.ker := h'.2.resolve_left hH
  constructor
  · intro k hk
    have hs := LinearMap.mem_ker.mp (hS hk)
    have he := hM.2 k
    change 0 ≤ pencil Q S (LinearEquiv.refl ℝ V) k k at he
    rw [pencil_apply,LinearEquiv.refl_apply,hs] at he
    simpa using he
  · intro j hj hjq
    have hs := LinearMap.mem_ker.mp (hS hj.2)
    have hzero : M j j=0 := by
      change pencil Q S (LinearEquiv.refl ℝ V) j j=0
      rw [pencil_apply,LinearEquiv.refl_apply,hs]
      simpa using hjq
    have hrad := LinearMap.mem_ker.mp (PSD.zero_diagonal_mem_kernel M hM j hzero)
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    have hApp := congrArg (fun f : Module.Dual ℝ V => f v) hrad
    change pencil Q S (LinearEquiv.refl ℝ V) j v=0 at hApp
    rw [pencil_apply] at hApp
    simp only [LinearEquiv.refl_apply] at hApp
    rw [hs] at hApp
    have hkill : S v j=0 := correction_vanishes_on_dependent_kernel A X v j
      (LinearMap.mem_ker.mp hj.1)
    rw [hkill] at hApp
    simpa using hApp

/-- Necessary half of the tied common existence condition: the entire
shared difference restriction vanishes and the overlap is globally radical. -/
theorem tied_nonfullyanchored_necessary
    (H K : Submodule ℝ V) (A : V →ₗ[ℝ] W) (Q : Form V)
    (X : V →ₗ[ℝ] Module.Dual ℝ W) (M : Form V)
    (h : InterpretedTied H K A Q X M) (hH : H≠⊤) :
    (∀ u ∈ K, ∀ v ∈ K, Q u v=0) ∧ (A.ker ⊓ K : Submodule ℝ V) ≤ Q.ker := by
  have h' := (interpretedTied_iff H K A Q X M).mp h
  obtain ⟨hM,hS⟩ := h'.2.2.resolve_left hH
  constructor
  · intro u hu v hv
    have hm := LinearMap.mem_ker.mp (hM hu)
    have hsu := LinearMap.mem_ker.mp (hS hu)
    have hsv := LinearMap.mem_ker.mp (hS hv)
    have he := congrArg (fun B : Form V => B u v) h'.2.1
    rw [pencil_apply] at he
    simp only [LinearEquiv.refl_apply] at he
    rw [hm,hsu,hsv] at he
    simpa using he.symm
  · intro j hj
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    have hm := LinearMap.mem_ker.mp (hM hj.2)
    have hs := LinearMap.mem_ker.mp (hS hj.2)
    have he := congrArg (fun B : Form V => B j v) h'.2.1
    rw [pencil_apply] at he
    simp only [LinearEquiv.refl_apply] at he
    rw [hm,hs,
      correction_vanishes_on_dependent_kernel A X v j (LinearMap.mem_ker.mp hj.1)] at he
    simpa using he.symm

end NecessaryExistence

end LinkedQuadratic


namespace CommonSection

noncomputable section
open Module

variable {k X Z Y : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y]

/-- The actual gauge-invariant value carrier, not a global graph claim. -/
def CommonValues (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X where
  carrier := {x | ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy g hg
    simp [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a x hx g hg
    simp [map_smul, hx g hg]

theorem mem_commonValues_iff (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔
      ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x := Iff.rfl

theorem exists_shear_scalar (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1) (c : k) :
    ∃ t : k, t ≠ 0 ∧ 1 + t * c ≠ 0 := by
  by_cases hc : 1 + c = 0
  · obtain ⟨a, ha0, ha1⟩ := hfield
    have hcc : c = -1 := by linear_combination hc
    refine ⟨a, ha0, ?_⟩
    intro h
    rw [hcc] at h
    exact ha1 (by linear_combination -h)
  · exact ⟨1, one_ne_zero, by simpa using hc⟩

theorem charZero_three [CharZero k] : ∃ a : k, a ≠ 0 ∧ a ≠ 1 := by
  exact ⟨2, by norm_num, by norm_num⟩

theorem exists_separating_covector [FiniteDimensional k X]
    (A : Submodule k X) (x : X) (hx : x ∉ A) :
    ∃ l : Dual k X, l ∈ A.dualAnnihilator ∧ l x ≠ 0 := by
  classical
  by_contra! h
  apply hx
  rw [← (show A.dualAnnihilator.dualCoannihilator = A from
    Subspace.dualAnnihilator_dualCoannihilator_eq)]
  exact (Submodule.mem_dualCoannihilator x).2 h

theorem mem_commonValues_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔ K ≤ F.ker ∨ x ∈ A := by
  constructor
  · intro hx
    by_cases hk : K ≤ F.ker
    · exact Or.inl hk
    · right
      by_contra ha
      have hex : ∃ v : X, v ∈ K ∧ v ∉ F.ker := by
        by_contra! h
        exact hk h
      obtain ⟨v, hv, hv'⟩ := hex
      obtain ⟨l, hl, hlx⟩ := exists_separating_covector A x ha
      obtain ⟨t, ht, hdet⟩ := exists_shear_scalar hfield (l v)
      have he := (mem_commonValues_iff F A K x).1 hx
        (DemandGauge.shear t v l hdet)
        (DemandGauge.shear_gauge A K t v hv l hl hdet)
      rw [DemandGauge.shear_apply, map_add, map_smul] at he
      have hz : (t * l x) • F v = 0 := by
        exact add_left_cancel (by simpa using he : F x + (t * l x) • F v = F x + 0)
      have hFv := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero ht hlx)
      exact hv' (LinearMap.mem_ker.mpr hFv)
  · rintro (hk | ha)
    · apply (mem_commonValues_iff F A K x).2
      intro g hg
      have hh := LinearMap.mem_ker.mp (hk (hg.2 x))
      rw [map_sub, sub_eq_zero] at hh
      exact hh
    · exact (mem_commonValues_iff F A K x).2 (fun g hg => by rw [hg.1 x ha])

def ExpectedCarrier (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X := by
  classical
  exact if K ≤ F.ker then ⊤ else A

theorem commonValues_eq [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    CommonValues F A K = ExpectedCarrier F A K := by
  classical
  ext x
  rw [mem_commonValues_classification hfield]
  by_cases h : K ≤ F.ker <;> simp [ExpectedCarrier, h]

theorem graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    (∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F.comp g.toLinearMap = F) ↔
      K ≤ F.ker ∨ A = ⊤ := by
  constructor
  · intro h
    by_cases hk : K ≤ F.ker
    · exact Or.inl hk
    · right
      apply Submodule.eq_top_iff'.2
      intro x
      have hx : x ∈ CommonValues F A K := (mem_commonValues_iff F A K x).2
        (fun g hg => LinearMap.congr_fun (h g hg) x)
      exact ((mem_commonValues_classification hfield F A K x).1 hx).resolve_left hk
  · intro h g hg
    ext x
    refine (mem_commonValues_iff F A K x).1 ?_ g hg
    apply (mem_commonValues_classification hfield F A K x).2
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; trivial)

section LinearLift

/-- An actual linear lift of a prescribed linear output exists exactly by range containment. -/
theorem lift_iff_range_le (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] X, F.comp s = J) ↔ J.range ≤ F.range := by
  constructor
  · rintro ⟨s, hs⟩ y ⟨u, rfl⟩
    exact ⟨s u, LinearMap.congr_fun hs u⟩
  · intro h
    obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective F.rangeRestrict
      (LinearMap.range_eq_top.mpr (by
        intro z
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩))
    let J' : Y →ₗ[k] F.range := J.codRestrict F.range (fun y => h (LinearMap.mem_range_self J y))
    refine ⟨r.comp J', ?_⟩
    ext y
    have ht := LinearMap.congr_fun hr (J' y)
    exact congrArg Subtype.val ht

/-- Retain a supplied previous lift on an actual subspace, not just a previous existence status. -/
theorem lift_extend_iff (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] X) (h₀ : F.comp s₀ = J.comp Y₀.subtype) :
    (∃ s : Y →ₗ[k] X, F.comp s = J ∧ s.comp Y₀.subtype = s₀) ↔ J.range ≤ F.range := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact (lift_iff_range_le F J).1 ⟨s, hs⟩
  · intro h
    obtain ⟨s₁, hs₁⟩ := (lift_iff_range_le F J).2 h
    let d : Y₀ →ₗ[k] X := s₀ - s₁.comp Y₀.subtype
    have hd : F.comp d = 0 := by
      ext y
      have hy₀ := LinearMap.congr_fun h₀ y
      have hy₁ := LinearMap.congr_fun hs₁ (y : Y)
      simp only [LinearMap.comp_apply, d, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      exact sub_eq_zero.mpr (hy₀.trans hy₁.symm)
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective Y₀.subtype
      (LinearMap.ker_eq_bot.mpr Y₀.subtype_injective)
    refine ⟨s₁ + d.comp p, ?_, ?_⟩
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      have he := LinearMap.congr_fun hs₁ y
      change F (s₁ y) = J y at he
      have hz := LinearMap.congr_fun hd (p y)
      change F (d (p y)) = 0 at hz
      rw [he, hz, add_zero]
    · ext y
      have hp' := LinearMap.congr_fun hp y
      change p (y : Y) = y at hp'
      change s₁ (y : Y) + d (p (y : Y)) = s₀ y
      rw [hp']
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      abel

end LinearLift


section ActualReadings

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

def sourceCarrier (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) : Submodule k U :=
  (CommonValues F iX.range pX.ker).comap φ₀.toLinearMap

def sourceValue (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) :
    sourceCarrier F iX pX φ₀ →ₗ[k] Z :=
  F.comp (φ₀.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype)

def CommonLift (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) : Prop :=
  ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
    F.comp (φ.toLinearMap.comp s) = J

theorem sourceCarrier_mem_iff
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔
    ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = F (φ₀ u) := by
  change φ₀ u ∈ CommonValues F iX.range pX.ker ↔ _
  rw [mem_commonValues_iff]
  constructor
  · intro h φ hφ
    have hg := (DemandGauge.admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).1 hφ
    have hh := h (φ₀.symm.trans φ) hg
    simpa [LinearEquiv.trans_apply] using hh
  · intro h g hg
    let φ := φ₀.trans g
    have hcomp : φ₀.symm.trans φ = g := by
      ext x
      simp [φ, LinearEquiv.trans_apply]
    have hφ : DemandGauge.Admitted iU iX pU pX φ :=
      (DemandGauge.admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).2 (hcomp ▸ hg)
    simpa [φ, LinearEquiv.trans_apply] using h φ hφ

theorem anchor_mem_iff
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    φ₀ u ∈ iX.range ↔ u ∈ iU.range := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, φ₀.injective ((h₀.1 c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (h₀.1 c).symm⟩

theorem sourceCarrier_mem_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔ pX.ker ≤ F.ker ∨ u ∈ iU.range := by
  change φ₀ u ∈ CommonValues F iX.range pX.ker ↔ _
  rw [mem_commonValues_classification hfield, anchor_mem_iff iU iX pU pX φ₀ h₀]

theorem sourceCarrier_neutralized [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = ⊤ := by
  ext u
  rw [sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀]
  simp [hK]

theorem sourceCarrier_anchored [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : ¬ pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = iU.range := by
  ext u
  rw [sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀]
  simp [hK]

theorem sourceValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype) =
      sourceValue F iX pX φ₀ := by
  ext u
  exact (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).1 u.property φ hφ

theorem sourceCarrier_independent
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ₁ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (h₁ : DemandGauge.Admitted iU iX pU pX φ₁) :
    sourceCarrier F iX pX φ₀ = sourceCarrier F iX pX φ₁ := by
  ext u
  rw [sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀,
      sourceCarrier_mem_iff F iU iX pU pX φ₁ h₁]
  constructor
  · intro h φ hp
    exact (h φ hp).trans (h φ₁ h₁).symm
  · intro h φ hp
    exact (h φ hp).trans (h φ₀ h₀).symm

theorem sourceValue_range
    (F : X →ₗ[k] Z) (iX : C →ₗ[k] X) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) :
    (sourceValue F iX pX φ₀).range = (CommonValues F iX.range pX.ker).map F := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact Submodule.mem_map.mpr ⟨φ₀ u, u.property, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    have hh : φ₀.symm x ∈ sourceCarrier F iX pX φ₀ := by
      change φ₀ (φ₀.symm x) ∈ CommonValues F iX.range pX.ker
      rw [φ₀.apply_symm_apply]
      exact hx
    refine ⟨⟨φ₀.symm x, hh⟩, ?_⟩
    change F (φ₀ (φ₀.symm x)) = F x
    rw [φ₀.apply_symm_apply]

theorem commonLift_iff_reference_and_carrier
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
     F.comp (φ₀.toLinearMap.comp s) = J ∧ s.range ≤ sourceCarrier F iX pX φ₀ := by
  constructor
  · intro h
    refine ⟨h φ₀ h₀, ?_⟩
    rintro u ⟨y, rfl⟩
    apply (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ (s y)).2
    intro φ hφ
    exact (LinearMap.congr_fun (h φ hφ) y).trans
      (LinearMap.congr_fun (h φ₀ h₀) y).symm
  · rintro ⟨href, hrange⟩ φ hφ
    ext y
    exact ((sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ (s y)).1
      (hrange (LinearMap.mem_range_self s y)) φ hφ).trans
      (LinearMap.congr_fun href y)

theorem commonLift_iff_unique_typed_lift
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
      ∃! t : Y →ₗ[k] sourceCarrier F iX pX φ₀,
        (sourceCarrier F iX pX φ₀).subtype.comp t = s ∧
        (sourceValue F iX pX φ₀).comp t = J := by
  rw [commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀]
  constructor
  · rintro ⟨hs, hr⟩
    let t := s.codRestrict (sourceCarrier F iX pX φ₀) (fun y => hr (LinearMap.mem_range_self s y))
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · ext y
      rfl
    · ext y
      exact LinearMap.congr_fun hs y
    · intro t' hh
      ext y
      exact LinearMap.congr_fun hh.1 y
  · rintro ⟨t, ⟨hst, ht⟩, _⟩
    rw [← hst]
    constructor
    · ext y
      exact LinearMap.congr_fun ht y
    · rintro u ⟨y, rfl⟩
      exact (t y).property

theorem exists_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by
  rw [← sourceValue_range F iX pX φ₀, ← lift_iff_range_le]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := (commonLift_iff_unique_typed_lift F iU iX pU pX φ₀ h₀ J s).1 hs
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    refine ⟨(sourceCarrier F iX pX φ₀).subtype.comp t, ?_⟩
    apply (commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀ J _).2
    constructor
    · ext y
      exact LinearMap.congr_fun ht y
    · rintro u ⟨y, rfl⟩
      exact (t y).property

theorem exists_commonLift_iff_native [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
     (pX.ker ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ iX.range.map F := by
  rw [exists_commonLift_iff_image F iU iX pU pX φ₀ h₀, commonValues_eq hfield F]
  classical
  by_cases hK : pX.ker ≤ F.ker
  · have hE : ExpectedCarrier F iX.range pX.ker = ⊤ := by simp [ExpectedCarrier, hK]
    rw [hE, Submodule.map_top]
    simp only [hK, true_and]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · apply h.trans
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
        exact LinearMap.mem_range_self F x
  · simp [ExpectedCarrier, hK]

theorem extend_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] U)
    (hs₀ : CommonLift F iU iX pU pX (J.comp Y₀.subtype) s₀) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s ∧
         s.comp Y₀.subtype = s₀) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact (exists_commonLift_iff_image F iU iX pU pX φ₀ h₀ J).1 ⟨s, hs⟩
  · intro h
    obtain ⟨t₀, ht₀, _⟩ :=
      (commonLift_iff_unique_typed_lift F iU iX pU pX φ₀ h₀ (J.comp Y₀.subtype) s₀).1 hs₀
    rw [← sourceValue_range F iX pX φ₀] at h
    obtain ⟨t, ht, hret⟩ := (lift_extend_iff (sourceValue F iX pX φ₀) J Y₀ t₀ ht₀.2).2 h
    refine ⟨(sourceCarrier F iX pX φ₀).subtype.comp t, ?_, ?_⟩
    · apply (commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀ J _).2
      constructor
      · ext y
        exact LinearMap.congr_fun ht y
      · rintro u ⟨y, rfl⟩
        exact (t y).property
    · ext y
      exact (congrArg Subtype.val (LinearMap.congr_fun hret y)).trans
        (LinearMap.congr_fun ht₀.1 y)

end ActualReadings


section ActualValuesAndCandidates

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

theorem neutralized_factorization
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W) (hpX : Function.Surjective pX)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    ∃! fbar : W →ₗ[k] Z, fbar.comp pX = F ∧
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        fbar.comp pU = F.comp φ.toLinearMap := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective pX
    (LinearMap.range_eq_top.mpr hpX)
  let fbar := F.comp r
  have he : fbar.comp pX = F := by
    ext x
    have hp := LinearMap.congr_fun hr (pX x)
    change pX (r (pX x)) = pX x at hp
    have hsub : r (pX x) - x ∈ pX.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hp, sub_self]
    have hf := LinearMap.mem_ker.mp (hK hsub)
    rw [map_sub, sub_eq_zero] at hf
    exact hf
  refine ⟨fbar, ⟨he, ?_⟩, ?_⟩
  · intro φ hφ
    ext u
    change fbar (pU u) = F (φ u)
    rw [← hφ.2 u]
    exact LinearMap.congr_fun he (φ u)
  · intro a ha
    ext w
    obtain ⟨x, rfl⟩ := hpX w
    exact (LinearMap.congr_fun ha.1 x).trans (LinearMap.congr_fun he x).symm

theorem anchored_source_value
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) (c : C) :
    F (φ (iU c)) = F (iX c) := by rw [hφ.1 c]

def anchoredValue (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU) :
    iU.range →ₗ[k] Z :=
  (F.comp iX).comp (LinearEquiv.ofInjective iU hi).symm.toLinearMap

theorem anchoredValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp iU.range.subtype) = anchoredValue F iU iX hi := by
  ext u
  let c := (LinearEquiv.ofInjective iU hi).symm u
  have he : iU c = (u : U) := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective iU hi).apply_symm_apply u)
  change F (φ (u : U)) = F (iX c)
  rw [← he, hφ.1 c]

/-- Pair the given target map with the actual quotient testing candidate membership. -/
def combinedMap (T : X →ₗ[k] Z) (S : Submodule k X) :
    X →ₗ[k] (Z × (X ⧸ S)) := T.prod S.mkQ

theorem combinedMap_equality_iff (T : X →ₗ[k] Z) (S : Submodule k X)
    (x : X) (z : Z) : combinedMap T S x = (z, 0) ↔ T x = z ∧ x ∈ S := by
  change (T x, S.mkQ x) = (z, 0) ↔ _
  rw [Prod.mk.injEq]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem combined_commonLift_iff
    (T : X →ₗ[k] Z) (S : Submodule k X)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift (combinedMap T S) iU iX pU pX
      (J.prod (0 : Y →ₗ[k] X ⧸ S)) s ↔
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        ∀ y, T (φ (s y)) = J y ∧ φ (s y) ∈ S := by
  constructor
  · intro h φ hφ y
    exact (combinedMap_equality_iff T S (φ (s y)) (J y)).1
      (LinearMap.congr_fun (h φ hφ) y)
  · intro h φ hφ
    apply LinearMap.ext
    intro y
    exact (combinedMap_equality_iff T S (φ (s y)) (J y)).2 (h φ hφ y)

theorem exists_commonPreimage_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (z : Z) :
    (∃ u : U, ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = z) ↔
      z ∈ (CommonValues F iX.range pX.ker).map F := by
  constructor
  · rintro ⟨u, hu⟩
    have hv := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).2
      (fun φ hφ => (hu φ hφ).trans (hu φ₀ h₀).symm)
    exact Submodule.mem_map.2 ⟨φ₀ u, hv, hu φ₀ h₀⟩
  · intro hz
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.1 hz
    refine ⟨φ₀.symm v, ?_⟩
    have hs : φ₀.symm v ∈ sourceCarrier F iX pX φ₀ := by
      change φ₀ (φ₀.symm v) ∈ CommonValues F iX.range pX.ker
      simpa using hv
    intro φ hφ
    have ht := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ _).1 hs φ hφ
    simpa using ht.trans (by simpa using he : F (φ₀ (φ₀.symm v)) = z)

theorem source_graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) :
    (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) ↔
       pX.ker ≤ F.ker ∨ iU.range = ⊤ := by
  constructor
  · intro h
    by_cases hK : pX.ker ≤ F.ker
    · exact Or.inl hK
    · right
      apply Submodule.eq_top_iff'.2
      intro u
      have hu := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).2
        (fun φ hφ => LinearMap.congr_fun (h φ hφ) u)
      exact ((sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀ u).1 hu).resolve_left hK
  · intro h φ hφ
    ext u
    apply (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).1 _ φ hφ
    apply (sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀ u).2
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; trivial)

theorem commonLift_without_graph [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z)
    (hK : ¬ pX.ker ≤ F.ker) (hA : iU.range ≠ ⊤)
    (hJ : J.range ≤ iX.range.map F) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ∧
    ¬ (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) := by
  rw [exists_commonLift_iff_native hfield F iU iX pU pX φ₀ h₀,
      source_graph_agreement_iff hfield F iU iX pU pX φ₀ h₀]
  exact ⟨Or.inr hJ, by rintro (h | h); exact hK h; exact hA h⟩

end ActualValuesAndCandidates


section AffineFamilies

theorem lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    F.comp s = J ↔ ∃! t : Y →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp t := by
  constructor
  · intro hs
    let d := s - s₀
    have hd : ∀ y, d y ∈ F.ker := by
      intro y
      apply LinearMap.mem_ker.mpr
      change F (s y - s₀ y) = 0
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs y).trans (LinearMap.congr_fun h₀ y).symm
    let t := d.codRestrict F.ker hd
    refine ⟨t, ?_, ?_⟩
    · ext y
      change s y = s₀ y + (s y - s₀ y)
      abel
    · intro t' h'
      ext y
      have h := LinearMap.congr_fun h' y
      change s y = s₀ y + (t' y : X) at h
      change (t' y : X) = s y - s₀ y
      rw [h]
      abel
  · rintro ⟨t, ht, _⟩
    rw [ht]
    ext y
    change F (s₀ y + (t y : X)) = J y
    rw [map_add, LinearMap.mem_ker.mp (t y).property, add_zero]
    exact LinearMap.congr_fun h₀ y

theorem retained_lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    (F.comp s = J ∧ s.comp Y₀.subtype = s₀.comp Y₀.subtype) ↔
    ∃! t : (Y ⧸ Y₀) →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp (t.comp Y₀.mkQ) := by
  constructor
  · rintro ⟨hs, hret⟩
    obtain ⟨u, hu, huuniq⟩ := (lift_affine_parameterization F J s₀ s h₀).1 hs
    have hc : Y₀ ≤ u.ker := by
      intro y hy
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      have h := LinearMap.congr_fun hu y
      change s y = s₀ y + (u y : X) at h
      have hsame := LinearMap.congr_fun hret (⟨y, hy⟩ : Y₀)
      change s y = s₀ y at hsame
      have hz : (u y : X) = 0 := by
        rw [hsame] at h
        exact add_left_cancel (by simpa using h.symm : s₀ y + (u y : X) = s₀ y + 0)
      exact hz
    let t := Y₀.liftQ u hc
    have ht : t.comp Y₀.mkQ = u := Submodule.liftQ_mkQ Y₀ u hc
    refine ⟨t, ?_, ?_⟩
    · change s = s₀ + F.ker.subtype.comp (t.comp Y₀.mkQ)
      rw [ht]
      exact hu
    · intro t' h'
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := Y₀.mkQ_surjective z
      have hh := huuniq (t'.comp Y₀.mkQ) h'
      rw [← ht] at hh
      exact LinearMap.congr_fun hh y
  · rintro ⟨t, ht, _⟩
    constructor
    · apply (lift_affine_parameterization F J s₀ s h₀).2
      let u := t.comp Y₀.mkQ
      refine ⟨u, ht, ?_⟩
      intro u' hu'
      ext y
      have h1 := LinearMap.congr_fun ht y
      have h2 := LinearMap.congr_fun hu' y
      change s y = s₀ y + (u y : X) at h1
      change s y = s₀ y + (u' y : X) at h2
      exact add_left_cancel (h2.symm.trans h1)
    · ext y
      rw [ht]
      change s₀ (y : Y) + (t (Y₀.mkQ (y : Y)) : X) = s₀ (y : Y)
      have hz : Y₀.mkQ (y : Y) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact y.property
      simp [hz]

end AffineFamilies


section NativeBudgets

def neutralKernel (F : X →ₗ[k] Z) (K : Submodule k X) : Submodule k X :=
  K ⊓ F.ker

theorem neutralKernel_characterization (F : X →ₗ[k] Z) (K L : Submodule k X) :
    L ≤ neutralKernel F K ↔ L ≤ K ∧ L ≤ F.ker := le_inf_iff

theorem neutralKernel_image (F : X →ₗ[k] Z) (K : Submodule k X) :
    (F.comp K.subtype).ker.map K.subtype = neutralKernel F K := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hx
    rw [← he]
    exact ⟨v.property, hv⟩
  · intro hx
    exact Submodule.mem_map.mpr ⟨⟨x, hx.1⟩, hx.2, rfl⟩

theorem neutralKernel_rank_cost [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    finrank k K - finrank k (neutralKernel F K) = finrank k (F.comp K.subtype).range := by
  have hdim := (Submodule.equivMapOfInjective K.subtype K.subtype_injective
    (F.comp K.subtype).ker).finrank_eq
  rw [neutralKernel_image F K] at hdim
  have hr := (F.comp K.subtype).finrank_range_add_finrank_ker
  omega

theorem neutralKernel_minimum [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    ∃ L : Submodule k X, L ≤ K ∧ L ≤ F.ker ∧
      finrank k K - finrank k L = finrank k (F.comp K.subtype).range ∧
      ∀ L' : Submodule k X, L' ≤ K → L' ≤ F.ker →
        finrank k (F.comp K.subtype).range ≤ finrank k K - finrank k L' := by
  refine ⟨neutralKernel F K, inf_le_left, inf_le_right, neutralKernel_rank_cost F K, ?_⟩
  intro L' hK hF
  have h := Submodule.finrank_mono ((neutralKernel_characterization F K L').2 ⟨hK, hF⟩)
  rw [← neutralKernel_rank_cost F K]
  omega

/-- The dimension of the actual demanded image remaining after projecting out
    the already anchored target image. -/
def unanchoredDemand (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X) :
    Submodule k (Z ⧸ A.map F) := J.range.map (A.map F).mkQ

theorem anchor_cost_lower [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A A' : Submodule k X)
    (hA : A ≤ A') (hJ : J.range ≤ A'.map F) :
    finrank k (unanchoredDemand F J A) ≤ finrank k A' - finrank k A := by
  let g : A' →ₗ[k] Z ⧸ A.map F := (A.map F).mkQ.comp (F.comp A'.subtype)
  have hd : unanchoredDemand F J A ≤ g.range := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hx, hxw⟩ := Submodule.mem_map.mp (hJ hw)
    refine ⟨⟨x,hx⟩, ?_⟩
    change (A.map F).mkQ (F x) = z
    rw [hxw, hwz]
  let i : A →ₗ[k] g.ker := (Submodule.inclusion hA).codRestrict g.ker (by
    intro x
    apply LinearMap.mem_ker.mpr
    change (A.map F).mkQ (F x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩)
  have hi : Function.Injective i := by
    intro x y h
    apply Submodule.inclusion_injective hA
    exact congrArg Subtype.val h
  have hdimA := LinearMap.finrank_le_finrank_of_injective hi
  have hdimD := Submodule.finrank_mono hd
  have hdimG := g.finrank_range_add_finrank_ker
  omega

theorem anchor_cost_minimum [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X)
    (hJ : J.range ≤ F.range) :
    ∃ A' : Submodule k X, A ≤ A' ∧ J.range ≤ A'.map F ∧
      finrank k A' - finrank k A = finrank k (unanchoredDemand F J A) ∧
      ∀ A'' : Submodule k X, A ≤ A'' → J.range ≤ A''.map F →
        finrank k (unanchoredDemand F J A) ≤ finrank k A'' - finrank k A := by
  let D := unanchoredDemand F J A
  let g : X →ₗ[k] Z ⧸ A.map F := (A.map F).mkQ.comp F
  have hd : D.subtype.range ≤ g.range := by
    rw [Submodule.range_subtype]
    intro z hz
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hxw⟩ := hJ hw
    refine ⟨x, ?_⟩
    change (A.map F).mkQ (F x) = z
    rw [hxw, hwz]
  obtain ⟨s, hs⟩ := (lift_iff_range_le g D.subtype).2 hd
  let A' := A ⊔ s.range
  have hA : A ≤ A' := le_sup_left
  have hJ' : J.range ≤ A'.map F := by
    intro z hz
    let d : D := ⟨(A.map F).mkQ z, Submodule.mem_map.mpr ⟨z, hz, rfl⟩⟩
    have he := LinearMap.congr_fun hs d
    change (A.map F).mkQ (F (s d)) = (A.map F).mkQ z at he
    have hdiff : z - F (s d) ∈ A.map F := by
      have hh : (A.map F).mkQ (z - F (s d)) = 0 := by rw [map_sub, he, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
      exact hh
    obtain ⟨a, ha, hFa⟩ := Submodule.mem_map.mp hdiff
    refine Submodule.mem_map.mpr ⟨a + s d, ?_, ?_⟩
    · exact Submodule.mem_sup.mpr ⟨a, ha, s d, LinearMap.mem_range_self s d, rfl⟩
    · rw [map_add, hFa]
      abel
  have hlow := anchor_cost_lower F J A A' hA hJ'
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A s.range
  have hsRank := LinearMap.finrank_range_le s
  have hup : finrank k A' - finrank k A ≤ finrank k D := by
    change finrank k ↥(A ⊔ s.range) - finrank k A ≤ finrank k D
    omega
  refine ⟨A', hA, hJ', le_antisymm hup hlow, ?_⟩
  intro A'' ha hj
  exact anchor_cost_lower F J A A'' ha hj

end NativeBudgets


section ActualRefinementBudget

variable {U : Type*} [AddCommGroup U] [Module k U]

/-- The canonical actual refinement is a matching declaration along a supplied
    reference reading; these are still actual source linear maps. -/
def RefinedCommonExists (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) : Prop :=
  ∃ s : Y →ₗ[k] U, CommonLift F
    (DemandGauge.refinementSourceAnchor φ₀ A) A.subtype
    (DemandGauge.refinementSourceReadout φ₀ K) K.mkQ J s

theorem refinedCommonExists_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) :
    RefinedCommonExists F J φ₀ A K ↔
      (K ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ A.map F := by
  rw [RefinedCommonExists,
    exists_commonLift_iff_native hfield F
      (DemandGauge.refinementSourceAnchor φ₀ A) A.subtype
      (DemandGauge.refinementSourceReadout φ₀ K) K.mkQ φ₀
      (DemandGauge.canonical_refinement_consistent φ₀ A K),
    Submodule.range_subtype, Submodule.ker_mkQ]

/-- Sharp at-most anchor/readout dimension budgets for one actual section demand.
    All proposed refinements are realized by the canonical matched declarations,
    not merely arbitrary dimension numbers. The reference is supplied. -/
theorem one_demand_budget [FiniteDimensional k X] [FiniteDimensional k Z]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X)
    (hJ : J.range ≤ F.range) (u v : ℕ) :
    (∃ A' K' : Submodule k X, A ≤ A' ∧ K' ≤ K ∧
      finrank k A' - finrank k A ≤ u ∧ finrank k K - finrank k K' ≤ v ∧
      RefinedCommonExists F J φ₀ A' K') ↔
    finrank k (unanchoredDemand F J A) ≤ u ∨
      finrank k (F.comp K.subtype).range ≤ v := by
  constructor
  · rintro ⟨A', K', hA, hK, hu, hv, hs⟩
    rcases (refinedCommonExists_iff hfield F J φ₀ A' K').1 hs with hn | ha
    · right
      obtain ⟨L, hLK, hLF, hL, hmin⟩ := neutralKernel_minimum F K
      exact (hmin K' hK hn.1).trans hv
    · left
      exact (anchor_cost_lower F J A A' hA ha).trans hu
  · rintro (ha | hn)
    · obtain ⟨A', hA, hAJ, hdim, _⟩ := anchor_cost_minimum F J A hJ
      refine ⟨A', K, hA, le_rfl, hdim.le.trans ha, by simp, ?_⟩
      exact (refinedCommonExists_iff hfield F J φ₀ A' K).2 (Or.inr hAJ)
    · obtain ⟨L, hLK, hLF, hdim, _⟩ := neutralKernel_minimum F K
      refine ⟨A, L, le_rfl, hLK, by simp, hdim.le.trans hn, ?_⟩
      exact (refinedCommonExists_iff hfield F J φ₀ A L).2 (Or.inl ⟨hLF, hJ⟩)

theorem old_common_lift_retained_under_refinement
    {C W : Type*} [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (A' K' : Submodule k X) (ha : iX.range ≤ A') (hk : K' ≤ pX.ker)
    (s : Y →ₗ[k] U) (hs : CommonLift F iU iX pU pX J s) :
    CommonLift F (DemandGauge.refinementSourceAnchor φ₀ A') A'.subtype
      (DemandGauge.refinementSourceReadout φ₀ K') K'.mkQ J s := by
  intro φ hφ
  exact hs φ (DemandGauge.chosen_refinement_implies_old_reading
    iU iX pU pX φ₀ φ h₀ A' K' ha hk hφ)

end ActualRefinementBudget

end
end CommonSection


open scoped BigOperators
namespace NativeLaw

section Structure
variable {X Y A B W : Type*} [AddCommGroup W]

def interaction (f : X → Y → W) (x₀ : X) (y₀ : Y) (x : X) (y : Y) : W :=
  f x y - f x y₀ - f x₀ y + f x₀ y₀

def RowEq (f : X → Y → W) (x x' : X) : Prop :=
  ∀ y y', f x y - f x' y = f x y' - f x' y'

def ColEq (f : X → Y → W) (y y' : Y) : Prop :=
  ∀ x x', f x y - f x y' = f x' y - f x' y'

theorem row_refl (f : X → Y → W) (x : X) : RowEq f x x := by
  intro y y'
  simp

theorem row_symm (f : X → Y → W) {x x' : X} (h : RowEq f x x') : RowEq f x' x := by
  intro y y'
  have e := h y y'
  calc
    f x' y - f x y = -(f x y - f x' y) := by abel
    _ = -(f x y' - f x' y') := by rw [e]
    _ = _ := by abel

theorem row_trans (f : X → Y → W) {x x' x'' : X}
    (h : RowEq f x x') (h' : RowEq f x' x'') : RowEq f x x'' := by
  intro y y'
  calc
    f x y - f x'' y = (f x y - f x' y) + (f x' y - f x'' y) := by abel
    _ = (f x y' - f x' y') + (f x' y' - f x'' y') := by rw [h y y', h' y y']
    _ = _ := by abel

def rowSetoid (f : X → Y → W) : Setoid X where
  r := RowEq f
  iseqv := ⟨row_refl f, row_symm f, row_trans f⟩

def colSetoid (f : X → Y → W) : Setoid Y := rowSetoid (fun y x => f x y)

def rowLabel (f : X → Y → W) : X → Quotient (rowSetoid f) :=
  Quotient.mk (rowSetoid f)

def colLabel (f : X → Y → W) : Y → Quotient (colSetoid f) :=
  Quotient.mk (colSetoid f)

theorem rowLabel_eq_iff (f : X → Y → W) (x x' : X) :
    rowLabel f x = rowLabel f x' ↔ RowEq f x x' := by
  exact Quotient.eq_iff_equiv

theorem colLabel_eq_iff (f : X → Y → W) (y y' : Y) :
    colLabel f y = colLabel f y' ↔ ColEq f y y' := by
  exact Quotient.eq_iff_equiv

theorem rowLabel_surjective (f : X → Y → W) : Function.Surjective (rowLabel f) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x, rfl⟩

theorem colLabel_surjective (f : X → Y → W) : Function.Surjective (colLabel f) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ y => exact ⟨y, rfl⟩

theorem rowEq_iff_interaction (f : X → Y → W) (x₀ : X) (y₀ : Y) (x x' : X) :
    RowEq f x x' ↔ ∀ y, interaction f x₀ y₀ x y = interaction f x₀ y₀ x' y := by
  constructor
  · intro h y
    unfold interaction
    calc
      f x y - f x y₀ - f x₀ y + f x₀ y₀ =
          (f x y - f x' y) - (f x y₀ - f x' y₀) +
            (f x' y - f x' y₀ - f x₀ y + f x₀ y₀) := by abel
      _ = _ := by rw [h y y₀]; simp
  · intro h y y'
    have d (v : Y) : f x v - f x' v = f x y₀ - f x' y₀ := by
      calc
        f x v - f x' v =
            (interaction f x₀ y₀ x v - interaction f x₀ y₀ x' v) +
              (f x y₀ - f x' y₀) := by unfold interaction; abel
        _ = _ := by rw [h v]; simp
    exact (d y).trans (d y').symm

theorem colEq_iff_interaction (f : X → Y → W) (x₀ : X) (y₀ : Y) (y y' : Y) :
    ColEq f y y' ↔ ∀ x, interaction f x₀ y₀ x y = interaction f x₀ y₀ x y' := by
  have t (x : X) (v : Y) : interaction (fun y x => f x y) y₀ x₀ v x =
      interaction f x₀ y₀ x v := by unfold interaction; abel
  change RowEq (fun y x => f x y) y y' ↔ _
  rw [rowEq_iff_interaction _ y₀ x₀]
  simp only [t]

theorem interaction_potentials (f : X → Y → W) (u : X → W) (v : Y → W) (x₀ : X) (y₀ : Y)
    (x : X) (y : Y) :
    interaction (fun i j => f i j + u i + v j) x₀ y₀ x y = interaction f x₀ y₀ x y := by
  dsimp only [interaction]
  abel

theorem rowEq_potentials (f : X → Y → W) (u : X → W) (v : Y → W) (x₀ : X) (y₀ : Y)
    (x x' : X) :
    RowEq (fun i j => f i j + u i + v j) x x' ↔ RowEq f x x' := by
  rw [rowEq_iff_interaction _ x₀ y₀, rowEq_iff_interaction _ x₀ y₀]
  simp only [interaction_potentials]

theorem colEq_potentials (f : X → Y → W) (u : X → W) (v : Y → W) (x₀ : X) (y₀ : Y)
    (y y' : Y) :
    ColEq (fun i j => f i j + u i + v j) y y' ↔ ColEq f y y' := by
  rw [colEq_iff_interaction _ x₀ y₀, colEq_iff_interaction _ x₀ y₀]
  simp only [interaction_potentials]

def HasPotentials (f : X → Y → W) (p : X → A) (q : Y → B) : Prop :=
  ∃ (u : X → W) (v : Y → W) (h : A → B → W),
    ∀ x y, f x y = u x + v y + h (p x) (q y)

def Refines {T C D : Type*} (p : T → C) (p' : T → D) : Prop :=
  ∀ ⦃t t'⦄, p t = p t' → p' t = p' t'

theorem refines_iff_factor {T C D : Type*} (p : T → C) (p' : T → D)
    (hp : Function.Surjective p) :
    Refines p p' ↔ ∃ g : C → D, p' = g ∘ p := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hp.hasRightInverse
    refine ⟨p' ∘ s, ?_⟩
    funext t
    exact h (hs (p t)).symm
  · rintro ⟨g, rfl⟩ t t' h
    exact congrArg g h

theorem potentials_imply_refinement (f : X → Y → W) (p : X → A) (q : Y → B)
    (h : HasPotentials f p q) :
    Refines p (rowLabel f) ∧ Refines q (colLabel f) := by
  obtain ⟨u, v, h, he⟩ := h
  constructor
  · intro x x' hp
    apply (rowLabel_eq_iff f x x').2
    intro y y'
    rw [he x y, he x' y, he x y', he x' y', hp]
    abel
  · intro y y' hq
    apply (colLabel_eq_iff f y y').2
    intro x x'
    rw [he x y, he x y', he x' y, he x' y', hq]
    abel

theorem interaction_constant_on_labels (f : X → Y → W) (p : X → A) (q : Y → B)
    (x₀ : X) (y₀ : Y) (hp : Refines p (rowLabel f)) (hq : Refines q (colLabel f))
    {x x' : X} {y y' : Y} (hx : p x = p x') (hy : q y = q y') :
    interaction f x₀ y₀ x y = interaction f x₀ y₀ x' y' := by
  have hr := (rowEq_iff_interaction f x₀ y₀ x x').1 ((rowLabel_eq_iff f x x').1 (hp hx))
  have hc := (colEq_iff_interaction f x₀ y₀ y y').1 ((colLabel_eq_iff f y y').1 (hq hy))
  exact (hr y).trans (hc x')

theorem potentials_iff_refinement (f : X → Y → W) (p : X → A) (q : Y → B) (x₀ : X) (y₀ : Y) :
    HasPotentials f p q ↔ Refines p (rowLabel f) ∧ Refines q (colLabel f) := by
  constructor
  · exact potentials_imply_refinement f p q
  · rintro ⟨hp, hq⟩
    classical
    let s : A → X := fun a => if h : ∃ x, p x = a then h.choose else x₀
    let t : B → Y := fun b => if h : ∃ y, q y = b then h.choose else y₀
    have hs (x : X) : p (s (p x)) = p x := by
      have h : ∃ x', p x' = p x := ⟨x, rfl⟩
      unfold s
      rw [dite_eq_left h]
      exact h.choose_spec
    have ht (y : Y) : q (t (q y)) = q y := by
      have h : ∃ y', q y' = q y := ⟨y, rfl⟩
      unfold t
      rw [dite_eq_left h]
      exact h.choose_spec
    refine ⟨fun x => f x y₀, fun y => f x₀ y - f x₀ y₀,
      fun a b => interaction f x₀ y₀ (s a) (t b), ?_⟩
    intro x y
    change f x y = f x y₀ + (f x₀ y - f x₀ y₀) + interaction f x₀ y₀ (s (p x)) (t (q y))
    rw [interaction_constant_on_labels f p q x₀ y₀ hp hq (hs x) (ht y)]
    unfold interaction
    abel

theorem canonical_potentials (f : X → Y → W) (x₀ : X) (y₀ : Y) :
    HasPotentials f (rowLabel f) (colLabel f) := by
  apply (potentials_iff_refinement f _ _ x₀ y₀).2
  exact ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem protected_principal {A₀ B₀ : Type*} (f : X → Y → W) (p₀ : X → A₀) (q₀ : Y → B₀)
    (p : X → A) (q : Y → B) (x₀ : X) (y₀ : Y) :
    (HasPotentials f p q ∧ Refines p p₀ ∧ Refines q q₀) ↔
      Refines p (fun x => (rowLabel f x, p₀ x)) ∧
      Refines q (fun y => (colLabel f y, q₀ y)) := by
  rw [potentials_iff_refinement f p q x₀ y₀]
  constructor
  · rintro ⟨⟨hp, hq⟩, hp₀, hq₀⟩
    exact ⟨fun _ _ e => Prod.ext (hp e) (hp₀ e), fun _ _ e => Prod.ext (hq e) (hq₀ e)⟩
  · rintro ⟨hp, hq⟩
    exact ⟨⟨fun _ _ e => congrArg Prod.fst (hp e), fun _ _ e => congrArg Prod.fst (hq e)⟩,
      fun _ _ e => congrArg Prod.snd (hp e), fun _ _ e => congrArg Prod.snd (hq e)⟩

theorem canonical_unique_coarsest (f : X → Y → W) (p : X → A) (q : Y → B) (x₀ : X) (y₀ : Y)
    (h : HasPotentials f p q)
    (hg : ∀ (p' : X → Quotient (rowSetoid f)) (q' : Y → Quotient (colSetoid f)),
      HasPotentials f p' q' → Refines p' p ∧ Refines q' q) :
    (Refines p (rowLabel f) ∧ Refines (rowLabel f) p) ∧
    (Refines q (colLabel f) ∧ Refines (colLabel f) q) := by
  have h₁ := potentials_imply_refinement f p q h
  have h₂ := hg _ _ (canonical_potentials f x₀ y₀)
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

end Structure

section Signed
open Classical

variable {X Y A B W : Type*} [Fintype X] [Fintype Y]
variable [AddCommGroup W] [Module ℝ W]

abbrev Table (X Y : Type*) := X → Y → ℝ

def rowSum : Table X Y →ₗ[ℝ] (X → ℝ) where
  toFun z x := ∑ y, z x y
  map_add' z w := by ext x; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c z := by ext x; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

def colSum : Table X Y →ₗ[ℝ] (Y → ℝ) where
  toFun z y := ∑ x, z x y
  map_add' z w := by ext y; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c z := by ext y; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

noncomputable def coarse (p : X → A) (q : Y → B) : Table X Y →ₗ[ℝ] Table A B where
  toFun z a b := by
    classical
    exact ∑ w : X × Y, if (p w.1, q w.2) = (a,b) then z w.1 w.2 else 0
  map_add' z w := by
    classical
    ext a b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  map_smul' c z := by
    classical
    ext a b
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp

def demand (f : X → Y → W) : Table X Y →ₗ[ℝ] W where
  toFun z := ∑ w : X × Y, z w.1 w.2 • f w.1 w.2
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

def ZeroMarginal (z : Table X Y) : Prop :=
  rowSum z = 0 ∧ colSum z = 0

def zeroMarginalSubmodule : Submodule ℝ (Table X Y) :=
  rowSum.ker ⊓ colSum.ker

theorem mem_zeroMarginalSubmodule (z : Table X Y) :
    z ∈ zeroMarginalSubmodule ↔ ZeroMarginal z := by
  rfl

noncomputable def cell (x : X) (y : Y) : Table X Y := fun i j => by
  classical
  exact if (i,j) = (x,y) then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem cell_apply (x i : X) (y j : Y) :
    cell x y i j = if (i,j) = (x,y) then 1 else 0 := by
  classical
  rfl

omit [Fintype X] [Fintype Y] in
theorem cell_apply_of_eq (x : X) (y : Y) : cell x y x y = 1 := by
  classical
  simp [cell]

omit [Fintype X] in
theorem rowSum_cell (x : X) (y : Y) (i : X) :
    rowSum (cell x y) i = if i = x then 1 else 0 := by
  classical
  change (∑ j, cell x y i j) = _
  simp only [cell_apply, Prod.mk.injEq]
  by_cases hi : i = x
  · simp [hi]
  · simp [hi]

omit [Fintype Y] in
theorem colSum_cell (x : X) (y : Y) (j : Y) :
    colSum (cell x y) j = if j = y then 1 else 0 := by
  classical
  change (∑ i, cell x y i j) = _
  simp only [cell_apply, Prod.mk.injEq]
  by_cases hj : j = y
  · simp [hj]
  · simp [hj]

theorem coarse_cell (p : X → A) (q : Y → B) (x : X) (y : Y) :
    coarse p q (cell x y) = cell (p x) (q y) := by
  classical
  ext a b
  change (∑ r : X × Y, if (p r.1,q r.2) = (a,b) then cell x y r.1 r.2 else 0) = _
  rw [Finset.sum_eq_single (x,y)]
  · simp only [cell_apply_of_eq, cell_apply]
    by_cases h : (p x,q y) = (a,b)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · intro r _ hr
    have hh : (r.1,r.2) ≠ (x,y) := hr
    simp only [cell_apply, ite_eq_right hh, ite_self]
  · simp

theorem demand_cell (f : X → Y → W) (x : X) (y : Y) :
    demand f (cell x y) = f x y := by
  classical
  change (∑ r : X × Y, cell x y r.1 r.2 • f r.1 r.2) = _
  rw [Finset.sum_eq_single (x,y)]
  · simp [cell_apply_of_eq]
  · intro r _ hr
    have hh : (r.1,r.2) ≠ (x,y) := hr
    simp only [cell_apply, ite_eq_right hh, zero_smul]
  · simp

noncomputable def switch (x x' : X) (y y' : Y) : Table X Y :=
  cell x y - cell x y' - cell x' y + cell x' y'

theorem switch_zeroMarginal (x x' : X) (y y' : Y) : ZeroMarginal (switch x x' y y') := by
  classical
  constructor
  · ext i
    simp only [switch, map_add, map_sub, Pi.add_apply, Pi.sub_apply, rowSum_cell, Pi.zero_apply]
    abel
  · ext j
    simp only [switch, map_add, map_sub, Pi.add_apply, Pi.sub_apply, colSum_cell, Pi.zero_apply]
    abel

theorem coarse_switch (p : X → A) (q : Y → B) (x x' : X) (y y' : Y) :
    coarse p q (switch x x' y y') = switch (p x) (p x') (q y) (q y') := by
  simp only [switch, map_add, map_sub, coarse_cell]

theorem coarse_switch_row_collapsed (p : X → A) (q : Y → B)
    {x x' : X} (y y' : Y) (h : p x = p x') :
    coarse p q (switch x x' y y') = 0 := by
  rw [coarse_switch, h]
  unfold switch
  abel

theorem coarse_switch_col_collapsed (p : X → A) (q : Y → B)
    (x x' : X) {y y' : Y} (h : q y = q y') :
    coarse p q (switch x x' y y') = 0 := by
  rw [coarse_switch, h]
  unfold switch
  abel

theorem demand_switch (f : X → Y → W) (x x' : X) (y y' : Y) :
    demand f (switch x x' y y') = f x y - f x y' - f x' y + f x' y' := by
  simp only [switch, map_add, map_sub, demand_cell]

def SignedAdequate (f : X → Y → W) (p : X → A) (q : Y → B) : Prop :=
  ∀ z, ZeroMarginal z → coarse p q z = 0 → demand f z = 0

theorem signed_implies_refinement (f : X → Y → W) (p : X → A) (q : Y → B)
    (h : SignedAdequate f p q) :
    Refines p (rowLabel f) ∧ Refines q (colLabel f) := by
  constructor
  · intro x x' hp
    apply (rowLabel_eq_iff f x x').2
    intro y y'
    have e := h (switch x x' y y') (switch_zeroMarginal x x' y y')
      (coarse_switch_row_collapsed p q y y' hp)
    rw [demand_switch] at e
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have t := sub_eq_zero.mp (show (f x y - f x' y) - (f x y' - f x' y') = 0 from
        calc _ = _ := by abel
             _ = 0 := e)
      exact sub_eq_sub_iff_add_eq_add.mp t)
  · intro y y' hq
    apply (colLabel_eq_iff f y y').2
    intro x x'
    have e := h (switch x x' y y') (switch_zeroMarginal x x' y y')
      (coarse_switch_col_collapsed p q x x' hq)
    rw [demand_switch] at e
    apply sub_eq_zero.mp
    calc _ = _ := by abel
         _ = 0 := e

theorem demand_row_potential (u : X → W) (z : Table X Y) :
    demand (fun x (_ : Y) => u x) z = ∑ x, rowSum z x • u x := by
  simp only [demand, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, rowSum, Finset.sum_smul]

theorem demand_col_potential (v : Y → W) (z : Table X Y) :
    demand (fun (_ : X) y => v y) z = ∑ y, colSum z y • v y := by
  change (∑ r : X × Y, z r.1 r.2 • v r.2) = ∑ y, colSum z y • v y
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [colSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]

theorem demand_coarse_pullback [Fintype A] [Fintype B] (p : X → A) (q : Y → B)
    (h : A → B → W) (z : Table X Y) :
    demand (fun x y => h (p x) (q y)) z = demand h (coarse p q z) := by
  classical
  let g : X × Y → A × B := fun r => (p r.1,q r.2)
  change (∑ r : X × Y, z r.1 r.2 • h (g r).1 (g r).2) =
    ∑ s : A × B, (∑ r : X × Y, if g r = s then z r.1 r.2 else 0) • h s.1 s.2
  rw [← Finset.sum_fiberwise Finset.univ g (fun r => z r.1 r.2 • h (g r).1 (g r).2)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_smul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hh : g r = s <;> simp [hh]

theorem potentials_exact_readout [Fintype A] [Fintype B]
    (f : X → Y → W) (p : X → A) (q : Y → B)
    (u : X → W) (v : Y → W) (h : A → B → W)
    (hf : ∀ x y, f x y = u x + v y + h (p x) (q y)) (z : Table X Y) :
    demand f z = (∑ x, rowSum z x • u x) + (∑ y, colSum z y • v y) +
      demand h (coarse p q z) := by
  rw [← demand_row_potential, ← demand_col_potential, ← demand_coarse_pullback]
  change (∑ r : X × Y, z r.1 r.2 • f r.1 r.2) =
    (∑ r : X × Y, z r.1 r.2 • u r.1) + (∑ r : X × Y, z r.1 r.2 • v r.2) +
      ∑ r : X × Y, z r.1 r.2 • h (p r.1) (q r.2)
  simp only [hf, smul_add, Finset.sum_add_distrib]

theorem potentials_imply_signed [Fintype A] [Fintype B]
    (f : X → Y → W) (p : X → A) (q : Y → B) (hf : HasPotentials f p q) :
    SignedAdequate f p q := by
  obtain ⟨u, v, h, he⟩ := hf
  intro z hz hc
  rw [potentials_exact_readout f p q u v h he, hz.1, hz.2, hc]
  simp

theorem signed_iff_potentials [Fintype A] [Fintype B]
    (f : X → Y → W) (p : X → A) (q : Y → B) (x₀ : X) (y₀ : Y) :
    SignedAdequate f p q ↔ HasPotentials f p q := by
  constructor
  · intro h
    exact (potentials_iff_refinement f p q x₀ y₀).2 (signed_implies_refinement f p q h)
  · exact potentials_imply_signed f p q

theorem signed_iff_canonical [Fintype A] [Fintype B]
    (f : X → Y → W) (p : X → A) (q : Y → B) (x₀ : X) (y₀ : Y) :
    SignedAdequate f p q ↔ Refines p (rowLabel f) ∧ Refines q (colLabel f) := by
  rw [signed_iff_potentials f p q x₀ y₀, potentials_iff_refinement f p q x₀ y₀]

end Signed

section ActualFibre
open Classical
variable {X Y A B W V : Type*} [Fintype X] [Fintype Y]
variable [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]

def Law (μ : X → ℝ) (ν : Y → ℝ) (L₀ : Table X Y) : Prop :=
  (∀ x y, 0 ≤ L₀ x y) ∧ rowSum L₀ = μ ∧ colSum L₀ = ν

def PositiveBase (μ : X → ℝ) (ν : Y → ℝ) : Prop :=
  ∃ L₀ : Table X Y, Law μ ν L₀ ∧ ∀ x y, 0 < L₀ x y

def FibreDetermines (μ : X → ℝ) (ν : Y → ℝ)
    (L : Table X Y →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) : Prop :=
  ∀ L₀ L₀', Law μ ν L₀ → Law μ ν L₀' → L L₀ = L L₀' → M L₀ = M L₀'

theorem law_difference_zeroMarginal (μ : X → ℝ) (ν : Y → ℝ) {L₀ L₀' : Table X Y}
    (h : Law μ ν L₀) (h' : Law μ ν L₀') : ZeroMarginal (L₀ - L₀') := by
  constructor
  · rw [map_sub, h.2.1, h'.2.1, sub_self]
  · rw [map_sub, h.2.2, h'.2.2, sub_self]

theorem exists_positive_perturbation (μ : X → ℝ) (ν : Y → ℝ)
    (x₀ : X) (y₀ : Y) (L₀ z : Table X Y) (hL₀ : Law μ ν L₀)
    (hpos : ∀ x y, 0 < L₀ x y) (hz : ZeroMarginal z) :
    ∃ t : ℝ, 0 < t ∧ Law μ ν (L₀ + t • z) := by
  let f : X × Y → ℝ := fun r => L₀ r.1 r.2 / (|z r.1 r.2| + 1)
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset (X × Y)) f
    ⟨(x₀,y₀), Finset.mem_univ _⟩
  let t := f r
  have ht : 0 < t := by
    apply div_pos (hpos _ _)
    have := abs_nonneg (z r.1 r.2)
    linarith
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro x y
    have h₁ : t ≤ L₀ x y / (|z x y| + 1) := hr (x,y) (Finset.mem_univ _)
    have ha := abs_nonneg (z x y)
    have hd : 0 < |z x y| + 1 := by linarith
    have h₂ := (le_div_iff₀ hd).mp h₁
    have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs (z x y)) ht.le
    change 0 ≤ L₀ x y + t * z x y
    nlinarith
  · rw [map_add, map_smul, hL₀.2.1, hz.1, smul_zero, add_zero]
  · rw [map_add, map_smul, hL₀.2.2, hz.2, smul_zero, add_zero]

theorem fibreDetermines_iff_signed (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (L : Table X Y →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) :
    FibreDetermines μ ν L M ↔
      ∀ z, ZeroMarginal z → L z = 0 → M z = 0 := by
  constructor
  · intro h z hz hL
    obtain ⟨L₀, hL₀, hpos⟩ := hbase
    obtain ⟨t, ht, hL₀z⟩ :=
      exists_positive_perturbation μ ν x₀ y₀ L₀ z hL₀ hpos hz
    have h₁ : L (L₀ + t • z) = L L₀ := by rw [map_add, map_smul, hL, smul_zero, add_zero]
    have h₂ := h (L₀ + t • z) L₀ hL₀z hL₀ h₁
    rw [map_add, map_smul] at h₂
    have h₃ : t • M z = 0 := by
      exact add_left_cancel (h₂.trans (add_zero (M L₀)).symm)
    exact (smul_eq_zero.mp h₃).resolve_left ht.ne'
  · intro h L₀ L₀' hL₀ hL₀' hL
    have hz := law_difference_zeroMarginal μ ν hL₀ hL₀'
    have hLz : L (L₀ - L₀') = 0 := by rw [map_sub, hL, sub_self]
    have hMz := h (L₀-L₀') hz hLz
    rw [map_sub] at hMz
    exact sub_eq_zero.mp hMz

def Sufficient (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → W) (p : X → A) (q : Y → B) : Prop :=
  FibreDetermines μ ν (coarse p q) (demand f)

theorem actual_sufficient_iff_canonical [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (f : X → Y → W) (p : X → A) (q : Y → B) :
    Sufficient μ ν f p q ↔ Refines p (rowLabel f) ∧ Refines q (colLabel f) := by
  rw [Sufficient, fibreDetermines_iff_signed μ ν x₀ y₀ hbase]
  exact signed_iff_canonical f p q x₀ y₀

theorem actual_sufficient_iff_potentials [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (f : X → Y → W) (p : X → A) (q : Y → B) :
    Sufficient μ ν f p q ↔ HasPotentials f p q := by
  rw [actual_sufficient_iff_canonical μ ν x₀ y₀ hbase,
    potentials_iff_refinement f p q x₀ y₀]

theorem actual_joint_readout_formula [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (L₀ : Table X Y) (hL₀ : Law μ ν L₀)
    (f : X → Y → W) (p : X → A) (q : Y → B)
    (u : X → W) (v : Y → W) (h : A → B → W)
    (hf : ∀ x y, f x y = u x + v y + h (p x) (q y)) :
    demand f L₀ = (∑ x, μ x • u x) + (∑ y, ν y • v y) + demand h (coarse p q L₀) := by
  rw [potentials_exact_readout f p q u v h hf, hL₀.2.1, hL₀.2.2]

theorem canonical_actual_sufficient (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (f : X → Y → W) :
    Sufficient μ ν f (rowLabel f) (colLabel f) := by
  let : Fintype (Quotient (rowSetoid f)) := Quotient.fintype _
  let : Fintype (Quotient (colSetoid f)) := Quotient.fintype _
  apply (actual_sufficient_iff_potentials μ ν x₀ y₀ hbase _ _ _).2
  exact canonical_potentials f x₀ y₀

theorem protected_actual_principal [Fintype A] [Fintype B] {A₀ B₀ : Type*}
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (f : X → Y → W) (p₀ : X → A₀) (q₀ : Y → B₀)
    (p : X → A) (q : Y → B) :
    (Sufficient μ ν f p q ∧ Refines p p₀ ∧ Refines q q₀) ↔
      Refines p (fun x => (rowLabel f x, p₀ x)) ∧
      Refines q (fun y => (colLabel f y, q₀ y)) := by
  rw [actual_sufficient_iff_potentials μ ν x₀ y₀ hbase]
  exact protected_principal f p₀ q₀ p q x₀ y₀

def restrictedKernel (L : Table X Y →ₗ[ℝ] V) : Submodule ℝ (Table X Y) :=
  zeroMarginalSubmodule ⊓ L.ker

theorem fibreDetermines_iff_kernel_le (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (L : Table X Y →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) :
    FibreDetermines μ ν L M ↔ restrictedKernel L ≤ restrictedKernel M := by
  rw [fibreDetermines_iff_signed μ ν x₀ y₀ hbase]
  constructor
  · intro h z hz
    change z ∈ zeroMarginalSubmodule ∧ z ∈ L.ker at hz
    change z ∈ zeroMarginalSubmodule ∧ z ∈ M.ker
    exact ⟨hz.1, h z ((mem_zeroMarginalSubmodule z).1 hz.1) hz.2⟩
  · intro h z hz hL
    have hmem : z ∈ restrictedKernel L := ⟨(mem_zeroMarginalSubmodule z).2 hz, hL⟩
    exact (h hmem).2

theorem whole_law_determined_iff (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (L : Table X Y →ₗ[ℝ] V) :
    FibreDetermines μ ν L (LinearMap.id : Table X Y →ₗ[ℝ] Table X Y) ↔
      restrictedKernel L = ⊥ := by
  rw [fibreDetermines_iff_kernel_le μ ν x₀ y₀ hbase]
  have h : restrictedKernel (LinearMap.id : Table X Y →ₗ[ℝ] Table X Y) = ⊥ := by
    simp [restrictedKernel]
  rw [h]
  exact le_bot_iff

end ActualFibre

section Dimension
open Classical
variable {X Y A B C D : Type*} [Fintype X] [Fintype Y]

theorem table_cell_expansion (z : Table X Y) :
    (∑ r : X × Y, z r.1 r.2 • cell r.1 r.2) = z := by
  ext x y
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (x,y)]
  · simp [cell_apply_of_eq]
  · intro r _ hr
    have hr' : (x,y) ≠ (r.1,r.2) := Ne.symm hr
    simp only [cell_apply, ite_eq_right hr', smul_zero]
  · simp

theorem coarse_comp [Fintype A] [Fintype B] (p : X → A) (q : Y → B)
    (p' : A → C) (q' : B → D) (z : Table X Y) :
    coarse p' q' (coarse p q z) = coarse (p' ∘ p) (q' ∘ q) z := by
  nth_rewrite 1 2 [← table_cell_expansion z]
  simp only [map_sum, map_smul, coarse_cell, Function.comp_apply]

theorem coarse_id (z : Table X Y) : coarse id id z = z := by
  nth_rewrite 1 [← table_cell_expansion z]
  simp only [map_sum, map_smul, coarse_cell, id_eq]
  exact table_cell_expansion z

theorem rowSum_coarse [Fintype A] [Fintype B] (p : X → A) (q : Y → B)
    (z : Table X Y) (a : A) :
    rowSum (coarse p q z) a = ∑ x, if p x = a then rowSum z x else 0 := by
  change (∑ b : B, ∑ r : X × Y, if (p r.1,q r.2) = (a,b) then z r.1 r.2 else 0) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ r : X × Y, if p r.1 = a then z r.1 r.2 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Prod.mk.injEq]
      by_cases h : p r.1 = a <;> simp [h, eq_comm]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      change (∑ y, if p x = a then z x y else 0) = if p x = a then (∑ y, z x y) else 0
      by_cases h : p x = a <;> simp [h]

theorem colSum_coarse [Fintype A] [Fintype B] (p : X → A) (q : Y → B)
    (z : Table X Y) (b : B) :
    colSum (coarse p q z) b = ∑ y, if q y = b then colSum z y else 0 := by
  change (∑ a : A, ∑ r : X × Y, if (p r.1,q r.2) = (a,b) then z r.1 r.2 else 0) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ r : X × Y, if q r.2 = b then z r.1 r.2 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Prod.mk.injEq]
      by_cases h : q r.2 = b <;> simp [h, eq_comm]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      change (∑ x, if q y = b then z x y else 0) = if q y = b then (∑ x, z x y) else 0
      by_cases h : q y = b <;> simp [h]

theorem coarse_preserves_zeroMarginal [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (z : Table X Y) (hz : ZeroMarginal z) :
    ZeroMarginal (coarse p q z) := by
  constructor
  · ext a
    rw [rowSum_coarse, hz.1]
    simp
  · ext b
    rw [colSum_coarse, hz.2]
    simp

theorem coarse_onto_zeroMarginal [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (w : Table A B) (hw : ZeroMarginal w) :
    ∃ z : Table X Y, ZeroMarginal z ∧ coarse p q z = w := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  obtain ⟨t, ht⟩ := hq.hasRightInverse
  refine ⟨coarse s t w, coarse_preserves_zeroMarginal s t w hw, ?_⟩
  rw [coarse_comp, hs.comp_eq_id, ht.comp_eq_id]
  exact coarse_id w

theorem coarse_image_zeroMarginal [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    zeroMarginalSubmodule.map (coarse p q) = zeroMarginalSubmodule := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_zeroMarginalSubmodule _).2
      (coarse_preserves_zeroMarginal p q z ((mem_zeroMarginalSubmodule z).1 hz))
  · intro hw
    obtain ⟨z, hz, he⟩ := coarse_onto_zeroMarginal p q hp hq w ((mem_zeroMarginalSubmodule w).1 hw)
    exact ⟨z, (mem_zeroMarginalSubmodule z).2 hz, he⟩

theorem zeroMarginal_interior_unique (x₀ : X) (y₀ : Y) (z : Table X Y)
    (hz : ZeroMarginal z) (h : ∀ x y, x ≠ x₀ → y ≠ y₀ → z x y = 0) :
    z = 0 := by
  have hrow (x : X) (hx : x ≠ x₀) : ∀ y, z x y = 0 := by
    intro y
    by_cases hy : y = y₀
    · subst y
      have hr : ∑ j, z x j = 0 := congrFun hz.1 x
      rwa [Finset.sum_eq_single y₀ (fun j _ hj => h x j hx hj) (by simp)] at hr
    · exact h x y hx hy
  ext x y
  by_cases hx : x = x₀
  · subst x
    have hc : ∑ i, z i y = 0 := congrFun hz.2 y
    rwa [Finset.sum_eq_single x₀ (fun i _ hi => hrow i hi y) (by simp)] at hc
  · exact hrow x hx y

abbrev Interior (x₀ : X) (y₀ : Y) := {x : X // x ≠ x₀} × {y : Y // y ≠ y₀}

def interiorMap (x₀ : X) (y₀ : Y) : (zeroMarginalSubmodule : Submodule ℝ (Table X Y)) →ₗ[ℝ]
    (Interior x₀ y₀ → ℝ) where
  toFun z r := z.1 r.1.1 r.2.1
  map_add' z w := by rfl
  map_smul' c z := by rfl

theorem interiorMap_injective (x₀ : X) (y₀ : Y) :
    Function.Injective (interiorMap x₀ y₀) := by
  intro z w h
  have e : z.1 - w.1 = 0 := by
    apply zeroMarginal_interior_unique x₀ y₀
    · exact (mem_zeroMarginalSubmodule _).1 (zeroMarginalSubmodule.sub_mem z.2 w.2)
    · intro x y hx hy
      exact sub_eq_zero.mpr (congrFun h (⟨x,hx⟩,⟨y,hy⟩))
  exact Subtype.ext (sub_eq_zero.mp e)

omit [Fintype X] [Fintype Y] in
theorem switch_interior (x₀ : X) (y₀ : Y) (r s : Interior x₀ y₀) :
    switch r.1.1 x₀ r.2.1 y₀ s.1.1 s.2.1 = if s = r then 1 else 0 := by
  have hx := s.1.2
  have hy := s.2.2
  simp only [switch, Pi.add_apply, Pi.sub_apply, cell_apply, Prod.mk.injEq, hx, hy,
    false_and, and_false, ite_false, sub_zero, add_zero]
  congr 1
  simp [Prod.ext_iff, Subtype.ext_iff]

theorem interiorMap_surjective (x₀ : X) (y₀ : Y) :
    Function.Surjective (interiorMap x₀ y₀) := by
  intro w
  let z : Table X Y := ∑ r : Interior x₀ y₀, w r • switch r.1.1 x₀ r.2.1 y₀
  have hz : z ∈ (zeroMarginalSubmodule : Submodule ℝ (Table X Y)) := by
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    exact (mem_zeroMarginalSubmodule _).2 (switch_zeroMarginal _ _ _ _)
  refine ⟨⟨z,hz⟩, ?_⟩
  funext s
  change z s.1.1 s.2.1 = w s
  unfold z
  simp only [Finset.sum_apply, Pi.smul_apply, switch_interior]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

noncomputable def interiorEquiv (x₀ : X) (y₀ : Y) :
    (zeroMarginalSubmodule : Submodule ℝ (Table X Y)) ≃ₗ[ℝ] (Interior x₀ y₀ → ℝ) :=
  LinearEquiv.ofBijective (interiorMap x₀ y₀) ⟨interiorMap_injective x₀ y₀, interiorMap_surjective x₀ y₀⟩

theorem zeroMarginal_dimension (x₀ : X) (y₀ : Y) :
    Module.finrank ℝ (zeroMarginalSubmodule : Submodule ℝ (Table X Y)) =
      (Fintype.card X - 1) * (Fintype.card Y - 1) := by
  rw [(interiorEquiv x₀ y₀).finrank_eq, Module.finrank_pi, Fintype.card_prod]
  have hx : Fintype.card {x : X // x ≠ x₀} = Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl (fun x : X => x = x₀)]
    simp
  have hy : Fintype.card {y : Y // y ≠ y₀} = Fintype.card Y - 1 := by
    rw [Fintype.card_subtype_compl (fun y : Y => y = y₀)]
    simp
  rw [hx, hy]

theorem coarse_image_dimension [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (x₀ : X) (y₀ : Y) :
    Module.finrank ℝ (zeroMarginalSubmodule.map (coarse p q)) =
      (Fintype.card A - 1) * (Fintype.card B - 1) := by
  rw [coarse_image_zeroMarginal p q hp hq]
  exact zeroMarginal_dimension (p x₀) (q y₀)

end Dimension

section RetainedGrade
open Classical
variable {X Y A B A' B' V W : Type*} [Fintype X] [Fintype Y]
variable [AddCommGroup V] [Module ℝ V]

def actualDifferenceSpan (μ : X → ℝ) (ν : Y → ℝ) (L : Table X Y →ₗ[ℝ] V) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ P Q, Law μ ν P ∧ Law μ ν Q ∧ v = L P - L Q}

theorem actualDifferenceSpan_eq_image (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (hbase : PositiveBase μ ν) (L : Table X Y →ₗ[ℝ] V) :
    actualDifferenceSpan μ ν L = zeroMarginalSubmodule.map L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,Q,hP,hQ,rfl⟩
    exact ⟨P-Q, (mem_zeroMarginalSubmodule _).2 (law_difference_zeroMarginal μ ν hP hQ), map_sub L P Q⟩
  · rintro v ⟨z,hz,rfl⟩
    obtain ⟨P,hP,hpos⟩ := hbase
    obtain ⟨t,ht,hPt⟩ :=
      exists_positive_perturbation μ ν x₀ y₀ P z hP hpos ((mem_zeroMarginalSubmodule z).1 hz)
    have he : t • L z = L (P + t • z) - L P := by
      rw [map_add, map_smul]
      abel
    have hm : t • L z ∈ actualDifferenceSpan μ ν L :=
      Submodule.subset_span ⟨_, _, hPt, hP, he⟩
    have h := (actualDifferenceSpan μ ν L).smul_mem t⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h

theorem actual_table_dimension [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y) (hbase : PositiveBase μ ν)
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Module.finrank ℝ (actualDifferenceSpan μ ν (coarse p q)) =
      (Fintype.card A - 1) * (Fintype.card B - 1) := by
  rw [actualDifferenceSpan_eq_image μ ν x₀ y₀ hbase]
  exact coarse_image_dimension p q hp hq x₀ y₀

omit [Fintype X] [Fintype Y] in
theorem switch_ne_zero {x x' : X} {y y' : Y} (hx : x ≠ x') (hy : y ≠ y') :
    switch x x' y y' ≠ (0 : Table X Y) := by
  intro h
  have e := congrFun (congrFun h x) y
  simp [switch, cell_apply, hx, hy] at e

theorem grade_implies_row_refinement (p : X → A) (q : Y → B) (p' : X → A') (q' : Y → B')
    (h : restrictedKernel (coarse p q) ≤ restrictedKernel (coarse p' q'))
    (hq' : ∃ y y', q' y ≠ q' y') :
    Refines p p' := by
  obtain ⟨y,y',hy⟩ := hq'
  intro x x' hx
  by_contra hneq
  have hm : switch x x' y y' ∈ restrictedKernel (coarse p q) :=
    ⟨(mem_zeroMarginalSubmodule _).2 (switch_zeroMarginal _ _ _ _),
      coarse_switch_row_collapsed p q y y' hx⟩
  have he : coarse p' q' (switch x x' y y') = 0 := (h hm).2
  rw [coarse_switch] at he
  exact switch_ne_zero hneq hy he

theorem grade_implies_col_refinement (p : X → A) (q : Y → B) (p' : X → A') (q' : Y → B')
    (h : restrictedKernel (coarse p q) ≤ restrictedKernel (coarse p' q'))
    (hp' : ∃ x x', p' x ≠ p' x') :
    Refines q q' := by
  obtain ⟨x,x',hx⟩ := hp'
  intro y y' hy
  by_contra hneq
  have hm : switch x x' y y' ∈ restrictedKernel (coarse p q) :=
    ⟨(mem_zeroMarginalSubmodule _).2 (switch_zeroMarginal _ _ _ _),
      coarse_switch_col_collapsed p q x x' hy⟩
  have he : coarse p' q' (switch x x' y y') = 0 := (h hm).2
  rw [coarse_switch] at he
  exact switch_ne_zero hx hneq he

theorem refinement_implies_grade [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (p' : X → A') (q' : Y → B')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : Refines p p') (hc : Refines q q') :
    restrictedKernel (coarse p q) ≤ restrictedKernel (coarse p' q') := by
  obtain ⟨g,rfl⟩ := (refines_iff_factor p p' hp).1 hr
  obtain ⟨k,rfl⟩ := (refines_iff_factor q q' hq).1 hc
  intro z hz
  change z ∈ zeroMarginalSubmodule ∧ coarse p q z = 0 at hz
  refine ⟨hz.1, ?_⟩
  change coarse (g ∘ p) (k ∘ q) z = 0
  rw [← coarse_comp p q g k, hz.2, map_zero]

theorem nonzero_grade_iff_refinement [Fintype A] [Fintype B]
    (p : X → A) (q : Y → B) (p' : X → A') (q' : Y → B')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hp' : ∃ x x', p' x ≠ p' x') (hq' : ∃ y y', q' y ≠ q' y') :
    restrictedKernel (coarse p q) ≤ restrictedKernel (coarse p' q') ↔
      Refines p p' ∧ Refines q q' := by
  constructor
  · intro h
    exact ⟨grade_implies_row_refinement p q p' q' h hq',
      grade_implies_col_refinement p q p' q' h hp'⟩
  · rintro ⟨hr,hc⟩
    exact refinement_implies_grade p q p' q' hp hq hr hc

theorem actual_nonzero_grade_iff_refinement [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y) (hbase : PositiveBase μ ν)
    (p : X → A) (q : Y → B) (p' : X → A') (q' : Y → B')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hp' : ∃ x x', p' x ≠ p' x') (hq' : ∃ y y', q' y ≠ q' y') :
    FibreDetermines μ ν (coarse p q) (coarse p' q') ↔
      Refines p p' ∧ Refines q q' := by
  rw [fibreDetermines_iff_kernel_le μ ν x₀ y₀ hbase]
  exact nonzero_grade_iff_refinement p q p' q' hp hq hp' hq'

theorem class_count_le_of_refinement {T C D : Type*} [Fintype C] [Fintype D]
    (p : T → C) (p' : T → D) (hp : Function.Surjective p) (hp' : Function.Surjective p')
    (h : Refines p p') : Fintype.card D ≤ Fintype.card C := by
  obtain ⟨g,rfl⟩ := (refines_iff_factor p p' hp).1 h
  exact Fintype.card_le_of_surjective g (Function.Surjective.of_comp hp')

variable [AddCommGroup W] [Module ℝ W]

theorem canonical_minimal_class_counts [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y) (hbase : PositiveBase μ ν)
    (f : X → Y → W) [Fintype (Quotient (rowSetoid f))] [Fintype (Quotient (colSetoid f))]
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hs : Sufficient μ ν f p q) :
    Fintype.card (Quotient (rowSetoid f)) ≤ Fintype.card A ∧
      Fintype.card (Quotient (colSetoid f)) ≤ Fintype.card B := by
  have h := (actual_sufficient_iff_canonical μ ν x₀ y₀ hbase f p q).1 hs
  exact ⟨class_count_le_of_refinement p (rowLabel f) hp (rowLabel_surjective f) h.1,
    class_count_le_of_refinement q (colLabel f) hq (colLabel_surjective f) h.2⟩

theorem canonical_minimal_actual_dimension [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y) (hbase : PositiveBase μ ν)
    (f : X → Y → W) [Fintype (Quotient (rowSetoid f))] [Fintype (Quotient (colSetoid f))]
    (p : X → A) (q : Y → B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hs : Sufficient μ ν f p q) :
    Module.finrank ℝ (actualDifferenceSpan μ ν (coarse (rowLabel f) (colLabel f))) ≤
      Module.finrank ℝ (actualDifferenceSpan μ ν (coarse p q)) := by
  have h := canonical_minimal_class_counts μ ν x₀ y₀ hbase f p q hp hq hs
  rw [actual_table_dimension μ ν x₀ y₀ hbase _ _ (rowLabel_surjective f) (colLabel_surjective f),
    actual_table_dimension μ ν x₀ y₀ hbase p q hp hq]
  exact Nat.mul_le_mul (Nat.sub_le_sub_right h.1 1) (Nat.sub_le_sub_right h.2 1)

end RetainedGrade

section ProtectedFibre
open Classical
variable {X Y V W : Type*} [Fintype X] [Fintype Y]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem positiveBase_product (μ : X → ℝ) (ν : Y → ℝ)
    (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (hμsum : ∑ x, μ x = 1) (hνsum : ∑ y, ν y = 1) :
    PositiveBase μ ν := by
  refine ⟨fun x y => μ x * ν y, ⟨fun x y => (mul_pos (hμ x) (hν y)).le, ?_, ?_⟩,
    fun x y => mul_pos (hμ x) (hν y)⟩
  · ext x
    change ∑ y, μ x * ν y = μ x
    rw [← Finset.mul_sum, hνsum, mul_one]
  · ext y
    change ∑ x, μ x * ν y = ν y
    rw [← Finset.sum_mul, hμsum, one_mul]

def protectedDifferenceSpan (μ : X → ℝ) (ν : Y → ℝ) (L : Table X Y →ₗ[ℝ] V) (v : V)
    (M : Table X Y →ₗ[ℝ] W) : Submodule ℝ W :=
  Submodule.span ℝ {w | ∃ P Q, Law μ ν P ∧ Law μ ν Q ∧ L P = v ∧ L Q = v ∧ w = M P - M Q}

theorem protectedDifferenceSpan_eq_image (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (L : Table X Y →ₗ[ℝ] V) (v : V) (M : Table X Y →ₗ[ℝ] W)
    (hbase : ∃ P : Table X Y, Law μ ν P ∧ L P = v ∧ ∀ x y, 0 < P x y) :
    protectedDifferenceSpan μ ν L v M = (restrictedKernel L).map M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,Q,hP,hQ,hLP,hLQ,rfl⟩
    have hz := (mem_zeroMarginalSubmodule _).2 (law_difference_zeroMarginal μ ν hP hQ)
    have hL : L (P-Q) = 0 := by rw [map_sub, hLP, hLQ, sub_self]
    exact ⟨P-Q, ⟨hz,hL⟩, map_sub M P Q⟩
  · rintro w ⟨z,hz,rfl⟩
    obtain ⟨P,hP,hLP,hpos⟩ := hbase
    obtain ⟨t,ht,hPt⟩ :=
      exists_positive_perturbation μ ν x₀ y₀ P z hP hpos ((mem_zeroMarginalSubmodule z).1 hz.1)
    have hL : L z = 0 := hz.2
    have hLPt : L (P + t • z) = v := by rw [map_add, map_smul, hL, smul_zero, add_zero, hLP]
    have he : t • M z = M (P + t • z) - M P := by rw [map_add, map_smul]; abel
    have hm : t • M z ∈ protectedDifferenceSpan μ ν L v M :=
      Submodule.subset_span ⟨_, _, hPt, hP, hLPt, hLP, he⟩
    have h := (protectedDifferenceSpan μ ν L v M).smul_mem t⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h

theorem map_restrictedKernel_factored (N : W →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) :
    (restrictedKernel (N.comp M)).map M = zeroMarginalSubmodule.map M ⊓ N.ker := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz.1,rfl⟩,hz.2⟩
  · rintro ⟨⟨z,hz,rfl⟩,hN⟩
    exact ⟨z,⟨hz,hN⟩,rfl⟩

theorem protected_dimension_factored (N : W →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) :
    Module.finrank ℝ ((restrictedKernel (N.comp M)).map M) +
      Module.finrank ℝ (zeroMarginalSubmodule.map (N.comp M)) =
        Module.finrank ℝ (zeroMarginalSubmodule.map M) := by
  let S := zeroMarginalSubmodule.map M
  let R := N.comp S.subtype
  have h₁ : R.range = zeroMarginalSubmodule.map (N.comp M) := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨z,hz,he⟩ := w.2
      exact ⟨z,hz,by change N (M z) = N w.1; rw [he]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨M z,⟨z,hz,rfl⟩⟩,rfl⟩
  have h₂ : R.ker.map S.subtype = S ⊓ N.ker := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.2,hv⟩
    · rintro ⟨hw,hw'⟩
      exact ⟨⟨w,hw⟩,hw',rfl⟩
  have h₃ := Submodule.finrank_map_subtype_eq S R.ker
  rw [h₂] at h₃
  have h := R.finrank_range_add_finrank_ker
  rw [h₁, ← h₃, ← map_restrictedKernel_factored N M] at h
  exact (Nat.add_comm _ _).trans h

theorem actual_protected_dimension_factored
    (μ : X → ℝ) (ν : Y → ℝ) (x₀ : X) (y₀ : Y)
    (N : W →ₗ[ℝ] V) (M : Table X Y →ₗ[ℝ] W) (v : V)
    (hbase : ∃ P : Table X Y, Law μ ν P ∧ N (M P) = v ∧ ∀ x y, 0 < P x y) :
    Module.finrank ℝ (protectedDifferenceSpan μ ν (N.comp M) v M) +
      Module.finrank ℝ (actualDifferenceSpan μ ν (N.comp M)) =
        Module.finrank ℝ (actualDifferenceSpan μ ν M) := by
  have hpos : PositiveBase μ ν := by
    obtain ⟨P,hP,_,hp⟩ := hbase
    exact ⟨P,hP,hp⟩
  rw [protectedDifferenceSpan_eq_image μ ν x₀ y₀ _ v _ hbase,
    actualDifferenceSpan_eq_image μ ν x₀ y₀ hpos,
    actualDifferenceSpan_eq_image μ ν x₀ y₀ hpos]
  exact protected_dimension_factored N M

end ProtectedFibre
end NativeLaw
