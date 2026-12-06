import Mathlib

namespace SpindleAdditive

theorem feasibility
    {X I : Type*} {U : I → Type*} (p : ∀ i, X → U i) (D : Set X) :
    (∃ Q : ∀ i, U i → Prop, ∀ x, x ∈ D ↔ ∀ i, Q i (p i x)) ↔
      {x | ∀ i, p i x ∈ p i '' D} = D := by
  constructor
  · rintro ⟨Q,hQ⟩
    ext x
    constructor
    · intro hx
      apply (hQ x).mpr
      intro i
      obtain ⟨y, hy, hyx⟩ := hx i
      rw [← hyx]
      exact (hQ y).mp hy i
    · exact fun hx i => ⟨x, hx, rfl⟩
  · intro he
    refine ⟨fun i u => u ∈ p i '' D, fun x => ?_⟩
    exact Set.ext_iff.mp he.symm x

theorem kernel_domination
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (M : V →ₗ[ℝ] W)
    (f : V →ₗ[ℝ] ℝ) (N : Seminorm ℝ V) :
    (∀ c, M c = 0 → |f c| ≤ N c) ↔
      ∃ h : W →ₗ[ℝ] ℝ, ∀ c, |f c - h (M c)| ≤ N c := by
  constructor
  · intro H
    have hp : ∀ (a : ℝ), 0 < a → ∀ x, N (a • x) = a * N x := by
      intro a ha x
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha]
    have hf : ∀ (x : ↥(f.toPMap M.ker).domain), f.toPMap M.ker x ≤ N (x : V) := by
      intro x
      exact (le_abs_self (f (x : V))).trans (H x x.property)
    obtain ⟨e, he, hN⟩ := exists_extension_of_le_sublinear
      (f.toPMap M.ker) N hp (map_add_le_add N) hf
    have ha : f - e ∈ M.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro x hx
      have hs : e x = f x := he ⟨x, hx⟩
      simp [hs]
    obtain ⟨h, hh⟩ := ha
    refine ⟨h, fun x => ?_⟩
    have hx : h (M x) = f x - e x := DFunLike.congr_fun hh x
    rw [hx, sub_sub_cancel]
    have hl := hN (-x)
    rw [map_neg, map_neg_eq_map] at hl
    exact abs_le.mpr ⟨neg_le.mp hl, hN x⟩
  · rintro ⟨h, hh⟩ c hc
    simpa [hc] using hh c

noncomputable def allowance {D : Type*} (η : D → ℝ) (c : D →₀ ℝ) : ℝ :=
  c.sum (fun x t => |t| * η x)

theorem allowance_add {D : Type*} (η : D → ℝ) (hη : ∀ x, 0 ≤ η x)
    (c d : D →₀ ℝ) : allowance η (c + d) ≤ allowance η c + allowance η d := by
  classical
  unfold allowance
  rw [Finsupp.sum_of_support_subset (c + d) Finsupp.support_add _ (by simp),
      Finsupp.sum_of_support_subset c (Finset.subset_union_left (s₂ := d.support)) _ (by simp),
      Finsupp.sum_of_support_subset d (Finset.subset_union_right (s₁ := c.support)) _ (by simp),
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hη i)

theorem allowance_smul {D : Type*} (η : D → ℝ) (a : ℝ) (c : D →₀ ℝ) :
    allowance η (a • c) = ‖a‖ * allowance η c := by
  unfold allowance
  rw [Finsupp.sum_smul_index (by simp)]
  simp [Finsupp.sum, Finset.mul_sum, Real.norm_eq_abs, abs_mul, mul_assoc]

theorem feature_budget
    {D W : Type*} [AddCommGroup W] [Module ℝ W]
    (v : D → W) (f η : D → ℝ) (hη : ∀ x, 0 ≤ η x) :
    (∀ c : D →₀ ℝ, Finsupp.linearCombination ℝ v c = 0 →
          |Finsupp.linearCombination ℝ f c| ≤ allowance η c) ↔
      ∃ h : W →ₗ[ℝ] ℝ, ∀ x, |f x - h (v x)| ≤ η x := by
  classical
  let N := Seminorm.of (allowance η) (allowance_add η hη) (allowance_smul η)
  constructor
  · intro H
    obtain ⟨h, hh⟩ := (kernel_domination (Finsupp.linearCombination ℝ v)
      (Finsupp.linearCombination ℝ f) N).mp H
    refine ⟨h, fun x => ?_⟩
    have hx := hh (Finsupp.single x 1)
    change _ ≤ allowance η (Finsupp.single x 1) at hx
    simpa [allowance] using hx
  · rintro ⟨h, hh⟩ c hc
    have hz : ∑ x ∈ c.support, c x * h (v x) = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
        using congrArg h hc
    change |∑ x ∈ c.support, c x * f x| ≤ ∑ x ∈ c.support, |c x| * η x
    calc
      _ = |∑ x ∈ c.support, c x * (f x - h (v x))| := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
      _ ≤ ∑ x ∈ c.support, |c x * (f x - h (v x))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun x _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hh x) (abs_nonneg _))

noncomputable def incidence {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (x : D) : Sigma U →₀ ℝ :=
  ∑ i, Finsupp.single ⟨i, p i x⟩ 1

theorem additive_budget
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f η : D → ℝ) (hη : ∀ x, 0 ≤ η x) :
    (∀ c : D →₀ ℝ, Finsupp.linearCombination ℝ (incidence p) c = 0 →
          |Finsupp.linearCombination ℝ f c| ≤ allowance η c) ↔
      ∃ h : ∀ i, U i → ℝ, ∀ x, |f x - ∑ i, h i (p i x)| ≤ η x := by
  classical
  rw [feature_budget _ _ _ hη]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun i y => h (Finsupp.single ⟨i, y⟩ 1), fun x => ?_⟩
    simpa [incidence, map_sum] using hh x
  · rintro ⟨h, hh⟩
    refine ⟨Finsupp.linearCombination ℝ (fun u : Sigma U => h u.1 u.2), fun x => ?_⟩
    simpa [incidence, map_sum] using hh x

open scoped Classical in
theorem fibre_balance
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (c : D →₀ ℝ) :
    Finsupp.linearCombination ℝ (incidence p) c = 0 ↔
      ∀ i (u : U i), ∑ x ∈ c.support, (if p i x = u then c x else 0) = 0 := by
  classical
  have hpoint (x : D) (i : I) (u : U i) :
      incidence p x ⟨i, u⟩ = if p i x = u then 1 else 0 := by
    rw [incidence, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro j _ hj
      simp [hj]
    · simp
  have hsum (i : I) (u : U i) :
      (Finsupp.linearCombination ℝ (incidence p) c) ⟨i, u⟩ =
      ∑ x ∈ c.support, (if p i x = u then c x else 0) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply,
      hpoint, smul_eq_mul]
  constructor
  · intro h i u
    rw [← hsum, h]
    rfl
  · intro h
    ext ⟨i,u⟩
    rw [hsum, h]
    rfl

open scoped Classical in
theorem balanced_budget
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f η : D → ℝ) (hη : ∀ x, 0 ≤ η x) :
    (∀ c : D →₀ ℝ,
      (∀ i (u : U i), ∑ x ∈ c.support, (if p i x = u then c x else 0) = 0) →
      |∑ x ∈ c.support, c x * f x| ≤ ∑ x ∈ c.support, |c x| * η x) ↔
      ∃ h : ∀ i, U i → ℝ, ∀ x, |f x - ∑ i, h i (p i x)| ≤ η x := by
  simp_rw [← fibre_balance]
  exact additive_budget p f η hη

theorem uniform_budget
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ c : D →₀ ℝ, Finsupp.linearCombination ℝ (incidence p) c = 0 →
      (∑ x ∈ c.support, |c x|) ≤ 1 → |Finsupp.linearCombination ℝ f c| ≤ t) ↔
      ∃ h : ∀ i, U i → ℝ, ∀ x, |f x - ∑ i, h i (p i x)| ≤ t := by
  classical
  rw [← additive_budget p f (fun _ => t) (fun _ => ht)]
  let L := allowance (fun _ : D => 1)
  have hL (c : D →₀ ℝ) : L c = ∑ x ∈ c.support, |c x| := by
    simp [L, allowance, Finsupp.sum]
  have ha (c : D →₀ ℝ) : allowance (fun _ => t) c = L c * t := by
    simp [allowance, Finsupp.sum, hL, Finset.sum_mul]
  constructor
  · intro H c hc
    rw [ha]
    by_cases hz : c = 0
    · simp [hz, hL]
    have hp : 0 < L c := by
      rw [hL]
      refine Finset.sum_pos (fun x hx => abs_pos.mpr (Finsupp.mem_support_iff.mp hx)) ?_
      simpa using hz
    have hk : Finsupp.linearCombination ℝ (incidence p) ((L c)⁻¹ • c) = 0 := by
      simp [hc]
    have hl : L ((L c)⁻¹ • c) = 1 := by
      change allowance _ _ = _
      rw [allowance_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact inv_mul_cancel₀ hp.ne'
    have hh := H ((L c)⁻¹ • c) hk (by rw [← hL, hl])
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)] at hh
    exact (inv_mul_le_iff₀ hp).mp hh
  · intro H c hc hsmall
    have hh := H c hc
    rw [ha, hL] at hh
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hsmall ht)

noncomputable def discrepancies
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) : Set ℝ :=
  {z | ∃ c : D →₀ ℝ, Finsupp.linearCombination ℝ (incidence p) c = 0 ∧
        (∑ x ∈ c.support, |c x|) ≤ 1 ∧ z = |Finsupp.linearCombination ℝ f c|}

def losses {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ h : ∀ i, U i → ℝ, ∀ x, |f x - ∑ i, h i (p i x)| ≤ t}

theorem losses_eq_upperBounds
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) :
    losses p f = upperBounds (discrepancies p f) := by
  ext t
  constructor
  · rintro ⟨ht, hh⟩ z ⟨c, hc, hnorm, rfl⟩
    exact (uniform_budget p f t ht).mpr hh c hc hnorm
  · intro H
    have ht : 0 ≤ t := H (show 0 ∈ discrepancies p f from ⟨0, by simp⟩)
    exact ⟨ht, (uniform_budget p f t ht).mp (fun c hc hnorm => H ⟨c, hc, hnorm, rfl⟩)⟩

theorem minimax_attained
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) (hb : BddAbove (discrepancies p f)) :
    IsLeast (losses p f) (sSup (discrepancies p f)) := by
  rw [losses_eq_upperBounds]
  exact isLUB_csSup (show (discrepancies p f).Nonempty from ⟨0, 0, by simp⟩) hb

theorem minimax_unbounded
    {D I : Type*} [Fintype I] {U : I → Type*}
    (p : ∀ i, D → U i) (f : D → ℝ) (hb : ¬ BddAbove (discrepancies p f)) :
    losses p f = ∅ := by
  rw [losses_eq_upperBounds]
  exact Set.not_nonempty_iff_eq_empty.mp hb

end SpindleAdditive
