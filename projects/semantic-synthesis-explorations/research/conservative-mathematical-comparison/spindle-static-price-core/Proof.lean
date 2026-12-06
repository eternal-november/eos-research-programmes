import Mathlib

namespace SpindlePrice

theorem cone_price {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (C : V → ℝ → Prop)
    (hzero : C 0 0)
    (hadd : ∀ v w b d, C v b → C w d → C (v + w) (b + d))
    (hmul : ∀ (a : ℝ), 0 < a → ∀ v b, C v b → C (a • v) (a * b)) :
    (∀ v b, C v b → b ≤ p v) ↔
      ∃ h : V →ₗ[ℝ] ℝ, (∀ v, |h v| ≤ p v) ∧ (∀ v b, C v b → b ≤ h v) := by
  constructor
  · intro H
    let B (x : V) : Set ℝ := {r | ∃ v b, C v b ∧ r = p (x + v) - b}
    let q (x : V) := sInf (B x)
    have ne (x : V) : (B x).Nonempty := ⟨p x, 0, 0, hzero, by simp⟩
    have low (x : V) : BddBelow (B x) := by
      refine ⟨-p (-x), ?_⟩
      rintro _ ⟨v,b,hc,rfl⟩
      have ht := map_add_le_add p (-x) (x + v)
      rw [neg_add_cancel_left] at ht
      linarith [H v b hc]
    have up (x v : V) (b : ℝ) (hc : C v b) : q x ≤ p (x + v) - b :=
      csInf_le (low x) ⟨v, b, hc, rfl⟩
    have down (x : V) (r : ℝ) (hr : ∀ v b, C v b → r ≤ p (x + v) - b) :
        r ≤ q x := by
      apply le_csInf (ne x)
      rintro _ ⟨v,b,hc,rfl⟩
      exact hr v b hc
    have q0 : 0 ≤ q 0 := by
      apply down
      intro v b hc
      simpa using H v b hc
    have qa (x y : V) : q (x + y) ≤ q x + q y := by
      apply sub_le_iff_le_add.mp
      apply down
      intro v b h1
      have hx : q (x + y) - (p (x + v) - b) ≤ q y := by
        apply down
        intro w d h2
        have hu := up (x + y) (v + w) (b + d) (hadd _ _ _ _ h1 h2)
        rw [add_add_add_comm] at hu
        linarith [map_add_le_add p (x + v) (y + w)]
      linarith
    have scale (a : ℝ) (ha : 0 < a) (x : V) : q (a • x) ≤ a * q x := by
      rw [mul_comm]
      apply (div_le_iff₀ ha).mp
      apply down
      intro v b hc
      apply (div_le_iff₀ ha).mpr
      have hu := up (a • x) (a • v) (a * b) (hmul a ha v b hc)
      rw [← smul_add, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha] at hu
      linarith
    have qs (a : ℝ) (ha : 0 < a) (x : V) : q (a • x) = a * q x := by
      apply le_antisymm (scale a ha x)
      have ht := scale a⁻¹ (inv_pos.mpr ha) (a • x)
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at ht
      exact (le_inv_mul_iff₀ ha).mp ht
    let f := (0 : V →ₗ[ℝ] ℝ).toPMap ⊥
    have hf : ∀ (x : f.domain), f x ≤ q (x : V) := by
      intro x
      have hx : (x : V) = 0 := (Submodule.mem_bot ℝ).mp x.property
      change 0 ≤ q (x : V)
      rw [hx]
      exact q0
    obtain ⟨h, _, hq⟩ := exists_extension_of_le_sublinear f q qs qa hf
    have hp (v : V) : h v ≤ p v := by simpa using (hq v).trans (up v 0 0 hzero)
    refine ⟨h, ?_, ?_⟩
    · intro v
      have hn := hp (-v)
      rw [map_neg, map_neg_eq_map] at hn
      exact abs_le.mpr ⟨neg_le.mp hn, hp v⟩
    · intro v b hc
      simpa using (hq (-v)).trans (up (-v) v b hc)
  · rintro ⟨h, hp, hv⟩ v b hc
    exact (hv v b hc).trans ((le_abs_self _).trans (hp v))

theorem mixture_price {V X : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (u : X → V) (b : X → ℝ) :
    (∀ c : X →₀ ℝ, 0 ≤ c →
      Finsupp.linearCombination ℝ b c ≤ p (Finsupp.linearCombination ℝ u c)) ↔
      ∃ h : V →ₗ[ℝ] ℝ, (∀ v, |h v| ≤ p v) ∧ (∀ x, b x ≤ h (u x)) := by
  let U := Finsupp.linearCombination ℝ u
  let B := Finsupp.linearCombination ℝ b
  let C (v : V) (r : ℝ) := ∃ c : X →₀ ℝ, 0 ≤ c ∧ U c = v ∧ B c = r
  have hz : C 0 0 := ⟨0, le_rfl, map_zero _, map_zero _⟩
  have ha : ∀ v w r s, C v r → C w s → C (v+w) (r+s) := by
    rintro _ _ _ _ ⟨c,hc,rfl,rfl⟩ ⟨d,hd,rfl,rfl⟩
    exact ⟨c+d,add_nonneg hc hd,map_add _ _ _,map_add _ _ _⟩
  have hm : ∀ (a : ℝ), 0 < a → ∀ v r, C v r → C (a • v) (a * r) := by
    rintro a ha _ _ ⟨c,hc,rfl,rfl⟩
    exact ⟨a • c,fun x => mul_nonneg ha.le (hc x),map_smul _ _ _,map_smul _ _ _⟩
  constructor
  · intro H
    obtain ⟨h,hp,hc⟩ := (cone_price p C hz ha hm).mp (by
      rintro _ _ ⟨c,hc,rfl,rfl⟩
      exact H c hc)
    refine ⟨h,hp,fun x => hc _ _ ?_⟩
    exact ⟨Finsupp.single x 1, by simp, by simp [U], by simp [B]⟩
  · rintro ⟨h,hp,hx⟩ c hc
    refine le_trans ?_ ((le_abs_self _).trans (hp _))
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hx x) (hc x))

theorem split_bound
    {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Nonempty (X i)]
    (g : ∀ i, X i → ℝ) (b : ℝ)
    (H : ∀ x : (∀ i, X i), b ≤ ∑ i, g i (x i)) :
    ∃ l : I → ℝ, b ≤ ∑ i, l i ∧ ∀ i x, l i ≤ g i x := by
  classical
  let x : ∀ i, X i := fun i => Classical.choice inferInstance
  let l := fun i => sInf (Set.range (g i))
  have swap (y : ∀ i, X i) (i : I) (z : X i) :
      (∑ j, g j (Function.update y i z j)) =
        g i z + ∑ j ∈ Finset.univ.erase i, g j (y j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  have hlo (i : I) : BddBelow (Set.range (g i)) := by
    refine ⟨b - ∑ j ∈ Finset.univ.erase i, g j (x j), ?_⟩
    rintro _ ⟨z,rfl⟩
    have hh := H (Function.update x i z)
    rw [swap] at hh
    linarith
  refine ⟨l, ?_, fun i y => csInf_le (hlo i) ⟨y, rfl⟩⟩
  by_contra! he
  let ε := (b - ∑ i, l i) / ((Fintype.card I : ℝ) + 1)
  have hp : 0 < ε := div_pos (sub_pos.mpr he) (by positivity)
  have near (i : I) : ∃ y, g i y ≤ l i + ε := by
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (g i))
      (show l i < l i + ε from lt_add_of_pos_right _ hp)
    exact ⟨y,hy.le⟩
  choose y hy using near
  have hs := (H y).trans (Finset.sum_le_sum (fun i _ => hy i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have ht : ε * ((Fintype.card I : ℝ) + 1) = b - ∑ i, l i :=
    div_mul_cancel₀ _ (by positivity)
  linarith

noncomputable def mass {X : Type*} : (X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ => 1)

theorem normalized_price {V X : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (u : X → V) (b : X → ℝ) :
    (∀ c : X →₀ ℝ, 0 ≤ c → mass c = 1 →
      Finsupp.linearCombination ℝ b c ≤ p (Finsupp.linearCombination ℝ u c)) ↔
      ∃ h : V →ₗ[ℝ] ℝ, (∀ v, |h v| ≤ p v) ∧ (∀ x, b x ≤ h (u x)) := by
  rw [← mixture_price]
  constructor
  · intro H c hc
    by_cases hz : c = 0
    · simp [hz]
    have hm : 0 < mass c := by
      simp only [mass, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one]
      refine Finset.sum_pos (fun x hx => lt_of_le_of_ne (hc x) (Finsupp.mem_support_iff.mp hx).symm) ?_
      simpa using hz
    have hi := inv_pos.mpr hm
    have hh := H ((mass c)⁻¹ • c) (fun x => mul_nonneg hi.le (hc x)) (by simp [hm.ne'])
    rw [map_smul, map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hi, smul_eq_mul] at hh
    exact le_of_mul_le_mul_left hh hi
  · exact fun H c hc _ => H c hc

theorem marginal_sum
    {V I : Type*} [Fintype I] {X : I → Type*} [AddCommGroup V] [Module ℝ V]
    (u : ∀ i, X i → V) (c : (∀ i, X i) →₀ ℝ) :
    (∑ i, Finsupp.linearCombination ℝ (u i) (Finsupp.mapDomain (fun x => x i) c)) =
      Finsupp.linearCombination ℝ (fun x => ∑ i, u i (x i)) c := by
  simp_rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem factor_price
    {V I : Type*} [Fintype I] {X : I → Type*} [∀ i, Nonempty (X i)]
    [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)
    (u : ∀ i, X i → V) (f : ∀ i, X i → ℝ) (b : ℝ) :
    (∀ μ : ∀ i, X i →₀ ℝ, (∀ i, 0 ≤ μ i ∧ mass (μ i) = 1) →
      b ≤ (∑ i, Finsupp.linearCombination ℝ (f i) (μ i)) +
        p (∑ i, Finsupp.linearCombination ℝ (u i) (μ i))) ↔
    ∃ h : V →ₗ[ℝ] ℝ, (∀ v, |h v| ≤ p v) ∧
      ∃ l : I → ℝ, b ≤ ∑ i, l i ∧ ∀ i x, l i ≤ f i x + h (u i x) := by
  classical
  constructor
  · intro H
    let U := fun x : (∀ i, X i) => ∑ i, u i (x i)
    let F := fun x : (∀ i, X i) => ∑ i, f i (x i)
    obtain ⟨h,hp,hh⟩ := (normalized_price p U (fun x => b - F x)).mp (by
      intro c hc hm
      have he := H (fun i => Finsupp.mapDomain (fun x => x i) c) (by
        intro i
        refine ⟨Finsupp.mapDomain_nonneg hc, ?_⟩
        simpa [mass, Finsupp.linearCombination_mapDomain, Function.comp_def] using hm)
      rw [marginal_sum, marginal_sum] at he
      have hf : Finsupp.linearCombination ℝ (fun x => b - F x) c =
          b - Finsupp.linearCombination ℝ F c := by
        simp only [mass, Finsupp.linearCombination_apply, Finsupp.sum,
          smul_eq_mul, mul_one] at hm
        simp [Finsupp.linearCombination_apply, Finsupp.sum,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
      rw [hf]
      exact sub_le_iff_le_add'.mpr he)
    refine ⟨h,hp,?_⟩
    apply split_bound (fun i x => f i x + h (u i x))
    intro x
    simpa [U,F,map_sum,Finset.sum_add_distrib] using sub_le_iff_le_add'.mp (hh x)
  · rintro ⟨h,hp,l,hl,hlb⟩ μ hm
    have avg (i : I) : l i ≤ Finsupp.linearCombination ℝ (f i) (μ i) +
        h (Finsupp.linearCombination ℝ (u i) (μ i)) := by
      have ht := (hm i).2
      simp only [mass,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_one] at ht
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      calc
        l i = ∑ x ∈ (μ i).support, μ i x * l i := by rw [← Finset.sum_mul, ht, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun x _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hlb i x) ((hm i).1 x))
    have hs := hl.trans (Finset.sum_le_sum (fun i _ => avg i))
    rw [Finset.sum_add_distrib, ← map_sum] at hs
    exact hs.trans (add_le_add_right ((le_abs_self _).trans (hp _)) _)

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


theorem capped_price
    {S I : Type*} [Fintype I] {X : I → Type*} [∀ i, Nonempty (X i)]
    (M : S → ℝ) (hM : ∀ s, 0 ≤ M s) (u : ∀ i, X i → S →₀ ℝ)
    (f : ∀ i, X i → ℝ) (b : ℝ) :
    (∀ μ : ∀ i, X i →₀ ℝ, (∀ i, 0 ≤ μ i ∧ mass (μ i) = 1) →
      b ≤ (∑ i, Finsupp.linearCombination ℝ (f i) (μ i)) +
        allowance M (∑ i, Finsupp.linearCombination ℝ (u i) (μ i))) ↔
    ∃ P : S → ℝ, (∀ s, |P s| ≤ M s) ∧
      ∃ l : I → ℝ, b ≤ ∑ i, l i ∧
        ∀ i x, l i ≤ f i x + Finsupp.linearCombination ℝ P (u i x) := by
  let p := Seminorm.of (allowance M) (allowance_add M hM) (allowance_smul M)
  constructor
  · intro H
    obtain ⟨h,hp,l,hl,hh⟩ := (factor_price p u f b).mp H
    let P := fun s : S => h (Finsupp.single s 1)
    refine ⟨P, ?_, l,hl,?_⟩
    · intro s
      have hs := hp (Finsupp.single s 1)
      change _ ≤ allowance M (Finsupp.single s 1) at hs
      simpa [allowance] using hs
    · have he : Finsupp.linearCombination ℝ P = h := by
        ext s
        simp [P]
      simpa only [he] using hh
  · rintro ⟨P,hp,l,hl,hh⟩
    apply (factor_price p u f b).mpr
    refine ⟨Finsupp.linearCombination ℝ P,?_,l,hl,hh⟩
    intro c
    change |∑ s ∈ c.support, c s * P s| ≤ ∑ s ∈ c.support, |c s| * M s
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp s) (abs_nonneg _)))

variable {S I : Type*} [Fintype I] {X : I → Type*}

def lawValues (M : S → ℝ) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ) : Set ℝ :=
  {z | ∃ μ : ∀ i, X i →₀ ℝ, (∀ i, 0 ≤ μ i ∧ mass (μ i) = 1) ∧
    z = (∑ i, Finsupp.linearCombination ℝ (f i) (μ i)) +
      allowance M (∑ i, Finsupp.linearCombination ℝ (u i) (μ i))}

def certified (M : S → ℝ) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ) : Set ℝ :=
  {b | ∃ P : S → ℝ, (∀ s, |P s| ≤ M s) ∧
    ∃ l : I → ℝ, b ≤ ∑ i, l i ∧
      ∀ i x, l i ≤ f i x + Finsupp.linearCombination ℝ P (u i x)}

theorem certified_eq_lowerBounds [∀ i, Nonempty (X i)]
    (M : S → ℝ) (hM : ∀ s, 0 ≤ M s) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ) :
    certified M u f = lowerBounds (lawValues M u f) := by
  ext b
  constructor
  · rintro hb _ ⟨μ,hm,rfl⟩
    exact (capped_price M hM u f b).mpr hb μ hm
  · intro hb
    exact (capped_price M hM u f b).mp (fun μ hm => hb ⟨μ,hm,rfl⟩)

theorem best_attained [∀ i, Nonempty (X i)]
    (M : S → ℝ) (hM : ∀ s, 0 ≤ M s) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ)
    (hb : BddBelow (lawValues M u f)) :
    IsGreatest (certified M u f) (sInf (lawValues M u f)) := by
  classical
  rw [certified_eq_lowerBounds M hM]
  have hn : (lawValues M u f).Nonempty := by
    let μ := fun i => Finsupp.single (Classical.choice (inferInstance : Nonempty (X i))) (1 : ℝ)
    exact ⟨_, μ, by simp [μ, mass], rfl⟩
  exact isGLB_csInf hn hb

theorem no_finite_bound [∀ i, Nonempty (X i)]
    (M : S → ℝ) (hM : ∀ s, 0 ≤ M s) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ)
    (hb : ¬ BddBelow (lawValues M u f)) :
    certified M u f = ∅ := by
  rw [certified_eq_lowerBounds M hM]
  exact Set.not_nonempty_iff_eq_empty.mp hb

theorem obstruction [∀ i, Nonempty (X i)]
    (M : S → ℝ) (hM : ∀ s, 0 ≤ M s) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ)
    (b : ℝ) (hb : b ∉ certified M u f) :
    ∃ z ∈ lawValues M u f, z < b := by
  by_contra! H
  apply hb
  rw [certified_eq_lowerBounds M hM]
  exact H

theorem uncapped [∀ i, Nonempty (X i)]
    (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ) (b : ℝ) :
    (∃ P : S → ℝ, ∃ l : I → ℝ, b ≤ ∑ i, l i ∧
      ∀ i x, l i ≤ f i x + Finsupp.linearCombination ℝ P (u i x)) ↔
    ∃ M : S → ℝ, (∀ s, 0 ≤ M s) ∧ b ∈ lowerBounds (lawValues M u f) := by
  constructor
  · rintro ⟨P,l,hl,hx⟩
    refine ⟨fun s => |P s|,fun s => abs_nonneg _,?_⟩
    rw [← certified_eq_lowerBounds _ (fun s => abs_nonneg (P s))]
    exact ⟨P,fun _ => le_rfl,l,hl,hx⟩
  · rintro ⟨M,hM,hb⟩
    rw [← certified_eq_lowerBounds M hM] at hb
    obtain ⟨P,_,l,hl,hx⟩ := hb
    exact ⟨P,l,hl,hx⟩

theorem original_bound
    (M : S → ℝ) (u : ∀ i, X i → S →₀ ℝ) (f : ∀ i, X i → ℝ) (b : ℝ)
    (hb : b ∈ certified M u f) (x : ∀ i, X i) (hx : ∑ i, u i (x i) = 0) :
    b ≤ ∑ i, f i (x i) := by
  obtain ⟨P,hp,l,hl,hh⟩ := hb
  have ht := hl.trans (Finset.sum_le_sum (fun i _ => hh i (x i)))
  rwa [Finset.sum_add_distrib, ← map_sum, hx, map_zero, add_zero] at ht

noncomputable def ports {J : Type*} [Fintype J] (t : J → S) (w : J → ℝ) : S →₀ ℝ :=
  ∑ j, Finsupp.single (t j) (w j)

theorem price_ports {J : Type*} [Fintype J] (t : J → S) (w : J → ℝ) (P : S → ℝ) :
    Finsupp.linearCombination ℝ P (ports t w) = ∑ j, w j * P (t j) := by
  simp [ports, map_sum, smul_eq_mul]

open scoped Classical in
theorem mass_ports
    {J : I → Type*} [∀ i, Fintype (J i)]
    (t : ∀ i, X i → J i → S) (w : ∀ i, J i → ℝ) (μ : ∀ i, X i →₀ ℝ) (s : S) :
    (∑ i, Finsupp.linearCombination ℝ (fun x => ports (t i x) (w i)) (μ i)) s =
    ∑ i, ∑ j, w i j * (∑ x ∈ (μ i).support, if t i x j = s then μ i x else 0) := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, ports, smul_eq_mul, Finsupp.single_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  split_ifs <;> simp [mul_comm]

end SpindlePrice
