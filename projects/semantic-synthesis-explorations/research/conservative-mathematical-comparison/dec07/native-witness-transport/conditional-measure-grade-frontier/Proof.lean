import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace RelativeMeasureGrade

variable {X Y Z W I : Type*}

section Kernels
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def Pos (κ : Kernel X Y) (s : Set Y) : Set X := {x | κ x s ≠ 0}

theorem measurable_pos (κ : Kernel X Y) {s : Set Y} (hs : MeasurableSet s) :
    MeasurableSet (Pos κ s) := by
  exact (measurableSet_eq_fun (κ.measurable_coe hs) measurable_const).compl

theorem pos_empty (κ : Kernel X Y) : Pos κ ∅ = ∅ := by
  ext x
  simp [Pos]

theorem pos_monotone (κ : Kernel X Y) {s t : Set Y} (h : s ⊆ t) :
    Pos κ s ⊆ Pos κ t := by
  intro x hx hn
  exact hx (measure_mono_null h hn)

theorem pos_union (κ : Kernel X Y) (s t : Set Y) :
    Pos κ (s ∪ t) = Pos κ s ∪ Pos κ t := by
  ext x
  change ((κ x) (s ∪ t) ≠ 0) ↔ ((κ x) s ≠ 0 ∨ (κ x) t ≠ 0)
  rw [ne_eq,measure_union_null_iff]
  tauto

theorem pos_iUnion (κ : Kernel X Y) [Countable I] (s : I → Set Y) :
    Pos κ (⋃ i, s i) = ⋃ i, Pos κ (s i) := by
  classical
  ext x
  simp only [Pos,mem_setOf_eq,mem_iUnion]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    exact h (measure_iUnion_null hn)
  · rintro ⟨i,hi⟩ hz
    exact hi (measure_mono_null (subset_iUnion s i) hz)

theorem comp_zero_iff (κ : Kernel X Y) (η : Kernel Y Z) (x : X)
    {s : Set Z} (hs : MeasurableSet s) :
    (η ∘ₖ κ) x s = 0 ↔ κ x (Pos η s) = 0 := by
  rw [Kernel.comp_apply' η κ x hs,lintegral_eq_zero_iff (η.measurable_coe hs)]
  change (∀ᵐ a ∂κ x, η a s = 0) ↔ _
  rw [ae_iff]
  rfl

theorem pos_composition (κ : Kernel X Y) (η : Kernel Y Z)
    {s : Set Z} (hs : MeasurableSet s) :
    Pos (η ∘ₖ κ) s = Pos κ (Pos η s) := by
  ext x
  exact not_congr (comp_zero_iff κ η x hs)

theorem bind_zero_iff (μ : Measure X) (κ : Kernel X Y) {s : Set Y}
    (hs : MeasurableSet s) :
    Measure.bind μ κ s = 0 ↔ ∀ᵐ x ∂μ, κ x s = 0 := by
  rw [Measure.bind_apply hs κ.measurable.aemeasurable,
    lintegral_eq_zero_iff (κ.measurable_coe hs)]
  rfl

theorem bind_null_pos_iff (μ : Measure X) (κ : Kernel X Y) {s : Set Y}
    (hs : MeasurableSet s) :
    Measure.bind μ κ s = 0 ↔ μ (Pos κ s) = 0 := by
  rw [bind_zero_iff μ κ hs,ae_iff]
  rfl

theorem null_fibre_transfer (μ : Measure X) (ν : Measure Y) (κ : Kernel X Y)
    (h : Measure.bind μ κ ≪ ν) {s : Set Y} (hs : MeasurableSet s)
    (hn : ν s = 0) : ∀ᵐ x ∂μ, κ x s = 0 := by
  exact (bind_zero_iff μ κ hs).mp (h hn)

theorem contextual_version_transport (μ ρ : Measure X) (κ η : Kernel X Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : ⇑κ =ᵐ[μ] ⇑η) (hac : ρ ≪ μ) :
    ρ ⊗ₘ κ = ρ ⊗ₘ η := by
  exact Measure.compProd_congr (h.filter_mono hac.ae_le)

def RectLE (μ : Measure X) (κ η : Kernel X Y) : Prop :=
  ∀ s : Set Y, MeasurableSet s → ∀ᵐ x ∂μ, κ x s ≠ 0 → η x s ≠ 0

theorem rect_refl (μ : Measure X) (κ : Kernel X Y) : RectLE μ κ κ := by
  intro s hs
  exact Filter.Eventually.of_forall fun _ h => h

theorem rect_trans (μ : Measure X) (κ η ξ : Kernel X Y)
    (h : RectLE μ κ η) (k : RectLE μ η ξ) : RectLE μ κ ξ := by
  intro s hs
  filter_upwards [h s hs,k s hs] with x hx kx
  exact fun h' => kx (hx h')

theorem pos_of_null_difference {μ : Measure X} {s t : Set X}
    (h : μ (s \ t) = 0) : μ s ≠ 0 → μ t ≠ 0 := by
  intro hs ht
  apply hs
  exact measure_mono_null (show s ⊆ (s \ t) ∪ t from by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inr hxt
    · exact Or.inl ⟨hx,hxt⟩) (measure_union_null h ht)

theorem rect_comp_mono (μ : Measure X) (ν : Measure Y)
    (κ κ' : Kernel X Y) (η η' : Kernel Y Z)
    (hκ : RectLE μ κ κ') (hη : RectLE ν η η')
    (hac : Measure.bind μ κ ≪ ν) :
    RectLE μ (η ∘ₖ κ) (η' ∘ₖ κ') := by
  intro s hs
  let A := Pos η s
  let B := Pos η' s
  have hA : MeasurableSet A := measurable_pos η hs
  have hB : MeasurableSet B := measurable_pos η' hs
  have hn : ν (A \ B) = 0 := by
    have h := (ae_iff.mp (hη s hs))
    have he : A \ B = {x | ¬ (η x s ≠ 0 → η' x s ≠ 0)} := by
      ext x
      simp only [A,B,Pos,mem_diff,mem_setOf_eq]
      tauto
    rwa [he]
  have hf := null_fibre_transfer μ ν κ hac (hA.diff hB) hn
  filter_upwards [hf,hκ B hB] with x hx hx'
  intro hp hq
  have hp' : κ x A ≠ 0 := (not_congr (comp_zero_iff κ η x hs)).mp hp
  have hm : κ x B ≠ 0 := pos_of_null_difference hx hp'
  have hm' : κ' x B ≠ 0 := hx' hm
  exact hm' ((comp_zero_iff κ' η' x hs).mp hq)

theorem joint_ac_of_fibre_ac (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : ∀ᵐ x ∂μ, κ x ≪ η x) :
    μ ⊗ₘ κ ≪ μ ⊗ₘ η := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at hz ⊢
  filter_upwards [hz,h] with x hx hxac
  exact hxac hx

theorem joint_zero_iff (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsSFiniteKernel κ] {s : Set (X × Y)}
    (hs : MeasurableSet s) :
    (μ ⊗ₘ κ) s = 0 ↔ ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' s) = 0 := by
  rw [Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)]
  rfl

theorem joint_test_ac (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) {s : Set (X × Y)} (hs : MeasurableSet s)
    (hn : ∀ᵐ x ∂μ, η x (Prod.mk x ⁻¹' s) = 0) :
    ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' s) = 0 :=
  (joint_zero_iff μ κ hs).mp (h ((joint_zero_iff μ η hs).mpr hn))

theorem joint_test_ac_iff (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (μ ⊗ₘ κ ≪ μ ⊗ₘ η) ↔
      ∀ s : Set (X × Y), MeasurableSet s →
        (∀ᵐ x ∂μ, η x (Prod.mk x ⁻¹' s) = 0) →
        (∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' s) = 0) := by
  constructor
  · intro h s hs hn
    exact joint_test_ac μ κ η h hs hn
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    exact (joint_zero_iff μ κ hs).mpr (h s hs ((joint_zero_iff μ η hs).mp hz))

end Kernels

section Atomic
variable [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

theorem coupling_snd_cylinder (τ : Measure (X × Y)) (ν : Measure Y)
    (hm : Measure.map Prod.snd τ = ν) {B : Set Y} (hB : MeasurableSet B) :
    τ (Set.univ ×ˢ B) = ν B := by
  rw [← hm, Measure.map_apply measurable_snd hB]
  congr 1
  ext p
  simp

theorem coupling_fst_cylinder (τ : Measure (X × Y)) (μ : Measure X)
    (hm : Measure.map Prod.fst τ = μ) {A : Set X} (hA : MeasurableSet A) :
    τ (A ×ˢ Set.univ) = μ A := by
  rw [← hm, Measure.map_apply measurable_fst hA]
  congr 1
  ext p
  simp

theorem source_atomic_slice_null (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hm : Measure.map Prod.snd τ = ν)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (a : X) (ha : μ {a} ≠ 0) :
    τ (H ∩ ({a} ×ˢ Set.univ)) = 0 := by
  let B := Prod.mk a ⁻¹' H
  have hB : MeasurableSet B := hH.preimage (measurable_const.prodMk measurable_id)
  have hsub : {a} ×ˢ B ⊆ H := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hh : x = a := hx
    subst x
    exact hy
  have hz := measure_mono_null hsub h0
  rw [Measure.prod_prod] at hz
  have hν : ν B = 0 := (mul_eq_zero.mp hz).resolve_left ha
  have hcy := coupling_snd_cylinder τ ν hm hB
  exact measure_mono_null (show H ∩ ({a} ×ˢ Set.univ) ⊆ Set.univ ×ˢ B from by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : x = a := hy.1
    subst x
    exact ⟨mem_univ _,hx⟩) (hcy.trans hν)

theorem target_atomic_slice_null (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hm : Measure.map Prod.fst τ = μ)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (b : Y) (hb : ν {b} ≠ 0) :
    τ (H ∩ (Set.univ ×ˢ {b})) = 0 := by
  let A := (fun x => (x,b)) ⁻¹' H
  have hA : MeasurableSet A := hH.preimage (measurable_id.prodMk measurable_const)
  have hsub : A ×ˢ {b} ⊆ H := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hh : y = b := hy
    subst y
    exact hx
  have hz := measure_mono_null hsub h0
  rw [Measure.prod_prod] at hz
  have hμ : μ A = 0 := (mul_eq_zero.mp hz).resolve_right hb
  have hcy := coupling_fst_cylinder τ μ hm hA
  exact measure_mono_null (show H ∩ (Set.univ ×ˢ {b}) ⊆ A ×ˢ Set.univ from by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : y = b := hy.2
    subst y
    exact ⟨hx,mem_univ _⟩) (hcy.trans hμ)

theorem source_countable_atoms_null (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hm : Measure.map Prod.snd τ = ν)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (A : Set X) (hc : A.Countable) (ha : ∀ a ∈ A, μ {a} ≠ 0) :
    τ (H ∩ (A ×ˢ Set.univ)) = 0 := by
  have he : H ∩ (A ×ˢ Set.univ) =
      ⋃ a ∈ A, H ∩ ({a} ×ˢ Set.univ) := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_univ,and_true,mem_iUnion,mem_singleton_iff]
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨p.1,hp',hp,rfl⟩
    · rintro ⟨a,ha',hp,he⟩
      exact ⟨hp,he.symm ▸ ha'⟩
  rw [he,measure_biUnion_null_iff hc]
  exact fun a hA => source_atomic_slice_null μ ν τ hm hH h0 a (ha a hA)

theorem target_countable_atoms_null (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hm : Measure.map Prod.fst τ = μ)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (B : Set Y) (hc : B.Countable) (hb : ∀ b ∈ B, ν {b} ≠ 0) :
    τ (H ∩ (Set.univ ×ˢ B)) = 0 := by
  have he : H ∩ (Set.univ ×ˢ B) =
      ⋃ b ∈ B, H ∩ (Set.univ ×ˢ {b}) := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_univ,true_and,mem_iUnion,mem_singleton_iff]
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨p.2,hp',hp,rfl⟩
    · rintro ⟨b,hb',hp,he⟩
      exact ⟨hp,he.symm ▸ hb'⟩
  rw [he,measure_biUnion_null_iff hc]
  exact fun b hB => target_atomic_slice_null μ ν τ hm hH h0 b (hb b hB)

theorem source_hidden_mass_bound (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hfst : Measure.map Prod.fst τ = μ)
    (hsnd : Measure.map Prod.snd τ = ν)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (A : Set X) (hc : A.Countable) (ha : ∀ a ∈ A, μ {a} ≠ 0) :
    τ H ≤ μ Aᶜ := by
  classical
  have hn := source_countable_atoms_null μ ν τ hsnd hH h0 A hc ha
  calc
    τ H ≤ τ ((Aᶜ ×ˢ Set.univ) ∪ (H ∩ (A ×ˢ Set.univ))) := by
      apply measure_mono
      intro p hp
      by_cases h : p.1 ∈ A
      · exact Or.inr ⟨hp,h,mem_univ _⟩
      · exact Or.inl ⟨h,mem_univ _⟩
    _ ≤ τ (Aᶜ ×ˢ Set.univ) + τ (H ∩ (A ×ˢ Set.univ)) := measure_union_le _ _
    _ = μ Aᶜ := by rw [hn,add_zero,coupling_fst_cylinder τ μ hfst hc.measurableSet.compl]

theorem target_hidden_mass_bound (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hfst : Measure.map Prod.fst τ = μ)
    (hsnd : Measure.map Prod.snd τ = ν)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (B : Set Y) (hc : B.Countable) (hb : ∀ b ∈ B, ν {b} ≠ 0) :
    τ H ≤ ν Bᶜ := by
  classical
  have hn := target_countable_atoms_null μ ν τ hfst hH h0 B hc hb
  calc
    τ H ≤ τ ((Set.univ ×ˢ Bᶜ) ∪ (H ∩ (Set.univ ×ˢ B))) := by
      apply measure_mono
      intro p hp
      by_cases h : p.2 ∈ B
      · exact Or.inr ⟨hp,mem_univ _,h⟩
      · exact Or.inl ⟨mem_univ _,h⟩
    _ ≤ τ (Set.univ ×ˢ Bᶜ) + τ (H ∩ (Set.univ ×ˢ B)) := measure_union_le _ _
    _ = ν Bᶜ := by rw [hn,add_zero,coupling_snd_cylinder τ ν hsnd hc.measurableSet.compl]

theorem joint_hidden_mass_bound (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hfst : Measure.map Prod.fst τ = μ)
    (hsnd : Measure.map Prod.snd τ = ν)
    {H : Set (X × Y)} (hH : MeasurableSet H) (h0 : (μ.prod ν) H = 0)
    (A : Set X) (B : Set Y) (hc : A.Countable) (hd : B.Countable)
    (ha : ∀ a ∈ A, μ {a} ≠ 0) (hb : ∀ b ∈ B, ν {b} ≠ 0) :
    τ H ≤ min (μ Aᶜ) (ν Bᶜ) :=
  le_min (source_hidden_mass_bound μ ν τ hfst hsnd hH h0 A hc ha)
    (target_hidden_mass_bound μ ν τ hfst hsnd hH h0 B hd hb)

theorem atomic_source_coupling_ac (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hfst : Measure.map Prod.fst τ = μ)
    (hsnd : Measure.map Prod.snd τ = ν)
    (A : Set X) (hc : A.Countable) (ha : ∀ a ∈ A, μ {a} ≠ 0)
    (hfull : μ Aᶜ = 0) : τ ≪ μ.prod ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro H hH h0
  exact le_antisymm ((source_hidden_mass_bound μ ν τ hfst hsnd hH h0 A hc ha).trans
    (le_of_eq hfull)) bot_le

theorem atomic_target_coupling_ac (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (τ : Measure (X × Y)) (hfst : Measure.map Prod.fst τ = μ)
    (hsnd : Measure.map Prod.snd τ = ν)
    (B : Set Y) (hc : B.Countable) (hb : ∀ b ∈ B, ν {b} ≠ 0)
    (hfull : ν Bᶜ = 0) : τ ≪ μ.prod ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro H hH h0
  exact le_antisymm ((target_hidden_mass_bound μ ν τ hfst hsnd hH h0 B hc hb).trans
    (le_of_eq hfull)) bot_le

end Atomic

section Diagonal
variable [MeasurableSpace X] [MeasurableEq X] [MeasurableSingletonClass X]

theorem diagonal_sections (x : X) :
    Prod.mk x ⁻¹' Set.diagonal X = {x} := by
  ext y
  simp [Set.diagonal,eq_comm]

theorem diagonal_product_null (μ : Measure X) [SFinite μ] [NoAtoms μ] :
    (μ.prod μ) (Set.diagonal X) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  simp [diagonal_sections,measure_singleton]

theorem diagonal_native_mass (μ : Measure X) [SFinite μ] :
    (μ ⊗ₘ Kernel.deterministic id measurable_id) (Set.diagonal X) = μ Set.univ := by
  rw [Measure.compProd_apply measurableSet_diagonal]
  simp [Kernel.deterministic_apply,diagonal_sections]

theorem diagonal_mixture_rect_equiv (μ : Measure X) :
    RectLE μ (Kernel.const X μ) (Kernel.const X μ + Kernel.deterministic id measurable_id) ∧
      RectLE μ (Kernel.const X μ + Kernel.deterministic id measurable_id) (Kernel.const X μ) := by
  constructor
  · intro s hs
    exact Filter.Eventually.of_forall fun x h => by
      change μ s ≠ 0 at h
      rw [Kernel.add_apply,Measure.add_apply,Kernel.const_apply]
      exact fun hz => h ((add_eq_zero.mp hz).1)
  · intro s hs
    by_cases h : μ s = 0
    · have hn := measure_eq_zero_iff_ae_notMem.mp h
      filter_upwards [hn] with x hx
      simp [Kernel.add_apply,Kernel.const_apply,Kernel.deterministic_apply,Measure.add_apply,
        Measure.dirac_apply,h,hx]
    · exact Filter.Eventually.of_forall fun x _ => by simpa [Kernel.const_apply] using h

theorem diagonal_mixture_hidden (μ : Measure X) [SFinite μ] [NoAtoms μ]
    [IsProbabilityMeasure μ] :
    (μ ⊗ₘ Kernel.const X μ) (Set.diagonal X) = 0 ∧
      (μ ⊗ₘ (Kernel.const X μ + Kernel.deterministic id measurable_id))
        (Set.diagonal X) = 1 := by
  constructor
  · rw [Measure.compProd_const,diagonal_product_null]
  · rw [Measure.compProd_add_right,Measure.add_apply,Measure.compProd_const,
      diagonal_product_null,diagonal_native_mass,measure_univ,zero_add]

end Diagonal

section Reference
variable [MeasurableSpace X]

theorem contextual_universal_reference_iff (μ ρ : Measure X) [SFinite ρ] :
    ρ ≪ μ ↔
      ∀ κ η : Kernel X Bool, IsMarkovKernel κ → IsMarkovKernel η →
        (⇑κ =ᵐ[μ] ⇑η) → ρ ⊗ₘ κ = ρ ⊗ₘ η := by
  classical
  constructor
  · intro h κ η hκ hη he
    letI := hκ
    letI := hη
    exact contextual_version_transport μ ρ κ η he h
  · intro hall
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    let κ : Kernel X Bool := Kernel.deterministic (fun _ : X => true) measurable_const
    let η : Kernel X Bool := Kernel.deterministic (fun _ : X => false) measurable_const
    let ξ : Kernel X Bool := Kernel.piecewise hs κ η
    have hκ : IsMarkovKernel κ := inferInstance
    have hη : IsMarkovKernel η := inferInstance
    letI := hκ
    letI := hη
    have hξ : IsMarkovKernel ξ := inferInstance
    letI := hξ
    have he : ⇑ξ =ᵐ[μ] ⇑η := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      simp [ξ,Kernel.piecewise_apply,hx]
    have h := hall ξ η hξ hη he
    have htest := congrArg (fun m : Measure (X × Bool) => m (Set.univ ×ˢ {true})) h
    change (ρ ⊗ₘ ξ) (Set.univ ×ˢ {true}) = (ρ ⊗ₘ η) (Set.univ ×ˢ {true}) at htest
    rw [Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton true),
      Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton true)] at htest
    simp only [Measure.restrict_univ] at htest
    have hx : (fun x => ξ x {true}) = s.indicator (fun _ : X => (1:ℝ≥0∞)) := by
      funext x
      by_cases hxs : x ∈ s <;>
        simp [ξ,κ,η,Kernel.piecewise_apply,Kernel.deterministic_apply,Measure.dirac_apply,hxs]
    have hy : (fun x => η x {true}) = fun _ : X => (0:ℝ≥0∞) := by
      funext x
      simp [η,Kernel.deterministic_apply,Measure.dirac_apply]
    rw [hx,hy,lintegral_indicator_const hs,one_mul,lintegral_zero] at htest
    exact htest

end Reference

section MarkAtoms
variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem weighted_mark_positive (m : ℕ → X) (w : ℕ → ℝ≥0∞)
    (hw : ∀ n, w n ≠ 0) (i : ℕ) :
    (Measure.sum (fun n => w n • Measure.dirac (m n))) {m i} ≠ 0 := by
  intro h
  rw [Measure.sum_apply _ (measurableSet_singleton (m i)),ENNReal.tsum_eq_zero] at h
  have hi := h i
  apply hw i
  simpa [Measure.smul_apply,Measure.dirac_apply] using hi

theorem countable_mark_law_exact (m : ℕ → X) (w : ℕ → ℝ≥0∞)
    (hw : ∀ n, w n ≠ 0) (x : X) :
    (Measure.sum (fun n => w n • Measure.dirac (m n))) {x} ≠ 0 ↔ x ∈ Set.range m := by
  constructor
  · intro h
    by_contra hn
    apply h
    rw [Measure.sum_apply _ (measurableSet_singleton x),ENNReal.tsum_eq_zero]
    intro n
    have hmn : m n ≠ x := fun he => hn ⟨n,he⟩
    simp [Measure.smul_apply,Measure.dirac_apply,hmn]
  · rintro ⟨i,rfl⟩
    exact weighted_mark_positive m w hw i

end MarkAtoms

section Joint
variable [MeasurableSpace X] [MeasurableSpace Y]

theorem section_restrict_source (H : Set (X × Y)) (B : Set X) (x : X)
    (hx : x ∈ B) :
    Prod.mk x ⁻¹' (H ∩ (B ×ˢ Set.univ)) = Prod.mk x ⁻¹' H := by
  ext y
  simp [hx]

theorem section_restrict_source_empty (H : Set (X × Y)) (B : Set X) (x : X)
    (hx : x ∉ B) :
    Prod.mk x ⁻¹' (H ∩ (B ×ˢ Set.univ)) = ∅ := by
  ext y
  simp [hx]

theorem joint_ac_imp_joint_pos (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) {H : Set (X × Y)} (hH : MeasurableSet H) :
    ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' H) ≠ 0 → η x (Prod.mk x ⁻¹' H) ≠ 0 := by
  classical
  let B : Set X := {x | η x (Prod.mk x ⁻¹' H) = 0}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hH) measurable_const
  let S := H ∩ (B ×ˢ Set.univ)
  have hS : MeasurableSet S := hH.inter (hB.prod MeasurableSet.univ)
  have hn : ∀ᵐ x ∂μ, η x (Prod.mk x ⁻¹' S) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ B
    · rw [show Prod.mk x ⁻¹' S = Prod.mk x ⁻¹' H from section_restrict_source H B x hx]
      exact hx
    · rw [show Prod.mk x ⁻¹' S = ∅ from section_restrict_source_empty H B x hx,
        measure_empty]
  have hk := joint_test_ac μ κ η h hS hn
  filter_upwards [hk] with x hx
  intro hκ hη
  have hBx : x ∈ B := hη
  exact hκ (by simpa only [S,section_restrict_source H B x hBx] using hx)

theorem joint_pos_test_iff_ac (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (μ ⊗ₘ κ ≪ μ ⊗ₘ η) ↔
      ∀ H : Set (X × Y), MeasurableSet H →
        ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' H) ≠ 0 → η x (Prod.mk x ⁻¹' H) ≠ 0 := by
  constructor
  · intro h H hH
    exact joint_ac_imp_joint_pos μ κ η h hH
  · intro h
    apply (joint_test_ac_iff μ κ η).mpr
    intro H hH hn
    filter_upwards [h H hH,hn] with x hx hx'
    by_contra hk
    exact hx hk hx'

theorem joint_ac_implies_rect (μ : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) : RectLE μ κ η := by
  intro s hs
  have H := joint_ac_imp_joint_pos μ κ η h (MeasurableSet.univ.prod hs)
  have he (x : X) : Prod.mk x ⁻¹' (Set.univ ×ˢ s) = s := by ext y; simp
  simpa only [he] using H

theorem countable_common_conull (μ : Measure X) [Countable I] (P : X → I → Prop)
    (h : ∀ i, ∀ᵐ x ∂μ, P x i) : ∀ᵐ x ∂μ, ∀ i, P x i :=
  ae_all_iff.mpr h

theorem integrated_hidden_bound (μ : Measure X) (h a b : X → ℝ≥0∞)
    (Hb : ∀ᵐ x ∂μ, h x ≤ min (a x) (b x)) :
    (∫⁻ x, h x ∂μ) ≤ ∫⁻ x, min (a x) (b x) ∂μ :=
  lintegral_mono_ae Hb

end Joint

end RelativeMeasureGrade
