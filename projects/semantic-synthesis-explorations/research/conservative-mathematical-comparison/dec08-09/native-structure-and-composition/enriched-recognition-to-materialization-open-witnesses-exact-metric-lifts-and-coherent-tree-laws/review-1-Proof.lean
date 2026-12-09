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
