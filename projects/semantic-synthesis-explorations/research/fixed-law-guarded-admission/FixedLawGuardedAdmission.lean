import Mathlib

open Set
open scoped BigOperators

namespace QualifiedHull1558

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A compact generating set has compact ordinary convex hull in finite dimension. -/
theorem compact_convexHull_finiteDimensional (S : Set V) (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let n := Module.finrank ℝ V + 1
  let P : Set ((Fin n → ℝ) × (Fin n → V)) :=
    (stdSimplex ℝ (Fin n)).prod (Set.univ.pi fun _ => S)
  let F : (Fin n → ℝ) × (Fin n → V) → V := fun q => ∑ i, q.1 i • q.2 i
  have hP : IsCompact P := (isCompact_stdSimplex _).prod (isCompact_univ_pi fun _ => hS)
  have hcF : Continuous F := by
    unfold F
    fun_prop
  have himage : F '' P = convexHull ℝ S := by
    ext x
    constructor
    · rintro ⟨⟨w, z⟩, hp, hEq⟩
      change w ∈ stdSimplex ℝ (Fin n) ∧ z ∈ Set.univ.pi (fun _ => S) at hp
      exact mem_convexHull_of_exists_fintype w z hp.1.1 hp.1.2
        (Set.mem_univ_pi.mp hp.2) hEq
    · intro hx
      have hN : S.Nonempty := by
        by_contra hn
        have he := Set.not_nonempty_iff_eq_empty.mp hn
        simp [he] at hx
      obtain ⟨z0, hz0⟩ := hN
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨t, ht, hi, hxt⟩ := hx
      rw [Finset.convexHull_eq] at hxt
      obtain ⟨w, hw, hws, hwx⟩ := hxt
      rw [Finset.centerMass_eq_of_sum_1 t id hws] at hwx
      let m := Fintype.card ↥t
      have hm : m ≤ n := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : Fin m ≃ ↥t := (Fintype.equivFin ↥t).symm
      let ww : Fin m → ℝ := fun i => w (e i)
      let zz : Fin m → V := fun i => e i
      have hwpos (i : Fin m) : 0 ≤ ww i := hw _ (e i).property
      have hzmem (i : Fin m) : zz i ∈ S := ht (e i).property
      have hww : ∑ i, ww i = 1 := by
        calc
          ∑ i, ww i = ∑ a : ↥t, w a := e.sum_comp (fun a : ↥t => w (a : V))
          _ = ∑ a ∈ t, w a := (Finset.sum_subtype t (fun _ => Iff.rfl) w).symm
          _ = 1 := hws
      have hwzx : ∑ i, ww i • zz i = x := by
        calc
          ∑ i, ww i • zz i = ∑ a : ↥t, w a • (id a : V) :=
            e.sum_comp (fun a : ↥t => w (a : V) • id (a : V))
          _ = ∑ a ∈ t, w a • id a :=
            (Finset.sum_subtype t (fun _ => Iff.rfl) (fun a => w a • id a)).symm
          _ = x := hwx
      have hPad : ∃ (wp : Fin (m + (n - m)) → ℝ) (zp : Fin (m + (n - m)) → V),
          (∀ i, 0 ≤ wp i) ∧ (∑ i, wp i = 1) ∧ (∀ i, zp i ∈ S) ∧
            ∑ i, wp i • zp i = x := by
        let wp : Fin (m + (n - m)) → ℝ :=
          Fin.addCases (motive := fun _ => ℝ) ww (fun _ => 0)
        let zp : Fin (m + (n - m)) → V :=
          Fin.addCases (motive := fun _ => V) zz (fun _ => z0)
        refine ⟨wp, zp, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases ?_ ?_ i
          · intro j
            simpa [wp] using hwpos j
          · intro j
            simp [wp]
        · rw [Fin.sum_univ_add]
          simpa [wp] using hww
        · intro i
          refine Fin.addCases ?_ ?_ i
          · intro j
            simpa [zp] using hzmem j
          · intro j
            simpa [zp] using hz0
        · rw [Fin.sum_univ_add]
          simpa [wp, zp] using hwzx
      rw [Nat.add_sub_of_le hm] at hPad
      obtain ⟨wp, zp, hp0, hp1, hpz, hpx⟩ := hPad
      exact ⟨(wp, zp), ⟨⟨hp0, hp1⟩, Set.mem_univ_pi.mpr hpz⟩, hpx⟩
  rw [← himage]
  exact hP.image hcF


/-- The least compatible compact generator for an attained finite-dimensional hull. -/
def carrier (K : Set V) : Set V := closure (extremePoints ℝ K)

/-- Only geometry: this does not assert admissibility in any additional world law. -/
def RealizesHull (K S : Set V) : Prop := IsCompact S ∧ convexHull ℝ S = K

omit [FiniteDimensional ℝ V] in
/-- Every exact compact generator contains the closed extremal carrier. -/
theorem carrier_subset_of_realizes {K S : Set V} (h : RealizesHull K S) :
    carrier K ⊆ S := by
  apply closure_minimal _ h.1.isClosed
  rw [← h.2]
  exact extremePoints_convexHull_subset

/-- Both extremal and full carriers realize the *ordinary* same hull. -/
theorem compatible_endpoints {K S : Set V} (h : RealizesHull K S) :
    RealizesHull K (carrier K) ∧ RealizesHull K K ∧ carrier K ⊆ S ∧ S ⊆ K := by
  have hKc : IsCompact K := by
    rw [← h.2]
    exact compact_convexHull_finiteDimensional S h.1
  have hKv : Convex ℝ K := by
    rw [← h.2]
    exact convex_convexHull ℝ S
  have heK : carrier K ⊆ K := closure_minimal extremePoints_subset hKc.isClosed
  have hEc : IsCompact (carrier K) := hKc.closure_of_subset extremePoints_subset
  have hHEc : IsCompact (convexHull ℝ (carrier K)) :=
    compact_convexHull_finiteDimensional _ hEc
  have hKHE : K ⊆ convexHull ℝ (carrier K) := by
    calc
      K = closure (convexHull ℝ (extremePoints ℝ K)) :=
        (closure_convexHull_extremePoints hKc hKv).symm
      _ ⊆ closure (convexHull ℝ (carrier K)) :=
        closure_mono (convexHull_mono subset_closure)
      _ = convexHull ℝ (carrier K) := hHEc.isClosed.closure_eq
  refine ⟨⟨hEc, le_antisymm (convexHull_min heK hKv) hKHE⟩,
    ⟨hKc, hKv.convexHull_eq⟩, carrier_subset_of_realizes h, ?_⟩
  rw [← h.2]
  exact subset_convexHull ℝ S

/-- In the geometric class no extra points outside this interval are needed. -/
theorem realizes_iff_between {K S : Set V} (h : RealizesHull K S) (T : Set V) :
    RealizesHull K T ↔ IsCompact T ∧ carrier K ⊆ T ∧ T ⊆ K := by
  constructor
  · intro hT
    have H := compatible_endpoints hT
    exact ⟨hT.1, H.2.2.1, H.2.2.2⟩
  · rintro ⟨hT, hlo, hhi⟩
    have H := compatible_endpoints h
    refine ⟨hT, le_antisymm ?_ ?_⟩
    · rw [← H.2.1.2]
      exact convexHull_mono hhi
    · rw [← H.1.2]
      exact convexHull_mono hlo

/-- The incidence readout of disjoint lawful atoms; no closure is taken in the hit. -/
def HitMask {ι : Type*} (A : ι → Set V) (S : Set V) : Set ι :=
  {i | (S ∩ A i).Nonempty}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem hitMask_mono {ι : Type*} (A : ι → Set V) {S T : Set V} (h : S ⊆ T) :
    HitMask A S ⊆ HitMask A T := by
  intro i hi
  obtain ⟨z, hz, ha⟩ := hi
  exact ⟨z, h hz, ha⟩

/-- Each selected optional atom gets one point, so no other atom is accidentally hit. -/
theorem realize_intermediate_mask {ι : Type*} [Finite ι] (A : ι → Set V)
    (hDisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {K S : Set V} (h : RealizesHull K S) (J : Set ι)
    (hlo : HitMask A (carrier K) ⊆ J) (hhi : J ⊆ HitMask A K) :
    ∃ f : ↥(J \ HitMask A (carrier K)) → V,
      (∀ i, f i ∈ K ∩ A i.1) ∧
      RealizesHull K (carrier K ∪ Set.range f) ∧
      HitMask A (carrier K ∪ Set.range f) = J := by
  classical
  have hex : ∀ i : ↥(J \ HitMask A (carrier K)), ∃ x, x ∈ K ∩ A i.1 :=
    fun i => hhi i.property.1
  choose f hf using hex
  have H := compatible_endpoints h
  have hU : carrier K ∪ Set.range f ⊆ K := by
    apply Set.union_subset (H.2.2.1.trans H.2.2.2)
    rintro x ⟨i, rfl⟩
    exact (hf i).1
  refine ⟨f, hf, (realizes_iff_between h _).mpr
    ⟨H.1.1.union (Set.finite_range f).isCompact, Set.subset_union_left, hU⟩, ?_⟩
  ext i
  constructor
  · rintro ⟨x, hx, hxa⟩
    rcases hx with hx | hx
    · exact hlo ⟨x, hx, hxa⟩
    · obtain ⟨j, rfl⟩ := hx
      have heq : j.1 = i := by
        by_contra hne
        exact (Set.disjoint_left.mp (hDisj hne) (hf j).2) hxa
      rw [← heq]
      exact j.property.1
  · intro hi
    by_cases hhit : i ∈ HitMask A (carrier K)
    · exact hitMask_mono A Set.subset_union_left hhit
    · let j : ↥(J \ HitMask A (carrier K)) := ⟨i, hi, hhit⟩
      exact ⟨f j, Or.inr ⟨j, rfl⟩, (hf j).2⟩

/-- This interval, and only this interval, is the possible mask set from hull data. -/
theorem possible_masks_iff {ι : Type*} [Finite ι] (A : ι → Set V)
    (hDisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {K S : Set V} (h : RealizesHull K S) (J : Set ι) :
    (∃ T, RealizesHull K T ∧ HitMask A T = J) ↔
      HitMask A (carrier K) ⊆ J ∧ J ⊆ HitMask A K := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    have H := compatible_endpoints hT
    exact ⟨hitMask_mono A H.2.2.1, hitMask_mono A H.2.2.2⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨f, _, hT, hm⟩ := realize_intermediate_mask A hDisj h J hlo hhi
    exact ⟨carrier K ∪ Set.range f, hT, hm⟩

/-- Exact readout of an original joint guarded continuation, with witnesses. -/
def GuardedHit {W : Type*} (guard : Set V) (R : V → W → Prop)
    (bad : Set W) (T : Set V) : Prop :=
  ∃ x ∈ T, x ∈ guard ∧ ∃ y ∈ bad, R x y

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem guardedHit_mono {W : Type*} {T U : Set V} (h : T ⊆ U)
    (guard : Set V) (R : V → W → Prop) (bad : Set W) :
    GuardedHit guard R bad T → GuardedHit guard R bad U := by
  rintro ⟨x, hx, hnext⟩
  exact ⟨x, h hx, hnext⟩

/-- At a fixed qualified guard/continuation the endpoints decide when no new claim
about the hidden compact support is needed. -/
theorem guarded_verdict_iff_endpoints {W : Type*} {K S : Set V} (h : RealizesHull K S)
    (guard : Set V) (R : V → W → Prop) (bad : Set W) :
    (∀ T, RealizesHull K T →
      (GuardedHit guard R bad T ↔ GuardedHit guard R bad (carrier K))) ↔
      (GuardedHit guard R bad K ↔ GuardedHit guard R bad (carrier K)) := by
  constructor
  · intro hAll
    exact hAll K (compatible_endpoints h).2.1
  · intro hends T hT
    have H := compatible_endpoints hT
    exact ⟨fun hhit => hends.mp (guardedHit_mono H.2.2.2 guard R bad hhit),
           guardedHit_mono H.2.2.1 guard R bad⟩

end QualifiedHull1558


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QualifiedAdmission1556

variable {H X Y R E : Type*}
variable [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSpace R] [MeasurableSpace E]

/-- Positive predecessor of a history-dependent event under the given kernel. -/
def PosPull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) (C : Set (A × B)) : Set A :=
  {a | (K a) (Prod.mk a ⁻¹' C) ≠ 0}

/-- Joint original law, with both previous histories still available at the second return. -/
noncomputable def ReturnLaw (μ : Measure H) (K : Kernel H X) (L : Kernel (H × X) Y) :
    Measure ((H × X) × Y) :=
  (μ ⊗ₘ K) ⊗ₘ L

instance (μ : Measure H) [SFinite μ] (K : Kernel H X) [IsSFiniteKernel K]
    (L : Kernel (H × X) Y) [IsSFiniteKernel L] : SFinite (ReturnLaw μ K L) := by
  unfold ReturnLaw
  infer_instance

/-- Failure event in the actual product measure, not an event in a fresh tail run. -/
noncomputable def FailureMass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (T : Kernel A B) (F : Set B) : ℝ≥0∞ :=
  (ν ⊗ₘ T) (Prod.snd ⁻¹' F)

theorem measurableSet_posPull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) [IsSFiniteKernel K] {C : Set (A × B)} (hC : MeasurableSet C) :
    MeasurableSet (PosPull K C) := by
  have hs : PosPull K C = {a | (0 : ℝ≥0∞) < (K a) (Prod.mk a ⁻¹' C)} := by
    ext a
    change (K a) (Prod.mk a ⁻¹' C) ≠ 0 ↔ 0 < (K a) (Prod.mk a ⁻¹' C)
    exact pos_iff_ne_zero.symm
  rw [hs]
  exact measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left hC)

theorem null_compProd_iff_posPull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K]
    {C : Set (A × B)} (hC : MeasurableSet C) :
    (μ ⊗ₘ K) C = 0 ↔ μ (PosPull K C) = 0 := by
  rw [Measure.compProd_apply hC,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hC)]
  change (∀ᵐ a ∂μ, (K a) (Prod.mk a ⁻¹' C) = 0) ↔ μ (PosPull K C) = 0
  exact ae_iff

/-- An actual two-return event is null precisely on the twice conditioned predecessor. -/
theorem twoReturn_null_iff_nested_posPull (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsSFiniteKernel L]
    {C : Set ((H × X) × Y)} (hC : MeasurableSet C) :
    ReturnLaw μ K L C = 0 ↔ μ (PosPull K (PosPull L C)) = 0 := by
  unfold ReturnLaw
  rw [null_compProd_iff_posPull (μ ⊗ₘ K) L hC,
      null_compProd_iff_posPull μ K (measurableSet_posPull L hC)]

/-- Exact iterated integrals on one law. The third kernel consumes the full original past. -/
theorem twoReturn_failureMass_integral (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsSFiniteKernel L]
    (T : Kernel ((H × X) × Y) R) [IsSFiniteKernel T]
    {F : Set R} (hF : MeasurableSet F) :
    FailureMass (ReturnLaw μ K L) T F =
      ∫⁻ h, ∫⁻ x, ∫⁻ y, (T ((h, x), y)) F ∂L (h, x) ∂K h ∂μ := by
  unfold FailureMass
  rw [Measure.compProd_apply (hF.preimage measurable_snd)]
  change ∫⁻ u, (T u) F ∂(ReturnLaw μ K L) = _
  unfold ReturnLaw
  have hm : Measurable (fun z => (T z) F) := T.measurable_coe hF
  rw [Measure.lintegral_compProd hm]
  have hn : Measurable (fun ab => ∫⁻ y, (T (ab, y)) F ∂L ab) :=
    Measurable.lintegral_kernel_prod_right hm
  rw [Measure.lintegral_compProd hn]

/-- Tail zero failure, actual bad-entry mass zero, and the original nested
positive-pullback test are equivalent. Tail qualification is only almost everywhere
under this very law and makes no assertion about supported null histories. -/
theorem same_law_tail_admission (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsSFiniteKernel L]
    (T : Kernel ((H × X) × Y) R) [IsSFiniteKernel T]
    {F : Set R} (hF : MeasurableSet F)
    (entry : ((H × X) × Y) → E) (hentry : Measurable entry)
    {G : Set E} (hG : MeasurableSet G)
    (hTail : ∀ᵐ u ∂(ReturnLaw μ K L), (T u) F ≠ 0 ↔ entry u ∈ G) :
    (FailureMass (ReturnLaw μ K L) T F = 0 ↔
      (Measure.map entry (ReturnLaw μ K L)) G = 0) ∧
    ((Measure.map entry (ReturnLaw μ K L)) G = 0 ↔
      μ (PosPull K (PosPull L (entry ⁻¹' G))) = 0) := by
  have hEq : PosPull T (Prod.snd ⁻¹' F) =ᶠ[ae (ReturnLaw μ K L)] entry ⁻¹' G := by
    filter_upwards [hTail] with u hu
    change ((T u) F ≠ 0) = (entry u ∈ G)
    exact propext hu
  have hMap := Measure.map_apply hentry hG (μ := ReturnLaw μ K L)
  constructor
  · rw [FailureMass, null_compProd_iff_posPull (ReturnLaw μ K L) T
      (hF.preimage measurable_snd), measure_congr hEq, hMap]
  · rw [hMap]
    exact twoReturn_null_iff_nested_posPull μ K L (hG.preimage hentry)

/-- An independent original support contract. The two support relations are on full
histories, not the almost-everywhere kernels or the actor's local keys. -/
def SupportedBad (I : Set H) (S : Set (H × X)) (U C : Set ((H × X) × Y)) : Prop :=
  ∃ h x y, h ∈ I ∧ (h, x) ∈ S ∧ ((h, x), y) ∈ U ∧ ((h, x), y) ∈ C

theorem witness_of_nonzero_of_compl_null {A : Type*} [MeasurableSpace A]
    (ν : Measure A) {S B : Set A} (hS : ν Sᶜ = 0) (hB : ν B ≠ 0) :
    ∃ a, a ∈ S ∧ a ∈ B := by
  by_contra! h
  exact hB (measure_mono_null (fun _ hx => fun hs => h _ hs hx) hS)

/-- Nonzero actual mass lifts to one supported original history through both cuts,
without claiming any particular concrete point has positive singleton mass. -/
theorem positive_branch_lifts_original_support (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsSFiniteKernel L]
    {I : Set H} {S : Set (H × X)} {U C : Set ((H × X) × Y)}
    (hC : MeasurableSet C) (hI : μ Iᶜ = 0)
    (hS : ∀ h ∈ I, (K h) (Prod.mk h ⁻¹' S)ᶜ = 0)
    (hU : ∀ h ∈ I, ∀ x, (h, x) ∈ S → (L (h, x)) (Prod.mk (h, x) ⁻¹' U)ᶜ = 0)
    (hPos : ReturnLaw μ K L C ≠ 0) :
    SupportedBad I S U C := by
  have hr : μ (PosPull K (PosPull L C)) ≠ 0 :=
    fun hz => hPos ((twoReturn_null_iff_nested_posPull μ K L hC).mpr hz)
  obtain ⟨h, hhI, hh⟩ := witness_of_nonzero_of_compl_null μ hI hr
  obtain ⟨x, hxS, hx⟩ := witness_of_nonzero_of_compl_null (K h) (hS h hhI) hh
  obtain ⟨y, hyU, hyC⟩ := witness_of_nonzero_of_compl_null (L (h, x)) (hU h hhI x hxS) hx
  exact ⟨h, x, y, hhI, hxS, hyU, hyC⟩

/-- In an exact positive-atom profile both directions hold. The strictly positive
singleton qualifications are extra evidence, not consequences of support or finiteness. -/
theorem exact_support_reflection_with_positive_atoms (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsSFiniteKernel L]
    {I : Set H} {S : Set (H × X)} {U C : Set ((H × X) × Y)}
    (hC : MeasurableSet C) (hI : μ Iᶜ = 0)
    (hS : ∀ h ∈ I, (K h) (Prod.mk h ⁻¹' S)ᶜ = 0)
    (hU : ∀ h ∈ I, ∀ x, (h, x) ∈ S → (L (h, x)) (Prod.mk (h, x) ⁻¹' U)ᶜ = 0)
    (hpI : ∀ h ∈ I, μ {h} ≠ 0)
    (hpS : ∀ h ∈ I, ∀ x, (h, x) ∈ S → (K h) {x} ≠ 0)
    (hpU : ∀ h ∈ I, ∀ x, (h, x) ∈ S → ∀ y, ((h, x), y) ∈ U → (L (h, x)) {y} ≠ 0) :
    ReturnLaw μ K L C ≠ 0 ↔ SupportedBad I S U C := by
  refine ⟨positive_branch_lifts_original_support μ K L hC hI hS hU, ?_⟩
  rintro ⟨h, x, y, hi, hs, hu, hc⟩ hz
  have hx : (h, x) ∈ PosPull L C := by
    intro he
    exact hpU h hi x hs y hu (measure_mono_null (Set.singleton_subset_iff.mpr hc) he)
  have hh : h ∈ PosPull K (PosPull L C) := by
    intro he
    exact hpS h hi x hs (measure_mono_null (Set.singleton_subset_iff.mpr hx) he)
  exact hpI h hi (measure_mono_null (Set.singleton_subset_iff.mpr hh)
    ((twoReturn_null_iff_nested_posPull μ K L hC).mp hz))

theorem compProd_left_cylinder {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [SFinite ν] (T : Kernel A B) [IsMarkovKernel T]
    {S : Set A} (hS : MeasurableSet S) :
    (ν ⊗ₘ T) (Prod.fst ⁻¹' S) = ν S := by
  rw [← Set.prod_univ, Measure.compProd_apply_prod hS MeasurableSet.univ]
  simp

/-- An original null first-return cylinder stays null after a total real second
return. It can still supply a newly failing supported history. -/
theorem null_supported_demand_separates_grades (μ : Measure H) [SFinite μ]
    (K : Kernel H X) [IsSFiniteKernel K] (L : Kernel (H × X) Y) [IsMarkovKernel L]
    {I : Set H} {S N : Set (H × X)} {U C D : Set ((H × X) × Y)}
    (hC : MeasurableSet C) (hN : MeasurableSet N) (hN₀ : (μ ⊗ₘ K) N = 0)
    (hI : μ Iᶜ = 0)
    (hS : ∀ h ∈ I, (K h) (Prod.mk h ⁻¹' S)ᶜ = 0)
    (hU : ∀ h ∈ I, ∀ x, (h, x) ∈ S → (L (h, x)) (Prod.mk (h, x) ⁻¹' U)ᶜ = 0)
    (hD : D ⊆ Prod.fst ⁻¹' N)
    (hSure : ¬ SupportedBad I S U C)
    (hWitness : SupportedBad I S U D) :
    ReturnLaw μ K L (C ∪ D) = 0 ∧ SupportedBad I S U (C ∪ D) := by
  have hOld : ReturnLaw μ K L C = 0 := by
    by_contra h
    exact hSure (positive_branch_lifts_original_support μ K L hC hI hS hU h)
  have hCyl : ReturnLaw μ K L (Prod.fst ⁻¹' N) = 0 := by
    rw [ReturnLaw, compProd_left_cylinder (μ ⊗ₘ K) L hN, hN₀]
  refine ⟨measure_union_null hOld (measure_mono_null hD hCyl), ?_⟩
  obtain ⟨h, x, y, hi, hs, hu, hd⟩ := hWitness
  exact ⟨h, x, y, hi, hs, hu, Or.inr hd⟩

end QualifiedAdmission1556


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QualifiedGuardedBridge

open QualifiedHull1558 QualifiedAdmission1556

section ActualCut

variable {H X Y R V W : Type*}
variable [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSpace R] [MeasurableSpace V]

/-- Only originally admitted complete histories contribute to this readout.
A proof frame or a horizon endpoint does not become a new source history. -/
def ActualReadouts (read : ((H × X) × Y) → V) (I : Set H) (S : Set (H × X))
    (U : Set ((H × X) × Y)) : Set V :=
  {v | ∃ h x y, h ∈ I ∧ (h, x) ∈ S ∧ ((h, x), y) ∈ U ∧ read ((h, x), y) = v}

/-- The one fixed guarded continuation demand used in both original proof channels. -/
def Demand (guard : Set V) (r : V → W → Prop) (bad : Set W) : Set V :=
  {v | v ∈ guard ∧ ∃ y ∈ bad, r v y}

structure CutSupport (μ : Measure H) (κ : Kernel H X) (η : Kernel (H × X) Y)
    (I : Set H) (S : Set (H × X)) (U : Set ((H × X) × Y)) : Prop where
  initial : μ Iᶜ = 0
  first : ∀ h ∈ I, (κ h) (Prod.mk h ⁻¹' S)ᶜ = 0
  second : ∀ h ∈ I, ∀ x, (h, x) ∈ S → (η (h, x)) (Prod.mk (h, x) ⁻¹' U)ᶜ = 0

/-- This is the pushforward of the original dependent two-cut law. -/
noncomputable def CutLaw (μ : Measure H) (κ : Kernel H X) (η : Kernel (H × X) Y)
    (read : ((H × X) × Y) → V) : Measure V :=
  Measure.map read (ReturnLaw μ κ η)

/-- Concentration is derived from the original support/conditional-law qualification
and the proved geometric image cover; it is not presumed from an outer hull. -/
theorem actual_cover_carries_cut_law
    (μ : Measure H) [SFinite μ] (κ : Kernel H X) [IsSFiniteKernel κ]
    (η : Kernel (H × X) Y) [IsSFiniteKernel η]
    {read : ((H × X) × Y) → V} (hread : Measurable read)
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    (scope : CutSupport μ κ η I S U)
    {A : Set V} (hA : MeasurableSet A) (cover : ActualReadouts read I S U ⊆ A) :
    CutLaw μ κ η read Aᶜ = 0 := by
  rw [CutLaw, Measure.map_apply hread hA.compl]
  by_contra hpos
  obtain ⟨h, x, y, hi, hs, hu, hbad⟩ :=
    positive_branch_lifts_original_support μ κ η (hA.compl.preimage hread)
      scope.initial scope.first scope.second hpos
  exact hbad (cover ⟨h, x, y, hi, hs, hu, rfl⟩)

end ActualCut

section SameLawGeometry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- Compact hull completions constrained to carry the same particular measure. -/
def CarriesHull (ν : Measure V) (K A : Set V) : Prop :=
  RealizesHull K A ∧ ν Aᶜ = 0

/-- Least carrier on the geometric class with this unchanged law. The measure's
topological support is not the declared set of physically possible histories. -/
def LawCarrier (ν : Measure V) (K : Set V) : Set V := carrier K ∪ ν.support

theorem carriesHull_iff_between {K S : Set V} (h : RealizesHull K S)
    (ν : Measure V) (A : Set V) :
    CarriesHull ν K A ↔ IsCompact A ∧ LawCarrier ν K ⊆ A ∧ A ⊆ K := by
  constructor
  · rintro ⟨hA, hn⟩
    have z := (realizes_iff_between h A).mp hA
    have hn' : A ∈ ae ν := ae_iff.mpr hn
    refine ⟨z.1, Set.union_subset z.2.1 ?_, z.2.2⟩
    exact Measure.support_subset_of_isClosed z.1.isClosed hn'
  · rintro ⟨hc, hlo, hhi⟩
    have he : carrier K ⊆ A := Set.subset_union_left.trans hlo
    have hs : ν.support ⊆ A := Set.subset_union_right.trans hlo
    exact ⟨(realizes_iff_between h A).mpr ⟨hc, he, hhi⟩,
      measure_mono_null (Set.compl_subset_compl.mpr hs) Measure.measure_compl_support⟩

theorem fixed_law_compatible_endpoints {ν : Measure V} {K S : Set V}
    (h : CarriesHull ν K S) :
    CarriesHull ν K (LawCarrier ν K) ∧ CarriesHull ν K K := by
  have hI := (carriesHull_iff_between h.1 ν S).mp h
  have hE := compatible_endpoints h.1
  have hc : IsCompact (LawCarrier ν K) :=
    hE.1.1.union (hI.1.of_isClosed_subset Measure.isClosed_support
      (Set.subset_union_right.trans hI.2.1))
  exact ⟨(carriesHull_iff_between h.1 ν _).mpr ⟨hc, subset_rfl, hI.2.1.trans hI.2.2⟩,
    (carriesHull_iff_between h.1 ν _).mpr ⟨hE.2.1.1, hI.2.1.trans hI.2.2, subset_rfl⟩⟩

/-- An exact no-new-geometric-query criterion with the law held fixed. -/
theorem fixed_law_guarded_verdict_iff_endpoints {ν : Measure V} {K S : Set V}
    (h : CarriesHull ν K S) (guard : Set V) (r : V → W → Prop) (bad : Set W) :
    (∀ A, CarriesHull ν K A →
      (GuardedHit guard r bad A ↔ GuardedHit guard r bad (LawCarrier ν K))) ↔
      (GuardedHit guard r bad K ↔ GuardedHit guard r bad (LawCarrier ν K)) := by
  constructor
  · intro hAll
    exact hAll K (fixed_law_compatible_endpoints h).2
  · intro hEnds A hA
    have hi := (carriesHull_iff_between h.1 ν A).mp hA
    exact ⟨fun hhit => hEnds.mp (guardedHit_mono hi.2.2 guard r bad hhit),
           guardedHit_mono hi.2.1 guard r bad⟩

/-- The topological-support criterion reflects positive mass for *open* demands.
No openness is inferred for an actual guard, especially at tie/equality faces. -/
theorem open_demand_hits_measure_support_iff_pos (ν : Measure V)
    (guard : Set V) (r : V → W → Prop) (bad : Set W)
    (hD : IsOpen (Demand guard r bad)) :
    GuardedHit guard r bad ν.support ↔ ν (Demand guard r bad) ≠ 0 := by
  constructor
  · rintro ⟨v, hv, hd⟩
    exact (Measure.mem_support_iff_forall v).mp hv _
      (hD.mem_nhds hd) |>.ne'
  · intro hν
    obtain ⟨v, hv, hd⟩ :=
      witness_of_nonzero_of_compl_null ν Measure.measure_compl_support hν
    exact ⟨v, hv, hd⟩

end SameLawGeometry

section SharedAdmission

variable {H X Y R V W : Type*}
variable [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSpace R] [MeasurableSpace V]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [OpensMeasurableSpace V]

omit [FiniteDimensional ℝ V] in
/-- One source-qualified envelope is both a geometric hull realization and a
carrier of the particular original weighted return law. -/
theorem original_cut_carries_qualified_hull
    (μ : Measure H) [SFinite μ] (κ : Kernel H X) [IsSFiniteKernel κ]
    (η : Kernel (H × X) Y) [IsSFiniteKernel η]
    {read : ((H × X) × Y) → V} (hread : Measurable read)
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    (scope : CutSupport μ κ η I S U)
    {K A : Set V} (hull : RealizesHull K A) (cover : ActualReadouts read I S U ⊆ A) :
    CarriesHull (CutLaw μ κ η read) K A := by
  exact ⟨hull, actual_cover_carries_cut_law μ κ η hread scope hull.1.isClosed.measurableSet cover⟩

/-- A single qualified geometric exclusion yields the original sure demand exclusion
and the same-law weighted predecessor-null and tail failure-null conclusions.
Full histories, actual readout and kernel are identical in both uses. -/
theorem original_guarded_hull_excludes_both_grades
    (μ : Measure H) [SFinite μ] (κ : Kernel H X) [IsSFiniteKernel κ]
    (η : Kernel (H × X) Y) [IsSFiniteKernel η]
    {read : ((H × X) × Y) → V} (hread : Measurable read)
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    (scope : CutSupport μ κ η I S U)
    {K A : Set V} (hull : RealizesHull K A) (cover : ActualReadouts read I S U ⊆ A)
    (guard : Set V) (r : V → W → Prop) (bad : Set W)
    (hD : MeasurableSet (Demand guard r bad)) (excluded : ¬ GuardedHit guard r bad K)
    (T : Kernel ((H × X) × Y) R) [IsSFiniteKernel T]
    {F : Set R} (hF : MeasurableSet F)
    (hTail : ∀ᵐ z ∂(ReturnLaw μ κ η), (T z) F ≠ 0 ↔ read z ∈ Demand guard r bad) :
    ¬ SupportedBad I S U (read ⁻¹' Demand guard r bad) ∧
    CutLaw μ κ η read (Demand guard r bad) = 0 ∧
    μ (PosPull κ (PosPull η (read ⁻¹' Demand guard r bad))) = 0 ∧
    FailureMass (ReturnLaw μ κ η) T F = 0 := by
  have hA : A ⊆ K := (compatible_endpoints hull).2.2.2
  have hDis : Demand guard r bad ⊆ Aᶜ := by
    intro v hv ha
    exact excluded ⟨v, hA ha, hv⟩
  have hCarrier := original_cut_carries_qualified_hull μ κ η hread scope hull cover
  have hNull : CutLaw μ κ η read (Demand guard r bad) = 0 :=
    measure_mono_null hDis hCarrier.2
  have hGate := same_law_tail_admission μ κ η T hF read hread hD hTail
  refine ⟨?_, hNull, hGate.2.mp hNull, hGate.1.mpr hNull⟩
  rintro ⟨h, x, y, hi, hs, hu, hd⟩
  exact hDis hd (cover ⟨h, x, y, hi, hs, hu, rfl⟩)

omit [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    [OpensMeasurableSpace V] [FiniteDimensional ℝ V] in
/-- Reflection of a geometric mandatory hit uses a separate original path lift.
An outer envelope alone cannot supply that witness. -/
theorem compulsory_guard_hit_reflects_sure_with_lift
    {read : ((H × X) × Y) → V}
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    {K A : Set V} (hull : RealizesHull K A) (lift : A ⊆ ActualReadouts read I S U)
    (guard : Set V) (r : V → W → Prop) (bad : Set W)
    (hit : GuardedHit guard r bad (carrier K)) :
    SupportedBad I S U (read ⁻¹' Demand guard r bad) := by
  obtain ⟨v, hv, hd⟩ := hit
  obtain ⟨h, x, y, hi, hs, hu, hv'⟩ := lift (carrier_subset_of_realizes hull hv)
  refine ⟨h, x, y, hi, hs, hu, ?_⟩
  change read ((h, x), y) ∈ Demand guard r bad
  exact hv'.symm ▸ hd

omit [FiniteDimensional ℝ V] [OpensMeasurableSpace V] in
/-- Independent null evidence can coexist with a real compulsory sure counterpath. -/
theorem compulsory_sure_hit_can_be_weighted_null
    (μ : Measure H) [SFinite μ] (κ : Kernel H X) [IsSFiniteKernel κ]
    (η : Kernel (H × X) Y) [IsSFiniteKernel η]
    {read : ((H × X) × Y) → V} (hread : Measurable read)
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    {K A : Set V} (hull : RealizesHull K A) (lift : A ⊆ ActualReadouts read I S U)
    (guard : Set V) (r : V → W → Prop) (bad : Set W)
    (hD : MeasurableSet (Demand guard r bad))
    (hit : GuardedHit guard r bad (carrier K))
    (nullDemand : CutLaw μ κ η read (Demand guard r bad) = 0)
    (T : Kernel ((H × X) × Y) R) [IsSFiniteKernel T]
    {F : Set R} (hF : MeasurableSet F)
    (hTail : ∀ᵐ z ∂(ReturnLaw μ κ η), (T z) F ≠ 0 ↔ read z ∈ Demand guard r bad) :
    SupportedBad I S U (read ⁻¹' Demand guard r bad) ∧
    FailureMass (ReturnLaw μ κ η) T F = 0 := by
  exact ⟨compulsory_guard_hit_reflects_sure_with_lift hull lift guard r bad hit,
    (same_law_tail_admission μ κ η T hF read hread hD hTail).1.mpr nullDemand⟩


/-- Under an exact attained original readout, a hit on either the mandatory
extremal geometry or fixed-law support lifts to a genuine supported history. -/
theorem fixed_law_mandatory_hit_reflects_sure_with_lift
    (μ : Measure H) [SFinite μ] (κ : Kernel H X) [IsSFiniteKernel κ]
    (η : Kernel (H × X) Y) [IsSFiniteKernel η]
    {read : ((H × X) × Y) → V} (hread : Measurable read)
    {I : Set H} {S : Set (H × X)} {U : Set ((H × X) × Y)}
    (scope : CutSupport μ κ η I S U)
    {K A : Set V} (hull : RealizesHull K A) (actual : ActualReadouts read I S U = A)
    (guard : Set V) (r : V → W → Prop) (bad : Set W)
    (hit : GuardedHit guard r bad (LawCarrier (CutLaw μ κ η read) K)) :
    SupportedBad I S U (read ⁻¹' Demand guard r bad) := by
  have ha := original_cut_carries_qualified_hull μ κ η hread scope hull
    (le_of_eq actual)
  have hLower := ((carriesHull_iff_between hull (CutLaw μ κ η read) A).mp ha).2.1
  obtain ⟨v, hv, hd⟩ := hit
  have hva : v ∈ ActualReadouts read I S U := actual.symm ▸ hLower hv
  obtain ⟨h, x, y, hi, hs, hu, hv'⟩ := hva
  refine ⟨h, x, y, hi, hs, hu, ?_⟩
  change read ((h, x), y) ∈ Demand guard r bad
  exact hv'.symm ▸ hd

end SharedAdmission

end QualifiedGuardedBridge
