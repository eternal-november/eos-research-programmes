import Mathlib
open Set MeasureTheory
open scoped ENNReal
namespace ObservableCopy
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def BinaryEvent (A : Set X) : Prop := μ A=0 ∨ μ A=1

theorem probability_bound (A : Set X) : μ A≤1 := by
  simpa only [measure_univ] using measure_mono (μ:=μ) (subset_univ A)

theorem binary_compl (A : Set X) (hm:MeasurableSet A)
    (h:BinaryEvent μ A) : BinaryEvent μ Aᶜ := by
  have hfin : μ A≠∞ := ne_of_lt (lt_of_le_of_lt (probability_bound μ A) ENNReal.one_lt_top)
  have he := measure_compl (μ:=μ) hm hfin
  rcases h with h | h
  · right
    simpa [h] using he
  · left
    simpa [h] using he

theorem binary_iUnion (A : ℕ→Set X) (h:∀ n,BinaryEvent μ (A n)) :
    BinaryEvent μ (⋃ n,A n) := by
  classical
  by_cases hz : ∀ n,μ (A n)=0
  · exact Or.inl (measure_iUnion_null hz)
  · push_neg at hz
    obtain ⟨n,hn⟩ := hz
    have he : μ (A n)=1 := (h n).resolve_left hn
    right
    apply le_antisymm (probability_bound μ _)
    rw [←he]
    exact measure_mono (subset_iUnion A n)

def binarySigma : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ BinaryEvent μ A
  measurableSet_empty := ⟨MeasurableSet.empty,Or.inl (measure_empty)⟩
  measurableSet_compl A h := ⟨h.1.compl,binary_compl μ A h.1 h.2⟩
  measurableSet_iUnion A h := ⟨MeasurableSet.iUnion (fun n => (h n).1),
    binary_iUnion μ A (fun n => (h n).2)⟩

theorem binary_generated (F : Set (Set X))
    (h:∀ A∈F,MeasurableSet A ∧ BinaryEvent μ A)
    (A:Set X) (hm:@MeasurableSet X (MeasurableSpace.generateFrom F) A) :
    MeasurableSet A ∧ BinaryEvent μ A := by
  have he : MeasurableSpace.generateFrom F ≤ binarySigma μ :=
    MeasurableSpace.generateFrom_le h
  exact (MeasurableSpace.le_def.mp he) A hm

theorem binary_inter_product (A B:Set X) (hm:MeasurableSet A)
    (h:BinaryEvent μ A) : μ (A∩B)=μ A*μ B := by
  rcases h with h | h
  · have he : μ (A∩B)=0 := le_antisymm (h ▸ measure_mono inter_subset_left) bot_le
    rw [he,h,zero_mul]
  · have hc : μ Aᶜ=0 := by
      rw [measure_compl hm (by rw [h]; exact ENNReal.one_ne_top),measure_univ,h,tsub_self]
    have hs : B⊆(A∩B)∪Aᶜ := by
      intro b hb
      by_cases ha:b∈A
      · exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ha
    have hle : μ B≤μ (A∩B) := calc
      μ B≤μ ((A∩B)∪Aᶜ) := measure_mono hs
      _≤μ (A∩B)+μ Aᶜ := measure_union_le _ _
      _=μ (A∩B) := by rw [hc,add_zero]
    rw [h,one_mul]
    exact le_antisymm (measure_mono inter_subset_right) hle

noncomputable def chosenSide (A:Set X) : Set X := by
  classical
  exact if μ A=1 then A else Aᶜ

omit [IsProbabilityMeasure μ] in
theorem chosenSide_measurable (A:Set X) (h:MeasurableSet A) :
    MeasurableSet (chosenSide μ A) := by
  classical
  unfold chosenSide
  split
  · exact h
  · exact h.compl

theorem chosenSide_full (A:Set X) (hm:MeasurableSet A) (h:BinaryEvent μ A) :
    μ (chosenSide μ A)=1 := by
  classical
  unfold chosenSide
  split
  · assumption
  · rename_i hn
    have hz : μ A=0 := h.resolve_right hn
    rw [measure_compl hm (by rw [hz]; exact ENNReal.zero_ne_top),measure_univ,hz,tsub_zero]

omit [IsProbabilityMeasure μ] in
theorem chosenSide_agrees (A:Set X) (a b:X)
    (ha:a∈chosenSide μ A) (hb:b∈chosenSide μ A) :
    (a∈A ↔ b∈A) := by
  classical
  unfold chosenSide at *
  split at ha
  · rename_i he
    rw [if_pos he] at hb
    simp [ha,hb]
  · rename_i he
    rw [if_neg he] at hb
    exact iff_of_false ha hb

theorem conull_iInter (A:ℕ→Set X) (hm:∀ n,MeasurableSet (A n))
    (h:∀ n,μ (A n)=1) : μ (⋂ n,A n)=1 := by
  have hc : ∀ n,μ (A n)ᶜ=0 := by
    intro n
    rw [measure_compl (hm n) (by rw [h n]; exact ENNReal.one_ne_top),
      measure_univ,h n,tsub_self]
  have hcu : μ ((⋂ n,A n)ᶜ)=0 := by
    rw [compl_iInter]
    exact measure_iUnion_null hc
  have hmeas : MeasurableSet (⋂ n,A n) := MeasurableSet.iInter hm
  have hfin : μ (⋂ n,A n)ᶜ≠∞ := by rw [hcu]; exact ENNReal.zero_ne_top
  have he := measure_compl hmeas.compl hfin
  rw [measure_univ,hcu,tsub_zero,compl_compl] at he
  exact he

theorem countable_probe_class (A:ℕ→Set X) (hm:∀ n,MeasurableSet (A n))
    (h:∀ n,BinaryEvent μ (A n)) :
    ∃ x:X, ∃ C:Set X, MeasurableSet C ∧ μ C=1 ∧ C={y|∀ n,y∈A n ↔ x∈A n} := by
  classical
  let C:Set X := ⋂ n,chosenSide μ (A n)
  have hmc : MeasurableSet C := MeasurableSet.iInter
    (fun n=>chosenSide_measurable μ (A n) (hm n))
  have hc : μ C=1 := conull_iInter μ _ (fun n=>chosenSide_measurable μ _ (hm n))
    (fun n=>chosenSide_full μ _ (hm n) (h n))
  have hne : C.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,measure_empty] at hc
    exact zero_ne_one hc
  obtain ⟨x,hx⟩ := hne
  refine ⟨x,C,hmc,hc,?_⟩
  ext y
  constructor
  · intro hy
    change ∀ n,y∈A n ↔ x∈A n
    intro n
    exact chosenSide_agrees μ _ _ _ (mem_iInter.mp hy n) (mem_iInter.mp hx n)
  · intro hy
    apply mem_iInter.mpr
    intro n
    have hmem : x∈chosenSide μ (A n) := mem_iInter.mp hx n
    have he : y∈A n ↔ x∈A n := hy n
    unfold chosenSide at hmem ⊢
    split
    · rename_i hp
      rw [if_pos hp] at hmem
      exact he.mpr hmem
    · rename_i hp
      rw [if_neg hp] at hmem
      exact fun hym => hmem (he.mp hym)

theorem countable_separation_forces_atom (A:ℕ→Set X) (hm:∀ n,MeasurableSet (A n))
    (h:∀ n,BinaryEvent μ (A n))
    (sep:∀ x y:X,(∀ n,x∈A n ↔ y∈A n)→x=y) :
    ∃ x:X, μ {x}=1 := by
  obtain ⟨x,C,hmc,hc,hEq⟩ := countable_probe_class μ A hm h
  have he : C={x} := by
    rw [hEq]
    ext y
    constructor
    · intro hy
      exact sep _ _ hy
    · intro hy
      subst y
      exact fun n=>Iff.rfl
  exact ⟨x,he ▸ hc⟩

omit [IsProbabilityMeasure μ] in
theorem singleton_probes_binary [NoAtoms μ] (x:X) : BinaryEvent μ {x} :=
  Or.inl (measure_singleton x)

theorem atomless_countable_separating_not_all_binary [NoAtoms μ] (A:ℕ→Set X)
    (hm:∀ n,MeasurableSet (A n))
    (sep:∀ x y:X,(∀ n,x∈A n ↔ y∈A n)→x=y) :
    ∃ n,¬ BinaryEvent μ (A n) := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨x,hx⟩ := countable_separation_forces_atom μ A hm h sep
  rw [measure_singleton] at hx
  exact zero_ne_one hx

section Couplings
variable {Y : Type*} [MeasurableSpace Y] (ν:Measure Y)
    (γ:Measure (X×Y)) [IsProbabilityMeasure γ]
omit [IsProbabilityMeasure μ] in
theorem binary_marginal_joint_rectangle (hleft:Measure.map Prod.fst γ=μ)
    (hright:Measure.map Prod.snd γ=ν) (A:Set X) (B:Set Y)
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hb:BinaryEvent μ A) :
    γ (A×ˢB)=μ A*ν B := by
  have h1 : γ (Prod.fst ⁻¹' A)=μ A := by
    rw [← Measure.map_apply measurable_fst hA,hleft]
  have h2 : γ (Prod.snd ⁻¹' B)=ν B := by
    rw [← Measure.map_apply measurable_snd hB,hright]
  have ha : BinaryEvent γ (Prod.fst ⁻¹' A) := by
    rw [BinaryEvent,h1]
    exact hb
  have he : A×ˢB=(Prod.fst ⁻¹' A)∩(Prod.snd ⁻¹' B) := by rfl
  rw [he,binary_inter_product γ _ _ (hA.preimage measurable_fst) ha,h1,h2]
end Couplings
end ObservableCopy
