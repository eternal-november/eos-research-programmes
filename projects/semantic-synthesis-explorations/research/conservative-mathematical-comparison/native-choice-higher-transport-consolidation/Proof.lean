import Mathlib
noncomputable section
open Set
namespace GradedJointConsolidation

section FiniteCoordinates
variable {V : Type*} {D : V → Type*}
variable [∀ v, TopologicalSpace (D v)] [∀ v, DiscreteTopology (D v)]
def Supported (s : Finset V) (A : Set (∀ v, D v)) : Prop :=
  ∀ x y, (∀ v ∈ s, x v = y v) → (x ∈ A ↔ y ∈ A)

def Cylinder (s : Finset V) (x : ∀ v, D v) : Set (∀ v, D v) :=
  { y | ∀ v ∈ s, y v = x v }


omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem cylinder_mem (s : Finset V) (x : ∀ v, D v) : x ∈ Cylinder s x := by
  intro v hv
  rfl

omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem cylinder_supported (s : Finset V) (x : ∀ v, D v) : Supported s (Cylinder s x) := by
  intro y z h
  constructor
  · intro hy v hv
    exact (h v hv).symm.trans (hy v hv)
  · intro hz v hv
    exact (h v hv).trans (hz v hv)

theorem supported_open {s : Finset V} {A : Set (∀ v, D v)} (h : Supported s A) : IsOpen A := by
  classical
  rw [isOpen_pi_iff]
  intro x hx
  refine ⟨s,fun v => {x v},?_,?_⟩
  · intro i hi
    exact ⟨isOpen_discrete _,rfl⟩
  · intro y hy
    apply (h y x (fun v hv => Set.mem_singleton_iff.mp (Set.mem_pi.mp hy v hv))).2
    exact hx

omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem supported_compl {s : Finset V} {A : Set (∀ v, D v)} (h : Supported s A) : Supported s Aᶜ := by
  intro x y he
  exact not_congr (h x y he)

theorem supported_closed {s : Finset V} {A : Set (∀ v, D v)} (h : Supported s A) : IsClosed A := by
  exact isOpen_compl_iff.mp (supported_open (supported_compl h))

theorem cylinder_open (s : Finset V) (x : ∀ v, D v) : IsOpen (Cylinder s x) := by
  exact supported_open (cylinder_supported s x)

theorem cylinder_closed (s : Finset V) (x : ∀ v, D v) : IsClosed (Cylinder s x) := by
  exact supported_closed (cylinder_supported s x)

theorem closure_finite_agrees {F : Set (∀ v, D v)} {x : ∀ v, D v} (h : x ∈ closure F) (s : Finset V) : ∃ y ∈ F, ∀ v ∈ s, y v = x v := by
  obtain ⟨y,hy⟩ := mem_closure_iff.mp h (Cylinder s x) (cylinder_open s x) (cylinder_mem s x)
  exact ⟨y,hy.2,hy.1⟩

omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem exact_coordinates_fixed {F : Set (∀ v, D v)} {x : ∀ v, D v} (h : x ∉ F) : ¬ ∃ y ∈ F, ∀ v, y v = x v := by
  rintro ⟨y,hy,he⟩
  exact h (funext he ▸ hy)

omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem supported_inter [DecidableEq V] {s t : Finset V} {A B : Set (∀ v, D v)} (ha : Supported s A) (hb : Supported t B) : Supported (s ∪ t) (A ∩ B) := by
  intro x y h
  exact and_congr (ha x y (fun v hv => h v (Finset.mem_union_left _ hv))) (hb x y (fun v hv => h v (Finset.mem_union_right _ hv)))

theorem compact_iff_closed_finite_image (F : Set (∀ v, D v)) : IsCompact F ↔ IsClosed F ∧ ∀ v, ((fun x => x v) '' F).Finite := by
  constructor
  · intro h
    exact ⟨h.isClosed,fun v => isCompact_iff_finite.mp (h.image (continuous_apply v))⟩
  · rintro ⟨hc,hf⟩
    let P : (v : V) → Set (D v) := fun v => (fun x => x v) '' F
    apply (isCompact_pi_infinite (s := P) (fun v => (hf v).isCompact)).of_isClosed_subset hc
    intro x hx v
    exact ⟨x,hx,rfl⟩

omit [∀ v, DiscreteTopology (D v)] [∀ v, TopologicalSpace (D v)] in
theorem infinite_projection_avoids (F : Set (∀ v, D v)) (v : V) (h : ((fun x => x v) '' F).Infinite) (s : Finset (D v)) : ∃ x ∈ F, x v ∉ s := by
  classical
  by_contra H
  apply h
  apply s.finite_toSet.subset
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  exact H ⟨x,hx,hn⟩

end FiniteCoordinates

section Certificates
variable {X I W : Type*}
def CertOK (active : X → Prop) (occurs : X → W → Prop) (x : X) : Option W → Prop
  | none => ¬ active x
  | some w => active x ∧ occurs x w


theorem certificate_exists_iff (active : X → Prop) (occurs : X → W → Prop) (x : X) : (∃ c, CertOK active occurs x c) ↔ (active x → ∃ w, occurs x w) := by
  classical
  constructor
  · rintro ⟨c,hc⟩ ha
    cases c with
    | none => exact False.elim (hc ha)
    | some w => exact ⟨w,hc.2⟩
  · intro h
    by_cases ha : active x
    · obtain ⟨w,hw⟩ := h ha
      exact ⟨some w,⟨ha,hw⟩⟩
    · exact ⟨none,ha⟩

theorem inactive_certificate_unique (active : X → Prop) (occurs : X → W → Prop) (x : X) (h : ¬ active x) : ∀ c, CertOK active occurs x c ↔ c = none := by
  intro c
  cases c with
  | none => simp [CertOK,h]
  | some w => simp [CertOK,h]

theorem active_certificate_some (active : X → Prop) (occurs : X → W → Prop) (x : X) (h : active x) (w : W) : CertOK active occurs x (some w) ↔ occurs x w := by
  simp [CertOK,h]

theorem active_forbids_dummy (active : X → Prop) (occurs : X → W → Prop) (x : X) (h : active x) : ¬ CertOK active occurs x none := by
  exact fun H => H h

theorem independent_certificates {C : I → Type*} (A : ∀ i, C i → Prop) : (∃ f : ∀ i, C i, ∀ i, A i (f i)) ↔ ∀ i, ∃ c, A i c := by
  constructor
  · rintro ⟨f,hf⟩ i
    exact ⟨f i,hf i⟩
  · intro H
    exact ⟨fun i => Classical.choose (H i),fun i => Classical.choose_spec (H i)⟩

theorem joint_projection {C : I → Type*} (F : Set X) (A : ∀ i, X → C i → Prop) (x : X) : (∃ f : ∀ i, C i, x ∈ F ∧ ∀ i, A i x (f i)) ↔ x ∈ F ∧ ∀ i, ∃ c, A i x c := by
  constructor
  · rintro ⟨f,hF,hf⟩
    exact ⟨hF,fun i => ⟨f i,hf i⟩⟩
  · rintro ⟨hF,h⟩
    exact ⟨fun i => Classical.choose (h i),hF,fun i => Classical.choose_spec (h i)⟩

theorem certificate_cannot_override_occurrence (active : X → Prop) (occurs : X → W → Prop) (x : X) (h : active x) (H : ∀ w, ¬ occurs x w) : ¬ ∃ c, CertOK active occurs x c := by
  intro hc
  obtain ⟨w,hw⟩ := (certificate_exists_iff active occurs x).1 hc h
  exact H w hw

end Certificates

section ViableTopology
variable {X I W : Type*} [TopologicalSpace X]
def ObligOpen (A : Set X) (B : W → Set X) : Set X := Aᶜ ∪ ⋃ w, B w


theorem oblig_open (A : Set X) (B : W → Set X) (ha : IsClosed A) (hb : ∀ w, IsOpen (B w)) : IsOpen (ObligOpen A B) := by
  exact ha.isOpen_compl.union (isOpen_iUnion hb)

omit [TopologicalSpace X] in
theorem oblig_exact (A : Set X) (B : W → Set X) (x : X) : x ∈ ObligOpen A B ↔ (x ∈ A → ∃ w, x ∈ B w) := by
  classical
  simp only [ObligOpen,Set.mem_union,Set.mem_compl_iff,Set.mem_iUnion]
  tauto

theorem compact_tower (F : Set X) (A : ℕ → Set X) (hf : IsCompact F) (ha : ∀ n, IsClosed (A n)) (hn : ∀ n, (F ∩ A n).Nonempty) (hanti : Antitone A) : (F ∩ ⋂ n, A n).Nonempty := by
  apply hf.inter_iInter_nonempty A ha
  intro s
  obtain ⟨x,hx,hA⟩ := hn (s.sup id)
  refine ⟨x,hx,?_⟩
  simp only [Set.mem_iInter]
  intro i hi
  exact hanti (show i ≤ s.sup id from Finset.le_sup (f := id) hi) hA

variable {C : I → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, DiscreteTopology (C i)]
def CoordinateAdmissible (A : ∀ i, C i → Set X) (i : I) : Set (X × (∀ i, C i)) :=
  {p | p.1 ∈ A i (p.2 i)}


theorem coordinate_admissible_closed (A : ∀ i, C i → Set X) (i : I) (ha : ∀ c, IsClosed (A i c)) : IsClosed (CoordinateAdmissible A i) := by
  classical
  rw [←isOpen_compl_iff]
  have H : (CoordinateAdmissible A i)ᶜ = ⋃ c : C i, (A i c)ᶜ ×ˢ ((fun f : ∀ i,C i => f i) ⁻¹' {c}) := by
    ext p
    simp [CoordinateAdmissible]
  rw [H]
  apply isOpen_iUnion
  intro c
  exact (ha c).isOpen_compl.prod ((isOpen_discrete _).preimage (continuous_apply i))

theorem all_admissible_closed (F : Set X) (hF : IsClosed F) (A : ∀ i, C i → Set X) (ha : ∀ i c, IsClosed (A i c)) : IsClosed {p : X × (∀ i,C i) | p.1 ∈ F ∧ ∀ i, p.1 ∈ A i (p.2 i)} := by
  have H : {p : X × (∀ i,C i) | p.1 ∈ F ∧ ∀ i, p.1 ∈ A i (p.2 i)} = (Prod.fst ⁻¹' F) ∩ ⋂ i, CoordinateAdmissible A i := by
    ext p
    simp [CoordinateAdmissible]
  rw [H]
  exact (hF.preimage continuous_fst).inter (isClosed_iInter (fun i => coordinate_admissible_closed A i (ha i)))

omit [∀ i, DiscreteTopology (C i)] in
theorem compact_augmented_projection (J : Set (X × (∀ i,C i))) (h : IsCompact J) : IsCompact (Prod.fst '' J) := by
  exact h.image continuous_fst

end ViableTopology

section SparseExample
def oldIdx (i : Fin 2) : Fin 3 := ⟨2 * i.val,by omega⟩
def E3 : Set (Fin 3) := {i | 1 ≤ i.val}
def Q3 : Set (Fin 3) := {i | 2 ≤ i.val}
def depTruth {n : ℕ} (E Q : Set (Fin n)) (i : Fin n) : Prop :=
  ∀ j, i ≤ j → j ∈ E → j ∈ Q


theorem old_idx_injective : Function.Injective oldIdx := by
  intro i j h
  apply Fin.ext
  have H := congrArg Fin.val h
  simp [oldIdx] at H
  omega

theorem old_idx_monotone : Monotone oldIdx := by
  intro i j h
  change 2*i.val ≤ 2*j.val
  exact Nat.mul_le_mul_left 2 (Fin.le_def.mp h)

theorem sparse_old_same : oldIdx ⁻¹' E3 = oldIdx ⁻¹' Q3 := by
  ext i
  simp [oldIdx,E3,Q3]
  omega

theorem dep_old_low_false : ¬ depTruth E3 Q3 (0 : Fin 3) := by
  intro h
  have H := h (1 : Fin 3) (by decide) (by change 1 ≤ (1 : Fin 3).val; decide)
  have hne : (1 : Fin 3) ∉ Q3 := by change ¬ 2 ≤ (1 : Fin 3).val; decide
  exact hne H

theorem dep_old_mid_false : ¬ depTruth E3 Q3 (1 : Fin 3) := by
  intro h
  have H := h (1 : Fin 3) le_rfl (by change 1 ≤ (1 : Fin 3).val; decide)
  have hne : (1 : Fin 3) ∉ Q3 := by change ¬ 2 ≤ (1 : Fin 3).val; decide
  exact hne H

theorem dep_old_high_true : depTruth E3 Q3 (2 : Fin 3) := by
  intro j hj _
  simp [Q3,Fin.le_iff_val_le_val] at *
  exact hj

theorem sparse_dep_all (i : Fin 2) : depTruth (oldIdx ⁻¹' E3) (oldIdx ⁻¹' Q3) i := by
  rw [sparse_old_same]
  intro j hj hk
  exact hk

theorem sparse_dep_failure : (¬ depTruth E3 Q3 (oldIdx (0 : Fin 2))) ∧ depTruth (oldIdx ⁻¹' E3) (oldIdx ⁻¹' Q3) 0 := by
  exact ⟨dep_old_low_false,sparse_dep_all 0⟩

theorem const_comparison_chain {A B : Type*} (t : Fin 3 → (A → B)) (h : ∀ i j, i ≤ j → t i = t j) : ∀ i, t i = t 0 := by
  intro i
  exact (h 0 i (Fin.zero_le _)).symm

end SparseExample

section FactorShape
variable {W : Type*}
def toTwo : Option W → Fin 2
  | none => 1
  | some _ => 0
def Factors (x z : Fin 2) : Set (Option W) :=
  {w | x ≤ toTwo w ∧ toTwo w ≤ z}


theorem factor_zero_only : Factors (W := W) 0 0 = Set.range some := by
  ext w
  cases w with
  | none => simp [Factors,toTwo]
  | some a => simp [Factors,toTwo]

theorem factor_cross_all : Factors (W := W) 0 1 = Set.univ := by
  ext w
  cases w <;> simp [Factors,toTwo]

theorem factor_one_only : Factors (W := W) 1 1 = {none} := by
  ext w
  cases w <;> simp [Factors,toTwo]

theorem factor_zero_nonempty_iff : (Factors (W := W) 0 0).Nonempty ↔ Nonempty W := by
  rw [factor_zero_only]
  constructor
  · rintro ⟨_,a,rfl⟩
    exact ⟨a⟩
  · rintro ⟨a⟩
    exact ⟨some a,a,rfl⟩

end FactorShape

section Tower
def AtMostOne (b : ℕ → Bool) : Prop := ∀ i j, b i=true → b j=true → i=j
def Passed (n : ℕ) (b : ℕ → Bool) : Prop := ∃ j, b j=true ∧ n≤j
def OneBit (j : ℕ) (i : ℕ) : Bool := if i=j then true else false


theorem one_bit_at (j : ℕ) : OneBit j j = true := by
  simp [OneBit]

theorem one_bit_iff (j i : ℕ) : OneBit j i = true ↔ i=j := by
  by_cases h : i=j <;> simp [OneBit,h]

theorem one_bit_valid (j : ℕ) : AtMostOne (OneBit j) := by
  intro a b ha hb
  exact ((one_bit_iff j a).1 ha).trans ((one_bit_iff j b).1 hb).symm

theorem one_bit_grade_iff (j n : ℕ) : Passed n (OneBit j) ↔ n≤j := by
  constructor
  · rintro ⟨i,hi,hni⟩
    simpa [(one_bit_iff j i).1 hi] using hni
  · intro h
    exact ⟨j,one_bit_at j,h⟩

theorem grade_monotone (b : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : Passed m b → Passed n b := by
  rintro ⟨j,hj,hmj⟩
  exact ⟨j,hj,h.trans hmj⟩

theorem every_finite_grade (n : ℕ) : ∃ b : ℕ → Bool, AtMostOne b ∧ Passed n b := by
  exact ⟨OneBit n,one_bit_valid n,(one_bit_grade_iff n n).2 le_rfl⟩

theorem finite_family_grades (S : Finset ℕ) : ∃ b : ℕ → Bool, AtMostOne b ∧ ∀ n ∈ S, Passed n b := by
  refine ⟨OneBit (S.sup id),one_bit_valid _,?_⟩
  intro n hn
  exact (one_bit_grade_iff _ _).2 (Finset.le_sup (f := id) hn)

theorem no_all_grades (b : ℕ → Bool) (h : AtMostOne b) : ¬ ∀ n, Passed n b := by
  intro H
  obtain ⟨j,hj,_⟩ := H 0
  obtain ⟨k,hk,hle⟩ := H (j+1)
  have he := h j k hj hk
  omega

theorem zero_no_grade (n : ℕ) : ¬ Passed n (fun _ => false) := by
  rintro ⟨j,hj,_⟩
  contradiction

theorem zero_valid : AtMostOne (fun _ => false) := by
  intro i j h _
  contradiction

theorem unbounded_bit_matches_finite_zeros (S : Finset ℕ) (n : ℕ) : ∃ b : ℕ → Bool, AtMostOne b ∧ Passed n b ∧ ∀ i ∈ S, b i=false := by
  let j := max n (S.sup id + 1)
  refine ⟨OneBit j,one_bit_valid j,(one_bit_grade_iff j n).2 (le_max_left _ _),?_⟩
  intro i hi
  have hi' : i ≤ S.sup id := Finset.le_sup (f := id) hi
  have hj : S.sup id + 1 ≤ j := le_max_right _ _
  have hne : i≠j := by omega
  simp [OneBit,hne]

end Tower

section CountableTopology
variable {X I W : Type*} [TopologicalSpace X] [Countable I]


theorem all_open_obligations_gdelta (A : I → Set X) (B : I → W → Set X) (ha : ∀ i, IsClosed (A i)) (hb : ∀ i w, IsOpen (B i w)) : IsGδ (⋂ i, ObligOpen (A i) (B i)) := by
  exact IsGδ.iInter (fun i => (oblig_open (A i) (B i) (ha i) (hb i)).isGδ)

theorem viable_grade_gdelta (F : Set X) (hF : IsGδ F) (A : I → Set X) (B : I → W → Set X) (ha : ∀ i, IsClosed (A i)) (hb : ∀ i w, IsOpen (B i w)) : IsGδ (F ∩ ⋂ i, ObligOpen (A i) (B i)) := by
  exact hF.inter (all_open_obligations_gdelta A B ha hb)

end CountableTopology

section TowerTopology
def BaseProfiles : Set (ℕ → Bool) := {b | AtMostOne b}
def GradeProfiles (n : ℕ) : Set (ℕ → Bool) := {b | AtMostOne b ∧ Passed n b}


theorem base_profiles_closed : IsClosed BaseProfiles := by
  classical
  have H : BaseProfiles = ⋂ i : ℕ, ⋂ j : ℕ, {b : ℕ → Bool | ¬ (b i=true ∧ b j=true ∧ i≠j)} := by
    ext b
    simp only [BaseProfiles,Set.mem_setOf_eq,Set.mem_iInter,AtMostOne]
    constructor
    · intro h i j hbad
      exact hbad.2.2 (h i j hbad.1 hbad.2.1)
    · intro h i j hi hj
      by_contra ne
      exact h i j ⟨hi,hj,ne⟩
  rw [H]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply supported_closed (s := ({i,j} : Finset ℕ))
  intro x y h
  change (¬ (x i=true ∧ x j=true ∧ i≠j)) ↔ ¬ (y i=true ∧ y j=true ∧ i≠j)
  rw [h i (by simp),h j (by simp)]

theorem base_profiles_compact : IsCompact BaseProfiles := by
  exact base_profiles_closed.isCompact

theorem grade_profiles_nonempty (n : ℕ) : (GradeProfiles n).Nonempty := by
  exact ⟨OneBit n,one_bit_valid _, (one_bit_grade_iff n n).2 le_rfl⟩

theorem grade_profiles_antitone : Antitone GradeProfiles := by
  intro i j hij b hb
  exact ⟨hb.1,grade_monotone b hij hb.2⟩

theorem zero_closure_grade (n : ℕ) : (fun _ : ℕ => false) ∈ closure (GradeProfiles n) := by
  rw [mem_closure_iff]
  intro o ho hz
  obtain ⟨s,U,hU,hs⟩ := (isOpen_pi_iff.mp ho) _ hz
  obtain ⟨b,hb,hg,hz⟩ := unbounded_bit_matches_finite_zeros s n
  refine ⟨b,hs (Set.mem_pi.mpr ?_),⟨hb,hg⟩⟩
  intro i hi
  rw [hz i hi]
  exact (hU i hi).2

theorem no_zero_in_grade (n : ℕ) : (fun _ : ℕ => false) ∉ GradeProfiles n := by
  exact fun h => zero_no_grade n h.2

theorem grade_profiles_not_closed (n : ℕ) : ¬ IsClosed (GradeProfiles n) := by
  intro h
  exact no_zero_in_grade n (h.closure_subset (zero_closure_grade n))

theorem grade_profiles_not_compact (n : ℕ) : ¬ IsCompact (GradeProfiles n) := by
  intro h
  exact grade_profiles_not_closed n h.isClosed

theorem entire_tower_empty : (⋂ n : ℕ, GradeProfiles n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have h : ∀ n, b ∈ GradeProfiles n := Set.mem_iInter.mp hb
  exact no_all_grades b (h 0).1 (fun n => (h n).2)

end TowerTopology

section FiniteMenus
variable {X I : Type*} {W : I → Type*} [TopologicalSpace X]
def FullLocus (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) : Set X :=
  F ∩ ⋂ i, (A i)ᶜ ∪ ⋃ w, B i w
def MenuLocus (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (M : ∀ i, Finset (W i)) : Set X :=
  F ∩ ⋂ i, (A i)ᶜ ∪ ⋃ w ∈ M i, B i w


theorem compact_active_menu (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (i : I) (hF : IsCompact (FullLocus F A B)) (hA : IsClosed (A i)) (hB : ∀ w, IsOpen (B i w)) : ∃ M : Finset (W i), (FullLocus F A B ∩ A i) ⊆ ⋃ w ∈ M, B i w := by
  apply (hF.inter_right hA).elim_finite_subcover (B i) hB
  intro x hx
  have h := Set.mem_iInter.mp hx.1.2 i
  exact h.resolve_left (fun ha => ha hx.2)

omit [TopologicalSpace X] in
theorem menu_exact (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (M : ∀ i, Finset (W i)) (hM : ∀ i, (FullLocus F A B ∩ A i) ⊆ ⋃ w ∈ M i, B i w) : FullLocus F A B = MenuLocus F A B M := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,Set.mem_iInter.mpr (fun i => ?_)⟩
    by_cases ha : x∈A i
    · exact Or.inr (hM i ⟨hx,ha⟩)
    · exact Or.inl ha
  · intro hx
    refine ⟨hx.1,Set.mem_iInter.mpr (fun i => ?_)⟩
    rcases Set.mem_iInter.mp hx.2 i with ha|hb
    · exact Or.inl ha
    · apply Or.inr
      obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hb
      obtain ⟨_,hw'⟩ := Set.mem_iUnion.mp hw
      exact Set.mem_iUnion.mpr ⟨w,hw'⟩

theorem menu_locus_closed (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (M : ∀ i, Finset (W i)) (hF : IsClosed F) (hA : ∀ i, IsOpen (A i)) (hB : ∀ i w, IsClosed (B i w)) : IsClosed (MenuLocus F A B M) := by
  exact hF.inter (isClosed_iInter (fun i => (hA i).isClosed_compl.union (isClosed_biUnion_finset (fun w _ => hB i w))))

theorem finite_menus_imply_closed (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (M : ∀ i, Finset (W i)) (hM : ∀ i, (FullLocus F A B ∩ A i) ⊆ ⋃ w ∈ M i, B i w) (hF : IsClosed F) (hA : ∀ i, IsOpen (A i)) (hB : ∀ i w, IsClosed (B i w)) : IsClosed (FullLocus F A B) := by
  rw [menu_exact F A B M hM]
  exact menu_locus_closed F A B M hF hA hB

theorem compact_menu_equivalence (F : Set X) (A : I → Set X) (B : ∀ i, W i → Set X) (hF : IsCompact F) (hF' : IsClosed F) (ha : ∀ i, IsOpen (A i) ∧ IsClosed (A i)) (hb : ∀ i w, IsOpen (B i w) ∧ IsClosed (B i w)) : IsCompact (FullLocus F A B) ↔ ∃ M : ∀ i, Finset (W i), ∀ i, (FullLocus F A B ∩ A i) ⊆ ⋃ w ∈ M i, B i w := by
  constructor
  · intro h
    let H := fun i => compact_active_menu F A B i h (ha i).2 (fun w => (hb i w).1)
    exact ⟨fun i => Classical.choose (H i),fun i => Classical.choose_spec (H i)⟩
  · rintro ⟨M,hM⟩
    apply hF.of_isClosed_subset (finite_menus_imply_closed F A B M hM hF' (fun i => (ha i).1) (fun i w => (hb i w).2))
    exact Set.inter_subset_left

end FiniteMenus
end GradedJointConsolidation
end
