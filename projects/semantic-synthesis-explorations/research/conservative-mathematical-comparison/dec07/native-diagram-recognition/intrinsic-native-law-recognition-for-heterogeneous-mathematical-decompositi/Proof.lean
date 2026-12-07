import Mathlib
set_option autoImplicit false

namespace LawRecognition
section Hypergraph
variable {E T : Type*} (H : Set (Set E))
def Hits (S : Set E) : Prop := ∀ A ∈ H, (S ∩ A).Nonempty
def Least (S : Set E) : Prop := Hits H S ∧ ∀ T', Hits H T' → S ⊆ T'
def Minimal (S : Set E) : Prop := Hits H S ∧ ∀ T' ⊆ S, Hits H T' → S ⊆ T'
def MinEdge (A : Set E) : Prop := A ∈ H ∧ ∀ B ∈ H, B ⊆ A → A ⊆ B

theorem hits_mono {S U : Set E} (h : Hits H S) (inc : S ⊆ U) :
    Hits H U := by
  intro A ha
  obtain ⟨e,he,hea⟩ := h A ha
  exact ⟨e,inc he,hea⟩

theorem empty_edge_blocks (h : ∅ ∈ H) (S : Set E) :
    ¬ Hits H S := by
  intro hs
  obtain ⟨e,_,he⟩ := hs ∅ h
  exact he

theorem no_empty_edge_iff :
    Hits H Set.univ ↔ ∅ ∉ H := by
  constructor
  · intro h he
    exact empty_edge_blocks H he _ h
  · intro h A ha
    have ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro eq
      exact h (eq ▸ ha))
    obtain ⟨e,he⟩ := ne
    exact ⟨e,Set.mem_univ _,he⟩

theorem forced_iff_singleton (e : E) :
    (∀ S, Hits H S → e ∈ S) ↔ ({e} : Set E) ∈ H ∨ ∅ ∈ H := by
  classical
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have ht : Hits H ({e}ᶜ) := by
      intro A ha
      by_contra dis
      have sub : A ⊆ {e} := by
        intro a hea
        by_contra he
        exact dis ⟨a,he,hea⟩
      have ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        intro eq
        exact hn.2 (eq ▸ ha))
      obtain ⟨a,hea⟩ := ne
      have eq : a = e := sub hea
      have eqA : A = {e} := Set.Subset.antisymm sub (by
        intro b hb
        have : b = e := hb
        simpa [this,←eq] using hea)
      exact hn.1 (eqA ▸ ha)
    exact (by simp : e ∉ ({e} : Set E)ᶜ) (h _ ht)
  · rintro (h | h) S hs
    · obtain ⟨a,ha,he⟩ := hs _ h
      have eq : a = e := he
      simpa [eq] using ha
    · exact False.elim (empty_edge_blocks H h _ hs)

theorem least_iff_forced_hits (h : ∅ ∉ H) :
    (∃ S, Least H S) ↔ Hits H {e | ({e} : Set E) ∈ H} := by
  constructor
  · rintro ⟨S,hs,hl⟩
    apply hits_mono H hs
    intro e he
    rcases (forced_iff_singleton H e).mp (fun U hu => hl U hu he) with hm | bad
    · exact hm
    · exact False.elim (h bad)
  · intro ht
    refine ⟨_,ht,?_⟩
    intro U hu e he
    exact (forced_iff_singleton H e).mpr (Or.inl he) U hu

theorem hit_min_edges (hmin : ∀ A ∈ H, ∃ B, MinEdge H B ∧ B ⊆ A) (S : Set E) :
    Hits H S ↔ ∀ A, MinEdge H A → (S ∩ A).Nonempty := by
  constructor
  · intro h A ha
    exact h A ha.1
  · intro h A ha
    obtain ⟨B,hB,inc⟩ := hmin A ha
    obtain ⟨e,he,hb⟩ := h B hB
    exact ⟨e,he,inc hb⟩

theorem minimal_private_edge {S : Set E} (hs : Minimal H S) {e : E} (he : e ∈ S) :
    ∃ A ∈ H, S ∩ A = {e} := by
  classical
  have hn : ¬ Hits H (S \ {e}) := by
    intro ht
    have inc := hs.2 _ (Set.diff_subset) ht
    have := inc he
    exact this.2 rfl
  unfold Hits at hn
  push_neg at hn
  obtain ⟨A,ha,hn⟩ := hn
  have hnone : ¬ ((S \ {e}) ∩ A).Nonempty := Set.not_nonempty_iff_eq_empty.mpr hn
  obtain ⟨a,hsa,haa⟩ := hs.1 A ha
  have ea : a = e := by
    by_contra neq
    exact hnone ⟨a,⟨hsa,neq⟩,haa⟩
  refine ⟨A,ha,Set.Subset.antisymm ?_ ?_⟩
  · rintro b ⟨hsb,hab⟩
    by_contra hb
    exact hnone ⟨b,⟨hsb,hb⟩,hab⟩
  · intro b hb
    have eq : b = e := hb
    simpa [eq,←ea] using (show a ∈ S ∩ A from ⟨hsa,haa⟩)

theorem private_edges_minimal {S : Set E} (hs : Hits H S)
    (h : ∀ e ∈ S, ∃ A ∈ H, S ∩ A = {e}) : Minimal H S := by
  refine ⟨hs,?_⟩
  intro U inc hu e he
  obtain ⟨A,ha,eq⟩ := h e he
  obtain ⟨a,hua,haa⟩ := hu A ha
  have hh : a ∈ S ∩ A := ⟨inc hua,haa⟩
  rw [eq] at hh
  have ee : a = e := hh
  simpa [ee] using hua

theorem minimal_edge_witness {A : Set E} (ha : MinEdge H A) {e : E} (he : e ∈ A) :
    Hits H ({e} ∪ Aᶜ) := by
  classical
  intro B hb
  by_contra bad
  have sub : B ⊆ A := by
    intro b hbb
    by_contra hba
    exact bad ⟨b,Or.inr hba,hbb⟩
  have inc := ha.2 B hb sub
  exact bad ⟨e,Or.inl rfl,inc he⟩

theorem minimal_edge_for_irredundant {S : Set E} (hs : Minimal H S)
    (hmin : ∀ A ∈ H, ∃ B, MinEdge H B ∧ B ⊆ A) {e : E} (he : e ∈ S) :
    ∃ B, MinEdge H B ∧ e ∈ B := by
  obtain ⟨A,ha,eq⟩ := minimal_private_edge H hs he
  obtain ⟨B,hB,inc⟩ := hmin A ha
  obtain ⟨b,hb,hbb⟩ := hs.1 B hB.1
  have hh : b ∈ S ∩ A := ⟨hb,inc hbb⟩
  rw [eq] at hh
  have ee : b = e := hh
  exact ⟨B,hB,ee ▸ hbb⟩

variable (lab : E → T)
def ImageEdges : Set (Set T) := {B | ∃ A ∈ H, B = lab '' A}

theorem palette_iff (U : Set T) :
    Hits (ImageEdges H lab) U ↔ Hits H (lab ⁻¹' U) := by
  constructor
  · intro h A ha
    obtain ⟨t,ht,e,he,h⟩ := h (lab '' A) ⟨A,ha,rfl⟩
    exact ⟨e,show lab e ∈ U by rw [h]; exact ht,he⟩
  · intro h B hb
    obtain ⟨A,ha,rfl⟩ := hb
    obtain ⟨e,he,hea⟩ := h A ha
    exact ⟨lab e,he,⟨e,hea,rfl⟩⟩

end Hypergraph

section Core
variable {X E : Type*} (R : Set X) (Accept : E → X → Prop)
def ExactHard (S : Set E) : Prop :=
  ∀ x, x ∈ R ↔ ∀ e ∈ S, Accept e x
def HardEdges : Set (Set E) := {A | ∃ x ∉ R, A = {e | ¬ Accept e x}}

theorem hard_recognition (legal : ∀ e x, x ∈ R → Accept e x) (S : Set E) :
    ExactHard R Accept S ↔ Hits (HardEdges R Accept) S := by
  classical
  constructor
  · intro ex A ha
    obtain ⟨x,hx,rfl⟩ := ha
    by_contra hn
    apply hx
    apply (ex x).mpr
    intro e he
    by_contra bad
    exact hn ⟨e,he,bad⟩
  · intro hits x
    constructor
    · exact fun hx e _ => legal e x hx
    · intro ok
      by_contra hn
      obtain ⟨e,he,ha⟩ := hits {e | ¬ Accept e x} ⟨x,hn,rfl⟩
      exact ha (ok e he)

variable {V : Type*} (Scope : E → Set V)
def CoverEdges : Set (Set E) := {A | ∃ v : V, A = {e | v ∈ Scope e}}

theorem cover_recognition (S : Set E) :
    (∀ v : V, ∃ e ∈ S, v ∈ Scope e) ↔ Hits (CoverEdges Scope) S := by
  constructor
  · intro h A ha
    obtain ⟨v,rfl⟩ := ha
    obtain ⟨e,he,hv⟩ := h v
    exact ⟨e,he,hv⟩
  · intro h v
    obtain ⟨e,he,hv⟩ := h {e | v ∈ Scope e} ⟨v,rfl⟩
    exact ⟨e,he,hv⟩

variable {F : Type*} (D : F → Prop) (Violation : E → F → Prop)
def CostEdges : Set (Set E) := {A | ∃ d, D d ∧ A = {e | Violation e d}}

theorem cost_recognition (S : Set E) :
    (∀ d, D d → ∃ e ∈ S, Violation e d) ↔ Hits (CostEdges D Violation) S := by
  constructor
  · intro h A ha
    obtain ⟨d,hd,rfl⟩ := ha
    obtain ⟨e,he,hv⟩ := h d hd
    exact ⟨e,he,hv⟩
  · intro h d hd
    obtain ⟨e,he,hv⟩ := h {e | Violation e d} ⟨d,hd,rfl⟩
    exact ⟨e,he,hv⟩

theorem joint_recognition (legal : ∀ e x, x ∈ R → Accept e x) (S : Set E) :
    (ExactHard R Accept S ∧ (∀ v : V, ∃ e ∈ S, v ∈ Scope e) ∧
      (∀ d, D d → ∃ e ∈ S, Violation e d)) ↔
    Hits (HardEdges R Accept ∪ CoverEdges Scope ∪ CostEdges D Violation) S := by
  rw [hard_recognition R Accept legal, cover_recognition Scope, cost_recognition D Violation]
  constructor
  · rintro ⟨h1,h2,h3⟩ A ((ha | ha) | ha)
    · exact h1 A ha
    · exact h2 A ha
    · exact h3 A ha
  · intro h
    exact ⟨fun A ha => h A (Or.inl (Or.inl ha)),
      fun A ha => h A (Or.inl (Or.inr ha)),
      fun A ha => h A (Or.inr ha)⟩

end Core

section RetainedGrade
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] (L : M →+ N)
variable (C : AddSubmonoid M)
def Saturated : Prop := ∀ x y : M, L x = L y → (x ∈ C ↔ y ∈ C)
def BothDirections (k : M) : Prop := k ∈ C ∧ -k ∈ C

theorem saturation_iff :
    Saturated L C ↔ ∀ k : M, L k = 0 → BothDirections C k := by
  constructor
  · intro s k hk
    have hk' : L (-k) = L 0 := by simp [hk]
    have hh : L k = L 0 := by simp [hk]
    exact ⟨(s k 0 hh).mpr C.zero_mem,(s (-k) 0 hk').mpr C.zero_mem⟩
  · intro h x y eq
    have e1 : L (y-x) = 0 := by simp [eq]
    have e2 : L (x-y) = 0 := by simp [eq]
    have hyx := (h (y-x) e1).1
    have hxy := (h (x-y) e2).1
    constructor
    · intro hx
      have hh := C.add_mem hyx hx
      simpa using hh
    · intro hy
      have hh := C.add_mem hxy hy
      simpa using hh

theorem grade_loss (k : M) (hk : L k = 0) (bad : k ∉ C) :
    ¬ Saturated L C := by
  intro hs
  exact bad ((saturation_iff L C).mp hs k hk).1

theorem full_palette_saturation {P : Type*} (CS : P → AddSubmonoid M) :
    (∀ p, Saturated L (CS p)) ↔ ∀ k, L k = 0 → ∀ p, BothDirections (CS p) k := by
  simp only [saturation_iff]
  exact ⟨fun h k hk p => h p k hk, fun h p k hk => h k hk p⟩

end RetainedGrade

section ExchangeLaw
variable {A B : Type*} (f : A → B → ℝ) (r : A → A → Prop)
def BalancedEdge : Prop := ∀ a a' : A, r a a' → ∀ b b' : B,
    f a b + f a' b' = f a' b + f a b'

theorem balance_from_exchange
    (h : ∀ a a' : A, r a a' → ∀ b b' : B,
    f a' b + f a b' ≤ f a b + f a' b') :
    BalancedEdge f r := by
  intro a a' hr b b'
  have h1 := h a a' hr b b'
  have h2 := h a a' hr b' b
  linarith

theorem edge_difference (h : BalancedEdge f r) (b b' : B) {a a' : A} (hr : r a a') :
    f a b - f a b' = f a' b - f a' b' := by
  have eq := h a a' hr b b'
  linarith

theorem path_difference (h : BalancedEdge f r) (b b' : B) {a a' : A}
    (p : Relation.EqvGen r a a') :
    f a b - f a b' = f a' b - f a' b' := by
  induction p with
  | rel x y e => exact edge_difference f r h b b' e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem path_additive (h : BalancedEdge f r) (connected : ∀ a a', Relation.EqvGen r a a')
    (a0 : A) (b0 : B) (a : A) (b : B) :
    f a b = (f a b0 - f a0 b0) + f a0 b := by
  have eq := path_difference f r h b b0 (connected a a0)
  linarith

theorem additive_balance (u : A → ℝ) (v : B → ℝ)
    (eq : ∀ a b, f a b = u a + v b) : BalancedEdge f r := by
  intro a a' hr b b'
  simp only [eq]
  ring

theorem additive_gauge {u u' : A → ℝ} {v v' : B → ℝ}
    (eq : ∀ a b, u a + v b = u' a + v' b) (a0 : A) (b0 : B) :
    ∀ a b, u a - u' a = u a0 - u' a0 ∧
      v b - v' b = -(u a0 - u' a0) := by
  intro a b
  have e1 := eq a b0
  have e2 := eq a0 b0
  have e3 := eq a0 b
  constructor <;> linarith

end ExchangeLaw

section Conservation
variable {I X : Type*} (w : I → X → ℤ) (r : X → X → Prop)
def InvariantAlong (S : Set I) : Prop := ∀ i ∈ S, ∀ x y, r x y → w i x = w i y

theorem invariant_path (S : Set I) (h : InvariantAlong w r S)
    (i : I) (hi : i ∈ S) {x y : X} (p : Relation.EqvGen r x y) :
    w i x = w i y := by
  induction p with
  | rel _ _ e => exact h i hi _ _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem invariant_recognition (S : Set I) (conn : ∀ x y, Relation.EqvGen r x y) :
    InvariantAlong w r S ↔ ∀ i ∈ S, ∀ x y, w i x = w i y := by
  constructor
  · intro h i hi x y
    exact invariant_path w r S h i hi (conn x y)
  · intro h i hi x y _
    exact h i hi x y

end Conservation

section FourPair
def TropicalTriple (a b c : ℤ) : Prop :=
  (a=b ∧ a≤c) ∨ (a=c ∧ a≤b) ∨ (b=c ∧ b≤a)

theorem first_native : TropicalTriple 0 0 1 := by unfold TropicalTriple; omega
theorem second_native : TropicalTriple 0 1 0 := by unfold TropicalTriple; omega
theorem combined_not_native : ¬ TropicalTriple (0+0) (0+1) (1+0) := by unfold TropicalTriple; omega
theorem smallest_tie (a b c : ℤ) (hab : a≤b) (hbc : b≤c) :
    TropicalTriple a b c ↔ a=b := by
  unfold TropicalTriple
  omega

theorem two_native_triples (a b c : ℤ) (hab : a≤b) (hbc : b≤c) :
    ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      TropicalTriple a₁ b₁ c₁ ∧ TropicalTriple a₂ b₂ c₂ ∧
      a=a₁+a₂ ∧ b=b₁+b₂ ∧ c=c₁+c₂ := by
  refine ⟨a,a,c,0,b-a,0,Or.inl ⟨rfl,hab.trans hbc⟩,Or.inr (Or.inl ⟨rfl,by omega⟩),?_⟩
  omega

end FourPair

section LinearObstruction
variable {E : Type*}
variable (C : E → Set ℝ)
theorem nonnegative_sum {S : Finset E} {z : E → ℝ} (hz : ∀ e ∈ S, z e ∈ C e)
    (h : ∀ e ∈ S, ∀ c ∈ C e, 0 ≤ c) :
    0 ≤ ∑ e ∈ S, z e := by
  exact Finset.sum_nonneg (fun e he => h e he _ (hz e he))

theorem negative_total_requires_local_violation {S : Finset E} {z : E → ℝ}
    (hz : ∀ e ∈ S, z e ∈ C e)
    (neg : ∑ e ∈ S, z e < 0) : ∃ e ∈ S, ∃ c ∈ C e, c < 0 := by
  classical
  by_contra ht
  push_neg at ht
  have h := nonnegative_sum C hz ht
  linarith

end LinearObstruction

section MixedNative
abbrev Record := Fin 4 → Bool
def Feasible (x : Record) : Prop := x 0 ≠ x 1
def leftRecord (x : Record) : Record := Function.update (Function.update x 0 true) 1 false
def rightRecord (x : Record) : Record := Function.update (Function.update x 0 false) 1 true
def meetRecord (x y : Record) : Record := fun i => x i && y i
def joinRecord (x y : Record) : Record := fun i => x i || y i

theorem left_feasible (x : Record) : Feasible (leftRecord x) := by
  simp [Feasible,leftRecord,Function.update]
theorem right_feasible (x : Record) : Feasible (rightRecord x) := by
  simp [Feasible,rightRecord,Function.update]
theorem invalid_false_meet (x : Record) (h0 : x 0 = false) (h1 : x 1 = false) :
    meetRecord (leftRecord x) (rightRecord x) = x := by
  funext i
  fin_cases i <;> simp [meetRecord,leftRecord,rightRecord,Function.update,h0,h1]
theorem invalid_true_join (x : Record) (h0 : x 0 = true) (h1 : x 1 = true) :
    joinRecord (leftRecord x) (rightRecord x) = x := by
  funext i
  fin_cases i <;> simp [joinRecord,leftRecord,rightRecord,Function.update,h0,h1]

theorem lattice_type_cannot_exclude (P : Record → Prop) (hr : ∀ x, Feasible x → P x)
    (hm : ∀ x y, P x → P y → P (meetRecord x y))
    (hj : ∀ x y, P x → P y → P (joinRecord x y)) : ∀ x, P x := by
  intro x
  by_cases h : Feasible x
  · exact hr x h
  · have eq : x 0 = x 1 := by simpa [Feasible] using h
    have hL := hr _ (left_feasible x)
    have hR := hr _ (right_feasible x)
    cases hx : x 0
    · have hy : x 1 = false := eq.symm.trans hx
      rw [←invalid_false_meet x hx hy]
      exact hm _ _ hL hR
    · have hy : x 1 = true := eq.symm.trans hx
      rw [←invalid_true_join x hx hy]
      exact hj _ _ hL hR

def refRecord : Record := fun i => decide (i = 0)
def cost (x : Record) : ℤ := if x 2 = x 3 then 0 else 1
def Count (S : Finset (Fin 4)) (x : Record) : ℤ := ∑ i ∈ S, if x i then 1 else 0

theorem ref_feasible : Feasible refRecord := by simp [Feasible,refRecord]
theorem updated_feasible (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    Feasible (Function.update refRecord j true) := by
  simp [Feasible,Function.update,Ne.symm h0,Ne.symm h1,refRecord]

theorem count_change (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ S) (hj0 : j ≠ 0) :
    Count S (Function.update refRecord j true) = Count S refRecord + 1 := by
  classical
  unfold Count
  rw [←Finset.sum_erase_add _ _ hj,←Finset.sum_erase_add _ _ hj]
  have hs : (∑ i ∈ S.erase j, if Function.update refRecord j true i then (1:ℤ) else 0) =
      ∑ i ∈ S.erase j, if refRecord i then (1:ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have neq := (Finset.mem_erase.mp hi).1
    simp [Function.update,neq]
  rw [hs]
  simp [Function.update,refRecord,hj0]

theorem constant_sum_excludes (S : Finset (Fin 4))
    (h : ∀ x y, Feasible x → Feasible y → Count S x = Count S y)
    (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) : j ∉ S := by
  intro hj
  have eq := h (Function.update refRecord j true) refRecord (updated_feasible j h0 h1) ref_feasible
  rw [count_change S j hj h0] at eq
  omega

theorem constant_sum_not_y2 (S : Finset (Fin 4))
    (h : ∀ x y, Feasible x → Feasible y → Count S x = Count S y) : (2 : Fin 4) ∉ S := by
  exact constant_sum_excludes S h 2 (by decide) (by decide)

theorem constant_sum_not_y3 (S : Finset (Fin 4))
    (h : ∀ x y, Feasible x → Feasible y → Count S x = Count S y) : (3 : Fin 4) ∉ S := by
  exact constant_sum_excludes S h 3 (by decide) (by decide)

theorem const_sum_cost_same (S : Finset (Fin 4)) (g : Record → ℤ)
    (h : ∀ x y, Feasible x → Feasible y → Count S x = Count S y)
    (locality : ∀ x y : Record, (∀ i ∈ S, x i = y i) → g x = g y) :
    g (Function.update refRecord (2 : Fin 4) true) = g refRecord := by
  apply locality
  intro i hi
  have neq : i ≠ 2 := by
    intro eq
    exact constant_sum_not_y2 S h (eq ▸ hi)
  simp [Function.update,neq]

theorem cost_distinction :
    cost (Function.update refRecord (2 : Fin 4) true) ≠ cost refRecord := by
  simp [cost,refRecord,Function.update]

theorem pure_exchange_types_fail {E : Type*} (I : Finset E)
    (S : E → Finset (Fin 4)) (g : E → Record → ℤ)
    (h : ∀ e ∈ I, ∀ x y, Feasible x → Feasible y → Count (S e) x = Count (S e) y)
    (lc : ∀ e ∈ I, ∀ x y : Record, (∀ i ∈ S e, x i = y i) → g e x = g e y) :
    ¬ (∀ x, Feasible x → cost x = ∑ e ∈ I, g e x) := by
  intro he
  apply cost_distinction
  rw [he _ (updated_feasible 2 (by decide) (by decide)), he _ ref_feasible]
  apply Finset.sum_congr rfl
  intro e hm
  exact const_sum_cost_same (S e) (g e) (h e hm) (lc e hm)

end MixedNative
end LawRecognition
