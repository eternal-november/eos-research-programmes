import Mathlib
namespace JointThreshold
universe u v w
section Spectrum
variable {L : Type u} [CompleteLattice L] {I : Type v}
def pattern (g : I→L) (t : L) : Set I := {i | t ≤ g i}
def meetGrade (g : I→L) (J : Set I) : L := ⨅ i : J,g i
def occurs (g : I→L) (J : Set I) : Prop := ∃ t,pattern g t=J
theorem meet_le_member (g : I→L) {J : Set I} {i : I} (h : i∈J) :
    meetGrade g J ≤ g i := iInf_le (fun i : J => g i) ⟨i,h⟩
theorem threshold_le_meet (g : I→L) {J : Set I} {t : L}
    (h : J⊆pattern g t) : t ≤ meetGrade g J := by
  apply le_iInf
  intro i
  exact h i.2
theorem included_at_meet (g : I→L) (J : Set I) :
    J⊆pattern g (meetGrade g J) := by
  intro i h
  exact meet_le_member g h
theorem meet_pattern_exact (g : I→L) (J : Set I)
    (h : ∀ i∉J,¬meetGrade g J ≤ g i) : pattern g (meetGrade g J)=J := by
  apply Set.Subset.antisymm _ (included_at_meet g J)
  intro i hi
  by_contra hn
  exact h i hn hi
theorem occurs_iff (g : I→L) (J : Set I) :
    occurs g J ↔ ∀ i∉J,¬meetGrade g J ≤ g i := by
  constructor
  · rintro ⟨t,h⟩ i hi hm
    have ht : t ≤ meetGrade g J := by
      apply threshold_le_meet g
      rw [h]
    have hh : i∈pattern g t := ht.trans hm
    rw [h] at hh
    exact hi hh
  · intro h
    exact ⟨meetGrade g J,meet_pattern_exact g J h⟩
theorem not_occurs_iff (g : I→L) (J : Set I) :
    ¬occurs g J ↔ ∃ i∉J,meetGrade g J ≤ g i := by
  rw [occurs_iff]
  classical
  push_neg
  rfl
theorem all_occurs (g : I→L) : occurs g Set.univ := by
  refine ⟨⊥,?_⟩
  ext i
  simp [pattern]
theorem empty_pattern_iff (g : I→L) :
    occurs g ∅ ↔ ∀ i,g i≠⊤ := by
  rw [occurs_iff]
  have hm : meetGrade g (∅ : Set I)=⊤ := by
    apply top_unique
    apply le_iInf
    intro i
    exact False.elim i.2
  simp [hm]
theorem pattern_antitone (g : I→L) {t s : L} (h : t ≤ s) :
    pattern g s⊆pattern g t := by
  intro i hi
  exact h.trans hi
theorem pattern_join (g : I→L) (t s : L) :
    pattern g (t⊔s)=pattern g t∩pattern g s := by
  ext i
  simp [pattern,sup_le_iff]
theorem repeated_grade_no_separation (g : I→L) {i j : I} (h : g i=g j)
    (t : L) : i∈pattern g t ↔ j∈pattern g t := by simp [pattern,h]
theorem exact_spectrum_via_meets {M : Type w} [CompleteLattice M]
    (g : I→L) (g' : I→M)
    (h : ∀ J i,meetGrade g J ≤ g i ↔ meetGrade g' J ≤ g' i) :
    ∀ J,occurs g J↔occurs g' J := by
  intro J
  rw [occurs_iff,occurs_iff]
  simp_rw [h]
theorem exact_spectrum_via_surjection {M : Type w} [CompleteLattice M]
    (g : I→L) (g' : I→M) (f : L→M) (hs : Function.Surjective f)
    (h : ∀ t i,t ≤ g i↔f t ≤ g' i) :
    ∀ J,occurs g J↔occurs g' J := by
  intro J
  constructor
  · rintro ⟨t,ht⟩
    use f t
    ext i
    rw [← ht]
    exact (h t i).symm
  · rintro ⟨s,ht⟩
    obtain ⟨t,rfl⟩ := hs s
    use t
    ext i
    rw [← ht]
    exact h t i
theorem exact_spectrum_via_witnesses {M : Type w} [CompleteLattice M]
    (g : I→L) (g' : I→M) (f : L→M)
    (hreflect : ∀ t i,t ≤ g i↔f t ≤ g' i)
    (hnew : ∀ s : M,∃ t : L,∀ i,s ≤ g' i↔t ≤ g i) :
    ∀ J,occurs g J↔occurs g' J := by
  intro J
  constructor
  · rintro ⟨t,ht⟩
    use f t
    ext i
    rw [← ht]
    exact (hreflect t i).symm
  · rintro ⟨s,ht⟩
    obtain ⟨t,hh⟩ := hnew s
    use t
    ext i
    rw [← ht]
    exact (hh i).symm
end Spectrum

section Cut
variable {L : Type u} [CompleteLattice L] {M : Type v} [CompleteLattice M] {X : Type w}
def cut (g : X→L) (t : L) : Set X := {x | t ≤ g x}
theorem regrade_cut_union (g : X→L) (f : L→M) (hf : Monotone f) (h : M) :
    cut (f∘g) h=⋃ t : {t : L // h ≤ f t},cut g t := by
  ext x
  constructor
  · intro hx
    refine Set.mem_iUnion.mpr ⟨⟨g x,hx⟩,?_⟩
    exact le_refl _
  · intro hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
    exact t.2.trans (hf ht)
theorem cut_iInf_index_join (g : X→L) {A : Type v} (t : A→L) :
    (⋂ a,cut g (t a))=cut g (⨆ a,t a) := by
  ext x
  simp [cut,iSup_le_iff]
theorem common_regrade_cut (g : X→L) (f : L→M) (v : M)
    (t : L) (h : ∀ x,v ≤ f (g x)↔t ≤ g x) :
    cut (f∘g) v=cut g t := by
  ext x
  exact h x
theorem same_pattern_same_records {I : Type v} (g : I→L) (r : X→I)
    (t s : L) (h : pattern g t=pattern g s) :
    cut (g∘r) t=cut (g∘r) s := by
  ext x
  change r x∈pattern g t ↔ r x∈pattern g s
  rw [h]
theorem cut_naturality {Y : Type w} (g : X→L) (h : Y→L) (f : X→Y)
    (hf : ∀ x,g x ≤ h (f x)) (t : L) :
    Set.MapsTo f (cut g t) (cut h t) := by
  intro x hx
  exact hx.trans (hf x)
end Cut

section Contributions
variable {L : Type u} [CompleteLattice L] {P : Type v} {I : Type w}
theorem profile_join (g : I→L) (idx : P→I) :
    (⨆ p,g (idx p))=⨆ i : Set.range idx,g i := by
  apply le_antisymm
  · apply iSup_le
    intro p
    exact le_iSup_of_le ⟨idx p,⟨p,rfl⟩⟩ (le_refl _)
  · apply iSup_le
    rintro ⟨i,⟨p,rfl⟩⟩
    exact le_iSup (fun p=>g (idx p)) p
theorem exact_class_grade (g : P→L) (old : L) (p : P)
    (hp : g p=old) :
    (⨆ p,g p)=old ↔ ∀ p,g p ≤ old := by
  constructor
  · intro h q
    rw [← h]
    exact le_iSup _ q
  · intro h
    apply le_antisymm (iSup_le h)
    rw [← hp]
    exact le_iSup _ p
theorem coend_grade_inflates (g : P→L) (old : L)
    (h : ∃ p,¬g p ≤ old) : (⨆ p,g p)≠old := by
  rintro he
  obtain ⟨p,hp⟩ := h
  apply hp
  rw [← he]
  exact le_iSup _ p
theorem class_grade_after_join_map {M : Type u} [CompleteLattice M] (f : L→M)
    (hf : ∀ g : P→L,f (⨆ p,g p)=⨆ p,f (g p))
    (g : P→L) : f (⨆ p,g p)=⨆ p,f (g p) := hf g
theorem action_equations_on_complete_generators
    (T S : L→L) (g : I→L)
    (hgen : ∀ x : L,∃ J : Set I,x=⨆ i:J,g i)
    (hT : ∀ J : Set I,T (⨆ i:J,g i)=⨆ i:J,T (g i))
    (hS : ∀ J : Set I,S (⨆ i:J,g i)=⨆ i:J,S (g i))
    (h : ∀ i,T (g i)=S (g i)) : T=S := by
  funext x
  obtain ⟨J,rfl⟩ := hgen x
  rw [hT,hS]
  simp_rw [h]
end Contributions

section BooleanCounter
def collapseAtom : Fin 4→Fin 3 := fun i=> if i.val ≤ 1 then 0 else if i.val=2 then 1 else 2
def branchOne : Finset (Fin 4) := {0,2}
def branchTwo : Finset (Fin 4) := {1,3}
theorem disjoint_branches : branchOne∩branchTwo=∅ := by decide
theorem overlap_after_collapse :
    (branchOne.image collapseAtom)∩(branchTwo.image collapseAtom)={0} := by decide
theorem old_incomparable : ¬ branchOne⊆branchTwo ∧ ¬ branchTwo⊆branchOne := by decide
theorem new_incomparable :
    ¬ branchOne.image collapseAtom⊆branchTwo.image collapseAtom ∧
    ¬ branchTwo.image collapseAtom⊆branchOne.image collapseAtom := by decide
theorem new_overlap_threshold :
    ({0}:Finset (Fin 3))⊆branchOne.image collapseAtom ∧
    ({0}:Finset (Fin 3))⊆branchTwo.image collapseAtom ∧
    ¬ ({0}:Finset (Fin 3))⊆(∅:Finset (Fin 3)) := by decide
theorem old_no_nonempty_overlap (g : Finset (Fin 4))
    (h1 : g⊆branchOne) (h2 : g⊆branchTwo) : g=∅ := by
  have h : g⊆branchOne∩branchTwo := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨h1 hx,h2 hx⟩
  rw [disjoint_branches] at h
  exact Finset.subset_empty.mp h
end BooleanCounter

section Walk
variable {A : Type u}
inductive Walk (R : A→A→Prop) : ℕ→A→A→Prop
  | nil (x : A) : Walk R 0 x x
  | cons {n x y z} : R x y→Walk R n y z→Walk R (n+1) x z
theorem walk_map {B : Type v} {R : A→A→Prop} {S : B→B→Prop} (f : A→B)
    (h : ∀ x y,R x y→S (f x) (f y)) {n x y}
    (p : Walk R n x y) : Walk S n (f x) (f y) := by
  induction p with
  | nil z => exact Walk.nil _
  | cons hr p ih => exact Walk.cons (h _ _ hr) ih
theorem walk_concat {R : A→A→Prop} {m n x y z}
    (p : Walk R m x y) (q : Walk R n y z) : Walk R (n+m) x z := by
  induction p with
  | nil => simpa using q
  | cons hr p ih =>
    simpa [Nat.add_assoc] using Walk.cons hr (ih q)
theorem walk_pad {R : A→A→Prop} (hrefl : Reflexive R) {n x y}
    (p : Walk R n x y) (m : ℕ) : Walk R (n+m) x y := by
  induction m with
  | zero => simpa using p
  | succ m ih => exact Walk.cons (hrefl x) ih

def Block (R S : A→A→Prop) (x z : A) : Prop := ∃ y,R x y ∧ S y z
theorem edge_to_block {R S : A→A→Prop} (hr : Reflexive R) (hs : Reflexive S)
    {x y} (h : R x y∨S x y) : Block R S x y := by
  rcases h with h|h
  · exact ⟨y,h,hs y⟩
  · exact ⟨x,hr x,h⟩
theorem uniform_fixed_blocks {R S : A→A→Prop} (hr : Reflexive R) (hs : Reflexive S)
    {n x y} (p : Walk (fun x y=>R x y∨S x y) n x y) :
    Walk (Block R S) n x y := walk_map id (fun _ _ h=>edge_to_block hr hs h) p
theorem block_reflexive {R S : A→A→Prop} (hr : Reflexive R) (hs : Reflexive S) :
    Reflexive (Block R S) := fun x=>⟨x,hr x,hs x⟩
theorem uniform_blocks_of_bounded_diameter {R S : A→A→Prop}
    (hr : Reflexive R) (hs : Reflexive S) (n : ℕ) {x y : A}
    (h : ∃ k ≤ n,Walk (fun x y=>R x y∨S x y) k x y) :
    Walk (Block R S) n x y := by
  obtain ⟨k,hk,p⟩ := h
  have q := walk_pad (block_reflexive hr hs) (uniform_fixed_blocks hr hs p) (n-k)
  simpa only [Nat.add_sub_of_le hk] using q
end Walk
section Product
variable {I : Type u} {A : I→Type v}
def ProductRel (R : ∀ i,A i→A i→Prop) (x y : ∀ i,A i) : Prop := ∀ i,R i (x i) (y i)
theorem coordinate_walk_projection (R S : ∀ i,A i→A i→Prop)
    {n : ℕ} {x y : ∀ i,A i} (p : Walk (fun x y=>ProductRel R x y∨ProductRel S x y) n x y)
    (i : I) : Walk (fun a b=>R i a b∨S i a b) n (x i) (y i) := by
  induction p with
  | nil x => exact Walk.nil _
  | cons h p ih =>
    rcases h with h|h
    · exact Walk.cons (Or.inl (h i)) ih
    · exact Walk.cons (Or.inr (h i)) ih
theorem product_no_short_path (R S : ∀ i,A i→A i→Prop)
    {x y : ∀ i,A i} (i : I) (n : ℕ)
    (h : ∀ k ≤ n,¬Walk (fun a b=>R i a b∨S i a b) k (x i) (y i)) :
    ∀ k ≤ n,¬Walk (fun x y=>ProductRel R x y∨ProductRel S x y) k x y := by
  intro k hk hp
  exact h k hk (coordinate_walk_projection R S hp i)
end Product

section Quotient
variable {L : Type u} {M : Type v} [CompleteLattice L] [CompleteLattice M]
theorem exact_named_meet_via_test_reflection {I : Type w}
    (F : L→M) (hs : Function.Surjective F) (hm : Monotone F) (g : I→L)
    (hreflect : ∀ t i,F t ≤ F (g i)→t ≤ g i) :
    F (⨅ i,g i)=⨅ i,F (g i) := by
  apply le_antisymm
  · apply le_iInf
    intro i
    exact hm (iInf_le g i)
  · obtain ⟨t,ht⟩ := hs (⨅ i,F (g i))
    rw [← ht]
    apply hm
    apply le_iInf
    intro i
    apply hreflect t i
    rw [ht]
    exact iInf_le _ i
omit [CompleteLattice L] [CompleteLattice M] in
theorem equality_descends (F : L→M) (hs : Function.Surjective F)
    (s t : L→L) (s' t' : M→M)
    (h : s=t) (hsq : ∀ x,F (s x)=s' (F x)) (htq : ∀ x,F (t x)=t' (F x)) :
    s'=t' := by
  funext y
  obtain ⟨x,rfl⟩ := hs y
  rw [← hsq,← htq,h]
theorem transport_membership {A : Type w} (action : L→M) (cotensor : M→L)
    (h : GaloisConnection action cotensor) (g : A→M) (t : L) (i : A) :
    i∈pattern g (action t) ↔ i∈pattern (cotensor∘g) t := h t (g i)
theorem correlated_pattern_eq {A : Type w} (action : L→M) (cotensor : M→L)
    (h : GaloisConnection action cotensor) (g : A→M) (t : L) :
    pattern g (action t)=pattern (cotensor∘g) t := by
  ext i
  exact transport_membership action cotensor h g t i
end Quotient
section Principal
variable {B : Type u} {I : Type v} (R : B→I→Prop)
def IntWitness (i : I) : Prop := ∀ b,R b i
theorem no_common_exclusion {I : Type v} (R : Bool→I→Prop)
    (h : ∀ i,¬R true i∨¬R false i) : ¬∃ i,IntWitness R i := by
  rintro ⟨i,hi⟩
  rcases h i with hn|hn
  · exact hn (hi true)
  · exact hn (hi false)
end Principal
section ProductLift
variable {I : Type u} [DecidableEq I] {A : I→Type v}
theorem coord_step_lift (R : ∀ i,A i→A i→Prop) (hrefl : ∀ i,Reflexive (R i))
    (base : ∀ j,A j) (i : I) (x y : A i) (h : R i x y) :
    ProductRel R (Function.update base i x) (Function.update base i y) := by
  intro j
  by_cases he : j=i
  · subst j
    simpa using h
  · simpa [Function.update_of_ne he] using hrefl j (base j)
theorem coordinate_walk_lift (R S : ∀ i,A i→A i→Prop)
    (hr : ∀ i,Reflexive (R i)) (hs : ∀ i,Reflexive (S i))
    (base : ∀ j,A j) (i : I) {n : ℕ} {x y : A i}
    (p : Walk (fun x y=>R i x y∨S i x y) n x y) :
    Walk (fun x y=>ProductRel R x y∨ProductRel S x y) n
      (Function.update base i x) (Function.update base i y) := by
  induction p with
  | nil x => exact Walk.nil _
  | cons h p ih =>
    rcases h with h|h
    · exact Walk.cons (Or.inl (coord_step_lift R hr base i _ _ h)) ih
    · exact Walk.cons (Or.inr (coord_step_lift S hs base i _ _ h)) ih
end ProductLift

section ReflectedAdjoints
variable {L L' M M' : Type u} [CompleteLattice L] [CompleteLattice L']
    [CompleteLattice M] [CompleteLattice M']
theorem cotensor_exact_via_reflection
    (F : L→L') (G : M→M') (hs : Function.Surjective F)
    (hf : Monotone F) (hg : Monotone G)
    (a : L→M) (a' : L'→M') (r : M→L) (r' : M'→L')
    (h : GaloisConnection a r) (h' : GaloisConnection a' r')
    (equiv : ∀ x,a' (F x)=G (a x)) (y : M)
    (reflect : ∀ x,G (a x) ≤ G y→a x ≤ y) :
    F (r y)=r' (G y) := by
  apply le_antisymm
  · apply (h' _ _).mp
    rw [equiv]
    exact hg ((h _ _).mpr le_rfl)
  · obtain ⟨x,hx⟩ := hs (r' (G y))
    rw [← hx]
    apply hf
    apply (h _ _).mp
    apply reflect
    rw [← equiv,hx]
    exact (h' _ _).mpr le_rfl
end ReflectedAdjoints
end JointThreshold
