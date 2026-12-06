import Mathlib

open Set BigOperators
namespace NativeOrderCoherence

section Implications
variable {P : Type*}

def Down (r : P → P → Prop) (A : Set P) : Prop :=
  ∀ ⦃x y⦄, r x y → y ∈ A → x ∈ A

theorem down_empty (r : P → P → Prop) : Down r ∅ := by
  intro x y _ hy
  exact hy.elim

theorem down_univ (r : P → P → Prop) : Down r Set.univ := by
  intro x y _ _
  trivial

theorem down_inter (r : P → P → Prop) (A B : Set P)
    (hA : Down r A) (hB : Down r B) : Down r (A ∩ B) := by
  intro x y h xy
  exact ⟨hA h xy.1,hB h xy.2⟩

theorem down_union (r : P → P → Prop) (A B : Set P)
    (hA : Down r A) (hB : Down r B) : Down r (A ∪ B) := by
  intro x y h hy
  exact hy.elim (fun ha => Or.inl (hA h ha)) (fun hb => Or.inr (hB h hb))

theorem down_reflTransGen_iff (r : P → P → Prop) (A : Set P) :
    Down (Relation.ReflTransGen r) A ↔ Down r A := by
  constructor
  · intro h x y hxy hy
    exact h (Relation.ReflTransGen.single hxy) hy
  · intro h x y hxy
    induction hxy using Relation.ReflTransGen.trans_induction_on with
    | refl => exact id
    | single hxy => exact h hxy
    | trans _ _ ih1 ih2 => exact ih1 ∘ ih2

theorem equivalent_bits (r : P → P → Prop) (A : Set P)
    (h : Down (Relation.ReflTransGen r) A) {x y : P}
    (hxy : Relation.ReflTransGen r x y) (hyx : Relation.ReflTransGen r y x) :
    x ∈ A ↔ y ∈ A := ⟨h hyx,h hxy⟩

def PullRel (r : P → P → Prop) (M : Set (P → P)) (x y : P) : Prop :=
  ∃ f ∈ M, ∃ u v, r u v ∧ x = f u ∧ y = f v

theorem pullRel_exact (r : P → P → Prop) (M : Set (P → P)) (A : Set P) :
    Down (PullRel r M) A ↔ ∀ f ∈ M,Down r (f ⁻¹' A) := by
  constructor
  · intro h f hf x y hr hy
    exact h ⟨f,hf,x,y,hr,rfl,rfl⟩ hy
  · intro h x y hr hy
    obtain ⟨f,hf,u,v,huv,rfl,rfl⟩ := hr
    exact h f hf huv hy

theorem pullback_closure_exact (r : P → P → Prop) (M : Set (P → P)) (A : Set P) :
    Down (Relation.ReflTransGen (PullRel r M)) A ↔
      ∀ f ∈ M,Down r (f ⁻¹' A) :=
  (down_reflTransGen_iff _ _).trans (pullRel_exact r M A)

theorem pullback_closed_stable (r : P → P → Prop) (M : Set (P → P))
    (hM : ∀ f ∈ M,∀ g ∈ M, f ∘ g ∈ M) (A : Set P)
    (hA : ∀ f ∈ M,Down r (f ⁻¹' A)) (t : P → P) (ht : t ∈ M) :
    ∀ f ∈ M,Down r (f ⁻¹' (t ⁻¹' A)) := by
  intro f hf
  exact hA (t ∘ f) (hM t ht f hf)

theorem stable_family_in_largest (r : P → P → Prop) (M : Set (P → P))
    (C : Set (Set P)) (hC : ∀ A∈C,Down r A)
    (hSt : ∀ A∈C,∀ f∈M, f ⁻¹' A ∈ C) :
    ∀ A∈C,Down (Relation.ReflTransGen (PullRel r M)) A := by
  intro A ha
  apply (pullback_closure_exact r M A).mpr
  exact fun f hf => hC _ (hSt A ha f hf)

end Implications

section Generated
variable {P : Type*}

def SigPre (D : Set (Set P)) (x y : P) : Prop :=
  ∀ A∈D, y∈A → x∈A

theorem sigPre_refl (D : Set (Set P)) (x : P) : SigPre D x x :=
  fun _ _ h => h

theorem sigPre_trans (D : Set (Set P)) {x y z : P}
    (hxy : SigPre D x y) (hyz : SigPre D y z) : SigPre D x z :=
  fun A hA hz => hxy A hA (hyz A hA hz)

theorem sigPre_contains_order (r : P → P → Prop) (D : Set (Set P))
    (hD : ∀ A∈D,Down r A) {x y : P} (hxy : r x y) : SigPre D x y :=
  fun A hA hy => hD A hA hxy hy

theorem sigPre_antitone (D E : Set (Set P)) (h : D ⊆ E) :
    ∀ ⦃x y⦄, SigPre E x y → SigPre D x y := by
  intro x y hxy A hA hy
  exact hxy A (h hA) hy

theorem generator_is_down (D : Set (Set P)) (A : Set P) (hA : A∈D) :
    Down (SigPre D) A := by
  intro x y hxy hy
  exact hxy A hA hy

def LowerAt (D : Set (Set P)) (y : P) : Set P := {x | SigPre D x y}

theorem lowerAt_eq_inter (D : Set (Set P)) (y : P) :
    LowerAt D y = ⋂ A ∈ {A∈D | y∈A},A := by
  ext x
  simp only [LowerAt,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_sep_iff,SigPre]
  exact ⟨fun h _ hA => h _ hA.1 hA.2,fun h A hA hy => h A ⟨hA,hy⟩⟩

theorem lowerAt_down (D : Set (Set P)) (y : P) : Down (SigPre D) (LowerAt D y) :=
  by intro x z hxy hy; exact sigPre_trans D hxy hy

theorem down_eq_union_principal (D : Set (Set P)) (A : Set P)
    (hA : Down (SigPre D) A) : A = ⋃ y ∈ A,LowerAt D y := by
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,sigPre_refl D x⟩⟩
  · intro hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hyA,hxy⟩ := Set.mem_iUnion.mp hy
    exact hA hxy hyA

def BoundedFamily (C : Set (Set P)) : Prop :=
  ∅ ∈ C ∧ Set.univ ∈ C ∧
  (∀ A∈C,∀ B∈C,A∩B∈C) ∧ (∀ A∈C,∀ B∈C,A∪B∈C)

theorem down_family_bounded (r : P → P → Prop) :
    BoundedFamily {A : Set P | Down r A} :=
  ⟨down_empty r,down_univ r,fun A hA B hB => down_inter r A B hA hB,
    fun A hA B hB => down_union r A B hA hB⟩

theorem family_finite_inter (C : Set (Set P)) (hC : BoundedFamily C)
    {I : Type*} (s : Finset I) (A : I → Set P) (hA : ∀ i∈s,A i∈C) :
    (⋂ i ∈ s,A i) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.2.1
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact hC.2.2.1 _ (hA a (Finset.mem_insert_self _ _)) _
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem family_finite_union (C : Set (Set P)) (hC : BoundedFamily C)
    {I : Type*} (s : Finset I) (A : I → Set P) (hA : ∀ i∈s,A i∈C) :
    (⋃ i ∈ s,A i) ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.1
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact hC.2.2.2 _ (hA a (Finset.mem_insert_self _ _)) _
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem generated_downsets_minimal [Finite P] (D C : Set (Set P))
    (hC : BoundedFamily C) (hD : D⊆C)
    (A : Set P) (hA : Down (SigPre D) A) : A∈C := by
  classical
  have H : ∀ y : P,LowerAt D y∈C := by
    intro y
    let s := (Set.toFinite {B∈D | y∈B}).toFinset
    have he : (s : Set (Set P)) = {B∈D | y∈B} := Set.Finite.coe_toFinset _
    rw [lowerAt_eq_inter,←he]
    exact family_finite_inter C hC s id (fun i hi => hD (by
      have hh : i ∈ (s : Set (Set P)) := hi
      rw [he] at hh
      exact hh.1))
  let s := (Set.toFinite A).toFinset
  have he : (s : Set P) = A := Set.Finite.coe_toFinset _
  rw [down_eq_union_principal D A hA,←he]
  exact family_finite_union C hC s (LowerAt D) (fun i _ => H i)

def Generated (D : Set (Set P)) : Set (Set P) :=
  {A | ∀ C,BoundedFamily C → D⊆C → A∈C}

theorem generated_exact [Finite P] (D : Set (Set P)) :
    Generated D = {A | Down (SigPre D) A} := by
  ext A
  constructor
  · intro h
    exact h _ (down_family_bounded _) (fun B hB => generator_is_down D B hB)
  · intro h C hC hD
    exact generated_downsets_minimal D C hC hD A h

theorem bounded_family_relation_exact [Finite P] (C : Set (Set P)) (hC : BoundedFamily C) :
    C = {A | Down (SigPre C) A} := by
  ext A
  exact ⟨generator_is_down C A,generated_downsets_minimal C C hC (Subset.refl _) A⟩

theorem relation_recovered_from_downsets (r : P → P → Prop)
    (hr : Reflexive r) (ht : Transitive r) (x y : P) :
    SigPre {A | Down r A} x y ↔ r x y := by
  constructor
  · intro h
    have hA : Down r {z | r z y} := by intro z w hz hw; exact ht hz hw
    exact h _ hA (hr y)
  · exact sigPre_contains_order r _ (fun A hA => hA)

def Orbit (D : Set (Set P)) (M : Set (P → P)) : Set (Set P) :=
  {A | ∃ B∈D,∃ f∈M,A=f ⁻¹' B}

theorem seed_subset_orbit (D : Set (Set P)) (M : Set (P → P))
    (hi : id ∈ M) : D⊆Orbit D M := by
  intro A hA
  exact ⟨A,hA,id,hi,rfl⟩

theorem orbit_closed (D : Set (Set P)) (M : Set (P → P))
    (hm : ∀ f∈M,∀ g∈M,f∘g∈M) (A : Set P) (hA : A∈Orbit D M)
    (f : P → P) (hf : f∈M) : f ⁻¹' A ∈ Orbit D M := by
  obtain ⟨B,hB,g,hg,rfl⟩ := hA
  exact ⟨B,hB,g∘f,hm g hg f hf,rfl⟩

theorem orbit_sig_invariant (D : Set (Set P)) (M : Set (P → P))
    (hm : ∀ f∈M,∀ g∈M,f∘g∈M)
    (t : P → P) (ht : t∈M) {x y : P}
    (hxy : SigPre (Orbit D M) x y) : SigPre (Orbit D M) (t x) (t y) := by
  intro A hA hy
  exact hxy _ (orbit_closed D M hm A hA t ht) hy

theorem invariant_preimage (r : P → P → Prop) (t : P → P)
    (ht : ∀ ⦃x y⦄, r x y → r (t x) (t y))
    (A : Set P) (hA : Down r A) : Down r (t ⁻¹' A) :=
  by intro x y hxy hy; exact hA (ht hxy) hy

theorem preimage_closure_implies_invariant (C : Set (Set P)) (t : P → P)
    (hc : ∀ A∈C,t ⁻¹' A∈C) {x y : P} (h : SigPre C x y) :
    SigPre C (t x) (t y) :=
  fun A hA hy => h _ (hc A hA) hy

theorem stable_generated_minimal [Finite P] (D C : Set (Set P))
    (M : Set (P → P)) (hC : BoundedFamily C) (hD : D⊆C)
    (hSt : ∀ A∈C,∀ f∈M,f ⁻¹' A∈C)
    (A : Set P) (ha : Down (SigPre (Orbit D M)) A) : A∈C := by
  apply generated_downsets_minimal _ C hC _ A ha
  rintro B ⟨B',hB',f,hf,rfl⟩
  exact hSt B' (hD hB') f hf

end Generated

section Faithful
variable {P U : Type*}

def EqClassHits (r : P → P → Prop) (S : Set P) : Prop :=
  ∀ p,∃ s∈S,r p s ∧ r s p

def RestrictsInjectively (r : P → P → Prop) (S : Set P) : Prop :=
  ∀ A B : Set P, Down r A → Down r B → A∩S=B∩S → A=B

theorem class_hits_injective (r : P → P → Prop) (S : Set P)
    (h : EqClassHits r S) : RestrictsInjectively r S := by
  intro A B hA hB he
  ext p
  obtain ⟨s,hs,hps,hsp⟩ := h p
  constructor
  · intro hp
    have hsA : s∈A∩S := ⟨hA hsp hp,hs⟩
    rw [he] at hsA
    exact hB hps hsA.1
  · intro hp
    have hsB : s∈B∩S := ⟨hB hsp hp,hs⟩
    rw [←he] at hsB
    exact hA hps hsB.1

theorem principal_down_abs (r : P → P → Prop) (ht : Transitive r) (p : P) :
    Down r {x | r x p} := by intro x y hxy hy; exact ht hxy hy

theorem strict_principal_down (r : P → P → Prop) (ht : Transitive r) (p : P) :
    Down r {x | r x p ∧ ¬ r p x} := by
  intro x y hxy hy
  exact ⟨ht hxy hy.1,fun hpx => hy.2 (ht hpx hxy)⟩

theorem misses_class_not_injective (r : P → P → Prop) (S : Set P)
    (hr : Reflexive r) (ht : Transitive r) (p : P)
    (hm : ¬ ∃ s∈S,r p s ∧ r s p) : ¬ RestrictsInjectively r S := by
  intro h
  let A : Set P := {x | r x p}
  let B : Set P := {x | r x p ∧ ¬ r p x}
  have he : A∩S=B∩S := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      exact ⟨⟨hx,fun hpx => hm ⟨x,hs,hpx,hx⟩⟩,hs⟩
    · rintro ⟨hx,hs⟩
      exact ⟨hx.1,hs⟩
  have hAB := h A B (principal_down_abs r ht p) (strict_principal_down r ht p) he
  have hp : p∈A := hr p
  rw [hAB] at hp
  exact hp.2 (hr p)

theorem restriction_iff_hit (r : P → P → Prop) (S : Set P)
    (hr : Reflexive r) (ht : Transitive r) :
    RestrictsInjectively r S ↔ EqClassHits r S := by
  constructor
  · intro h p
    by_contra hn
    exact misses_class_not_injective r S hr ht p hn h
  · exact class_hits_injective r S

theorem preimage_equality_iff_inter_range (f : U → P) (A B : Set P) :
    f ⁻¹' A=f ⁻¹' B ↔ A∩Set.range f=B∩Set.range f := by
  constructor
  · intro h
    ext p
    constructor
    · rintro ⟨hp,⟨u,rfl⟩⟩
      have hu : u∈f ⁻¹' A := hp
      rw [h] at hu
      exact ⟨hu,⟨u,rfl⟩⟩
    · rintro ⟨hp,⟨u,rfl⟩⟩
      have hu : u∈f ⁻¹' B := hp
      rw [←h] at hu
      exact ⟨hu,⟨u,rfl⟩⟩
  · intro h
    ext u
    constructor
    · intro hu
      have hh : f u∈A∩Set.range f := ⟨hu,⟨u,rfl⟩⟩
      rw [h] at hh
      exact hh.1
    · intro hu
      have hh : f u∈B∩Set.range f := ⟨hu,⟨u,rfl⟩⟩
      rw [←h] at hh
      exact hh.1

theorem generated_faithful_iff [Finite P] (D : Set (Set P)) (f : U → P) :
    (∀ A B : Set P,A∈Generated D → B∈Generated D →
        f ⁻¹' A=f ⁻¹' B → A=B) ↔ EqClassHits (SigPre D) (Set.range f) := by
  rw [←restriction_iff_hit _ _ (sigPre_refl D) (fun _ _ _ => sigPre_trans D)]
  unfold RestrictsInjectively
  rw [generated_exact]
  constructor
  · intro h A B hA hB he
    exact h A B hA hB ((preimage_equality_iff_inter_range f A B).mpr he)
  · intro h A B hA hB he
    exact h A B hA hB ((preimage_equality_iff_inter_range f A B).mp he)

theorem native_mark_lift_iff (r : P → P → Prop)
    (hr : Reflexive r) (ht : Transitive r) (f : U → P) (V : Set U) :
    (∃ A,Down r A ∧ f ⁻¹' A=V) ↔
      ∀ u v,r (f u) (f v) → v∈V → u∈V := by
  constructor
  · rintro ⟨A,hA,rfl⟩ u v huv hv
    exact hA huv hv
  · intro h
    let A : Set P := {p | ∃ v∈V,r p (f v)}
    refine ⟨A,?_,?_⟩
    · intro x y hxy hy
      obtain ⟨v,hv,hyv⟩ := hy
      exact ⟨v,hv,ht hxy hyv⟩
    · ext u
      constructor
      · rintro ⟨v,hv,huv⟩
        exact h u v huv hv
      · intro hu
        exact ⟨u,hu,hr (f u)⟩

end Faithful


section WidthObstruction
variable {P : Type*} [PartialOrder P]

def Separates (A : Set P) (p s : P) : Prop :=
  ¬ (p∈A ↔ s∈A)

theorem separates_iff_two_sides (A : Set P) (p s : P) :
    Separates A p s ↔ (s∈A ∧ p∉A) ∨ (p∈A ∧ s∉A) := by
  classical
  unfold Separates
  tauto

theorem missing_signature_iff (D : Set (Set P)) (S : Set P) (p : P) :
    (¬ ∃ s∈S,SigPre D p s ∧ SigPre D s p) ↔
      ∀ s∈S,∃ A∈D,Separates A p s := by
  classical
  constructor
  · intro h s hs
    by_contra hn
    apply h
    refine ⟨s,hs,?_,?_⟩
    · intro A hA hsA
      by_contra hpA
      exact hn ⟨A,hA,(separates_iff_two_sides _ _ _).mpr (Or.inl ⟨hsA,hpA⟩)⟩
    · intro A hA hpA
      by_contra hsA
      exact hn ⟨A,hA,(separates_iff_two_sides _ _ _).mpr (Or.inr ⟨hpA,hsA⟩)⟩
  · intro h
    rintro ⟨s,hs,hps,hsp⟩
    obtain ⟨A,hA,hsep⟩ := h s hs
    exact hsep ⟨hsp A hA,hps A hA⟩

theorem chain_initial_one (C : Finset P) (D : Set (Set P))
    (hC : ∀ x∈C,∀ y∈C,x≤y ∨ y≤x) (hD : ∀ A∈D,Down (·≤·) A)
    (p : P) :
    ∃ G : Finset (Set P),(G : Set (Set P))⊆D ∧ G.card≤1 ∧
      ∀ s∈C,(∃ A∈D,s∈A ∧ p∉A) → ∃ A∈G,s∈A ∧ p∉A := by
  classical
  let L := C.filter fun s => ∃ A∈D,s∈A ∧ p∉A
  by_cases he : L.Nonempty
  · obtain ⟨l,hl⟩ := Finset.exists_maximal he
    have hlf := Finset.mem_filter.mp hl.1
    obtain ⟨A,hA,hlA,hpA⟩ := hlf.2
    refine ⟨{A},by simpa,by simp,?_⟩
    intro s hs hx
    have hsL : s∈L := Finset.mem_filter.mpr ⟨hs,hx⟩
    have hsl : s≤l := by
      rcases hC s hs l hlf.1 with h | h
      · exact h
      · exact hl.2 hsL h
    exact ⟨A,Finset.mem_singleton_self _,hD A hA hsl hlA,hpA⟩
  · refine ⟨∅,by simp,by simp,?_⟩
    intro s hs hx
    exact False.elim (he ⟨s,Finset.mem_filter.mpr ⟨hs,hx⟩⟩)

theorem chain_final_one (C : Finset P) (D : Set (Set P))
    (hC : ∀ x∈C,∀ y∈C,x≤y ∨ y≤x) (hD : ∀ A∈D,Down (·≤·) A)
    (p : P) :
    ∃ G : Finset (Set P),(G : Set (Set P))⊆D ∧ G.card≤1 ∧
      ∀ s∈C,(∃ A∈D,p∈A ∧ s∉A) → ∃ A∈G,p∈A ∧ s∉A := by
  classical
  let L := C.filter fun s => ∃ A∈D,p∈A ∧ s∉A
  by_cases he : L.Nonempty
  · obtain ⟨l,hl⟩ := Finset.exists_minimal he
    have hlf := Finset.mem_filter.mp hl.1
    obtain ⟨A,hA,hpA,hlA⟩ := hlf.2
    refine ⟨{A},by simpa,by simp,?_⟩
    intro s hs hx
    have hsL : s∈L := Finset.mem_filter.mpr ⟨hs,hx⟩
    have hls : l≤s := by
      rcases hC s hs l hlf.1 with h | h
      · exact hl.2 hsL h
      · exact h
    exact ⟨A,Finset.mem_singleton_self _,hpA,fun hsA => hlA (hD A hA hls hsA)⟩
  · refine ⟨∅,by simp,by simp,?_⟩
    intro s hs hx
    exact False.elim (he ⟨s,Finset.mem_filter.mpr ⟨hs,hx⟩⟩)

theorem chain_two_marks (C : Finset P) (D : Set (Set P))
    (hC : ∀ x∈C,∀ y∈C,x≤y ∨ y≤x) (hD : ∀ A∈D,Down (·≤·) A)
    (p : P) (hsep : ∀ s∈C,∃ A∈D,Separates A p s) :
    ∃ G : Finset (Set P),(G : Set (Set P))⊆D ∧ G.card≤2 ∧
      ∀ s∈C,∃ A∈G,Separates A p s := by
  classical
  obtain ⟨L,hL,hcL,hlo⟩ := chain_initial_one C D hC hD p
  obtain ⟨U,hU,hcU,hup⟩ := chain_final_one C D hC hD p
  refine ⟨L∪U,?_,?_,?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with ha | ha
    · exact hL ha
    · exact hU ha
  · exact (Finset.card_union_le _ _).trans (by omega)
  · intro s hs
    obtain ⟨A,hA,ha⟩ := hsep s hs
    rcases (separates_iff_two_sides A p s).mp ha with h | h
    · obtain ⟨B,hB,hb⟩ := hlo s hs ⟨A,hA,h⟩
      exact ⟨B,Finset.mem_union_left _ hB,(separates_iff_two_sides _ _ _).mpr (Or.inl hb)⟩
    · obtain ⟨B,hB,hb⟩ := hup s hs ⟨A,hA,h⟩
      exact ⟨B,Finset.mem_union_right _ hB,(separates_iff_two_sides _ _ _).mpr (Or.inr hb)⟩

theorem chain_cover_small_obstruction {I : Type*} [Fintype I] (C : I → Finset P)
    (S : Set P) (D : Set (Set P)) (hCover : S⊆⋃ i,(C i : Set P))
    (hSub : ∀ i,(C i : Set P)⊆S)
    (hC : ∀ i,∀ x∈C i,∀ y∈C i,x≤y ∨ y≤x)
    (hD : ∀ A∈D,Down (·≤·) A)
    (p : P) (hsep : ∀ s∈S,∃ A∈D,Separates A p s) :
    ∃ G : Finset (Set P),(G : Set (Set P))⊆D ∧ G.card≤2*Fintype.card I ∧
      ∀ s∈S,∃ A∈G,Separates A p s := by
  classical
  choose G hG hcard hGS using fun i => chain_two_marks (C i) D (hC i) hD p
    (fun s hs => hsep s (hSub i hs))
  let G' := Finset.univ.biUnion G
  refine ⟨G',?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hA
    exact hG i hi
  · calc
      G'.card ≤ ∑ i : I,(G i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : I,2 := Finset.sum_le_sum (fun i _ => hcard i)
      _ = 2*Fintype.card I := by simp [Nat.mul_comm]
  · intro s hs
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hCover hs)
    obtain ⟨A,hA,h⟩ := hGS i s hi
    exact ⟨A,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hA⟩,h⟩

end WidthObstruction


section NativeExtensions
variable {P Q I : Type*} [PartialOrder P] [PartialOrder Q]

def Extension (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a : P → Q) (f : P → Q) : Prop :=
  Monotone f ∧ (∀ p∈S,f p=a p) ∧ ∀ i p,f (t i p)=u i (f p)

def LeastExtension (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a : P → Q) (f : P → Q) : Prop :=
  Extension t u S a f ∧ ∀ g,Extension t u S a g → ∀ p,f p≤g p

def GreatestExtension (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a : P → Q) (f : P → Q) : Prop :=
  Extension t u S a f ∧ ∀ g,Extension t u S a g → ∀ p,g p≤f p

def PairOp (u : I → Q → Q) (i : I) (p : Q×Q) : Q×Q :=
  (u i p.1,u i p.2)

def Diagonal (Q : Type*) : Set (Q×Q) := {p | p.1=p.2}

theorem pair_first_extension (u : I → Q → Q) :
    Extension (PairOp u) u (Diagonal Q) Prod.fst Prod.fst := by
  exact ⟨fun _ _ h=>h.1,fun _ _=>rfl,fun _ _=>rfl⟩

theorem pair_second_extension (u : I → Q → Q) :
    Extension (PairOp u) u (Diagonal Q) Prod.fst Prod.snd := by
  refine ⟨fun _ _ h=>h.2,?_,fun _ _=>rfl⟩
  intro p hp
  exact hp.symm

def IsBinaryInf (a b m : Q) : Prop :=
  m ≤ a ∧ m ≤ b ∧ (∀ z : Q, z ≤ a → z ≤ b → z ≤ m)

def IsBinarySup (a b m : Q) : Prop :=
  a ≤ m ∧ b ≤ m ∧ (∀ z : Q, a ≤ z → b ≤ z → m ≤ z)

theorem least_diagonal_is_actual_inf (u : I → Q → Q) (f : Q×Q → Q)
    (hf : LeastExtension (PairOp u) u (Diagonal Q) Prod.fst f) (a b : Q) :
    IsBinaryInf a b (f (a,b)) := by
  refine ⟨hf.2 _ (pair_first_extension u) (a,b),hf.2 _ (pair_second_extension u) (a,b),?_⟩
  intro z hza hzb
  have he : f (z,z)=z := hf.1.2.1 _ rfl
  rw [←he]
  exact hf.1.1 (show (z,z) ≤ (a,b) from ⟨hza,hzb⟩)

theorem greatest_diagonal_is_actual_sup (u : I → Q → Q) (f : Q×Q → Q)
    (hf : GreatestExtension (PairOp u) u (Diagonal Q) Prod.fst f) (a b : Q) :
    IsBinarySup a b (f (a,b)) := by
  refine ⟨hf.2 _ (pair_first_extension u) (a,b),hf.2 _ (pair_second_extension u) (a,b),?_⟩
  intro z haz hbz
  have he : f (z,z)=z := hf.1.2.1 _ rfl
  rw [←he]
  exact hf.1.1 (show (a,b) ≤ (z,z) from ⟨haz,hbz⟩)

theorem least_diagonal_forces_actual_inf_preservation (u : I → Q → Q) (f : Q×Q → Q)
    (hf : LeastExtension (PairOp u) u (Diagonal Q) Prod.fst f) (i : I) (a b : Q) :
    IsBinaryInf (u i a) (u i b) (u i (f (a,b))) := by
  have he := hf.1.2.2 i (a,b)
  change f (u i a,u i b)=u i (f (a,b)) at he
  rw [←he]
  exact least_diagonal_is_actual_inf u f hf _ _

theorem greatest_diagonal_forces_actual_sup_preservation (u : I → Q → Q) (f : Q×Q → Q)
    (hf : GreatestExtension (PairOp u) u (Diagonal Q) Prod.fst f) (i : I) (a b : Q) :
    IsBinarySup (u i a) (u i b) (u i (f (a,b))) := by
  have he := hf.1.2.2 i (a,b)
  change f (u i a,u i b)=u i (f (a,b)) at he
  rw [←he]
  exact greatest_diagonal_is_actual_sup u f hf _ _

end NativeExtensions

section InfExtensions
variable {P Q I : Type*} [PartialOrder P] [SemilatticeInf Q]

theorem binary_inf_unique (a b m : Q) (hm : IsBinaryInf a b m) : m=a⊓b :=
  le_antisymm (le_inf hm.1 hm.2.1) (hm.2.2 _ inf_le_left inf_le_right)

theorem least_diagonal_forces_inf_operation (u : I → Q → Q) (f : Q×Q → Q)
    (hf : LeastExtension (PairOp u) u (Diagonal Q) Prod.fst f) (i : I) (a b : Q) :
    u i (a⊓b)=u i a⊓u i b := by
  have he := binary_inf_unique _ _ _ (least_diagonal_is_actual_inf u f hf a b)
  have he' := binary_inf_unique _ _ _
    (least_diagonal_forces_actual_inf_preservation u f hf i a b)
  simpa [he] using he'

theorem extension_inf (t : I → P → P) (u : I → Q → Q) (S : Set P) (a : P → Q)
    (hu : ∀ i x y,u i (x⊓y)=u i x⊓u i y) (f g : P → Q)
    (hf : Extension t u S a f) (hg : Extension t u S a g) :
    Extension t u S a (fun p=>f p⊓g p) := by
  refine ⟨fun _ _ h=>inf_le_inf (hf.1 h) (hg.1 h),?_,?_⟩
  · intro p hp
    change f p⊓g p = a p
    rw [hf.2.1 p hp,hg.2.1 p hp,inf_idem]
  · intro i p
    change f (t i p)⊓g (t i p) = u i (f p⊓g p)
    rw [hf.2.2 i p,hg.2.2 i p,hu]

theorem finite_extension_has_least [Finite P] [Finite Q]
    (t : I → P → P) (u : I → Q → Q) (S : Set P) (a : P → Q)
    (hu : ∀ i x y,u i (x⊓y)=u i x⊓u i y)
    (hne : ∃ f,Extension t u S a f) :
    ∃ f,LeastExtension t u S a f := by
  classical
  let C := (Set.toFinite {f : P → Q | Extension t u S a f}).toFinset
  have hc : ∀ f : P → Q,f∈C ↔ Extension t u S a f := by
    intro f
    simp [C]
  have hC : C.Nonempty := by
    obtain ⟨f,hf⟩ := hne
    exact ⟨f,(hc f).mpr hf⟩
  obtain ⟨f,hf⟩ := Finset.exists_minimal hC
  refine ⟨f,(hc f).mp hf.1,?_⟩
  intro g hg p
  let k := fun x=>f x⊓g x
  have hk : k∈C := (hc k).mpr (extension_inf t u S a hu f g ((hc f).mp hf.1) hg)
  have hle : k≤f := fun x=>inf_le_left
  have hge := hf.2 hk hle
  exact (hge p).trans inf_le_right

theorem nonmeet_operation_has_feasible_no_least (u : I → Q → Q)
    (i : I) (a b : Q) (h : u i (a⊓b)≠u i a⊓u i b) :
    (∃ f,Extension (PairOp u) u (Diagonal Q) Prod.fst f) ∧
      ¬ ∃ f,LeastExtension (PairOp u) u (Diagonal Q) Prod.fst f := by
  refine ⟨⟨Prod.fst,pair_first_extension u⟩,?_⟩
  rintro ⟨f,hf⟩
  exact h (least_diagonal_forces_inf_operation u f hf i a b)

end InfExtensions

section SupExtensions
variable {P Q I : Type*} [PartialOrder P] [SemilatticeSup Q]

theorem binary_sup_unique (a b m : Q) (hm : IsBinarySup a b m) : m=a⊔b :=
  le_antisymm (hm.2.2 _ le_sup_left le_sup_right) (sup_le hm.1 hm.2.1)

theorem greatest_diagonal_forces_sup_operation (u : I → Q → Q) (f : Q×Q → Q)
    (hf : GreatestExtension (PairOp u) u (Diagonal Q) Prod.fst f) (i : I) (a b : Q) :
    u i (a⊔b)=u i a⊔u i b := by
  have he := binary_sup_unique _ _ _ (greatest_diagonal_is_actual_sup u f hf a b)
  have he' := binary_sup_unique _ _ _
    (greatest_diagonal_forces_actual_sup_preservation u f hf i a b)
  simpa [he] using he'

theorem extension_sup (t : I → P → P) (u : I → Q → Q) (S : Set P) (a : P → Q)
    (hu : ∀ i x y,u i (x⊔y)=u i x⊔u i y) (f g : P → Q)
    (hf : Extension t u S a f) (hg : Extension t u S a g) :
    Extension t u S a (fun p=>f p⊔g p) := by
  refine ⟨fun _ _ h=>sup_le_sup (hf.1 h) (hg.1 h),?_,?_⟩
  · intro p hp
    change f p⊔g p = a p
    rw [hf.2.1 p hp,hg.2.1 p hp,sup_idem]
  · intro i p
    change f (t i p)⊔g (t i p) = u i (f p⊔g p)
    rw [hf.2.2 i p,hg.2.2 i p,hu]

theorem finite_extension_has_greatest [Finite P] [Finite Q]
    (t : I → P → P) (u : I → Q → Q) (S : Set P) (a : P → Q)
    (hu : ∀ i x y,u i (x⊔y)=u i x⊔u i y)
    (hne : ∃ f,Extension t u S a f) :
    ∃ f,GreatestExtension t u S a f := by
  classical
  let C := (Set.toFinite {f : P → Q | Extension t u S a f}).toFinset
  have hc : ∀ f : P → Q,f∈C ↔ Extension t u S a f := by
    intro f
    simp [C]
  have hC : C.Nonempty := by
    obtain ⟨f,hf⟩ := hne
    exact ⟨f,(hc f).mpr hf⟩
  obtain ⟨f,hf⟩ := Finset.exists_maximal hC
  refine ⟨f,(hc f).mp hf.1,?_⟩
  intro g hg p
  let k := fun x=>f x⊔g x
  have hk : k∈C := (hc k).mpr (extension_sup t u S a hu f g ((hc f).mp hf.1) hg)
  have hle : f≤k := fun x=>le_sup_left
  have hge := hf.2 hk hle
  exact le_sup_right.trans (hge p)

theorem nonsup_operation_has_feasible_no_greatest (u : I → Q → Q)
    (i : I) (a b : Q) (h : u i (a⊔b)≠u i a⊔u i b) :
    (∃ f,Extension (PairOp u) u (Diagonal Q) Prod.fst f) ∧
      ¬ ∃ f,GreatestExtension (PairOp u) u (Diagonal Q) Prod.fst f := by
  refine ⟨⟨Prod.fst,pair_first_extension u⟩,?_⟩
  rintro ⟨f,hf⟩
  exact h (greatest_diagonal_forces_sup_operation u f hf i a b)

end SupExtensions


section MeetPropagation
variable {Q : Type*} [SemilatticeInf Q]

theorem finite_inf_closed_has_least [Finite Q] (C : Set Q)
    (hcl : ∀ x∈C,∀ y∈C,x⊓y∈C) (hne : C.Nonempty) :
    ∃ x∈C,∀ y∈C,x≤y := by
  classical
  let s := (Set.toFinite C).toFinset
  have hs : ∀ x : Q,x∈s ↔ x∈C := by intro x; simp [s]; rfl
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx⟩ := Finset.exists_minimal (show s.Nonempty from ⟨p,(hs p).mpr hp⟩)
  refine ⟨x,(hs x).mp hx.1,?_⟩
  intro y hy
  have hz := hcl x ((hs x).mp hx.1) y hy
  exact (hx.2 ((hs _).mpr hz) inf_le_left).trans inf_le_right

theorem bounded_set_has_least_upper [Finite Q] (C : Set Q)
    (hne : ∃ y,∀ x∈C,x≤y) :
    ∃ y,(∀ x∈C,x≤y) ∧ ∀ z,(∀ x∈C,x≤z) → y≤z := by
  apply finite_inf_closed_has_least {y | ∀ x∈C,x≤y} ?_ hne
  intro a ha b hb x hx
  exact le_inf (ha x hx) (hb x hx)

theorem meet_preimage_has_least [Finite Q] (u : Q → Q)
    (h : ∀ x y,u (x⊓y)=u x⊓u y) (c : Q)
    (hne : ∃ x,c≤u x) :
    ∃ x,c≤u x ∧ ∀ y,c≤u y → x≤y := by
  apply finite_inf_closed_has_least {x | c≤u x} ?_ hne
  intro a ha b hb
  change c≤u (a⊓b)
  rw [h]
  exact le_inf ha hb

theorem meet_preimage_adjunction (u : Q → Q) (hu : Monotone u) (c b : Q)
    (hb : c≤u b) (hmin : ∀ y,c≤u y → b≤y) (y : Q) :
    b≤y ↔ c≤u y :=
  ⟨fun h=>hb.trans (hu h),hmin y⟩

end MeetPropagation

section LowerProof
variable {P Q I : Type*} [PartialOrder P] [SemilatticeInf Q]

def BelowExtensions (t : I → P → P) (u : I → Q → Q) (S : Set P) (a : P → Q)
    (b : P → Q) : Prop := ∀ f,Extension t u S a f → ∀ p,b p≤f p

theorem lower_anchor_bound (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b)
    (p : P) (hp : p∈S) (h : ¬ b p≤a p) :
    ¬ ∃ f,Extension t u S a f := by
  rintro ⟨f,hf⟩
  exact h (by rw [←hf.2.1 p hp]; exact hb f hf p)

theorem lower_order_obligation (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b) (p q : P) (hpq : p≤q)
    (f : P → Q) (hf : Extension t u S a f) :
    b p≤f q := (hb f hf p).trans (hf.1 hpq)

theorem lower_operation_forward (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b)
    (hu : ∀ i,Monotone (u i)) (i : I) (p : P)
    (f : P → Q) (hf : Extension t u S a f) :
    u i (b p)≤f (t i p) := by
  rw [hf.2.2 i p]
  exact hu i (hb f hf p)

theorem lower_operation_backward (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b)
    (i : I) (p : P) (z : Q) (hz : ∀ y,b (t i p)≤u i y → z≤y)
    (f : P → Q) (hf : Extension t u S a f) :
    z≤f p := by
  apply hz
  rw [←hf.2.2 i p]
  exact hb f hf _

theorem empty_backward_obstructs (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b)
    (i : I) (p : P) (h : ¬ ∃ y,b (t i p)≤u i y) :
    ¬ ∃ f,Extension t u S a f := by
  rintro ⟨f,hf⟩
  apply h
  exact ⟨f p,by rw [←hf.2.2 i p]; exact hb f hf _⟩

theorem bounded_update_preserves_lower (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b d : P → Q) (hb : BelowExtensions t u S a b)
    (hd : ∀ f,Extension t u S a f → ∀ p,d p≤f p)
    (c : P → Q)
    (hc : ∀ p,∀ z,b p≤z → d p≤z → c p≤z) :
    BelowExtensions t u S a c :=
  fun f hf p=>hc p (f p) (hb f hf p) (hd f hf p)

theorem absent_common_upper_obstructs (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b d : P → Q) (hb : BelowExtensions t u S a b)
    (hd : ∀ f,Extension t u S a f → ∀ p,d p≤f p)
    (p : P) (h : ¬ ∃ z,b p≤z ∧ d p≤z) :
    ¬ ∃ f,Extension t u S a f := by
  rintro ⟨f,hf⟩
  exact h ⟨f p,hb f hf p,hd f hf p⟩

theorem saturated_lower_exact (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a b : P → Q) (hb : BelowExtensions t u S a b)
    (hm : ∀ p q,p≤q → b p≤b q)
    (ha : ∀ p∈S,a p≤b p ∧ b p≤a p)
    (hf : ∀ i p,u i (b p)≤b (t i p))
    (hr : ∀ i p,b (t i p)≤u i (b p)) :
    LeastExtension t u S a b := by
  exact ⟨⟨fun p q hpq=>hm p q hpq,fun p hp=>le_antisymm (ha p hp).2 (ha p hp).1,
    fun i p=>le_antisymm (hr i p) (hf i p)⟩,hb⟩

theorem downward_bound_accepts_least (t : I → P → P) (u : I → Q → Q) (S : Set P)
    (a f : P → Q) (hf : LeastExtension t u S a f)
    (D : P → Set Q) (hD : ∀ p,Down (·≤·) (D p)) :
    (∃ g,Extension t u S a g ∧ ∀ p,g p∈D p) ↔ ∀ p,f p∈D p := by
  constructor
  · rintro ⟨g,hg,hgd⟩ p
    exact hD p (hf.2 g hg p) (hgd p)
  · intro h
    exact ⟨f,hf.1,h⟩

end LowerProof


section PartitionOrder
variable {P : Type*}

def EqPre (r : P → P → Prop) (x y : P) : Prop := r x y ∧ r y x

def MergeRel (r e : P → P → Prop) (x y : P) : Prop := r x y ∨ e x y

def MergePre (r e : P → P → Prop) := Relation.ReflTransGen (MergeRel r e)

theorem mergePre_contains_base (r e : P → P → Prop) {x y : P} (h : r x y) :
    MergePre r e x y := Relation.ReflTransGen.single (Or.inl h)

theorem mergePre_contains_eq (r e : P → P → Prop) {x y : P} (h : e x y) :
    MergePre r e x y := Relation.ReflTransGen.single (Or.inr h)

theorem mergePre_le (r e s : P → P → Prop) (hsr : Reflexive s) (hst : Transitive s)
    (hr : ∀ ⦃x y⦄,r x y → s x y) (he : ∀ ⦃x y⦄,e x y → s x y)
    {x y : P} (h : MergePre r e x y) : s x y := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact hsr _
  | single h => exact h.elim (fun h => hr h) (fun h => he h)
  | trans _ _ h1 h2 => exact hst h1 h2

theorem mergePre_cycle_exact_if_realized (r e s : P → P → Prop)
    (hsr : Reflexive s) (hst : Transitive s) (hes : Symmetric e)
    (hr : ∀ ⦃x y⦄,r x y → s x y)
    (he : ∀ x y,e x y ↔ EqPre s x y) (x y : P) :
    EqPre (MergePre r e) x y ↔ e x y := by
  constructor
  · rintro ⟨hxy,hyx⟩
    exact (he x y).mpr ⟨mergePre_le r e s hsr hst hr
      (fun _ _ h => ((he _ _).mp h).1) hxy,
      mergePre_le r e s hsr hst hr (fun _ _ h => ((he _ _).mp h).1) hyx⟩
  · intro h
    exact ⟨mergePre_contains_eq r e h,mergePre_contains_eq r e (hes h)⟩

theorem mergePre_invariant (r e : P → P → Prop) (t : P → P)
    (hr : ∀ ⦃x y⦄,r x y → r (t x) (t y))
    (he : ∀ ⦃x y⦄,e x y → e (t x) (t y)) {x y : P}
    (h : MergePre r e x y) : MergePre r e (t x) (t y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | single h => exact Relation.ReflTransGen.single (h.elim (fun h => Or.inl (hr h)) (fun h => Or.inr (he h)))
  | trans _ _ h1 h2 => exact h1.trans h2

theorem preorder_downset_order_reverse (r s : P → P → Prop)
    (hr : Reflexive r) (ht : Transitive r) :
    ({A | Down r A} : Set (Set P))⊆{A | Down s A} ↔
      ∀ ⦃x y⦄,s x y → r x y := by
  constructor
  · intro h x y hxy
    have hh : SigPre {A | Down r A} x y :=
      sigPre_contains_order s _ (fun A hA => h hA) hxy
    exact (relation_recovered_from_downsets r hr ht x y).mp hh
  · intro h A hA x y hs hy
    exact hA (h hs) hy

theorem native_mark_monotone_in_refinement (r s : P → P → Prop)
    (hs : ∀ ⦃x y⦄,s x y → r x y) {U : Type*} (f : U → P) (V : Set U)
    (h : ∃ A,Down r A ∧ f ⁻¹' A=V) :
    ∃ A,Down s A ∧ f ⁻¹' A=V := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,fun _ _ hxy hy => hA (hs hxy) hy,he⟩

theorem refinement_preserves_marks (r s : P → P → Prop)
    (hs : ∀ ⦃x y⦄,s x y → r x y) (D : Set (Set P))
    (hD : ∀ A∈D,Down r A) : ∀ A∈D,Down s A :=
  fun A hA _ _ hxy hy=>hD A hA (hs hxy) hy

end PartitionOrder

section MinimalBranches
variable {Q : Type*} [PartialOrder Q]

def MinElements (C : Set Q) : Set Q :=
  {x | x∈C ∧ ∀ y∈C,y≤x → x≤y}

theorem minimal_cofinal_exact (C D : Set Q) (hD : D⊆C)
    (hCover : ∀ x∈C,∃ y∈D,y≤x) :
    MinElements C=MinElements D := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := hCover x hx.1
    have he : x=y := le_antisymm (hx.2 y (hD hy) hxy) hxy
    refine ⟨he ▸ hy,?_⟩
    exact fun z hz hz' => hx.2 z (hD hz) hz'
  · intro hx
    refine ⟨hD hx.1,?_⟩
    intro y hy hyx
    obtain ⟨z,hz,hzy⟩ := hCover y hy
    exact (hx.2 z hz (hzy.trans hyx)).trans hzy

theorem finite_upset_has_minimal_below [Finite Q] (U : Set Q) (x : Q) (hx : x∈U) :
    ∃ m∈MinElements U,m≤x := by
  classical
  let C := (Set.toFinite {m∈U | m≤x}).toFinset
  have hC : ∀ m : Q,m∈C ↔ m∈U ∧ m≤x := by intro m; simp [C]
  obtain ⟨m,hm⟩ := Finset.exists_minimal (show C.Nonempty from ⟨x,(hC x).mpr ⟨hx,le_rfl⟩⟩)
  have hm' := (hC m).mp hm.1
  refine ⟨m,⟨hm'.1,?_⟩,hm'.2⟩
  intro y hy hym
  exact hm.2 ((hC y).mpr ⟨hy,hym.trans hm'.2⟩) hym

theorem upward_branch_exact [Finite Q] (U : Set Q) (hU : ∀ x∈U,∀ y,x≤y → y∈U)
    (x : Q) : x∈U ↔ ∃ m∈MinElements U,m≤x := by
  exact ⟨finite_upset_has_minimal_below U x,fun ⟨m,hm,hmx⟩=>hU m hm.1 x hmx⟩

end MinimalBranches

section SharpMarks
variable {P I : Type*}

theorem uniquely_required_mark {p : P} (s : I → P) (A : I → Set P)
    (D : Set (Set P)) (hD : D⊆Set.range A)
    (hsep : ∀ i j,Separates (A i) p (s j) ↔ i=j)
    (h : ∀ j,∃ B∈D,Separates B p (s j)) :
    D=Set.range A := by
  apply Subset.antisymm hD
  rintro B ⟨j,rfl⟩
  obtain ⟨C,hC,hCs⟩ := h j
  obtain ⟨i,rfl⟩ := hD hC
  rwa [(hsep i j).mp hCs] at hC

end SharpMarks


section OrderedAlgebra
variable {P Q O : Type*} {Ar : O → Type*} [PartialOrder P] [PartialOrder Q]

def AlgExtension (t : (o : O) → (Ar o → P) → P)
    (u : (o : O) → (Ar o → Q) → Q) (S : Set P) (a : P → Q)
    (f : P → Q) : Prop :=
  Monotone f ∧ (∀ p∈S,f p=a p) ∧ ∀ o (v : Ar o→P),
    f (t o v)=u o (f ∘ v)

def AlgLeast (t : (o : O) → (Ar o → P) → P)
    (u : (o : O) → (Ar o → Q) → Q) (S : Set P) (a : P → Q)
    (f : P → Q) : Prop :=
  AlgExtension t u S a f ∧ ∀ g,AlgExtension t u S a g → ∀ p,f p≤g p

def ProductAlg (u : (o : O) → (Ar o → Q) → Q)
    (o : O) (v : Ar o → Q×Q) : Q×Q :=
  (u o (Prod.fst ∘ v),u o (Prod.snd ∘ v))

theorem alg_fst_extension (u : (o : O) → (Ar o → Q) → Q) :
    AlgExtension (ProductAlg u) u (Diagonal Q) Prod.fst Prod.fst := by
  exact ⟨fun _ _ h=>h.1,fun _ _=>rfl,fun _ _=>rfl⟩

theorem alg_snd_extension (u : (o : O) → (Ar o → Q) → Q) :
    AlgExtension (ProductAlg u) u (Diagonal Q) Prod.fst Prod.snd := by
  refine ⟨fun _ _ h=>h.2,?_,fun _ _=>rfl⟩
  intro p hp
  exact hp.symm

theorem alg_diagonal_least_meet (u : (o : O) → (Ar o → Q) → Q)
    (f : Q×Q→Q)
    (hf : AlgLeast (ProductAlg u) u (Diagonal Q) Prod.fst f) (a b : Q) :
    IsBinaryInf a b (f (a,b)) := by
  refine ⟨hf.2 _ (alg_fst_extension u) (a,b),hf.2 _ (alg_snd_extension u) (a,b),?_⟩
  intro z hza hzb
  have h : f (z,z)=z := hf.1.2.1 _ rfl
  rw [←h]
  exact hf.1.1 (show (z,z)≤(a,b) from ⟨hza,hzb⟩)

theorem alg_least_forces_joint_inf (u : (o : O) → (Ar o → Q) → Q)
    (f : Q×Q→Q)
    (hf : AlgLeast (ProductAlg u) u (Diagonal Q) Prod.fst f)
    (o : O) (v w : Ar o→Q) :
    IsBinaryInf (u o v) (u o w) (u o (fun a => f (v a,w a))) := by
  have he := hf.1.2.2 o (fun a => (v a,w a))
  change f (u o (fun a => v a),u o (fun a => w a)) =
    u o (fun a => f (v a,w a)) at he
  rw [←he]
  exact alg_diagonal_least_meet u f hf _ _

end OrderedAlgebra

section OrderedMeetAlgebra
variable {P Q O : Type*} {Ar : O → Type*} [PartialOrder P] [SemilatticeInf Q]

theorem alg_extension_inf (t : (o : O) → (Ar o → P) → P)
    (u : (o : O) → (Ar o → Q) → Q) (S : Set P) (a : P → Q)
    (hu : ∀ o v w,u o (fun i => v i⊓w i)=u o v⊓u o w)
    (f g : P → Q) (hf : AlgExtension t u S a f) (hg : AlgExtension t u S a g) :
    AlgExtension t u S a (fun p=>f p⊓g p) := by
  refine ⟨fun _ _ h=>inf_le_inf (hf.1 h) (hg.1 h),?_,?_⟩
  · intro p hp
    change f p⊓g p=a p
    rw [hf.2.1 p hp,hg.2.1 p hp,inf_idem]
  · intro o v
    change f (t o v)⊓g (t o v)=u o (fun i=>f (v i)⊓g (v i))
    rw [hf.2.2 o v,hg.2.2 o v]
    exact (hu o (f∘v) (g∘v)).symm

theorem finite_alg_extension_has_least [Finite P] [Finite Q]
    (t : (o : O) → (Ar o → P) → P)
    (u : (o : O) → (Ar o → Q) → Q) (S : Set P) (a : P → Q)
    (hu : ∀ o v w,u o (fun i=>v i⊓w i)=u o v⊓u o w)
    (hne : ∃ f,AlgExtension t u S a f) :
    ∃ f,AlgLeast t u S a f := by
  let C : Set (P→Q) := {f | AlgExtension t u S a f}
  have hC : ∀ f∈C,∀ g∈C,f⊓g∈C := by
    intro f hf g hg
    exact alg_extension_inf t u S a hu f g hf hg
  obtain ⟨f,hf,hmin⟩ := finite_inf_closed_has_least C hC hne
  exact ⟨f,hf,fun g hg p => hmin g hg p⟩

theorem alg_diagonal_forces_joint_inf_preservation
    (u : (o : O) → (Ar o → Q) → Q) (f : Q×Q→Q)
    (hf : AlgLeast (ProductAlg u) u (Diagonal Q) Prod.fst f)
    (o : O) (v w : Ar o→Q) :
    u o (fun i=>v i⊓w i)=u o v⊓u o w := by
  have h : ∀ x y,f (x,y)=x⊓y :=
    fun x y=>binary_inf_unique _ _ _ (alg_diagonal_least_meet u f hf x y)
  have he := binary_inf_unique _ _ _ (alg_least_forces_joint_inf u f hf o v w)
  simpa only [h] using he

theorem alg_nonmeet_has_no_least (u : (o : O) → (Ar o → Q) → Q)
    (o : O) (v w : Ar o→Q) (h : u o (fun i=>v i⊓w i)≠u o v⊓u o w) :
    (∃ f,AlgExtension (ProductAlg u) u (Diagonal Q) Prod.fst f) ∧
      ¬ ∃ f,AlgLeast (ProductAlg u) u (Diagonal Q) Prod.fst f := by
  refine ⟨⟨Prod.fst,alg_fst_extension u⟩,?_⟩
  rintro ⟨f,hf⟩
  exact h (alg_diagonal_forces_joint_inf_preservation u f hf o v w)

theorem alg_tuple_backward_least [Finite Q] (o : O) [Finite (Ar o)]
    (u : (o : O) → (Ar o → Q) → Q)
    (hu : ∀ v w,u o (fun i=>v i⊓w i)=u o v⊓u o w) (c : Q)
    (h : ∃ v,c≤u o v) :
    ∃ v,c≤u o v ∧ ∀ w,c≤u o w → ∀ i,v i≤w i := by
  apply finite_inf_closed_has_least {v : Ar o→Q | c≤u o v} ?_ h
  intro v hv w hw
  change c≤u o (fun i=>v i⊓w i)
  rw [hu]
  exact le_inf hv hw

end OrderedMeetAlgebra


section MonotoneObjective
variable {Q : Type*} [PartialOrder Q]

def Optimal (C : Set Q) (f : Q→ℝ) (x : Q) : Prop :=
  x∈C ∧ ∀ y∈C,f x≤f y

theorem dominated_candidates_value_exact (C D : Set Q) (hD : D⊆C)
    (hCover : ∀ x∈C,∃ y∈D,y≤x)
    (f : Q→ℝ) (hf : Monotone f) (d : Q) (hd : Optimal D f d) :
    Optimal C f d := by
  refine ⟨hD hd.1,?_⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := hCover x hx
  exact (hd.2 y hy).trans (hf hyx)

theorem all_optimal_dominated_by_tied_candidate (C D : Set Q) (hD : D⊆C)
    (hCover : ∀ x∈C,∃ y∈D,y≤x)
    (f : Q→ℝ) (hf : Monotone f) (x : Q) :
    Optimal C f x ↔ x∈C ∧ ∃ d,Optimal D f d ∧ d≤x ∧ f d=f x := by
  constructor
  · intro hx
    obtain ⟨d,hd,hdx⟩ := hCover x hx.1
    have he := le_antisymm (hf hdx) (hx.2 d (hD hd))
    exact ⟨hx.1,d,⟨hd,fun y hy=>he ▸ hx.2 y (hD hy)⟩,hdx,he⟩
  · rintro ⟨hx,d,hd,_,he⟩
    refine ⟨hx,?_⟩
    intro y hy
    rw [←he]
    exact (dominated_candidates_value_exact C D hD hCover f hf d hd).2 y hy

noncomputable def IndicatorAbove (m x : Q) : ℝ := by
  classical
  exact if x ≤ m then 0 else 1

theorem indicator_monotone (m : Q) : Monotone (IndicatorAbove m) := by
  classical
  intro x y hxy
  by_cases hy : y ≤ m
  · have hx := hxy.trans hy
    simp [IndicatorAbove,hx,hy]
  · by_cases hx : x ≤ m <;> simp [IndicatorAbove,hx,hy]

theorem every_minimal_exposed_by_monotone_cost (C : Set Q) (m : Q) (hm : m∈MinElements C) :
    ∀ x,Optimal C (IndicatorAbove m) x ↔ x=m := by
  classical
  intro x
  constructor
  · intro hx
    have hcost := hx.2 m hm.1
    by_cases hxm : x ≤ m
    · exact le_antisymm hxm (hm.2 x hx.1 hxm)
    · norm_num [IndicatorAbove,hxm] at hcost
  · rintro rfl
    refine ⟨hm.1,fun y _ => ?_⟩
    by_cases hy : y ≤ x <;> simp [IndicatorAbove,hy]

theorem finite_monotone_sum_tie_iff {I : Type*} (S : Finset I) (a b : I→ℝ)
    (h : ∀ i∈S,a i≤b i) :
    (∑ i ∈ S, a i)=(∑ i ∈ S, b i) ↔ ∀ i∈S,a i=b i := by
  constructor
  · intro he i hi
    have hsum : (∑ j ∈ S, (b j - a j))=0 := by rw [Finset.sum_sub_distrib,he,sub_self]
    have hle := Finset.single_le_sum (f:=fun j=>b j-a j) (fun j hj=>sub_nonneg.mpr (h j hj)) hi
    rw [hsum] at hle
    linarith [h i hi]
  · intro he
    exact Finset.sum_congr rfl he

end MonotoneObjective

end NativeOrderCoherence
