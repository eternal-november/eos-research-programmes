import Mathlib
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace LatentIncidence

section Components
variable {X : Type*}

def Link (F : Set (Set X)) (x y : X) : Prop :=
  ∃ B ∈ F, x ∈ B ∧ y ∈ B

def Conn (F : Set (Set X)) (x y : X) : Prop :=
  Relation.EqvGen (Link F) x y

def component (F : Set (Set X)) (x : X) : Set X := {y | Conn F x y}

def Legal (F : Set (Set X)) (s : Setoid X) : Prop :=
  ∀ x, {y | s.r x y} ∈ F

def Absorbs (F : Set (Set X)) (s : Setoid X) : Prop :=
  ∀ x y, Link F x y → s.r x y

theorem conn_refl (F : Set (Set X)) (x : X) : Conn F x x := Relation.EqvGen.refl x

theorem conn_symm {F : Set (Set X)} {x y : X} (h : Conn F x y) : Conn F y x :=
  Relation.EqvGen.symm _ _ h

theorem conn_trans {F : Set (Set X)} {x y z : X}
    (h : Conn F x y) (k : Conn F y z) : Conn F x z :=
  Relation.EqvGen.trans _ _ _ h k

theorem link_conn {F : Set (Set X)} {x y : X} (h : Link F x y) : Conn F x y :=
  Relation.EqvGen.rel _ _ h

theorem native_block_in_component {F : Set (Set X)} {B : Set X}
    (hB : B ∈ F) {x : X} (hx : x ∈ B) : B ⊆ component F x := by
  intro y hy
  exact link_conn ⟨B,hB,hx,hy⟩

theorem equal_components_iff {F : Set (Set X)} {x y : X} :
    component F x = component F y ↔ Conn F x y := by
  constructor
  · intro h
    have hy : y ∈ component F y := conn_refl F y
    rwa [← h] at hy
  · intro h
    ext z
    constructor
    · intro hz
      exact conn_trans (conn_symm h) hz
    · intro hz
      exact conn_trans h hz

theorem conn_le_of_absorbs {F : Set (Set X)} {s : Setoid X}
    (h : Absorbs F s) {x y : X} (k : Conn F x y) : s.r x y := by
  induction k with
  | rel x y hxy => exact h x y hxy
  | refl x => exact s.refl x
  | symm x y hxy ih => exact s.symm ih
  | trans x y z hxy hyz ih₁ ih₂ => exact s.trans ih₁ ih₂

theorem legal_le_conn {F : Set (Set X)} {s : Setoid X} (h : Legal F s)
    {x y : X} (k : s.r x y) : Conn F x y :=
  link_conn ⟨{z | s.r x z},h x,s.refl x,k⟩

theorem legal_absorbing_exact {F : Set (Set X)} {s : Setoid X}
    (h : Legal F s) (k : Absorbs F s) (x y : X) : s.r x y ↔ Conn F x y :=
  ⟨legal_le_conn h,conn_le_of_absorbs k⟩

def connSetoid (F : Set (Set X)) : Setoid X where
  r := Conn F
  iseqv := ⟨conn_refl F,conn_symm,conn_trans⟩

theorem coarsest_legal_iff (F : Set (Set X)) :
    (∃ s : Setoid X, Legal F s ∧ Absorbs F s) ↔ ∀ x, component F x ∈ F := by
  constructor
  · rintro ⟨s,hs,ha⟩ x
    have he : component F x = {y | s.r x y} := by
      ext y
      exact (legal_absorbing_exact hs ha x y).symm
    rw [he]
    exact hs x
  · intro h
    exact ⟨connSetoid F,h,fun x y hxy => link_conn hxy⟩

theorem coarsest_unique_rel {F : Set (Set X)} {s t : Setoid X}
    (hs : Legal F s) (ha : Absorbs F s) (ht : Legal F t) (hb : Absorbs F t)
    (x y : X) : s.r x y ↔ t.r x y :=
  (legal_absorbing_exact hs ha x y).trans (legal_absorbing_exact ht hb x y).symm

theorem exact_class_refines_components {F : Set (Set X)} {s : Setoid X}
    (h : Legal F s) (x : X) : {y | s.r x y} ⊆ component F x :=
  fun _ hy => legal_le_conn h hy

def SameLabel {U : Type*} (B : U → Set X) (x y : X) : Prop :=
  ∃ u, x ∈ B u ∧ y ∈ B u

def ExactCover {U : Type*} (B : U → Set X) : Prop := ∀ x, ∃! u, x ∈ B u

theorem exact_sameLabel_refl {U : Type*} {B : U → Set X}
    (h : ExactCover B) (x : X) : SameLabel B x x := by
  obtain ⟨u,hu,_⟩ := h x
  exact ⟨u,hu,hu⟩

theorem exact_sameLabel_symm {U : Type*} {B : U → Set X} {x y : X}
    (h : SameLabel B x y) : SameLabel B y x := by
  obtain ⟨u,hx,hy⟩ := h
  exact ⟨u,hy,hx⟩

theorem exact_sameLabel_trans {U : Type*} {B : U → Set X}
    (h : ExactCover B) {x y z : X} (hxy : SameLabel B x y)
    (hyz : SameLabel B y z) : SameLabel B x z := by
  obtain ⟨u,hxu,hyu⟩ := hxy
  obtain ⟨v,hyv,hzv⟩ := hyz
  obtain ⟨w,_,hw⟩ := h y
  have he : u = v := (hw u hyu).trans (hw v hyv).symm
  exact ⟨u,hxu,he ▸ hzv⟩

theorem exact_label_class {U : Type*} {B : U → Set X}
    (h : ExactCover B) {u : U} {x : X} (hx : x ∈ B u) :
    {y | SameLabel B x y} = B u := by
  ext y
  constructor
  · rintro ⟨v,hxv,hyv⟩
    obtain ⟨w,_,hw⟩ := h x
    have he : v = u := (hw v hxv).trans (hw u hx).symm
    exact he ▸ hyv
  · intro hy
    exact ⟨u,hx,hy⟩

theorem exact_blocks_determined_by_pairs {U V : Type*}
    {B : U → Set X} {C : V → Set X}
    (hB : ExactCover B) (hC : ExactCover C)
    (eB : ∀ u, (B u).Nonempty) (eC : ∀ v, (C v).Nonempty)
    (hp : ∀ x y, SameLabel B x y ↔ SameLabel C x y) :
    Set.range B = Set.range C := by
  ext T
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := eB u
    obtain ⟨v,hv,_⟩ := hC x
    refine ⟨v,?_⟩
    rw [← exact_label_class hB hx,← exact_label_class hC hv]
    ext y
    exact (hp x y).symm
  · rintro ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := eC v
    obtain ⟨u,hu,_⟩ := hB x
    refine ⟨u,?_⟩
    rw [← exact_label_class hB hu,← exact_label_class hC hx]
    ext y
    exact hp x y

end Components

section Zeta
variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
variable {G : Type*} [AddCommGroup G]

def upperZeta (f : P → G) (p : P) : G :=
  ∑ q, if p ≤ q then f q else 0

def lowerZeta (f : P → G) (p : P) : G :=
  ∑ q, if q ≤ p then f q else 0

theorem upperZeta_sub (f g : P → G) (p : P) :
    upperZeta (fun q => f q - g q) p = upperZeta f p - upperZeta g p := by
  unfold upperZeta
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  split <;> simp_all

theorem upperZeta_zero (p : P) : upperZeta (fun _ => (0 : G)) p = 0 := by
  simp [upperZeta]

theorem upperZeta_strict (f : P → G) (p : P) :
    upperZeta f p = f p + ∑ q, if p < q then f q else 0 := by
  classical
  unfold upperZeta
  calc
    _ = ∑ q : P, ((if q = p then f p else 0) + (if p < q then f q else 0)) := by
      apply Finset.sum_congr rfl
      intro q hq
      by_cases h : q = p
      · subst q
        simp
      · by_cases hp : p ≤ q
        · have hlt : p < q := lt_of_le_of_ne hp (Ne.symm h)
          simp [h,hp,hlt]
        · have hlt : ¬ p < q := fun hlt => hp (le_of_lt hlt)
          simp [h,hp,hlt]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem upperZeta_kernel_trivial {f : P → G}
    (h : ∀ p, upperZeta f p = 0) : f = fun _ => 0 := by
  classical
  funext p
  induction p using (wellFounded_gt (α := P)).induction with
  | h p ih =>
    have hz : (∑ q : P, if p < q then f q else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      by_cases hlt : p < q
      · simp [hlt,ih q hlt]
      · simp [hlt]
    have hh := h p
    rw [upperZeta_strict,hz,add_zero] at hh
    exact hh

theorem upperZeta_injective : Function.Injective (upperZeta (P := P) (G := G)) := by
  intro f g h
  have h0 : ∀ p, upperZeta (fun q => f q - g q) p = 0 := by
    intro p
    rw [upperZeta_sub,h,sub_self]
  have hz := upperZeta_kernel_trivial h0
  funext p
  exact sub_eq_zero.mp (congrFun hz p)

noncomputable def unupper (h : P → G) : P → G :=
  (wellFounded_gt (α := P)).fix (fun p rec =>
    h p - ∑ q : P, if hlt : p < q then rec q hlt else 0)

theorem unupper_eq (h : P → G) (p : P) :
    unupper h p = h p - ∑ q : P, if p < q then unupper h q else 0 := by
  classical
  unfold unupper
  rw [WellFounded.fix_eq]
  congr 1

theorem upperZeta_unupper (h : P → G) :
    upperZeta (unupper h) = h := by
  funext p
  rw [upperZeta_strict,unupper_eq h p]
  abel

theorem unupper_upperZeta (f : P → G) : unupper (upperZeta f) = f :=
  upperZeta_injective (upperZeta_unupper _)

theorem upperZeta_surjective : Function.Surjective (upperZeta (P := P) (G := G)) :=
  fun h => ⟨unupper h,upperZeta_unupper h⟩

theorem lowerZeta_injective : Function.Injective (lowerZeta (P := P) (G := G)) :=
  @upperZeta_injective Pᵒᵈ _ _ _ G _

theorem lowerZeta_surjective : Function.Surjective (lowerZeta (P := P) (G := G)) :=
  @upperZeta_surjective Pᵒᵈ _ _ _ G _

end Zeta

section Positive
variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]

def UpAgree (Q : Set P) (f g : P → ℤ) : Prop :=
  ∀ p ∈ Q, upperZeta f p = upperZeta g p

def DownAgree (Q : Set P) (f g : P → ℤ) : Prop :=
  ∀ p ∈ Q, lowerZeta f p = lowerZeta g p

def StrictPositive (f : P → ℤ) : Prop := ∀ p, 0 < f p

noncomputable def plusPart (v : P → ℤ) (p : P) : ℤ := max (v p) 0 + 1

noncomputable def minusPart (v : P → ℤ) (p : P) : ℤ := max (-v p) 0 + 1

theorem plusPart_positive (v : P → ℤ) : StrictPositive (plusPart v) := by
  intro p
  unfold plusPart
  have h := le_max_right (v p) 0
  omega

theorem minusPart_positive (v : P → ℤ) : StrictPositive (minusPart v) := by
  intro p
  unfold minusPart
  have h := le_max_right (-v p) 0
  omega

theorem positive_difference (v : P → ℤ) (p : P) : plusPart v p - minusPart v p = v p := by
  unfold plusPart minusPart
  by_cases h : 0 ≤ v p
  · rw [max_eq_left h,max_eq_right (by omega)]
    omega
  · rw [max_eq_right (by omega),max_eq_left (by omega)]
    omega

theorem positive_separation {v : P → ℤ} {p : P} (h : v p ≠ 0) :
    plusPart v ≠ minusPart v := by
  intro he
  have hd := positive_difference v p
  rw [he,sub_self] at hd
  exact h hd.symm

theorem upper_agree_iff_kernel (Q : Set P) (f g : P → ℤ) :
    UpAgree Q f g ↔ ∀ p ∈ Q, upperZeta (fun q => f q - g q) p = 0 := by
  simp [UpAgree,upperZeta_sub,sub_eq_zero]

theorem positive_pair_realizes_upper_kernel (Q : Set P) (v : P → ℤ)
    (h : ∀ p ∈ Q, upperZeta v p = 0) :
    UpAgree Q (plusPart v) (minusPart v) := by
  apply (upper_agree_iff_kernel _ _ _).mpr
  intro p hp
  simpa only [positive_difference] using h p hp

theorem missing_upper_row_positive (Q : Set P) {p : P} (hp : p ∉ Q) :
    ∃ f g : P → ℤ, StrictPositive f ∧ StrictPositive g ∧
      UpAgree Q f g ∧ upperZeta f p ≠ upperZeta g p ∧ f ≠ g := by
  classical
  let h : P → ℤ := fun q => if q = p then 1 else 0
  let v := unupper h
  have hv : upperZeta v = h := upperZeta_unupper _
  refine ⟨plusPart v,minusPart v,plusPart_positive _,minusPart_positive _,?_,?_,?_⟩
  · apply positive_pair_realizes_upper_kernel Q v
    intro q hq
    have hne : q ≠ p := by
      intro he
      exact hp (he ▸ hq)
    rw [hv]
    simp [h,hne]
  · intro he
    have hd := upperZeta_sub (plusPart v) (minusPart v) p
    simp only [positive_difference,he,sub_self] at hd
    rw [hv] at hd
    simp [h] at hd
  · intro he
    have hz : v = fun _ => 0 := by
      funext q
      have hd := positive_difference v q
      rw [he,sub_self] at hd
      exact hd.symm
    have hh := congrFun hv p
    rw [hz,upperZeta_zero] at hh
    simp [h] at hh

theorem upper_identifiability_iff (Q : Set P) :
    (∀ f g : P → ℤ, StrictPositive f → StrictPositive g → UpAgree Q f g → f = g)
      ↔ Q = Set.univ := by
  constructor
  · intro h
    ext p
    constructor
    · intro _
      trivial
    · intro _
      by_contra hp
      obtain ⟨f,g,hf,hg,ha,_,hne⟩ := missing_upper_row_positive Q hp
      exact hne (h f g hf hg ha)
  · rintro rfl f g hf hg h
    apply upperZeta_injective
    funext p
    exact h p (Set.mem_univ p)

theorem lower_identifiability_iff (Q : Set P) :
    (∀ f g : P → ℤ, StrictPositive f → StrictPositive g → DownAgree Q f g → f = g)
      ↔ Q = Set.univ :=
  @upper_identifiability_iff Pᵒᵈ _ _ _ Q

end Positive

section Hull
variable {X P : Type*} [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]

noncomputable def membershipCount (B : P → Set X) (f : P → ℤ) (S : Set X) : ℤ := by
  classical
  exact ∑ p, if S ⊆ B p then f p else 0

noncomputable def containmentCount (B : P → Set X) (f : P → ℤ) (S : Set X) : ℤ := by
  classical
  exact ∑ p, if B p ⊆ S then f p else 0

theorem membership_hull_row (B : P → Set X) (f : P → ℤ) (S : Set X)
    (h : P) (hh : ∀ p, S ⊆ B p ↔ h ≤ p) :
    membershipCount B f S = upperZeta f h := by
  classical
  unfold membershipCount upperZeta
  apply Finset.sum_congr rfl
  intro p hp
  simp [hh p]

theorem containment_hull_row (B : P → Set X) (f : P → ℤ) (S : Set X)
    (h : P) (hh : ∀ p, B p ⊆ S ↔ p ≤ h) :
    containmentCount B f S = lowerZeta f h := by
  classical
  unfold containmentCount lowerZeta
  apply Finset.sum_congr rfl
  intro p hp
  simp [hh p]

theorem membership_empty_row (B : P → Set X) (f : P → ℤ) (S : Set X)
    (h : ∀ p, ¬ S ⊆ B p) : membershipCount B f S = 0 := by
  classical
  simp [membershipCount,h]

theorem containment_empty_row (B : P → Set X) (f : P → ℤ) (S : Set X)
    (h : ∀ p, ¬ B p ⊆ S) : containmentCount B f S = 0 := by
  classical
  simp [containmentCount,h]

def HullRows (B : P → Set X) (T : Set (Set X)) : Set P :=
  {h | ∃ S ∈ T, ∀ p, S ⊆ B p ↔ h ≤ p}

theorem membership_probes_equiv_rows (B : P → Set X) (T : Set (Set X))
    (complete : ∀ S ∈ T, (∀ p, ¬ S ⊆ B p) ∨ ∃ h, ∀ p, S ⊆ B p ↔ h ≤ p)
    (f g : P → ℤ) :
    (∀ S ∈ T, membershipCount B f S = membershipCount B g S)
      ↔ UpAgree (HullRows B T) f g := by
  constructor
  · rintro h p ⟨S,hS,hh⟩
    rw [← membership_hull_row B f S p hh,← membership_hull_row B g S p hh]
    exact h S hS
  · intro h S hS
    rcases complete S hS with hz | ⟨p,hp⟩
    · rw [membership_empty_row B f S hz,membership_empty_row B g S hz]
    · rw [membership_hull_row B f S p hp,membership_hull_row B g S p hp]
      exact h p ⟨S,hS,hp⟩

theorem membership_identifiability_iff (B : P → Set X) (T : Set (Set X))
    (complete : ∀ S ∈ T, (∀ p, ¬ S ⊆ B p) ∨ ∃ h, ∀ p, S ⊆ B p ↔ h ≤ p) :
    (∀ f g : P → ℤ, StrictPositive f → StrictPositive g →
      (∀ S ∈ T, membershipCount B f S = membershipCount B g S) → f = g)
      ↔ HullRows B T = Set.univ := by
  rw [← upper_identifiability_iff]
  constructor <;> intro h f g hf hg he
  · exact h f g hf hg ((membership_probes_equiv_rows B T complete f g).mpr he)
  · exact h f g hf hg ((membership_probes_equiv_rows B T complete f g).mp he)

def UpperRows (B : P → Set X) (T : Set (Set X)) : Set P :=
  {h | ∃ S ∈ T, ∀ p, B p ⊆ S ↔ p ≤ h}

theorem containment_probes_equiv_rows (B : P → Set X) (T : Set (Set X))
    (complete : ∀ S ∈ T, (∀ p, ¬ B p ⊆ S) ∨ ∃ h, ∀ p, B p ⊆ S ↔ p ≤ h)
    (f g : P → ℤ) :
    (∀ S ∈ T, containmentCount B f S = containmentCount B g S)
      ↔ DownAgree (UpperRows B T) f g := by
  constructor
  · rintro h p ⟨S,hS,hh⟩
    rw [← containment_hull_row B f S p hh,← containment_hull_row B g S p hh]
    exact h S hS
  · intro h S hS
    rcases complete S hS with hz | ⟨p,hp⟩
    · rw [containment_empty_row B f S hz,containment_empty_row B g S hz]
    · rw [containment_hull_row B f S p hp,containment_hull_row B g S p hp]
      exact h p ⟨S,hS,hp⟩

theorem containment_identifiability_iff (B : P → Set X) (T : Set (Set X))
    (complete : ∀ S ∈ T, (∀ p, ¬ B p ⊆ S) ∨ ∃ h, ∀ p, B p ⊆ S ↔ p ≤ h) :
    (∀ f g : P → ℤ, StrictPositive f → StrictPositive g →
      (∀ S ∈ T, containmentCount B f S = containmentCount B g S) → f = g)
      ↔ UpperRows B T = Set.univ := by
  rw [← lower_identifiability_iff]
  constructor <;> intro h f g hf hg he
  · exact h f g hf hg ((containment_probes_equiv_rows B T complete f g).mpr he)
  · exact h f g hf hg ((containment_probes_equiv_rows B T complete f g).mp he)

end Hull


section SupportIdentity
variable {X : Type*} {U V : Type*}

theorem exact_nonempty_support_injective {B : U → Set X}
    (hB : ExactCover B) (eB : ∀ u, (B u).Nonempty) : Function.Injective B := by
  intro u v h
  obtain ⟨x,hx⟩ := eB u
  have hy : x ∈ B v := h ▸ hx
  obtain ⟨w,_,hw⟩ := hB x
  exact (hw u hx).trans (hw v hy).symm

theorem exact_support_equiv {B : U → Set X} {C : V → Set X}
    (hB : ExactCover B) (hC : ExactCover C)
    (eB : ∀ u, (B u).Nonempty) (eC : ∀ v, (C v).Nonempty)
    (hp : ∀ x y, SameLabel B x y ↔ SameLabel C x y) :
    ∃ e : U ≃ V, ∀ u, C (e u) = B u := by
  classical
  have h := exact_blocks_determined_by_pairs hB hC eB eC hp
  have hl : ∀ u, ∃ v, C v = B u := by
    intro u
    have hu : B u ∈ Set.range B := ⟨u,rfl⟩
    rwa [h] at hu
  choose f hf using hl
  have fi : Function.Injective f := by
    intro u v he
    apply exact_nonempty_support_injective hB eB
    rw [← hf u,← hf v,he]
  have fs : Function.Surjective f := by
    intro v
    have hv : C v ∈ Set.range C := ⟨v,rfl⟩
    rw [← h] at hv
    obtain ⟨u,hu⟩ := hv
    refine ⟨u,exact_nonempty_support_injective hC eC ?_⟩
    rw [hf,hu]
  exact ⟨Equiv.ofBijective f ⟨fi,fs⟩,hf⟩

theorem maps_to_exact_unique {B : U → Set X} {C : V → Set X}
    (eB : ∀ u, (B u).Nonempty) (hC : ExactCover C)
    {f g : U → V} (hf : ∀ u, B u ⊆ C (f u)) (hg : ∀ u, B u ⊆ C (g u)) :
    f = g := by
  funext u
  obtain ⟨x,hx⟩ := eB u
  obtain ⟨w,_,hw⟩ := hC x
  exact (hw (f u) (hf u hx)).trans (hw (g u) (hg u hx)).symm

def DownHull (F : Set (Set X)) : Set (Set X) :=
  {S | ∃ B ∈ F, S ⊆ B}

def MaxBlocks (F : Set (Set X)) : Set (Set X) :=
  {B | B ∈ F ∧ ∀ C ∈ F, B ⊆ C → C ⊆ B}

theorem maxBlocks_downHull (F : Set (Set X)) : MaxBlocks (DownHull F) = MaxBlocks F := by
  ext B
  constructor
  · rintro ⟨⟨C,hC,hsub⟩,hm⟩
    have he : C = B := Set.Subset.antisymm (hm C ⟨C,hC,le_rfl⟩ hsub) hsub
    refine ⟨he ▸ hC,?_⟩
    intro D hD hBD
    exact hm D ⟨D,hD,le_rfl⟩ hBD
  · rintro ⟨hB,hm⟩
    refine ⟨⟨B,hB,le_rfl⟩,?_⟩
    rintro C ⟨D,hD,hCD⟩ hBC
    exact hCD.trans (hm D hD (hBC.trans hCD))

theorem all_existential_tests_preserve_maxima {F H : Set (Set X)}
    (h : DownHull F = DownHull H) : MaxBlocks F = MaxBlocks H := by
  rw [← maxBlocks_downHull F,h,maxBlocks_downHull]

theorem finite_existential_complete [Fintype U] (B : U → Set X) (S : Set X) :
    (∀ T : Finset X, (↑T : Set X) ⊆ S → ∃ u, (↑T : Set X) ⊆ B u) ↔
      ∃ u, S ⊆ B u := by
  classical
  constructor
  · intro h
    by_contra hn
    have hn' : ∀ u, ∃ x ∈ S, x ∉ B u := by
      intro u
      by_contra hu
      apply hn
      refine ⟨u,?_⟩
      intro x hx
      by_contra hb
      exact hu ⟨x,hx,hb⟩
    choose f hf hfb using hn'
    let T : Finset X := Finset.univ.image f
    have hTS : (↑T : Set X) ⊆ S := by
      intro x hx
      change x ∈ Finset.univ.image f at hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact hf u
    obtain ⟨u,hu⟩ := h T hTS
    have hm : f u ∈ (↑T : Set X) := by
      change f u ∈ Finset.univ.image f
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
    exact hfb u (hu hm)
  · rintro ⟨u,hu⟩ T hTS
    exact ⟨u,hTS.trans hu⟩

end SupportIdentity

section ProductBlocks
variable {I : Type*} {Y : I → Type*}

def box (D : ∀ i, Set (Y i)) : Set (∀ i, Y i) :=
  {x | ∀ i, x i ∈ D i}

theorem box_projection (D : ∀ i, Set (Y i))
    (h : (box D).Nonempty) (i : I) :
    (fun x : (∀ j, Y j) => x i) '' (box D) = D i := by
  classical
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx i
  · intro ha
    obtain ⟨x,hx⟩ := h
    refine ⟨Function.update x i a,?_,?_⟩
    · intro j
      by_cases he : j = i
      · subst j
        simpa using ha
      · rw [Function.update_of_ne he]
        exact hx j
    · simp

theorem nonempty_box_equal_factors {D E : ∀ i, Set (Y i)}
    (h : (box D).Nonempty) (he : box D = box E) :
    D = E := by
  have hE : (box E).Nonempty := he ▸ h
  funext i
  rw [← box_projection D h i,he,box_projection E hE i]

end ProductBlocks

section Intervals

def endpointsA : Bool → Fin 4 × Fin 4
  | false => (0,2)
  | true => (1,3)

def endpointsB : Bool → Fin 4 × Fin 4
  | false => (0,3)
  | true => (1,2)

def interval (p : Fin 4 × Fin 4) : Set (Fin 4) := {x | p.1 ≤ x ∧ x ≤ p.2}

def pointCount (e : Bool → Fin 4 × Fin 4) (x : Fin 4) : ℕ :=
  ∑ u : Bool, if (e u).1 ≤ x ∧ x ≤ (e u).2 then 1 else 0

theorem intervalA_covers : ∀ x : Fin 4, ∃ u, x ∈ interval (endpointsA u) := by
  change ∀ x, ∃ u : Bool, (endpointsA u).1 ≤ x ∧ x ≤ (endpointsA u).2
  decide

theorem intervalB_covers : ∀ x : Fin 4, ∃ u, x ∈ interval (endpointsB u) := by
  change ∀ x, ∃ u : Bool, (endpointsB u).1 ≤ x ∧ x ≤ (endpointsB u).2
  decide

theorem interval_point_count_same : ∀ x : Fin 4,
    pointCount endpointsA x = pointCount endpointsB x := by
  decide

theorem interval_lower_match : ∀ u, (endpointsA u).1 = (endpointsB u).1 := by
  decide

theorem interval_upper_match : ∀ u, (endpointsA u).2 = (endpointsB (!u)).2 := by
  decide

theorem interval_pairs_different :
    ∃ p : Fin 4 × Fin 4, p ∈ Set.range endpointsA ∧ p ∉ Set.range endpointsB := by
  decide

theorem intervals_supports_distinct :
    ∃ u, ∀ v, interval (endpointsA u) ≠ interval (endpointsB v) := by
  refine ⟨false,?_⟩
  intro v hv
  cases v
  · have hx : (3 : Fin 4) ∈ interval (endpointsB false) := by
      change (endpointsB false).1 ≤ 3 ∧ 3 ≤ (endpointsB false).2
      decide
    rw [← hv] at hx
    have hn : ¬ ((endpointsA false).1 ≤ 3 ∧ 3 ≤ (endpointsA false).2) := by decide
    exact hn hx
  · have hx : (0 : Fin 4) ∈ interval (endpointsA false) := by
      change (endpointsA false).1 ≤ 0 ∧ 0 ≤ (endpointsA false).2
      decide
    rw [hv] at hx
    have hn : ¬ ((endpointsB true).1 ≤ 0 ∧ 0 ≤ (endpointsB true).2) := by decide
    exact hn hx

def affineScore (a b : ℝ) (x : Fin 4) : ℝ := a * (x.val : ℝ) + b

theorem lower_endpoint_minimizes (p : Fin 4 × Fin 4) (x : Fin 4)
    (hx : x ∈ interval p) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    affineScore a b p.1 ≤ affineScore a b x := by
  have hle : (p.1.val : ℝ) ≤ x.val := by
    exact_mod_cast hx.1
  unfold affineScore
  linarith [mul_le_mul_of_nonneg_left hle ha]

theorem upper_endpoint_minimizes (p : Fin 4 × Fin 4) (x : Fin 4)
    (hx : x ∈ interval p) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    affineScore a b p.2 ≤ affineScore a b x := by
  have hle : (x.val : ℝ) ≤ p.2.val := by
    exact_mod_cast hx.2
  unfold affineScore
  linarith [mul_le_mul_of_nonpos_left hle ha]

theorem lower_endpoint_uniquely_minimizes (p : Fin 4 × Fin 4) (x : Fin 4)
    (hx : x ∈ interval p) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (he : affineScore a b p.1 = affineScore a b x) : x = p.1 := by
  by_contra hn
  have hlt : p.1 < x := lt_of_le_of_ne hx.1 (Ne.symm hn)
  have hreal : (p.1.val : ℝ) < x.val := by exact_mod_cast hlt
  unfold affineScore at he
  linarith [mul_lt_mul_of_pos_left hreal ha]

theorem upper_endpoint_uniquely_minimizes (p : Fin 4 × Fin 4) (x : Fin 4)
    (hx : x ∈ interval p) {a : ℝ} (ha : a < 0) (b : ℝ)
    (he : affineScore a b p.2 = affineScore a b x) : x = p.2 := by
  by_contra hn
  have hlt : x < p.2 := lt_of_le_of_ne hx.2 hn
  have hreal : (x.val : ℝ) < p.2.val := by exact_mod_cast hlt
  unfold affineScore at he
  linarith [mul_lt_mul_of_neg_left hreal ha]

theorem interval_affine_min_witness_same {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ e : Bool ≃ Bool, ∀ u,
      ∃ x, x ∈ interval (endpointsA u) ∧ x ∈ interval (endpointsB (e u)) ∧
        (∀ y ∈ interval (endpointsA u), affineScore a b x ≤ affineScore a b y) ∧
        (∀ y ∈ interval (endpointsB (e u)), affineScore a b x ≤ affineScore a b y) ∧
        (∀ y ∈ interval (endpointsA u), affineScore a b y = affineScore a b x → y = x) ∧
        (∀ y ∈ interval (endpointsB (e u)), affineScore a b y = affineScore a b x → y = x) := by
  have hA : ∀ u, (endpointsA u).1 ≤ (endpointsA u).2 := by decide
  have hB : ∀ u, (endpointsB u).1 ≤ (endpointsB u).2 := by decide
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,by decide,by decide⟩
    refine ⟨e,?_⟩
    intro u
    have he : (endpointsA u).2 = (endpointsB (e u)).2 := interval_upper_match u
    refine ⟨(endpointsA u).2,⟨hA u,le_rfl⟩,?_,?_,?_,?_,?_⟩
    · rw [he]
      exact ⟨hB (e u),le_rfl⟩
    · intro y hy
      exact upper_endpoint_minimizes _ _ hy hneg.le b
    · intro y hy
      rw [he]
      exact upper_endpoint_minimizes _ _ hy hneg.le b
    · intro y hy hy'
      exact upper_endpoint_uniquely_minimizes _ _ hy hneg b hy'.symm
    · intro y hy hy'
      rw [he] at hy' ⊢
      exact upper_endpoint_uniquely_minimizes _ _ hy hneg b hy'.symm
  · refine ⟨Equiv.refl Bool,?_⟩
    intro u
    have he : (endpointsA u).1 = (endpointsB u).1 := interval_lower_match u
    refine ⟨(endpointsA u).1,⟨le_rfl,hA u⟩,?_,?_,?_,?_,?_⟩
    · change (endpointsA u).1 ∈ interval (endpointsB u)
      rw [he]
      exact ⟨le_rfl,hB u⟩
    · intro y hy
      exact lower_endpoint_minimizes _ _ hy hpos.le b
    · intro y hy
      rw [he]
      exact lower_endpoint_minimizes _ _ hy hpos.le b
    · intro y hy hy'
      exact lower_endpoint_uniquely_minimizes _ _ hy hpos b hy'.symm
    · intro y hy hy'
      rw [he] at hy' ⊢
      exact lower_endpoint_uniquely_minimizes _ _ hy hpos b hy'.symm

end Intervals


section Rank
variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]

noncomputable def selectUpper (Q : Set P) : (P → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun f p := upperZeta f p.1
  map_add' f g := by
    ext p
    change upperZeta (fun q => f q + g q) p.1 = upperZeta f p.1 + upperZeta g p.1
    unfold upperZeta
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    split <;> simp_all
  map_smul' a f := by
    ext p
    change upperZeta (fun q => a * f q) p.1 = a * upperZeta f p.1
    unfold upperZeta
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    split <;> simp_all

theorem selectUpper_surj (Q : Set P) :
    Function.Surjective (selectUpper Q) := by
  classical
  intro h
  let g : P → ℚ := fun p => if hp : p ∈ Q then h ⟨p,hp⟩ else 0
  obtain ⟨f,hf⟩ := upperZeta_surjective g
  refine ⟨f,?_⟩
  funext p
  change upperZeta f p.1 = h p
  rw [hf]
  simp [g,p.2]

theorem selectUpper_range_dimension (Q : Set P) :
    Module.finrank ℚ (selectUpper Q).range = Nat.card Q := by
  classical
  letI : Fintype Q := Fintype.ofFinite Q
  rw [LinearMap.range_eq_top.mpr (selectUpper_surj Q)]
  simp [Nat.card_eq_fintype_card]

theorem selectUpper_defect (Q : Set P) :
    Module.finrank ℚ (selectUpper Q).ker = Fintype.card P - Nat.card Q := by
  have h := LinearMap.finrank_range_add_finrank_ker (selectUpper Q)
  rw [selectUpper_range_dimension,Module.finrank_pi] at h
  omega

end Rank


section Marked
variable {P L : Type*} [Fintype P] [PartialOrder P] [DecidableRel ((· ≤ ·) : P → P → Prop)]
variable {T : P → Type*} [∀ p, Fintype (T p)]

def markAt (r : ∀ p, L → T p → ℚ) (p : P) (n : T p → ℚ) (l : L) : ℚ :=
  ∑ t, r p l t * n t

def markExport (r : ∀ p, L → T p → ℚ) (n : ∀ p, T p → ℚ) (l : L) (h : P) : ℚ :=
  upperZeta (fun p => markAt r p (n p) l) h

theorem marked_agree_iff (r : ∀ p, L → T p → ℚ) (n m : ∀ p, T p → ℚ) :
    markExport r n = markExport r m ↔ ∀ p, markAt r p (n p) = markAt r p (m p) := by
  constructor
  · intro h p
    funext l
    have hl : (fun q => markAt r q (n q) l) = (fun q => markAt r q (m q) l) :=
      upperZeta_injective (congrFun h l)
    exact congrFun hl p
  · intro h
    funext l
    apply congrArg upperZeta
    funext p
    exact congrFun (h p) l

theorem marked_injective_iff (r : ∀ p, L → T p → ℚ) :
    Function.Injective (markExport r) ↔ ∀ p, Function.Injective (markAt r p) := by
  classical
  constructor
  · intro H p f g h
    let n : ∀ q, T q → ℚ := Function.update (fun _ _ => 0) p f
    let m : ∀ q, T q → ℚ := Function.update (fun _ _ => 0) p g
    have hm : markExport r n = markExport r m := by
      apply (marked_agree_iff r n m).mpr
      intro q
      by_cases he : q = p
      · subst q
        simpa [n,m] using h
      · simp [n,m,Function.update_of_ne he]
    have hnm := congrFun (H hm) p
    simpa [n,m] using hnm
  · intro H n m h
    funext p
    exact H p ((marked_agree_iff r n m).mp h p)

theorem native_direction_score_test {X : Type*} (f : X → ℝ) (B : Set X)
    {t : ℝ} {b : X} (hb : b ∈ B)
    (hmin : ∀ x ∈ B, f b ≤ f x) :
    t < f b ↔ B ⊆ {x | t < f x} := by
  constructor
  · intro h x hx
    exact h.trans_le (hmin x hx)
  · intro h
    exact h hb

theorem joint_minimum_test {X I : Type*} (f : I → X → ℝ) (B : Set X)
    (t : I → ℝ) (b : I → X) (hb : ∀ i, b i ∈ B)
    (hmin : ∀ i x, x ∈ B → f i (b i) ≤ f i x) :
    (∀ i, t i < f i (b i)) ↔ B ⊆ {x | ∀ i, t i < f i x} := by
  constructor
  · intro h x hx i
    exact (native_direction_score_test (f i) B (hb i) (hmin i)).mp (h i) hx
  · intro h i
    exact h (hb i) i

end Marked

end LatentIncidence
