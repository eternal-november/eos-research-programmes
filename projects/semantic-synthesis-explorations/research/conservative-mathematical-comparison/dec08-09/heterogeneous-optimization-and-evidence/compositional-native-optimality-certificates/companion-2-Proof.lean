import Mathlib
open Set
universe u v w
namespace NativeCert

def allElim {Z B : Type*} (p : Z → B) (U : Set Z) : Set B :=
  {b | ∀ z, p z = b → z ∈ U}

theorem elim_mem {Z B : Type*} (p : Z → B) (U : Set Z) (b : B) :
    b ∈ allElim p U ↔ p ⁻¹' {b} ⊆ U := by rfl

theorem elim_compl_image {Z B : Type*} (p : Z → B) (U : Set Z) :
    allElim p U = (p '' Uᶜ)ᶜ := by
  ext b
  change (∀ z, p z = b → z ∈ U) ↔ ¬ b ∈ p '' Uᶜ
  constructor
  · intro h
    rintro ⟨z,hz,rfl⟩
    exact hz (h z rfl)
  · intro h z hz
    by_contra hn
    exact h ⟨z,hn,hz⟩

theorem elim_adjunction {Z B : Type*} (p : Z → B) (U : Set Z) (V : Set B) :
    p ⁻¹' V ⊆ U ↔ V ⊆ allElim p U := by
  constructor
  · intro h b hb z hz
    apply h
    change p z ∈ V
    rwa [hz]
  · intro h z hz
    exact h hz z rfl

theorem elim_mono {Z B : Type*} (p : Z → B) : Monotone (allElim p) := by
  intro U V h b hb z hz
  exact h (hb z hz)

theorem elim_comp {Z Y B : Type*} (p : Z → Y) (q : Y → B) (U : Set Z) :
    allElim (q ∘ p) U = allElim q (allElim p U) := by
  ext b
  constructor
  · intro h y hy z hz
    exact h z (by change q (p z) = b; rw [hz,hy])
  · intro h z hz
    exact h (p z) hz z rfl

theorem elim_inter {Z B : Type*} (p : Z → B) (U V : Set Z) :
    allElim p (U ∩ V) = allElim p U ∩ allElim p V := by
  ext b
  constructor
  · intro h
    exact ⟨fun z hz => (h z hz).1,fun z hz => (h z hz).2⟩
  · rintro ⟨hU,hV⟩ z hz
    exact ⟨hU z hz,hV z hz⟩

theorem elim_iInter {Z B : Type*} {I : Type*} (p : Z → B) (U : I → Set Z) :
    allElim p (⋂ i,U i) = ⋂ i,allElim p (U i) := by
  ext b
  constructor
  · intro h
    exact mem_iInter.mpr (fun i z hz => mem_iInter.mp (h z hz) i)
  · intro h z hz
    exact mem_iInter.mpr (fun i => (mem_iInter.mp h i) z hz)

theorem elim_parent_union {Z Y : Type*} (p : Z → Y) (V : Set Y) (O : Set Z) :
    allElim p (p ⁻¹' V ∪ O) = V ∪ allElim p O := by
  ext y
  constructor
  · intro h
    by_cases hy : y ∈ V
    · exact Or.inl hy
    · right
      intro z hz
      rcases h z hz with hv|ho
      · exact False.elim (hy (hz ▸ hv))
      · exact ho
  · rintro (hy|ho) z hz
    · exact Or.inl (by change p z ∈ V; rwa [hz])
    · exact Or.inr (ho z hz)

theorem elim_nested_parent {Z Y B : Type*} (p : Z → Y) (q : Y → B)
    (V : Set Y) (O : Set Z) :
    allElim q (V ∪ allElim p O) = allElim (q ∘ p) (p ⁻¹' V ∪ O) := by
  rw [elim_comp,elim_parent_union]

def noRival {Z B : Type*} (p : Z → B) (F : Set Z) : Set B :=
  {b | ¬ ∃ z ∈ F, p z = b}

theorem noRival_eq {Z B : Type*} (p : Z → B) (F : Set Z) :
    noRival p F = allElim p Fᶜ := by
  ext b
  constructor
  · intro h z hz hf
    exact h ⟨z,hf,hz⟩
  · intro h
    rintro ⟨z,hf,hz⟩
    exact h z hz hf

theorem noRival_sound {Z B I : Type*} (p : Z → B) (F : Set Z) (O : I → Set Z)
    (hs : ∀ i, Disjoint F (O i)) {b : B}
    (h : b ∈ allElim p (⋃ i,O i)) : b ∈ noRival p F := by
  rintro ⟨z,hz,hp⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h z hp)
  exact Set.disjoint_left.mp (hs i) hz hi

theorem local_proofs_exact {Z : Type u} {I : Type v} {X : I → Type w}
    {P : I → Type*} (r : ∀ i,Z → X i) (F : Set Z) (Fi : ∀ i,Set (X i))
    (U : ∀ i,P i → Set (X i))
    (glue : F = ⋂ i,r i ⁻¹' Fi i)
    (complete : ∀ i,(Fi i)ᶜ = ⋃ j,U i j) :
    Fᶜ = ⋃ l : Σ i,P i, r l.1 ⁻¹' U l.1 l.2 := by
  classical
  ext z
  constructor
  · intro h
    have hi : ¬ ∀ i, r i z ∈ Fi i := by
      intro hh
      apply h
      rw [glue]
      exact mem_iInter.mpr hh
    push_neg at hi
    obtain ⟨i,hi⟩ := hi
    have hj : r i z ∈ ⋃ j,U i j := by rw [← complete i]; exact hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  · intro h hf
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    have hl' : r l.1 z ∈ (Fi l.1)ᶜ := by
      rw [complete]
      exact mem_iUnion.mpr ⟨l.2,hl⟩
    apply hl'
    rw [glue] at hf
    exact mem_iInter.mp hf l.1

def finiteRegion {Z I : Type*} (O : I → Set Z) (L : Finset I) : Set Z :=
  ⋃ i ∈ L,O i

theorem region_mem {Z I : Type*} (O : I → Set Z) (L : Finset I) (z : Z) :
    z ∈ finiteRegion O L ↔ ∃ i ∈ L, z ∈ O i := by simp [finiteRegion]

theorem region_mono {Z I : Type*} (O : I → Set Z) {L M : Finset I} (h : L ⊆ M) :
    finiteRegion O L ⊆ finiteRegion O M := by
  intro z hz
  obtain ⟨i,hi,ho⟩ := (region_mem _ _ _).mp hz
  exact (region_mem _ _ _).mpr ⟨i,h hi,ho⟩

theorem finite_leaf_sound {Z I B : Type*} (p : Z → B) (F : Set Z)
    (O : I → Set Z) (L : Finset I)
    (hO : ∀ i ∈ L, Disjoint F (O i)) :
    allElim p (finiteRegion O L) ⊆ noRival p F := by
  intro b hb
  rintro ⟨z,hz,hp⟩
  obtain ⟨i,hi,ho⟩ := (region_mem _ _ _).mp (hb z hp)
  exact Set.disjoint_left.mp (hO i hi) hz ho

theorem nested_flat_contains {Z Y B I : Type*} (p : Z → Y) (q : Y → B)
    (O : I → Set Z) (L : Finset I) (M : Set (Finset I))
    (h : ∀ K ∈ M, K ⊆ L) (V : Set Y) :
    allElim q (V ∪ ⋃ K ∈ M,allElim p (finiteRegion O K)) ⊆
      allElim (q ∘ p) (p ⁻¹' V ∪ finiteRegion O L) := by
  rw [elim_comp,elim_parent_union]
  apply elim_mono q
  intro y hy
  rcases hy with hv|hu
  · exact Or.inl hv
  · obtain ⟨K,hK,hp⟩ := mem_iUnion₂.mp hu
    exact Or.inr (elim_mono p (region_mono O (h K hK)) hp)

end NativeCert

namespace NativeCert
open Set
theorem elim_open_of_closed {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsClosedMap p) (U : Set Z) (hu : IsOpen U) :
    IsOpen (allElim p U) := by
  rw [elim_compl_image]
  exact (hp _ hu.isClosed_compl).isOpen_compl

theorem elim_open_iff_closed {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) :
    (∀ U : Set Z, IsOpen U → IsOpen (allElim p U)) ↔ IsClosedMap p := by
  constructor
  · intro h C hc
    have ho := h Cᶜ hc.isOpen_compl
    rw [elim_compl_image,compl_compl] at ho
    have hs := ho.isClosed_compl
    simpa only [compl_compl] using hs
  · exact elim_open_of_closed p

theorem finite_elim_mem {Z B I : Type*} [TopologicalSpace Z]
    (p : Z → B) (b : B) (hp : IsCompact (p ⁻¹' {b})) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) :
    b ∈ allElim p (⋃ i,O i) ↔ ∃ L : Finset I, b ∈ allElim p (finiteRegion O L) := by
  constructor
  · intro h
    have hs : p ⁻¹' {b} ⊆ ⋃ i,O i := (elim_mem _ _ _).mp h
    obtain ⟨L,hL⟩ := hp.elim_finite_subcover O ho hs
    exact ⟨L,(elim_mem _ _ _).mpr hL⟩
  · rintro ⟨L,hL⟩ z hz
    obtain ⟨i,_,hi⟩ := (region_mem _ _ _).mp (hL z hz)
    exact mem_iUnion.mpr ⟨i,hi⟩

theorem finite_elim {Z B I : Type*} [TopologicalSpace Z]
    (p : Z → B) (hp : ∀ b, IsCompact (p ⁻¹' {b})) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) :
    allElim p (⋃ i,O i) = ⋃ L : Finset I, allElim p (finiteRegion O L) := by
  ext b
  rw [mem_iUnion,finite_elim_mem p b (hp b) O ho]

theorem compact_of_finite_elim {Z : Type u} {B : Type v} [TopologicalSpace Z]
    (p : Z → B)
    (h : ∀ {I : Type u} (O : I → Set Z), (∀ i, IsOpen (O i)) →
      allElim p (⋃ i,O i) = ⋃ L : Finset I, allElim p (finiteRegion O L)) :
    ∀ b, IsCompact (p ⁻¹' {b}) := by
  intro b
  apply isCompact_iff_finite_subcover.mpr
  intro I O ho hcov
  have hb : b ∈ allElim p (⋃ i,O i) := (elim_mem _ _ _).mpr hcov
  rw [h O ho] at hb
  obtain ⟨L,hL⟩ := mem_iUnion.mp hb
  exact ⟨L,(elim_mem _ _ _).mp hL⟩

theorem proper_certificate_characterization {Z : Type u} {B : Type v}
    [TopologicalSpace Z] [TopologicalSpace B] (p : Z → B) (hc : Continuous p) :
    IsProperMap p ↔
      (∀ U : Set Z, IsOpen U → IsOpen (allElim p U)) ∧
      (∀ {I : Type u} (O : I → Set Z), (∀ i, IsOpen (O i)) →
        allElim p (⋃ i,O i) = ⋃ L : Finset I, allElim p (finiteRegion O L)) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  constructor
  · rintro ⟨_,hm,hk⟩
    exact ⟨elim_open_of_closed p hm,fun O ho => finite_elim p hk O ho⟩
  · rintro ⟨ho,hk⟩
    exact ⟨hc,(elim_open_iff_closed p).mp ho,compact_of_finite_elim p hk⟩

theorem directed_finite_upper {Z I : Type*} [Nonempty I]
    (O : I → Set Z) (hd : Directed (· ⊆ ·) O) (L : Finset I) :
    ∃ i : I, finiteRegion O L ⊆ O i := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,fun _ hz => by simp [finiteRegion] at hz⟩
  | insert a L ha ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,haj,hij⟩ := hd a i
    refine ⟨j,?_⟩
    intro z hz
    obtain ⟨k,hk,hz'⟩ := (region_mem _ _ _).mp hz
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact haj hz'
    · exact hij (hi ((region_mem _ _ _).mpr ⟨k,hk,hz'⟩))

theorem directed_elim {Z B I : Type*} [TopologicalSpace Z] [Nonempty I]
    (p : Z → B) (hp : ∀ b, IsCompact (p ⁻¹' {b})) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) (hd : Directed (· ⊆ ·) O) :
    allElim p (⋃ i,O i) = ⋃ i, allElim p (O i) := by
  ext b
  constructor
  · intro hb
    obtain ⟨L,hL⟩ := (finite_elim_mem p b (hp b) O ho).mp hb
    obtain ⟨i,hi⟩ := directed_finite_upper O hd L
    exact mem_iUnion.mpr ⟨i,elim_mono p hi hL⟩
  · intro hb z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨i,hi z hz⟩

theorem finiteRegion_open {Z I : Type*} [TopologicalSpace Z] (O : I → Set Z)
    (L : Finset I) (ho : ∀ i, IsOpen (O i)) :
    IsOpen (finiteRegion O L) := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ho i))

theorem finite_certificate_export {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i) :
    noRival p F = ⋃ L : Finset I, allElim p (finiteRegion O L) := by
  rw [noRival_eq,hex,finite_elim p (isProperMap_iff_isClosedMap_and_compact_fibers.mp hp).2.2 O ho]

theorem finite_certificate_region_open {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsClosedMap p) (O : I → Set Z) (ho : ∀ i, IsOpen (O i))
    (L : Finset I) : IsOpen (allElim p (finiteRegion O L)) :=
  elim_open_of_closed p hp _ (finiteRegion_open O L ho)

theorem noRival_open {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i) :
    IsOpen (noRival p F) := by
  rw [finite_certificate_export p hp F O ho hex]
  exact isOpen_iUnion (finite_certificate_region_open p
    (isProperMap_iff_isClosedMap_and_compact_fibers.mp hp).2.1 O ho)

end NativeCert

namespace NativeCert
open Set
def Rectangular {J B I : Type*} {Z : I → Type*}
    (p : ∀ i,Z i → B) (q : J → B) (r : ∀ i,J → Z i) : Prop :=
  ∀ (b : B) (z : ∀ i,Z i), (∀ i,p i (z i) = b) →
    ∃ j : J, q j = b ∧ ∀ i,r i j = z i

theorem branch_sound {J B I : Type*} {Z : I → Type*}
    (p : ∀ i,Z i → B) (q : J → B) (r : ∀ i,J → Z i)
    (comm : ∀ i j,p i (r i j) = q j) (O : ∀ i,Set (Z i)) :
    (⋃ i, allElim (p i) (O i)) ⊆ allElim q (⋃ i,r i ⁻¹' O i) := by
  intro b hb j hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨i,hi (r i j) ((comm i j).trans hq)⟩

theorem branch_exact_of_rect {J B I : Type*} {Z : I → Type*}
    (p : ∀ i,Z i → B) (q : J → B) (r : ∀ i,J → Z i)
    (comm : ∀ i j,p i (r i j) = q j) (hrect : Rectangular p q r)
    (O : ∀ i,Set (Z i)) :
    allElim q (⋃ i,r i ⁻¹' O i) = ⋃ i,allElim (p i) (O i) := by
  classical
  apply le_antisymm _ (branch_sound p q r comm O)
  intro b hb
  by_contra hn
  have hbad : ∀ i, ∃ z : Z i, p i z = b ∧ z ∉ O i := by
    intro i
    have hi : ¬ b ∈ allElim (p i) (O i) := fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)
    change ¬ ∀ z, p i z = b → z ∈ O i at hi
    push_neg at hi
    exact hi
  choose z hz using hbad
  obtain ⟨j,hj,hr⟩ := hrect b z (fun i => (hz i).1)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hb j hj)
  have hi' : r i j ∈ O i := hi
  rw [hr i] at hi'
  exact (hz i).2 hi'

theorem branch_rect_iff {J B I : Type*} {Z : I → Type*}
    (p : ∀ i,Z i → B) (q : J → B) (r : ∀ i,J → Z i)
    (comm : ∀ i j,p i (r i j) = q j) :
    (∀ O : ∀ i,Set (Z i), allElim q (⋃ i,r i ⁻¹' O i) = ⋃ i,allElim (p i) (O i)) ↔
      Rectangular p q r := by
  classical
  constructor
  · intro h b z hz
    by_contra hn
    let O (i : I) : Set (Z i) := {z i}ᶜ
    have hb : b ∈ allElim q (⋃ i,r i ⁻¹' O i) := by
      intro j hj
      have hnot : ¬ ∀ i,r i j = z i := fun hh => hn ⟨j,hj,hh⟩
      push_neg at hnot
      obtain ⟨i,hi⟩ := hnot
      exact mem_iUnion.mpr ⟨i,hi⟩
    rw [h O] at hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact hi (z i) (hz i) rfl
  · exact branch_exact_of_rect p q r comm

theorem diagonal_joint_certificate :
    let q : Bool → Unit := fun _ => ()
    let U : Set Bool := {true}
    let V : Set Bool := {false}
    () ∈ allElim q (U ∪ V) ∧ () ∉ allElim q U ∧ () ∉ allElim q V := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro b _
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h
    have hb : false ∈ ({true} : Set Bool) := h false rfl
    contradiction
  · intro h
    have hb : true ∈ ({false} : Set Bool) := h true rfl
    contradiction

section Context
variable {Z B Z' B' : Type*}
variable (p : Z → B) (p' : Z' → B') (h : Z' → Z) (g : B' → B)
def FibreBack : Prop :=
  ∀ b' z,p z = g b' → ∃ z',p' z' = b' ∧ h z' = z

theorem context_sound (comm : ∀ z',p (h z') = g (p' z')) (O : Set Z) :
    g ⁻¹' allElim p O ⊆ allElim p' (h ⁻¹' O) := by
  intro b' hb z' hz'
  exact hb (h z') (by rw [comm,hz'])

theorem context_exact_of_back (comm : ∀ z',p (h z') = g (p' z'))
    (back : FibreBack p p' h g) (O : Set Z) :
    g ⁻¹' allElim p O = allElim p' (h ⁻¹' O) := by
  apply le_antisymm (context_sound p p' h g comm O)
  intro b' hb z hz
  obtain ⟨z',hz',he⟩ := back b' z hz
  have ho := hb z' hz'
  change h z' ∈ O at ho
  rwa [he] at ho

theorem context_open_exact_iff [TopologicalSpace Z] [T1Space Z]
    (comm : ∀ z',p (h z') = g (p' z')) :
    (∀ O : Set Z, IsOpen O → g ⁻¹' allElim p O = allElim p' (h ⁻¹' O)) ↔
      FibreBack p p' h g := by
  classical
  constructor
  · intro hex b' z hz
    by_contra hn
    let O : Set Z := {z}ᶜ
    have hb : b' ∈ allElim p' (h ⁻¹' O) := by
      intro z' heq
      change h z' ∉ ({z} : Set Z)
      intro he
      exact hn ⟨z',heq,he⟩
    rw [← hex O isClosed_singleton.isOpen_compl] at hb
    exact hb z hz rfl
  · intro back O _
    exact context_exact_of_back p p' h g comm back O

theorem context_exact_iff (comm : ∀ z',p (h z') = g (p' z')) :
    (∀ O : Set Z, g ⁻¹' allElim p O = allElim p' (h ⁻¹' O)) ↔
      FibreBack p p' h g := by
  classical
  constructor
  · intro hex b' z hz
    by_contra hn
    let O : Set Z := {z}ᶜ
    have hb : b' ∈ allElim p' (h ⁻¹' O) := by
      intro z' heq
      change h z' ∉ ({z} : Set Z)
      intro he
      exact hn ⟨z',heq,he⟩
    rw [← hex O] at hb
    exact hb z hz rfl
  · exact fun back O => context_exact_of_back p p' h g comm back O

theorem pullback_elim (O : Set Z) :
    g ⁻¹' allElim p O =
      allElim (fun x : {a : Z × B' // p a.1 = g a.2} => x.1.2)
        ((fun x : {a : Z × B' // p a.1 = g a.2} => x.1.1) ⁻¹' O) := by
  apply context_exact_of_back
  · exact fun x => x.2
  · intro b' z hz
    exact ⟨⟨(z,b'),hz⟩,rfl,rfl⟩

theorem proof_payload_reuse {I K : Type*} [DecidableEq K]
    (comm : ∀ z',p (h z') = g (p' z')) (O : I → Set Z)
    (N : K → Set Z') (L : Finset I) (translate : I → Finset K)
    (ht : ∀ i ∈ L,h ⁻¹' O i ⊆ finiteRegion N (translate i)) :
    g ⁻¹' allElim p (finiteRegion O L) ⊆
      allElim p' (finiteRegion N (L.biUnion translate)) := by
  apply le_trans (context_sound p p' h g comm _)
  apply elim_mono p'
  intro z' hz'
  obtain ⟨i,hi,ho⟩ := (region_mem _ _ _).mp hz'
  obtain ⟨k,hk,hn⟩ := (region_mem _ _ _).mp (ht i hi ho)
  exact (region_mem _ _ _).mpr ⟨k,Finset.mem_biUnion.mpr ⟨i,hi,hk⟩,hn⟩

end Context

theorem attainable_grade_export {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (a : Z → B) (hp : IsProperMap a) (F : Set Z) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i) :
    (a '' F)ᶜ = ⋃ L : Finset I, allElim a (finiteRegion O L) := by
  rw [← finite_certificate_export a hp F O ho hex,noRival_eq,elim_compl_image,compl_compl]

end NativeCert

namespace NativeCert
open Set

theorem finite_net_export_exists {Z I : Type*} [PseudoMetricSpace Z] (K : Set Z)
    (hK : IsCompact K) (O : I → Set Z) (ho : ∀ i, IsOpen (O i))
    (hO : K ⊆ ⋃ i,O i) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : Set Z, N ⊆ K ∧ N.Finite ∧
      (∀ z ∈ K, ∃ n ∈ N, dist z n ≤ δ) ∧
      (∀ n ∈ N, ∃ i, Metric.closedBall n δ ⊆ O i) := by
  obtain ⟨d,hd,hball⟩ := lebesgue_number_lemma_of_metric hK ho hO
  have hd' : 0 < d/2 := by linarith
  obtain ⟨N,hN,hF,hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (d/2) hd'
  refine ⟨d/2,hd',N,hN,hF,?_,?_⟩
  · intro z hz
    obtain ⟨n,hn,hz'⟩ := mem_iUnion₂.mp (hcov hz)
    exact ⟨n,hn,le_of_lt hz'⟩
  · intro n hn
    obtain ⟨i,hi⟩ := hball n (hN hn)
    refine ⟨i,?_⟩
    intro z hz
    apply hi
    have hzd : dist z n ≤ d/2 := hz
    exact lt_of_le_of_lt hzd (by linarith)

theorem net_finite_certificate {Z I : Type*} [PseudoMetricSpace Z] [DecidableEq I]
    (K : Set Z) (N : Finset Z) (δ : ℝ) (O : I → Set Z)
    (hn : ∀ z ∈ K, ∃ n ∈ N, dist z n ≤ δ)
    (leaf : Z → I)
    (hm : ∀ n ∈ N, K ∩ Metric.closedBall n δ ⊆ O (leaf n)) :
    K ⊆ finiteRegion O (N.image leaf) := by
  intro z hz
  obtain ⟨n,hn',hzn⟩ := hn z hz
  exact (region_mem _ _ _).mpr ⟨leaf n,Finset.mem_image.mpr ⟨n,hn',rfl⟩,
    hm n hn' ⟨hz,hzn⟩⟩

theorem proper_compose {Z Y B : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace B] (p : Z → Y) (q : Y → B)
    (hp : IsProperMap p) (hq : IsProperMap q) : IsProperMap (q ∘ p) := hq.comp hp

theorem feasible_fibre_min {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z) (hF : IsClosed F)
    (c : Z → ℝ) (hc : LowerSemicontinuous c) (b : B)
    (hne : (p ⁻¹' {b} ∩ F).Nonempty) :
    ∃ z ∈ p ⁻¹' {b} ∩ F, IsMinOn c (p ⁻¹' {b} ∩ F) z := by
  have hK : IsCompact (p ⁻¹' {b} ∩ F) := 
    ((isProperMap_iff_isClosedMap_and_compact_fibers.mp hp).2.2 b).inter_right hF
  exact (hc.lowerSemicontinuousOn _).exists_isMinOn hne hK

theorem strict_value_cut_export {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z)
    (O : I → Set Z) (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i)
    (c : Z → ℝ) (hc : LowerSemicontinuous c) (t : ℝ) :
    {b : B | ∀ z ∈ F,p z = b → t < c z} =
      ⋃ L : Finset I, allElim (fun z : {z : Z // c z ≤ t} => p z.1)
        (finiteRegion (fun i => (fun z : {z : Z // c z ≤ t} => z.1) ⁻¹' O i) L) := by
  let D := {z : Z | c z ≤ t}
  let q : D → B := fun z => p z.1
  let F' : Set D := Subtype.val ⁻¹' F
  let O' (i : I) : Set D := Subtype.val ⁻¹' O i
  have hD : IsClosed D := (lowerSemicontinuous_iff_isClosed_preimage.mp hc) t
  have hp' : IsProperMap q := hp.restrict hD
  have ho' (i : I) : IsOpen (O' i) := (ho i).preimage continuous_subtype_val
  have hex' : F'ᶜ = ⋃ i,O' i := by
    ext z
    change z.1 ∈ Fᶜ ↔ z ∈ ⋃ i,O' i
    rw [hex]
    simp only [mem_iUnion]
    rfl
  change {b : B | ∀ z ∈ F,p z = b → t < c z} =
    ⋃ L : Finset I, allElim q (finiteRegion O' L)
  rw [← finite_certificate_export q hp' F' O' ho' hex']
  ext b
  constructor
  · intro hb
    change ∀ z ∈ F,p z = b → t < c z at hb
    rintro ⟨z,hz,hq⟩
    exact (not_lt_of_ge z.2) (hb z.1 hz hq)
  · intro hb z hz he
    by_contra hn
    exact hb ⟨⟨z,le_of_not_gt hn⟩,hz,he⟩

theorem strict_cut_open {Z B I : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z)
    (O : I → Set Z) (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i)
    (c : Z → ℝ) (hc : LowerSemicontinuous c) (t : ℝ) :
    IsOpen {b : B | ∀ z ∈ F,p z = b → t < c z} := by
  rw [strict_value_cut_export p hp F O ho hex c hc t]
  have hD : IsClosed {z : Z | c z ≤ t} := (lowerSemicontinuous_iff_isClosed_preimage.mp hc) t
  have hp' : IsProperMap (fun z : {z : Z // c z ≤ t} => p z.1) := hp.restrict hD
  exact isOpen_iUnion (finite_certificate_region_open _ hp'.isClosedMap _
    (fun i => (ho i).preimage continuous_subtype_val))

theorem strict_challenge_exhaust (t x : ℝ) :
    x < t ↔ ∃ n : ℕ, x ≤ t - 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < t-x by linarith)
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith

theorem strict_level_dual_sup (α : ℝ) (B : Set ℝ)
    (sound : ∀ t ∈ B,t ≤ α) (complete : ∀ t < α,t ∈ B) :
    sSup B = α := by
  have hne : B.Nonempty := ⟨α-1,complete _ (by linarith)⟩
  have hb : BddAbove B := ⟨α,sound⟩
  apply le_antisymm (csSup_le hne sound)
  by_contra hn
  have ht : sSup B < α := lt_of_not_ge hn
  let t := (sSup B + α)/2
  have htm : t ∈ B := complete _ (by dsimp [t]; linarith)
  have h' := le_csSup hb htm
  dsimp [t] at h'
  linarith

theorem epsilon_witness_bound {W : Type*} (F : Set W) (c : W → ℝ) (t ε : ℝ)
    (hl : ∀ z ∈ F,t ≤ c z) (w : W) (hw : w ∈ F) (hU : c w ≤ t+ε) :
    w ∈ F ∧ ∀ z ∈ F,c w ≤ c z + ε := by
  exact ⟨hw,fun z hz => by linarith [hl z hz]⟩

end NativeCert

namespace NativeCert
open Set
theorem proper_pullback {Z B B' : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    [TopologicalSpace B'] (p : Z → B) (g : B' → B)
    (hp : IsProperMap p) (hg : Continuous g) :
    IsProperMap (fun x : {a : Z × B' // p a.1 = g a.2} => x.1.2) := by
  let P := {a : Z × B' | p a.1 = g a.2}
  let q : P → B' := fun x => x.1.2
  change IsProperMap q
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_snd.comp continuous_subtype_val,?_,?_⟩
  · intro S hs
    obtain ⟨C,hC,he⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hs
    have hC' : IsClosed ((Prod.map p id) '' C) := hp.universally_closed B' C hC
    have hc : q '' S = (fun b' : B' => (g b',b')) ⁻¹' ((Prod.map p id) '' C) := by
      ext b'
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hx' : x.1 ∈ C := by
          change x ∈ Subtype.val ⁻¹' C
          rw [he]
          exact hx
        exact ⟨x.1,hx',Prod.ext x.2 rfl⟩
      · rintro ⟨⟨z,b''⟩,hz,h⟩
        have h1 : p z = g b' := congrArg Prod.fst h
        have h2 : b'' = b' := congrArg Prod.snd h
        subst b''
        exact ⟨⟨(z,b'),h1⟩,by rw [← he]; exact hz,rfl⟩
    rw [hc]
    exact hC'.preimage (hg.prodMk continuous_id)
  · intro b'
    let F : Set Z := p ⁻¹' {g b'}
    letI : CompactSpace F := isCompact_iff_compactSpace.mp
      ((isProperMap_iff_isClosedMap_and_compact_fibers.mp hp).2.2 (g b'))
    let a : F → P := fun z => ⟨(z.1,b'),z.2⟩
    have ha : Continuous a :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have hcomp : IsCompact (a '' (Set.univ : Set F)) := isCompact_univ.image ha
    have eq : a '' (Set.univ : Set F) = q ⁻¹' {b'} := by
      ext x
      constructor
      · rintro ⟨z,_,rfl⟩
        rfl
      · intro hx
        have hq : x.1.2 = b' := hx
        have hz : p x.1.1 = g b' := x.2.trans (congrArg g hq)
        refine ⟨⟨x.1.1,hz⟩,Set.mem_univ _,?_⟩
        apply Subtype.ext
        exact Prod.ext rfl hq.symm
    rwa [eq] at hcomp

def tailExclude (n : ℕ) : Set ℝ := {z | 1 / ((n : ℝ) + 1) < z}

theorem endpoint_no_finite_support (L : Finset ℕ) :
    ¬ Set.Ioc (0:ℝ) 1 ⊆ finiteRegion tailExclude L := by
  classical
  intro h
  let k := L.sup id
  let z : ℝ := 1 / ((k : ℝ) + 2)
  have hz : z ∈ Set.Ioc (0:ℝ) 1 := by
    refine ⟨by dsimp [z]; positivity,?_⟩
    dsimp [z]
    have hk : 0 ≤ (k : ℝ) := by positivity
    exact (div_le_iff₀ (by positivity : 0 < (k : ℝ)+2)).mpr (by linarith)
  obtain ⟨n,hn,ho⟩ := (region_mem _ _ _).mp (h hz)
  have hnk : n ≤ k := Finset.le_sup (f := id) hn
  have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
  have hle : z ≤ 1 / ((n : ℝ) + 1) := by
    dsimp [z]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact not_lt_of_ge hle ho

theorem strict_earlier_finite_support (t : ℝ) (ht : t < 0) :
    ∃ L : Finset ℕ, {z : ℝ | -z < t} ⊆ finiteRegion tailExclude L := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < -t by linarith)
  refine ⟨{n},?_⟩
  intro z hz
  have hz' : -z < t := hz
  exact (region_mem _ _ _).mpr ⟨n,Finset.mem_singleton_self _,by
    change 1 / ((n : ℝ)+1) < z
    linarith⟩

theorem all_positive_tail_cover : {z : ℝ | 0 < z} = ⋃ n, tailExclude n := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < z from hz)
    exact mem_iUnion.mpr ⟨n,hn⟩
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have hpos : 0 < (1 : ℝ) / ((n : ℝ)+1) := by positivity
    exact lt_trans hpos hn

theorem actual_nonattainment :
    (∀ z ∈ Set.Ioc (0:ℝ) 1, 0 ≤ z) ∧
    (∀ ε:ℝ,0<ε → ∃ z∈Set.Ioc (0:ℝ) 1,z<ε) ∧
    ¬ ∃ z∈Set.Ioc (0:ℝ) 1,z=0 := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact le_of_lt hz.1
  · intro ε he
    let z := min (ε/2) 1
    have hpos : 0 < z := by
      dsimp [z]
      exact lt_min (by linarith) (by norm_num)
    exact ⟨z,⟨hpos,min_le_right _ _⟩,lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  · rintro ⟨z,hz,rfl⟩
    exact (lt_irrefl 0) hz.1

theorem all_winner_certificate_exact {W Z B I : Type*}
    [TopologicalSpace Z] [TopologicalSpace B]
    (p : Z → B) (hp : IsProperMap p) (F : Set Z) (O : I → Set Z)
    (ho : ∀ i, IsOpen (O i)) (hex : Fᶜ = ⋃ i,O i)
    (V : Set W) (b : W → B) (R : W → W → Prop)
    (challenge : ∀ w ∈ V,b w ∈ noRival p F ↔ ∀ v ∈ V,R w v) :
    {w : W | w ∈ V ∧ ∀ v ∈ V,R w v} =
      {w : W | w ∈ V ∧ ∃ L : Finset I,b w ∈ allElim p (finiteRegion O L)} := by
  ext w
  constructor
  · rintro ⟨hw,hr⟩
    have hn := (challenge w hw).mpr hr
    rw [finite_certificate_export p hp F O ho hex] at hn
    exact ⟨hw,mem_iUnion.mp hn⟩
  · rintro ⟨hw,hL⟩
    refine ⟨hw,(challenge w hw).mp ?_⟩
    rw [finite_certificate_export p hp F O ho hex]
    exact mem_iUnion.mpr hL

end NativeCert
