import Mathlib

namespace ContextualFrontiers

open Set

variable {X Y Z L W : Type*}

def Up (r : X → X → Prop) (S : Set X) : Set X :=
  {x | ∃ y ∈ S, r y x}

def Covers (r : X → X → Prop) (S T : Set X) : Prop :=
  ∀ x ∈ T, ∃ y ∈ S, r y x

def Image (R : X → Set Y) (S : Set X) : Set Y :=
  {y | ∃ x ∈ S, y ∈ R x}

def Pull (R : X → Set Y) (B : Set Y) : Set X :=
  {x | ∃ y ∈ R x, y ∈ B}

def Hit (S B : Set X) : Prop := ∃ x ∈ S, x ∈ B

def Obs (T : Set (Set X)) (S : Set X) : Set (Set X) :=
  {B | B ∈ T ∧ Hit S B}

def Close (T : Set (Set X)) (S : Set X) : Set X :=
  {x | ∀ B ∈ T, x ∈ B → Hit S B}

def Dom (T : Set (Set X)) (p q : X) : Prop :=
  ∀ B ∈ T, q ∈ B → p ∈ B

def LocalLaw (r : X → X → Prop) (s : Y → Y → Prop) (R : X → Set Y) : Prop :=
  ∀ x x', r x x' → ∀ y ∈ R x', ∃ z ∈ R x, s z y

def LeastTest (T : Set (Set X)) (x : X) : Prop :=
  {y | Dom T y x} ∈ T

def LocalRefinement (T : Set (Set X)) : Prop :=
  ∀ x B C, B ∈ T → C ∈ T → x ∈ B → x ∈ C →
    ∃ D ∈ T, x ∈ D ∧ D ⊆ B ∩ C

def MarkLE [PartialOrder Y] (p q : Y × W) : Prop :=
  p.1 < q.1 ∨ p = q

def MinMarked [PartialOrder Y] (S : Set (Y × W)) : Set (Y × W) :=
  {p | p ∈ S ∧ ∀ q ∈ S, ¬ q.1 < p.1}

def TagOrder (r : X → X → Prop) (tag : X → L) (x y : X) : Prop :=
  r x y ∧ tag x = tag y

def BinImage (R : X → Y → Set Z) (S : Set X) (T : Set Y) : Set Z :=
  {z | ∃ x ∈ S, ∃ y ∈ T, z ∈ R x y}

theorem up_extensive (r : X → X → Prop) (hr : Reflexive r) (S : Set X) :
    S ⊆ Up r S := by
  intro x hx
  exact ⟨x,hx,hr x⟩

theorem up_mono (r : X → X → Prop) {S T : Set X} (h : S ⊆ T) :
    Up r S ⊆ Up r T := by
  rintro x ⟨y,hy,he⟩
  exact ⟨y,h hy,he⟩

theorem up_idempotent (r : X → X → Prop) (hr : Reflexive r) (ht : Transitive r) (S : Set X) :
    Up r (Up r S) = Up r S := by
  apply Subset.antisymm
  · rintro x ⟨y,⟨z,hz,hzy⟩,hyx⟩
    exact ⟨z,hz,ht hzy hyx⟩
  · exact up_extensive r hr (Up r S)

theorem cover_iff_up_subset (r : X → X → Prop) (hr : Reflexive r) (ht : Transitive r) (S T : Set X) :
    Covers r S T ↔ Up r T ⊆ Up r S := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := hx
    obtain ⟨z,hz,hzy⟩ := h y hy
    exact ⟨z,hz,ht hzy he⟩
  · intro h y hy
    exact h (up_extensive r hr T hy)

theorem localLaw_cover {r : X → X → Prop} {s : Y → Y → Prop} {R : X → Set Y}
    (h : LocalLaw r s R) {S T : Set X} (hc : Covers r S T) :
    Covers s (Image R S) (Image R T) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hy
  obtain ⟨z,hz,hzx⟩ := hc x hx
  obtain ⟨w,hw,hwy⟩ := h z x hzx y hxy
  exact ⟨w,⟨z,hz,hw⟩,hwy⟩

theorem localLaw_preserves_up_eq {r : X → X → Prop} {s : Y → Y → Prop} {R : X → Set Y}
    (hr : Reflexive r) (ht : Transitive r) (hs : Reflexive s) (hu : Transitive s)
    (h : LocalLaw r s R) {S T : Set X} (he : Up r S=Up r T) :
    Up s (Image R S)=Up s (Image R T) := by
  apply Set.Subset.antisymm
  · exact (cover_iff_up_subset s hs hu _ _).mp
      (localLaw_cover h ((cover_iff_up_subset r hr ht _ _).mpr (by rw [he])))
  · exact (cover_iff_up_subset s hs hu _ _).mp
      (localLaw_cover h ((cover_iff_up_subset r hr ht _ _).mpr (by rw [he])))

theorem up_single_pair {r : X → X → Prop} (ht : Transitive r)
    {x y : X} (h : r x y) :
    Up r ({x,y} : Set X) = Up r ({x} : Set X) := by
  ext z
  constructor
  · rintro ⟨w,hw,hz⟩
    rcases hw with hw|hw
    · exact ⟨x,rfl,hw ▸ hz⟩
    · change w=y at hw
      exact ⟨x,rfl,ht h (hw ▸ hz)⟩
  · rintro ⟨w,hw,hz⟩
    exact ⟨w,Or.inl hw,hz⟩

theorem preserve_up_eq_localLaw {r : X → X → Prop} {s : Y → Y → Prop}
    {R : X→Set Y} (ht : Transitive r) (hs : Reflexive s)
    (h : ∀ S T, Up r S=Up r T → Up s (Image R S)=Up s (Image R T)) :
    LocalLaw r s R := by
  intro x y he z hz
  have h0 : z ∈ Up s (Image R ({x,y}:Set X)) :=
    ⟨z,⟨y,Or.inr rfl,hz⟩,hs z⟩
  rw [h _ _ (up_single_pair ht he)] at h0
  obtain ⟨w,⟨a,ha,hw⟩,hwz⟩ := h0
  change a=x at ha
  exact ⟨w,ha ▸ hw,hwz⟩

theorem localLaw_iff_preserve {r : X → X → Prop} {s : Y → Y → Prop}
    {R : X→Set Y} (hr : Reflexive r) (ht : Transitive r) (hs : Reflexive s) (hu : Transitive s) :
    LocalLaw r s R ↔ ∀ S T, Up r S=Up r T → Up s (Image R S)=Up s (Image R T) := by
  exact ⟨fun h _ _ he => localLaw_preserves_up_eq hr ht hs hu h he,
    preserve_up_eq_localLaw ht hs⟩

theorem hit_image_iff_pull (R : X→Set Y) (S : Set X) (B : Set Y) :
    Hit (Image R S) B ↔ Hit S (Pull R B) := by
  constructor
  · rintro ⟨y,⟨x,hx,hy⟩,hb⟩
    exact ⟨x,hx,⟨y,hy,hb⟩⟩
  · rintro ⟨x,hx,⟨y,hy,hb⟩⟩
    exact ⟨y,⟨x,hx,hy⟩,hb⟩

theorem obs_mono (T : Set (Set X)) {S U : Set X} (h : S ⊆ U) :
    Obs T S ⊆ Obs T U := by
  intro B hB
  obtain ⟨x,hx,hb⟩ := hB.2
  exact ⟨hB.1,⟨x,h hx,hb⟩⟩

theorem obs_union (T : Set (Set X)) (S U : Set X) :
    Obs T (S∪U)=Obs T S∪Obs T U := by
  ext B
  constructor
  · rintro ⟨hT,⟨x,hx,hb⟩⟩
    rcases hx with hs|hu
    · exact Or.inl ⟨hT,⟨x,hs,hb⟩⟩
    · exact Or.inr ⟨hT,⟨x,hu,hb⟩⟩
  · rintro (⟨hT,⟨x,hx,hb⟩⟩|⟨hT,⟨x,hx,hb⟩⟩)
    · exact ⟨hT,⟨x,Or.inl hx,hb⟩⟩
    · exact ⟨hT,⟨x,Or.inr hx,hb⟩⟩

theorem obs_iUnion {I : Type*} (T : Set (Set X)) (S : I→Set X) :
    Obs T (⋃ i, S i)=⋃ i, Obs T (S i) := by
  ext B
  constructor
  · rintro ⟨hT,⟨x,hx,hB⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hT,⟨x,hi,hB⟩⟩
  · intro h
    obtain ⟨i,hT,⟨x,hx,hB⟩⟩ := mem_iUnion.mp h
    exact ⟨hT,⟨x,mem_iUnion.mpr ⟨i,hx⟩,hB⟩⟩

theorem close_extensive (T : Set (Set X)) (S : Set X) :
    S ⊆ Close T S := by
  intro x hx B _ hb
  exact ⟨x,hx,hb⟩

theorem close_mono (T : Set (Set X)) {S U : Set X} (h : S⊆U) :
    Close T S⊆Close T U := by
  intro x hx B hT hb
  obtain ⟨y,hy,hb'⟩ := hx B hT hb
  exact ⟨y,h hy,hb'⟩

theorem obs_close (T : Set (Set X)) (S : Set X) :
    Obs T (Close T S)=Obs T S := by
  apply Set.Subset.antisymm
  · rintro B ⟨hT,⟨x,hx,hb⟩⟩
    exact ⟨hT,hx B hT hb⟩
  · exact obs_mono T (close_extensive T S)

theorem close_idempotent (T : Set (Set X)) (S : Set X) :
    Close T (Close T S)=Close T S := by
  apply Set.Subset.antisymm
  · intro x hx B hT hb
    obtain ⟨y,hy,hb'⟩ := hx B hT hb
    exact hy B hT hb'
  · exact close_extensive T (Close T S)

theorem close_eq_of_obs_eq (T : Set (Set X)) {S U : Set X} (h : Obs T S=Obs T U) :
    Close T S=Close T U := by
  ext x
  constructor
  · intro hx B hT hb
    have hB : B ∈ Obs T S := ⟨hT,hx B hT hb⟩
    rw [h] at hB
    exact hB.2
  · intro hx B hT hb
    have hB : B ∈ Obs T U := ⟨hT,hx B hT hb⟩
    rw [← h] at hB
    exact hB.2

theorem obs_eq_iff_close_eq (T : Set (Set X)) (S U : Set X) :
    Obs T S=Obs T U ↔ Close T S=Close T U := by
  constructor
  · exact close_eq_of_obs_eq T
  · intro h
    rw [← obs_close T S, ← obs_close T U,h]

theorem obs_subset_iff_subset_close (T : Set (Set X)) (S U : Set X) :
    Obs T S⊆Obs T U ↔ S⊆Close T U := by
  constructor
  · intro h x hx B hT hb
    exact (h ⟨hT,⟨x,hx,hb⟩⟩).2
  · intro h B hB
    obtain ⟨x,hx,hb⟩ := hB.2
    exact ⟨hB.1,h hx B hB.1 hb⟩

theorem close_greatest_same_obs (T : Set (Set X)) (S U : Set X)
    (h : Obs T U=Obs T S) : U ⊆ Close T S :=
  (obs_subset_iff_subset_close T U S).mp (by rw [h])

theorem observation_congruence (T : Set (Set X)) (U : Set (Set Y))
    (R : X→Set Y) (h : ∀ B∈U, Pull R B∈T)
    {S S' : Set X} (he : Obs T S=Obs T S') :
    Obs U (Image R S)=Obs U (Image R S') := by
  ext B
  constructor
  · intro hB
    have k : Pull R B∈Obs T S := ⟨h B hB.1,(hit_image_iff_pull R S B).mp hB.2⟩
    rw [he] at k
    exact ⟨hB.1,(hit_image_iff_pull R S' B).mpr k.2⟩
  · intro hB
    have k : Pull R B∈Obs T S' := ⟨h B hB.1,(hit_image_iff_pull R S' B).mp hB.2⟩
    rw [← he] at k
    exact ⟨hB.1,(hit_image_iff_pull R S B).mpr k.2⟩

theorem bin_congruence_left (R : X→Y→Set Z)
    (TX : Set (Set X)) (TZ : Set (Set Z))
    (h : ∀ y B, B∈TZ → Pull (fun x => R x y) B ∈ TX)
    {S S' : Set X} (he : Obs TX S=Obs TX S') (U : Set Y) :
    Obs TZ (BinImage R S U)=Obs TZ (BinImage R S' U) := by
  ext B
  constructor
  · rintro ⟨hT,⟨z,⟨x,hx,y,hy,hz⟩,hb⟩⟩
    have hP : Pull (fun x => R x y) B∈Obs TX S :=
      ⟨h y B hT,⟨x,hx,⟨z,hz,hb⟩⟩⟩
    rw [he] at hP
    obtain ⟨x',hx',z',hz',hb'⟩ := hP.2
    exact ⟨hT,⟨z',⟨x',hx',y,hy,hz'⟩,hb'⟩⟩
  · rintro ⟨hT,⟨z,⟨x,hx,y,hy,hz⟩,hb⟩⟩
    have hP : Pull (fun x => R x y) B∈Obs TX S' :=
      ⟨h y B hT,⟨x,hx,⟨z,hz,hb⟩⟩⟩
    rw [← he] at hP
    obtain ⟨x',hx',z',hz',hb'⟩ := hP.2
    exact ⟨hT,⟨z',⟨x',hx',y,hy,hz'⟩,hb'⟩⟩

theorem bin_flip (R : X→Y→Set Z) (S : Set X) (U : Set Y) :
    BinImage R S U=BinImage (fun y x => R x y) U S := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,hz⟩
    exact ⟨y,hy,x,hx,hz⟩
  · rintro ⟨y,hy,x,hx,hz⟩
    exact ⟨x,hx,y,hy,hz⟩

theorem bin_congruence_both (R : X→Y→Set Z)
    (TX : Set (Set X)) (TY : Set (Set Y)) (TZ : Set (Set Z))
    (h : ∀ y B, B∈TZ → Pull (fun x => R x y) B∈TX)
    (k : ∀ x B, B∈TZ → Pull (fun y => R x y) B∈TY)
    {S S' : Set X} {U U' : Set Y}
    (he : Obs TX S=Obs TX S') (hf : Obs TY U=Obs TY U') :
    Obs TZ (BinImage R S U)=Obs TZ (BinImage R S' U') := by
  calc
    _ = Obs TZ (BinImage R S' U) := bin_congruence_left R TX TZ h he _
    _ = Obs TZ (BinImage (fun y x => R x y) U S') := by rw [bin_flip R S' U]
    _ = Obs TZ (BinImage (fun y x => R x y) U' S') :=
      bin_congruence_left _ TY TZ k hf _
    _ = _ := by rw [bin_flip R S' U']

theorem dom_refl (T : Set (Set X)) : Reflexive (Dom T) :=
  fun _ _ _ h => h

theorem dom_trans (T : Set (Set X)) : Transitive (Dom T) :=
  by
  intro a b c h k B hT hb
  exact h B hT (k B hT hb)

theorem dom_iff_singleton_obs (T : Set (Set X)) (p q : X) :
    Dom T p q ↔ Obs T ({q}:Set X) ⊆ Obs T ({p}:Set X) := by
  constructor
  · intro h B hB
    obtain ⟨z,hz,hb⟩ := hB.2
    change z=q at hz
    exact ⟨hB.1,⟨p,rfl,h B hB.1 (hz ▸ hb)⟩⟩
  · intro h B hT hq
    obtain ⟨z,hz,hb⟩ := (h ⟨hT,⟨q,rfl,hq⟩⟩).2
    change z=p at hz
    exact hz ▸ hb

theorem dom_eq_singleton_close (T : Set (Set X)) (p q : X) :
    Dom T p q ↔ q∈Close T ({p}:Set X) := by
  rw [dom_iff_singleton_obs,obs_subset_iff_subset_close]
  exact ⟨fun h => h rfl, fun h y hy => hy ▸ h⟩

theorem up_dom_subset_close (T : Set (Set X)) (S : Set X) :
    Up (Dom T) S⊆Close T S := by
  rintro x ⟨y,hy,h⟩ B hT hb
  exact ⟨y,hy,h B hT hb⟩

theorem cover_dom_obs_eq (T : Set (Set X)) {S U : Set X} (hSU : U⊆S)
    (h : Covers (Dom T) U S) : Obs T U=Obs T S := by
  apply Set.Subset.antisymm (obs_mono T hSU)
  apply (obs_subset_iff_subset_close T S U).mpr
  intro x hx
  exact up_dom_subset_close T U (h x hx)

theorem leastTest_contains (T : Set (Set X)) (x : X) :
    x∈{y | Dom T y x} := dom_refl T x

theorem leastTest_subset (T : Set (Set X)) {x : X} {B : Set X}
    (hT : B∈T) (hx : x∈B) : {y | Dom T y x}⊆B := by
  intro y hy
  exact hy B hT hx

theorem leastTest_up_eq (T : Set (Set X)) (h : ∀ x, LeastTest T x) (S : Set X) :
    Close T S=Up (Dom T) S := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,hdy⟩ := hx {y | Dom T y x} (h x) (leastTest_contains T x)
    exact ⟨y,hy,hdy⟩
  · exact up_dom_subset_close T S

theorem absent_leastTest_obstruction (T : Set (Set X)) {x : X}
    (h : ¬ LeastTest T x) :
    x∈Close T ({y | Dom T y x}ᶜ) ∧ x∉Up (Dom T) ({y | Dom T y x}ᶜ) := by
  classical
  constructor
  · intro B hT hb
    by_contra hn
    have hsub : B⊆{y | Dom T y x} := by
      intro y hy
      by_contra hne
      exact hn ⟨y,hne,hy⟩
    have he : B={y | Dom T y x} :=
      Set.Subset.antisymm hsub (leastTest_subset T hT hb)
    apply h
    unfold LeastTest
    rwa [← he]
  · rintro ⟨y,hy,hd⟩
    exact hy hd

theorem pointClosure_iff_leastTest (T : Set (Set X)) :
    (∀ S, Close T S=Up (Dom T) S) ↔ ∀ x, LeastTest T x := by
  constructor
  · intro h x
    by_contra hn
    obtain ⟨ha,hb⟩ := absent_leastTest_obstruction T hn
    rw [h] at ha
    exact hb ha
  · exact leastTest_up_eq T

theorem localRefinement_binary_union (T : Set (Set X)) (h : LocalRefinement T)
    (S U : Set X) : Close T (S∪U)=Close T S∪Close T U := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hn
    have hS : x∉Close T S := fun ks => hn (Or.inl ks)
    have hU : x∉Close T U := fun ku => hn (Or.inr ku)
    unfold Close at hS hU
    simp only [mem_setOf_eq] at hS hU
    push_neg at hS hU
    obtain ⟨B,hBT,hBx,hBS⟩ := hS
    obtain ⟨C,hCT,hCx,hCU⟩ := hU
    obtain ⟨D,hDT,hDx,hDC⟩ := h x B C hBT hCT hBx hCx
    obtain ⟨y,hy,hyD⟩ := hx D hDT hDx
    rcases hy with hy|hy
    · exact hBS ⟨y,hy,(hDC hyD).1⟩
    · exact hCU ⟨y,hy,(hDC hyD).2⟩
  · intro x hx
    rcases hx with hx|hx
    · exact close_mono T Set.subset_union_left hx
    · exact close_mono T Set.subset_union_right hx

theorem binary_union_localRefinement (T : Set (Set X))
    (h : ∀ S U, Close T (S∪U)=Close T S∪Close T U) : LocalRefinement T := by
  classical
  intro x B C hBT hCT hBx hCx
  by_contra hn
  have hS : x∉Close T Bᶜ := by
    intro hx
    obtain ⟨y,hy,hyB⟩ := hx B hBT hBx
    exact hy hyB
  have hU : x∉Close T Cᶜ := by
    intro hx
    obtain ⟨y,hy,hyC⟩ := hx C hCT hCx
    exact hy hyC
  have hc : x∈Close T (Bᶜ∪Cᶜ) := by
    intro D hDT hDx
    by_contra hnone
    apply hn
    refine ⟨D,hDT,hDx,?_⟩
    intro y hyD
    constructor
    · by_contra hb
      exact hnone ⟨y,Or.inl hb,hyD⟩
    · by_contra hC
      exact hnone ⟨y,Or.inr hC,hyD⟩
  rw [h] at hc
  exact hc.elim hS hU

theorem binaryUnion_iff_localRefinement (T : Set (Set X)) :
    (∀ S U, Close T (S∪U)=Close T S∪Close T U) ↔ LocalRefinement T :=
  ⟨binary_union_localRefinement T,localRefinement_binary_union T⟩

theorem close_empty_of_covered (T : Set (Set X)) (h : ∀ x, ∃ B∈T, x∈B) :
    Close T ∅=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨B,hT,hb⟩ := h x
  obtain ⟨y,hy,_⟩ := hx B hT hb
  exact hy

theorem markLE_refl [PartialOrder Y] : Reflexive (MarkLE (Y:=Y) (W:=W)) :=
  fun _ => Or.inr rfl

theorem markLE_trans [PartialOrder Y] : Transitive (MarkLE (Y:=Y) (W:=W)) := by
  intro a b c h k
  rcases h with h|rfl
  · rcases k with k|rfl
    · exact Or.inl (lt_trans h k)
    · exact Or.inl h
  · exact k

theorem markLE_antisymm [PartialOrder Y] {p q : Y×W}
    (h : MarkLE p q) (k : MarkLE q p) : p=q := by
  rcases h with h|h
  · rcases k with k|k
    · exact False.elim ((not_lt_of_ge (le_of_lt k)) h)
    · exact k.symm
  · exact h

theorem markLE_implies_value [PartialOrder Y] {p q : Y×W}
    (h : MarkLE p q) : p.1≤q.1 := by
  rcases h with h|rfl
  · exact le_of_lt h
  · rfl

theorem equal_value_markLE [PartialOrder Y] {p q : Y×W} (h : p.1=q.1) :
    MarkLE p q ↔ p=q := by
  constructor
  · rintro (k|k)
    · exact False.elim ((lt_irrefl p.1) (h.symm ▸ k))
    · exact k
  · intro h'
    exact Or.inr h'

theorem marked_min_up_eq [PartialOrder Y] (S : Set (Y×W))
    (h : ∀ p∈S, ∃ q∈MinMarked S, q.1≤p.1 ∧ (q.1=p.1 → q=p)) :
    Up MarkLE (MinMarked S)=Up MarkLE S := by
  apply Set.Subset.antisymm
  · exact up_mono MarkLE (fun _ h => h.1)
  · rintro p ⟨q,hq,hqp⟩
    obtain ⟨z,hz,hzq,hEq⟩ := h q hq
    have hzq' : MarkLE z q := by
      rcases lt_or_eq_of_le hzq with ht|he
      · exact Or.inl ht
      · exact Or.inr (hEq he)
    exact ⟨z,hz,markLE_trans hzq' hqp⟩

theorem marked_min_of_up [PartialOrder Y] {S : Set (Y×W)} {p : Y×W} :
    p∈MinMarked S ↔ p∈MinMarked (Up MarkLE S) := by
  constructor
  · intro h
    refine ⟨up_extensive _ markLE_refl _ h.1,?_⟩
    rintro q ⟨z,hz,hzq⟩ hqp
    exact h.2 z hz (lt_of_le_of_lt (markLE_implies_value hzq) hqp)
  · intro h
    obtain ⟨q,hq,hqp⟩ := h.1
    have he : q=p := by
      rcases hqp with hlt|he
      · exact False.elim (h.2 q (up_extensive _ markLE_refl _ hq) hlt)
      · exact he
    refine ⟨he ▸ hq,?_⟩
    intro z hz
    exact h.2 z (up_extensive _ markLE_refl _ hz)

theorem tagOrder_refines (r : X→X→Prop) (tag : X→L) {x y : X} :
    TagOrder r tag x y → r x y := fun h => h.1

theorem tagOrder_path_equal (r s : X→X→Prop) (tag : X→L)
    (h : ∀ x y, s x y → TagOrder r tag x y) {x y : X}
    (p : Relation.ReflTransGen s x y) : tag x=tag y := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e).2

theorem tag_exact_unsafe_connected (r s : X→X→Prop) (tag : X→L)
    (h : ∀ x y, s x y ↔ TagOrder r tag x y)
    {a b c : X} (hab : s a b) (hac : s a c) (hbc : r b c) (hno : ¬ s b c) : False := by
  apply hno
  have hb := (h a b).mp hab
  have hc := (h a c).mp hac
  exact (h b c).mpr ⟨hbc,hb.2.symm.trans hc.2⟩

theorem private_probe_necessary_record (T : Set (Set X)) {S : Set X} {x : X}
    (hx : x∈S) {B : Set X} (hT : B∈T) (hb : x∈B)
    (hunique : ∀ y∈S, y∈B → y=x)
    {U : Set X} (hu : U⊆S) (he : Obs T U=Obs T S) : x∈U := by
  have hB : B∈Obs T S := ⟨hT,⟨x,hx,hb⟩⟩
  rw [← he] at hB
  obtain ⟨y,hy,hyb⟩ := hB.2
  exact hunique y (hu hy) hyb ▸ hy

theorem no_private_probe_removable (T : Set (Set X)) {S : Set X} {x : X}
    (h : ∀ B∈T, x∈B → ∃ y∈S, y∈B ∧ y≠x) :
    Obs T (S\{x})=Obs T S := by
  classical
  apply Set.Subset.antisymm (obs_mono T Set.diff_subset)
  rintro B ⟨hT,⟨y,hy,hb⟩⟩
  by_cases he : y=x
  · obtain ⟨z,hz,hzb,hne⟩ := h B hT (he ▸ hb)
    exact ⟨hT,⟨z,⟨hz,hne⟩,hzb⟩⟩
  · exact ⟨hT,⟨y,⟨hy,he⟩,hb⟩⟩

end ContextualFrontiers
