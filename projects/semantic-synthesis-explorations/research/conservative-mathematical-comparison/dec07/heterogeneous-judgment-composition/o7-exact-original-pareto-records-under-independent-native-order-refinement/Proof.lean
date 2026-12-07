import Mathlib
set_option autoImplicit false
namespace ParetoNative
section Universal
variable {A I : Type*}
def MinOn (R : A → A → Prop) (S : Set A) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬R y x
def RootSafe (R F : A → A → Prop) (x : A) : Prop :=
  ∀ y, F y x → R y x
def DominRefine (R F : A → A → Prop) : Prop := ∀ x y, R x y → F x y
def CriticalMenu (R : A → A → Prop) (x : A) : Set A := {y | ¬R y x}
theorem min_refine (R F : A → A → Prop) (h : DominRefine R F) {S : Set A} {x : A} :
    MinOn F S x → MinOn R S x := by
  rintro ⟨hx,hm⟩
  exact ⟨hx,fun y hy hr => hm y hy (h y x hr)⟩
theorem safe_min (R F : A → A → Prop) {x : A} (h : RootSafe R F x) {S : Set A} :
    MinOn R S x → MinOn F S x := by
  rintro ⟨hx,hm⟩
  exact ⟨hx,fun y hy hf => hm y hy (h y hf)⟩
theorem min_critical (R : A → A → Prop) (hirr : ∀ x, ¬R x x) (x : A) :
    MinOn R (CriticalMenu R x) x := by
  exact ⟨hirr x,fun _ h => h⟩
theorem safe_iff_critical (R F : A → A → Prop) (hirr : ∀ x, ¬R x x) (x : A) :
    RootSafe R F x ↔ MinOn F (CriticalMenu R x) x := by
  constructor
  · intro h; exact safe_min R F h (min_critical R hirr x)
  · intro h y hy
    by_contra hn
    exact h.2 y hn hy
theorem universal_minimal_iff (R : A → A → Prop) (F : I → A → A → Prop)
    (hirr : ∀ x, ¬R x x) (href : ∀ i, DominRefine R (F i)) :
    (∀ S x, MinOn R S x ↔ ∃ i, MinOn (F i) S x) ↔
      ∀ x, ∃ i, RootSafe R (F i) x := by
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := (h (CriticalMenu R x) x).mp (min_critical R hirr x)
    exact ⟨i,(safe_iff_critical R (F i) hirr x).mpr hi⟩
  · intro h S x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := h x
      exact ⟨i,safe_min R (F i) hi hx⟩
    · rintro ⟨i,hi⟩
      exact min_refine R (F i) (href i) hi
theorem missing_safe_witness (R : A → A → Prop) (F : I → A → A → Prop)
    (hirr : ∀ x, ¬R x x) (x : A) (h : ¬∃ i, RootSafe R (F i) x) :
    MinOn R (CriticalMenu R x) x ∧ ¬∃ i, MinOn (F i) (CriticalMenu R x) x := by
  refine ⟨min_critical R hirr x,?_⟩
  rintro ⟨i,hi⟩
  exact h ⟨i,(safe_iff_critical R (F i) hirr x).mpr hi⟩
theorem safe_iff_min_every_menu (R F : A → A → Prop) (hirr : ∀ x, ¬R x x) (x : A) :
    RootSafe R F x ↔ ∀ S, MinOn R S x → MinOn F S x := by
  constructor
  · exact fun h _ => safe_min R F h
  · intro h
    exact (safe_iff_critical R F hirr x).mpr (h _ (min_critical R hirr x))
theorem safe_cover_reflects_strict (R : A → A → Prop) (F : I → A → A → Prop)
    (hcover : ∀ x, ∃ i, RootSafe R (F i) x) (href : ∀ i, DominRefine R (F i)) :
    ∀ x y, R x y ↔ ∀ i, F i x y := by
  intro x y
  constructor
  · exact fun hr i => href i x y hr
  · intro h
    obtain ⟨i,hi⟩ := hcover y
    exact hi x (h i)
end Universal

section Marks
variable {A X : Type*} (g : X → A) (R : A → A → Prop)
theorem min_mark_iff (S : Set X) (x : X) :
    MinOn (fun y z => R (g y) (g z)) S x ↔
      x ∈ S ∧ MinOn R (g '' S) (g x) := by
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,⟨⟨x,hx,rfl⟩,?_⟩⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm y hy
  · rintro ⟨hx,_,hm⟩
    exact ⟨hx,fun y hy => hm _ ⟨y,hy,rfl⟩⟩
theorem marks_tied (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (he : g x=g y) :
    MinOn (fun z w => R (g z) (g w)) S x ↔
      MinOn (fun z w => R (g z) (g w)) S y := by
  rw [min_mark_iff g R,min_mark_iff g R,he]
  simp [hx,hy]
theorem reconstruction_all_marks (S : Set X) :
    {x | MinOn (fun y z => R (g y) (g z)) S x} =
      S ∩ g ⁻¹' {a | MinOn R (g '' S) a} := by
  ext x
  exact min_mark_iff g R S x
end Marks

section Scalar
variable {A : Type*} [PartialOrder A]
def Down (x : A) : Set A := {z | z < x}
def ScalarStrict (f : A → ℝ) : Prop := ∀ x y, x < y → f x < f y
def Privileged (f : A → ℝ) (x : A) : Prop :=
  ∀ y, ¬ y < x → f x ≤ f y
def Incomp (x y : A) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x
def TieConflict (x y : A) : Prop := Incomp x y ∧ Down x ≠ Down y
theorem privilege_safe (f : A → ℝ) (x : A) :
    Privileged f x ↔ RootSafe (fun a b : A => a < b) (fun a b => f a < f b) x := by
  constructor
  · intro h y hy
    by_contra hn
    exact (not_lt_of_ge (h y hn)) hy
  · intro h y hy
    exact le_of_not_gt (fun hf => hy (h y hf))
theorem scalar_refines (f : A → ℝ) (h : ScalarStrict f) :
    DominRefine (fun x y : A => x < y) (fun x y => f x < f y) := h
theorem privilege_both_tied (f : A → ℝ) {x y : A}
    (hx : Privileged f x) (hy : Privileged f y) (hi : Incomp x y) : f x=f y := by
  exact le_antisymm (hx y (fun h => hi.2 (le_of_lt h)))
    (hy x (fun h => hi.1 (le_of_lt h)))
theorem privilege_tied_down (f : A → ℝ) (hf : ScalarStrict f)
    {x y : A} (hx : Privileged f x) (hy : Privileged f y) (he : f x=f y) :
    Down x=Down y := by
  ext z
  change z < x ↔ z < y
  constructor
  · intro hz
    by_contra hn
    have a := hf z x hz
    have b := hy z hn
    linarith only [a,b,he]
  · intro hz
    by_contra hn
    have a := hf z y hz
    have b := hx z hn
    linarith only [a,b,he]
theorem privilege_incomp_down (f : A → ℝ) (hf : ScalarStrict f)
    {x y : A} (hx : Privileged f x) (hy : Privileged f y) (hi : Incomp x y) :
    Down x=Down y := privilege_tied_down f hf hx hy (privilege_both_tied f hx hy hi)
theorem conflicts_separate (f : A → ℝ) (hf : ScalarStrict f)
    {x y : A} (h : TieConflict x y) (hx : Privileged f x) :
    ¬ Privileged f y := by
  intro hy
  exact h.2 (privilege_incomp_down f hf hx hy h.1)
theorem down_incl_of_le {x y : A} (h : x ≤ y) : Down x ⊆ Down y := by
  intro z hz
  exact lt_of_lt_of_le hz h
theorem down_strict_of_lt {x y : A} (h : x < y) : Down x ⊂ Down y := by
  refine ⟨down_incl_of_le (le_of_lt h),?_⟩
  intro hr
  exact (lt_irrefl x) (hr h)
theorem down_eq_incomp_or_eq {x y : A} (h : Down x=Down y) :
    Incomp x y ∨ x=y := by
  by_cases he : x=y
  · exact Or.inr he
  · left
    constructor
    · intro hl
      have ht : x<y := lt_of_le_of_ne hl he
      have := down_strict_of_lt ht
      exact (ne_of_lt this) h
    · intro hl
      have ht : y<x := lt_of_le_of_ne hl (Ne.symm he)
      have := down_strict_of_lt ht
      exact (ne_of_lt this) h.symm
def NoConflictOn (T : Set A) : Prop := ∀ x ∈ T, ∀ y ∈ T, Incomp x y → Down x=Down y
theorem privileged_set_conflict_free (f : A → ℝ) (hf : ScalarStrict f) (T : Set A)
    (h : ∀ x ∈ T, Privileged f x) : NoConflictOn T :=
  fun x hx y hy hi => privilege_incomp_down f hf (h x hx) (h y hy) hi
theorem weak_segment (T : Set A) (h : NoConflictOn T) {x y : A}
    (hx : x∈T) (hy : y∈T) (hne : ¬y<x) : Down x ⊆ Down y := by
  by_cases hxy : x≤y
  · exact down_incl_of_le hxy
  · have hyx : ¬y≤x := fun hyx => hne (lt_of_le_of_ne hyx (fun he => hxy (le_of_eq he.symm)))
    have he := h x hx y hy ⟨hxy,hyx⟩
    exact he.le
theorem strict_segment (T : Set A) (h : NoConflictOn T) {x y z : A}
    (hx : x∈T) (hy : y∈T) (hn : ¬z<x) (hz : z<y) : x<y := by
  have notsub : ¬Down y ⊆ Down x := fun k => hn (k hz)
  by_cases hxy : x≤y
  · exact lt_of_le_of_ne hxy (fun he => notsub (by rw [he]))
  · have hyx : ¬y≤x := fun le => notsub (down_incl_of_le le)
    exact (notsub (h x hx y hy ⟨hxy,hyx⟩).symm.le).elim
theorem strict_segment_down (T : Set A) (h : NoConflictOn T) {x y z : A}
    (hx : x∈T) (hy : y∈T) (hn : ¬z<x) (hz : z<y) : Down x ⊂ Down y :=
  down_strict_of_lt (strict_segment T h hx hy hn hz)
end Scalar
section Product
variable {A I : Type*} {P : I → Type*} [∀ i, PartialOrder (P i)]
variable (q : ∀ i, A → P i)
structure Profile (P : I → Type*) [∀ i, PartialOrder (P i)] where
  rel : ∀ i, P i → P i → Prop
  refl : ∀ i x, rel i x x
  trans : ∀ i x y z, rel i x y → rel i y z → rel i x z
  antisymm : ∀ i x y, rel i x y → rel i y x → x=y
  total : ∀ i x y, rel i x y ∨ rel i y x
  preserves : ∀ i x y, x≤y → rel i x y
def JLE (x y : A) : Prop := ∀ i, q i x ≤ q i y
def JLT (x y : A) : Prop := JLE q x y ∧ ¬JLE q y x
def PLE (p : Profile P) (x y : A) : Prop := ∀ i, p.rel i (q i x) (q i y)
def PLT (p : Profile P) (x y : A) : Prop := PLE q p x y ∧ ¬PLE q p y x
def JInc (x y : A) : Prop := ¬JLE q x y ∧ ¬JLE q y x
def LocalRoot (p : Profile P) (i : I) (a : P i) : Prop :=
  ∀ b, p.rel i b a → ¬p.rel i a b → b<a
def HasReplacements (x : A) : Prop := ∀ i b, ∃ y : A, q i y=b ∧
  ∀ j, j≠i → q j y=q j x
theorem jle_refl (x : A) : JLE q x x := fun _ => le_rfl
theorem jle_trans {x y z : A} (h : JLE q x y) (k : JLE q y z) :
    JLE q x z := fun i => (h i).trans (k i)
theorem jlt_irrefl (x : A) : ¬JLT q x x := fun h => h.2 h.1
theorem profile_weak_refines (p : Profile P) {x y : A} (h : JLE q x y) :
    PLE q p x y := fun i => p.preserves i _ _ (h i)
theorem profile_strict_refines (p : Profile P) {x y : A} (h : JLT q x y) :
    PLT q p x y := by
  refine ⟨profile_weak_refines q p h.1,?_⟩
  intro rev
  apply h.2
  intro i
  have he := p.antisymm i _ _ (p.preserves i _ _ (h.1 i)) (rev i)
  exact le_of_eq he.symm
theorem profile_equal_coords (p : Profile P) {x y : A}
    (h : PLE q p x y) (k : PLE q p y x) : ∀ i, q i x=q i y :=
  fun i => p.antisymm i _ _ (h i) (k i)
theorem profile_loose_pair (p : Profile P) {x y : A}
    (h : JInc q x y) (k : PLE q p y x) : PLT q p y x := by
  refine ⟨k,?_⟩
  intro rev
  apply h.1
  exact fun i => le_of_eq (profile_equal_coords q p rev k i)
theorem profile_safe_blockers (p : Profile P) (x : A) :
    RootSafe (JLT q) (PLT q p) x ↔
    ∀ y, JInc q x y → ∃ i, ¬p.rel i (q i y) (q i x) := by
  classical
  constructor
  · intro h y hi
    by_contra hn
    have hp : PLE q p y x := by
      intro i
      by_contra hb
      exact hn ⟨i,hb⟩
    exact hi.2 (h y (profile_loose_pair q p hi hp)).1
  · intro h y hy
    refine ⟨?_,?_⟩
    · by_contra hny
      have hnx : ¬JLE q x y := fun he => hy.2 (profile_weak_refines q p he)
      obtain ⟨i,hi⟩ := h y ⟨hnx,hny⟩
      exact hi (hy.1 i)
    · exact fun hh => hy.2 (profile_weak_refines q p hh)
theorem blocker_strict (p : Profile P) (i : I) {x y : A}
    (h : ¬p.rel i (q i y) (q i x)) : p.rel i (q i x) (q i y) :=
  (p.total i (q i x) (q i y)).resolve_right h
theorem native_predecessor_not_blockable (p : Profile P) (i : I) {x y : A}
    (h : q i y≤q i x) : p.rel i (q i y) (q i x) := p.preserves _ _ _ h
theorem root_from_local_roots (p : Profile P) (x : A)
    (h : ∀ i, LocalRoot p i (q i x)) :
    RootSafe (JLT q) (PLT q p) x := by
  intro y hy
  refine ⟨?_,fun hh => hy.2 (profile_weak_refines q p hh)⟩
  intro i
  by_cases hrev : p.rel i (q i x) (q i y)
  · exact le_of_eq (p.antisymm i _ _ (hy.1 i) hrev)
  · exact le_of_lt (h i _ (hy.1 i) hrev)
theorem local_root_from_replacements (p : Profile P) (x : A)
    (hrep : HasReplacements q x) (hs : RootSafe (JLT q) (PLT q p) x)
    (i : I) : LocalRoot p i (q i x) := by
  intro b hb hnr
  obtain ⟨y,hy,hother⟩ := hrep i b
  have hd : PLT q p y x := by
    constructor
    · intro j
      by_cases he : j=i
      · subst j; rw [hy]; exact hb
      · rw [hother j he]; exact p.refl _ _
    · intro rev
      exact hnr (hy ▸ rev i)
  have hn := hs y hd
  have hle : b≤q i x := hy ▸ hn.1 i
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hge : q i x≤b := le_of_eq heq.symm
  apply hn.2
  intro j
  by_cases he : j=i
  · subst j; rw [hy]; exact hge
  · rw [hother j he]
theorem full_root_iff_locals (p : Profile P) (x : A) (hrep : HasReplacements q x) :
    RootSafe (JLT q) (PLT q p) x ↔ ∀ i, LocalRoot p i (q i x) :=
  ⟨fun h i => local_root_from_replacements q p x hrep h i,root_from_local_roots q p x⟩
theorem local_roots_comparable (p : Profile P) (i : I) {a b : P i}
    (ha : LocalRoot p i a) (hb : LocalRoot p i b) : a≤b ∨ b≤a := by
  rcases p.total i a b with h|h
  · by_cases rev : p.rel i b a
    · exact Or.inl (le_of_eq (p.antisymm i _ _ h rev))
    · exact Or.inl (le_of_lt (hb a h rev))
  · by_cases rev : p.rel i a b
    · exact Or.inr (le_of_eq (p.antisymm i _ _ h rev))
    · exact Or.inr (le_of_lt (ha b h rev))
theorem root_box_chain (p : Profile P) {x y : A}
    (hx : HasReplacements q x) (hy : HasReplacements q y)
    (rx : RootSafe (JLT q) (PLT q p) x) (ry : RootSafe (JLT q) (PLT q p) y) :
    ∀ i, q i x ≤ q i y ∨ q i y ≤ q i x := by
  intro i
  exact local_roots_comparable p i
    (local_root_from_replacements q p x hx rx i)
    (local_root_from_replacements q p y hy ry i)
theorem independent_antichain_separates (p : Profile P) {x y : A}
    (hx : HasReplacements q x) (hy : HasReplacements q y)
    (rx : RootSafe (JLT q) (PLT q p) x)
    (hinc : ∃ i, ¬q i x ≤ q i y ∧ ¬q i y ≤ q i x) :
    ¬RootSafe (JLT q) (PLT q p) y := by
  intro ry
  obtain ⟨i,hi⟩ := hinc
  exact (root_box_chain q p hx hy rx ry i).elim hi.1 hi.2
theorem profile_union_exact (F : A → Profile P) :
    (∀ S x, MinOn (JLT q) S x ↔ ∃ a, MinOn (PLT q (F a)) S x) ↔
    ∀ x, ∃ a, ∀ y, JInc q x y → ∃ i, ¬(F a).rel i (q i y) (q i x) := by
  rw [universal_minimal_iff (JLT q) (fun a => PLT q (F a))
    (jlt_irrefl q) (fun a _ _ => profile_strict_refines q (F a))]
  constructor
  · intro h x; obtain ⟨a,ha⟩ := h x
    exact ⟨a,(profile_safe_blockers q (F a) x).mp ha⟩
  · intro h x; obtain ⟨a,ha⟩ := h x
    exact ⟨a,(profile_safe_blockers q (F a) x).mpr ha⟩
end Product

section Cycles
variable {A : Type*}
inductive PositivePath (R : A → A → Prop) : A → A → Prop
  | edge {x y} : R x y → PositivePath R x y
  | snoc {x y z} : PositivePath R x y → R y z → PositivePath R x z
theorem path_comp {R : A → A → Prop} {x y z : A}
    (h : PositivePath R x y) (k : PositivePath R y z) : PositivePath R x z := by
  induction k with
  | edge hh => exact PositivePath.snoc h hh
  | snoc _ hstep ih => exact PositivePath.snoc ih hstep
theorem path_relation {R S : A → A → Prop} (htrans : Transitive S)
    (hsub : ∀ x y, R x y → S x y) {x y : A} (h : PositivePath R x y) : S x y := by
  induction h with
  | edge hh => exact hsub _ _ hh
  | snoc _ hstep ih => exact htrans ih (hsub _ _ hstep)
theorem irreflexive_extension_no_cycles {R S : A → A → Prop} (hirr : ∀ x, ¬S x x)
    (htrans : Transitive S) (hsub : ∀ x y, R x y → S x y) :
    ∀ x, ¬PositivePath R x x :=
  fun x h => hirr x (path_relation htrans hsub h)
end Cycles

section ProfileCycles
variable {A I : Type*} {P : I → Type*} [∀ i, PartialOrder (P i)]
variable (q : ∀ i, A → P i)
def StrictProfile (p : Profile P) (i : I) (a b : P i) : Prop :=
  p.rel i a b ∧ ¬p.rel i b a
theorem profile_strict_irrefl (p : Profile P) (i : I) (a : P i) :
    ¬StrictProfile p i a a := fun h => h.2 h.1
theorem profile_strict_trans (p : Profile P) (i : I) : Transitive (StrictProfile p i) := by
  intro x y z h k
  refine ⟨p.trans i _ _ _ h.1 k.1,?_⟩
  intro rev
  exact h.2 (p.trans i _ _ _ k.1 rev)
theorem profile_strict_contains_native (p : Profile P) (i : I) (a b : P i) (h : a<b) :
    StrictProfile p i a b := by
  refine ⟨p.preserves i _ _ (le_of_lt h),?_⟩
  intro rev
  exact (ne_of_lt h) (p.antisymm i _ _ (p.preserves i _ _ (le_of_lt h)) rev)
def Augment {B : I → Type*} (R : ∀ i, B i → B i → Prop) (native : ∀ i, B i → B i → Prop)
    (i : I) (a b : B i) : Prop := native i a b ∨ R i a b
theorem profile_blocks_no_cycle (p : Profile P) (R : ∀ i, P i → P i → Prop)
    (h : ∀ i a b, R i a b → StrictProfile p i a b) (i : I) :
    ∀ a, ¬PositivePath (Augment R (fun _ a b => a<b) i) a a := by
  apply irreflexive_extension_no_cycles (profile_strict_irrefl p i) (profile_strict_trans p i)
  intro a b hab
  exact hab.elim (profile_strict_contains_native p i a b) (h i a b)
theorem root_from_selected_blockers (p : Profile P) (T : Set A)
    (R : ∀ i, P i → P i → Prop)
    (h : ∀ i a b, R i a b → StrictProfile p i a b)
    (coverage : ∀ x∈T, ∀ y, JInc q x y → ∃ i, R i (q i x) (q i y)) :
    ∀ x∈T, RootSafe (JLT q) (PLT q p) x := by
  intro x hx
  apply (profile_safe_blockers q p x).mpr
  intro y hy
  obtain ⟨i,hi⟩ := coverage x hx y hy
  exact ⟨i,(h i _ _ hi).2⟩
theorem profile_root_yields_blockers (p : Profile P) (T : Set A)
    (h : ∀ x∈T, RootSafe (JLT q) (PLT q p) x) :
    ∀ x∈T, ∀ y, JInc q x y → ∃ i, StrictProfile p i (q i x) (q i y) := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := (profile_safe_blockers q p x).mp (h x hx) y hy
  exact ⟨i,blocker_strict q p i hi,hi⟩
end ProfileCycles

section CorrelatedExample
abbrev Point := Fin 3 × Fin 3
def Hexagon (x : Point) : Prop :=
  x.1=x.2 ∨ (x.1=0 ∧ x.2=1) ∨ (x.1=1 ∧ x.2=2) ∨ (x.1=2 ∧ x.2=0)
def RankDom (a b : Fin 3 → ℕ) (y x : Point) : Prop :=
  a y.1 ≤ a x.1 ∧ b y.2 ≤ b x.2 ∧
    (a y.1 < a x.1 ∨ b y.2 < b x.2)
def HexSafe (a b : Fin 3 → ℕ) (x : Point) : Prop :=
  ∀ y : Point, Hexagon y → ¬RankDom a b y x
theorem hex_first_constraint (a b : Fin 3 → ℕ) (h : HexSafe a b (0,0)) :
    b 0 ≤ b 1 := by
  by_contra hn
  have ht : b 1 < b 0 := lt_of_not_ge hn
  exact h (0,1) (by unfold Hexagon; decide) ⟨le_rfl,le_of_lt ht,Or.inr ht⟩
theorem hex_second_constraint (a b : Fin 3 → ℕ) (h : HexSafe a b (1,1)) :
    b 1 ≤ b 2 := by
  by_contra hn
  have ht : b 2 < b 1 := lt_of_not_ge hn
  exact h (1,2) (by unfold Hexagon; decide) ⟨le_rfl,le_of_lt ht,Or.inr ht⟩
theorem hex_third_constraint (a b : Fin 3 → ℕ) (h : HexSafe a b (2,2)) :
    b 2 ≤ b 0 := by
  by_contra hn
  have ht : b 0 < b 2 := lt_of_not_ge hn
  exact h (2,0) (by unfold Hexagon; decide) ⟨le_rfl,le_of_lt ht,Or.inr ht⟩
theorem hex_all_forces_tie (a b : Fin 3 → ℕ)
    (h0 : HexSafe a b (0,0)) (h1 : HexSafe a b (1,1)) (h2 : HexSafe a b (2,2)) :
    b 0 = b 1 :=
  le_antisymm (hex_first_constraint a b h0)
    ((hex_second_constraint a b h1).trans (hex_third_constraint a b h2))
theorem hex_all_impossible (a b : Fin 3 → ℕ) (hinj : Function.Injective b) :
    ¬(HexSafe a b (0,0) ∧ HexSafe a b (1,1) ∧ HexSafe a b (2,2)) := by
  rintro ⟨h0,h1,h2⟩
  have he : (0:Fin 3)=1 := hinj (hex_all_forces_tie a b h0 h1 h2)
  exact (by decide : (0:Fin 3)≠1) he
def a01 : Fin 3 → ℕ := ![1,0,2]
def b01 : Fin 3 → ℕ := ![0,1,2]
def a12 : Fin 3 → ℕ := ![2,1,0]
def b12 : Fin 3 → ℕ := ![2,0,1]
def a20 : Fin 3 → ℕ := ![0,2,1]
def b20 : Fin 3 → ℕ := ![1,2,0]
theorem hex_01_both_safe : HexSafe a01 b01 (0,0) ∧ HexSafe a01 b01 (1,1) := by
  unfold HexSafe Hexagon RankDom
  decide
theorem hex_12_both_safe : HexSafe a12 b12 (1,1) ∧ HexSafe a12 b12 (2,2) := by
  unfold HexSafe Hexagon RankDom
  decide
theorem hex_20_both_safe : HexSafe a20 b20 (2,2) ∧ HexSafe a20 b20 (0,0) := by
  unfold HexSafe Hexagon RankDom
  decide
theorem hex_pair_rankings_injective :
    Function.Injective a01 ∧ Function.Injective b01 ∧
    Function.Injective a12 ∧ Function.Injective b12 ∧
    Function.Injective a20 ∧ Function.Injective b20 := by
  decide
end CorrelatedExample

section ScalarGraph
variable {A : Type*}
inductive Walk (W : A → A → Prop) : A → A → Prop
  | refl (x : A) : Walk W x x
  | step {x y} : W x y → Walk W x y
  | comp {x y z} : Walk W x y → Walk W y z → Walk W x z
def StrongReach (W S : A → A → Prop) (x y : A) : Prop :=
  ∃ a b, Walk W x a ∧ S a b ∧ Walk W b y
theorem strong_edge {W S : A → A → Prop} {x y : A} (h : S x y) :
    StrongReach W S x y := ⟨x,y,Walk.refl _,h,Walk.refl _⟩
theorem strong_extend_right {W S : A → A → Prop} {x y z : A}
    (h : StrongReach W S x y) (k : Walk W y z) : StrongReach W S x z := by
  obtain ⟨a,b,hxa,hab,hby⟩ := h
  exact ⟨a,b,hxa,hab,Walk.comp hby k⟩
theorem strong_extend_left {W S : A → A → Prop} {x y z : A}
    (h : Walk W x y) (k : StrongReach W S y z) : StrongReach W S x z := by
  obtain ⟨a,b,hya,hab,hbz⟩ := k
  exact ⟨a,b,Walk.comp h hya,hab,hbz⟩
theorem weighted_path_le {W : A → A → Prop} {f : A → ℝ}
    (hw : ∀ x y, W x y → f x ≤ f y) {x y : A} (h : Walk W x y) : f x ≤ f y := by
  induction h with
  | refl => exact le_rfl
  | step h => exact hw _ _ h
  | comp _ _ ih1 ih2 => exact ih1.trans ih2
theorem strong_path_lt {W S : A → A → Prop} {f : A → ℝ}
    (hw : ∀ x y, W x y → f x ≤ f y) (hs : ∀ x y, S x y → f x < f y)
    {x y : A} (h : StrongReach W S x y) : f x < f y := by
  obtain ⟨a,b,hxa,hab,hby⟩ := h
  exact lt_of_lt_of_le (lt_of_le_of_lt (weighted_path_le hw hxa) (hs a b hab))
    (weighted_path_le hw hby)
theorem weighted_cycle_obstruction {W S : A → A → Prop} {f : A → ℝ}
    (hw : ∀ x y, W x y → f x ≤ f y) (hs : ∀ x y, S x y → f x < f y) :
    ∀ x, ¬StrongReach W S x x := fun _x h => lt_irrefl _ (strong_path_lt hw hs h)
variable [Fintype A]
noncomputable def ancestors (W S : A → A → Prop) (x : A) : Finset A := by
  classical
  exact Finset.univ.filter (fun y => StrongReach W S y x)
theorem ancestor_mem (W S : A → A → Prop) (x y : A) :
    y ∈ ancestors W S x ↔ StrongReach W S y x := by classical simp [ancestors]
theorem ancestor_weak_subset (W S : A → A → Prop) {x y : A} (h : W x y) :
    ancestors W S x ⊆ ancestors W S y := by
  intro z hz
  exact (ancestor_mem W S y z).mpr
    (strong_extend_right ((ancestor_mem W S x z).mp hz) (Walk.step h))
theorem ancestor_strict_subset (W S : A → A → Prop)
    (hsub : ∀ x y, S x y → W x y) (hirr : ∀ x, ¬StrongReach W S x x)
    {x y : A} (h : S x y) : ancestors W S x ⊂ ancestors W S y := by
  refine ⟨ancestor_weak_subset W S (hsub x y h),?_⟩
  intro rev
  have hy : x ∈ ancestors W S y := (ancestor_mem W S y x).mpr (strong_edge h)
  exact hirr x ((ancestor_mem W S x x).mp (rev hy))
theorem weighted_ranking_exists (W S : A → A → Prop)
    (hsub : ∀ x y, S x y → W x y) (hirr : ∀ x, ¬StrongReach W S x x) :
    ∃ f : A → ℝ, (∀ x y, W x y → f x ≤ f y) ∧
      (∀ x y, S x y → f x < f y) := by
  refine ⟨fun x => (ancestors W S x).card,?_,?_⟩
  · intro x y h
    change ((ancestors W S x).card : ℝ) ≤ (ancestors W S y).card
    exact_mod_cast Finset.card_le_card (ancestor_weak_subset W S h)
  · intro x y h
    change ((ancestors W S x).card : ℝ) < (ancestors W S y).card
    exact_mod_cast Finset.card_lt_card (ancestor_strict_subset W S hsub hirr h)
theorem weighted_ranking_iff (W S : A → A → Prop)
    (hsub : ∀ x y, S x y → W x y) :
    (∃ f : A → ℝ, (∀ x y, W x y → f x ≤ f y) ∧
      (∀ x y, S x y → f x < f y)) ↔
      ∀ x, ¬StrongReach W S x x := by
  constructor
  · rintro ⟨f,hw,hs⟩
    exact weighted_cycle_obstruction hw hs
  · exact weighted_ranking_exists W S hsub

end ScalarGraph

section Cardinal
variable {A I : Type*} [PartialOrder A] [Fintype I]
theorem conflict_clique_lower {D : Type*} [Fintype D] (x : D → A) (f : I → A → ℝ)
    (strict : ∀ i, ScalarStrict (f i))
    (conflict : ∀ a b, a≠b → TieConflict (x a) (x b))
    (cover : ∀ a, ∃ i, Privileged (f i) (x a)) :
    Fintype.card D ≤ Fintype.card I := by
  classical
  choose k hk using cover
  apply Fintype.card_le_of_injective k
  intro a b he
  by_contra hn
  have hb : Privileged (f (k a)) (x b) := he ▸ hk b
  exact conflicts_separate (f (k a)) (strict (k a)) (conflict a b hn) (hk a) hb
theorem injected_privilege_comparable (f : A → ℝ) (hf : Function.Injective f)
    {x y : A} (hx : Privileged f x) (hy : Privileged f y) : x≤y ∨ y≤x := by
  by_contra hn
  push_neg at hn
  exact hn.1 (le_of_eq (hf (privilege_both_tied f hx hy hn)))
end Cardinal

section ExactTieSuff
variable {A : Type*} [PartialOrder A]
noncomputable def priorityIndex (T : Finset A) (x : A) : Finset A := by
  classical exact T.filter (fun t => ¬x<t)
theorem priority_mem (T : Finset A) (x t : A) :
    t ∈ priorityIndex T x ↔ t∈T ∧ ¬x<t := by classical simp [priorityIndex]
theorem priority_mono (T : Finset A) {x y : A} (h : x≤y) :
    priorityIndex T x ⊆ priorityIndex T y := by
  intro t ht
  obtain ⟨htt,hn⟩ := (priority_mem T x t).mp ht
  exact (priority_mem T y t).mpr ⟨htt,fun hlt => hn (lt_of_le_of_lt h hlt)⟩
theorem priority_strict_target (T : Finset A) {x y : A} (h : x<y) (hy : y∈T) :
    priorityIndex T x ⊂ priorityIndex T y := by
  refine ⟨priority_mono T (le_of_lt h),?_⟩
  intro hs
  have hm := hs ((priority_mem T y y).mpr ⟨hy,lt_irrefl y⟩)
  exact ((priority_mem T x y).mp hm).2 h
theorem priority_safe_subset (T : Finset A)
    (hT : NoConflictOn (↑T : Set A)) {t y : A} (ht : t∈T) (hny : ¬y<t) :
    priorityIndex T t ⊆ priorityIndex T y := by
  intro s hs
  obtain ⟨hss,hn⟩ := (priority_mem T t s).mp hs
  refine (priority_mem T y s).mpr ⟨hss,?_⟩
  intro hys
  by_cases hst : s≤t
  · exact hny (lt_of_lt_of_le hys hst)
  · have hts : ¬t≤s := by
      intro h
      have he : t≠s := fun he => hst (le_of_eq he.symm)
      exact hn (lt_of_le_of_ne h he)
    have he := hT t ht s hss ⟨hts,hst⟩
    have hm : y∈Down s := hys
    have ht' : y∈Down t := by rw [he]; exact hm
    exact hny ht'
variable [Fintype A]
noncomputable def lowerCount (x : A) : ℕ := by
  classical exact (Finset.univ.filter (fun z : A => z<x)).card
theorem lowerCount_strict {x y : A} (h : x<y) : lowerCount x < lowerCount y := by
  classical
  unfold lowerCount
  apply Finset.card_lt_card
  constructor
  · intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    exact hz.trans h
  · intro hrs
    have hx : x ∈ Finset.univ.filter (fun z : A => z<y) := by simp [h]
    have hn := hrs hx
    simp at hn
theorem lowerCount_bounded (x : A) : lowerCount x ≤ Fintype.card A := by
  classical
  unfold lowerCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
noncomputable def penalty (T : Finset A) (x : A) : ℕ := by
  classical exact if x∈T then 0 else lowerCount x+1
theorem penalty_zero (T : Finset A) {x : A} (h : x∈T) :
    penalty T x=0 := by classical simp [penalty,h]
theorem penalty_bound (T : Finset A) (x : A) :
    penalty T x ≤ Fintype.card A+1 := by
  classical
  unfold penalty
  split
  · omega
  · have h := lowerCount_bounded x
    omega
theorem penalty_strict_nontarget (T : Finset A) {x y : A} (h : x<y) (hn : y∉T) :
    penalty T x < penalty T y := by
  classical
  by_cases hx : x∈T
  · simp [penalty,hx,hn]
  · simpa [penalty,hx,hn] using lowerCount_strict h
noncomputable def rootRank (T : Finset A) (x : A) : ℕ :=
  (Fintype.card A+2)*(priorityIndex T x).card+penalty T x
theorem rank_primary_lt (T : Finset A) {x y : A}
    (h : (priorityIndex T x).card < (priorityIndex T y).card) :
    rootRank T x < rootRank T y := by
  have hh : (priorityIndex T x).card+1 ≤ (priorityIndex T y).card := h
  have hm := Nat.mul_le_mul_left (Fintype.card A+2) hh
  rw [Nat.mul_succ] at hm
  have hb := penalty_bound T x
  unfold rootRank
  omega
theorem rootRank_strict (T : Finset A) {x y : A} (h : x<y) :
    rootRank T x < rootRank T y := by
  have hle := Finset.card_le_card (priority_mono T (le_of_lt h))
  by_cases hl : (priorityIndex T x).card < (priorityIndex T y).card
  · exact rank_primary_lt T hl
  · have he : (priorityIndex T x).card = (priorityIndex T y).card := le_antisymm hle (le_of_not_gt hl)
    have hn : y∉T := fun hy => hl (Finset.card_lt_card (priority_strict_target T h hy))
    unfold rootRank
    rw [he]
    exact Nat.add_lt_add_left (penalty_strict_nontarget T h hn) _
theorem rootRank_privileged (T : Finset A) (hT : NoConflictOn (↑T : Set A))
    {t y : A} (ht : t∈T) (hny : ¬y<t) : rootRank T t ≤ rootRank T y := by
  have hle := Finset.card_le_card (priority_safe_subset T hT ht hny)
  by_cases hl : (priorityIndex T t).card < (priorityIndex T y).card
  · exact le_of_lt (rank_primary_lt T hl)
  · have he : (priorityIndex T t).card = (priorityIndex T y).card := le_antisymm hle (le_of_not_gt hl)
    unfold rootRank
    rw [he,penalty_zero T ht]
    omega
theorem conflict_free_iff_one_scalar (T : Finset A) :
    NoConflictOn (↑T : Set A) ↔
      ∃ f : A → ℝ, ScalarStrict f ∧ ∀ x∈T, Privileged f x := by
  constructor
  · intro h
    refine ⟨fun x => rootRank T x,?_,?_⟩
    · intro x y hxy
      change (rootRank T x : ℝ) < rootRank T y
      exact_mod_cast rootRank_strict T hxy
    · intro x hx y hy
      change (rootRank T x : ℝ) ≤ rootRank T y
      exact_mod_cast rootRank_privileged T h hx hy
  · rintro ⟨f,hf,h⟩
    exact privileged_set_conflict_free f hf (↑T : Set A) h
end ExactTieSuff

section WeakProduct
variable {A I : Type*} {P : I → Type*} [∀ i, PartialOrder (P i)]
variable (q : ∀ i, A → P i) (f : ∀ i, P i → ℝ)
def WLE (x y : A) : Prop := ∀ i, f i (q i x) ≤ f i (q i y)
def WLT (x y : A) : Prop := WLE q f x y ∧ ¬WLE q f y x
def WStrict : Prop := ∀ i a b, a<b → f i a < f i b
def Active (x : A) (i : I) : Prop := ∃ b, f i b < f i (q i x)
def WRootCondition (x : A) : Prop :=
  (∀ i b, f i b < f i (q i x) → b<q i x) ∧
  (∀ j, Active q f x j → ∀ i, i≠j → ∀ b, f i b ≤ f i (q i x) → b≤q i x)
def TwoReplacements (x : A) : Prop :=
  ∀ i (b : P i) j (c : P j), i≠j →
    ∃ y : A, q i y=b ∧ q j y=c ∧ ∀ k, k≠i → k≠j → q k y=q k x
theorem wstrict_weak (h : WStrict f) (i : I) {a b : P i} (hab : a≤b) :
    f i a ≤ f i b := by
  rcases eq_or_lt_of_le hab with he|hl
  · rw [he]
  · exact le_of_lt (h i a b hl)
theorem weak_native_le (h : WStrict f) {x y : A} (hxy : JLE q x y) :
    WLE q f x y := fun i => wstrict_weak f h i (hxy i)
theorem weak_native_strict (h : WStrict f) {x y : A} (hxy : JLT q x y) :
    WLT q f x y := by
  refine ⟨weak_native_le q f h hxy.1,?_⟩
  intro rev
  apply hxy.2
  intro i
  rcases eq_or_lt_of_le (hxy.1 i) with he|hl
  · exact le_of_eq he.symm
  · exact (not_lt_of_ge (rev i) (h i _ _ hl)).elim
omit [∀ i, PartialOrder (P i)] in
theorem weak_strict_coordinate {x y : A} (hy : WLT q f y x) :
    ∃ i, f i (q i y) < f i (q i x) := by
  by_contra hn
  apply hy.2
  intro i
  exact le_of_not_gt (fun hi => hn ⟨i,hi⟩)
theorem weak_root_conditions_suff (fstrict : WStrict f) (x : A)
    (hc : WRootCondition q f x) : RootSafe (JLT q) (WLT q f) x := by
  intro y hy
  obtain ⟨j,hj⟩ := weak_strict_coordinate q f hy
  refine ⟨?_,fun h => hy.2 (weak_native_le q f fstrict h)⟩
  intro i
  by_cases he : i=j
  · subst i
    exact le_of_lt (hc.1 j _ hj)
  · exact hc.2 j ⟨q j y,hj⟩ i he _ (hy.1 i)
theorem weak_root_first_necessary (x : A) (hrep : HasReplacements q x)
    (hs : RootSafe (JLT q) (WLT q f) x) :
    ∀ i b, f i b < f i (q i x) → b<q i x := by
  intro i b hb
  obtain ⟨y,hy,ho⟩ := hrep i b
  have hd : WLT q f y x := by
    constructor
    · intro j
      by_cases he : j=i
      · subst j; rw [hy]; exact le_of_lt hb
      · rw [ho j he]
    · intro rev
      exact (not_lt_of_ge (hy ▸ rev i)) hb
  have hn := hs y hd
  refine lt_of_le_of_ne (hy ▸ hn.1 i) ?_
  intro heq
  apply hn.2
  intro j
  by_cases he : j=i
  · subst j; rw [hy,heq]
  · rw [ho j he]
theorem weak_root_second_necessary (x : A) (hrep : TwoReplacements q x)
    (hs : RootSafe (JLT q) (WLT q f) x) :
    ∀ j, Active q f x j → ∀ i, i≠j → ∀ b, f i b ≤ f i (q i x) → b≤q i x := by
  intro j hact i hne b hb
  obtain ⟨c,hc⟩ := hact
  obtain ⟨y,hy,hz,ho⟩ := hrep i b j c hne
  have hd : WLT q f y x := by
    constructor
    · intro k
      by_cases hi : k=i
      · subst k; rw [hy]; exact hb
      · by_cases hj : k=j
        · subst k; rw [hz]; exact le_of_lt hc
        · rw [ho k hi hj]
    · intro rev
      exact (not_lt_of_ge (hz ▸ rev j)) hc
  exact hy ▸ (hs y hd).1 i
theorem weak_root_exact (fstrict : WStrict f) (x : A)
    (h1 : HasReplacements q x) (h2 : TwoReplacements q x) :
    RootSafe (JLT q) (WLT q f) x ↔ WRootCondition q f x := by
  constructor
  · intro h
    exact ⟨weak_root_first_necessary q f x h1 h,weak_root_second_necessary q f x h2 h⟩
  · exact weak_root_conditions_suff q f fstrict x
theorem two_active_weak_pred (x : A) (h : WRootCondition q f x)
    (hact : ∃ j k, j≠k ∧ Active q f x j ∧ Active q f x k) :
    ∀ i b, f i b ≤ f i (q i x) → b≤q i x := by
  obtain ⟨j,k,hjk,hj,hk⟩ := hact
  intro i b hb
  by_cases he : i=j
  · subst i; exact h.2 k hk j hjk b hb
  · exact h.2 j hj i he b hb
theorem active_from_native_predecessor (h : WStrict f) (x : A) (i : I)
    (hpre : ∃ b, b<q i x) : Active q f x i := by
  obtain ⟨b,hb⟩ := hpre
  exact ⟨b,h i b _ hb⟩
end WeakProduct

section ProfileCount
variable {A I J D : Type*} {P : I → Type*} [∀ i, PartialOrder (P i)]
  [Fintype J] [Fintype D]
variable (q : ∀ i, A → P i)
theorem profile_count_lower (x : D → A) (prof : J → Profile P)
    (hrepl : ∀ d, HasReplacements q (x d))
    (hdiff : ∀ d e, d≠e → ∃ i, ¬q i (x d) ≤ q i (x e) ∧ ¬q i (x e) ≤ q i (x d))
    (hc : ∀ d, ∃ j, RootSafe (JLT q) (PLT q (prof j)) (x d)) :
    Fintype.card D ≤ Fintype.card J := by
  classical
  choose k hk using hc
  apply Fintype.card_le_of_injective k
  intro d e he
  by_contra hn
  have hke : RootSafe (JLT q) (PLT q (prof (k d))) (x e) := he ▸ hk e
  exact independent_antichain_separates q (prof (k d)) (hrepl d) (hrepl e) (hk d)
    (hdiff d e hn) hke
end ProfileCount
end ParetoNative
