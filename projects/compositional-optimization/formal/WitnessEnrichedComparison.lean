import Mathlib

namespace Prism.WitnessEnriched

universe u v w z r

section Weight
variable {X : Type u} {Q : Type v} [CompleteLattice Q]
variable (wt : X → Q)

def weightSup (S : Set X) : Q := sSup (wt '' S)
def cutSet (t : Q) : Set X := {x | wt x ≤ t}

theorem weight_le_iff (S : Set X) (t : Q) :
    weightSup wt S ≤ t ↔ ∀ x ∈ S, wt x ≤ t := by
  simp [weightSup,sSup_le_iff]

theorem weight_mono : Monotone (weightSup wt) := by
  intro A B h
  exact sSup_le_sSup (by rintro a ⟨x,hx,rfl⟩; exact ⟨x,h hx,rfl⟩)

theorem weight_singleton (x : X) : weightSup wt {x} = wt x := by
  simp [weightSup]

theorem weight_cut_adjunction (S : Set X) (t : Q) :
    weightSup wt S ≤ t ↔ S ⊆ cutSet wt t :=
  weight_le_iff wt S t

theorem weight_union {ι : Type w} (S : ι → Set X) :
    weightSup wt (⋃ i, S i) = ⨆ i, weightSup wt (S i) := by
  apply le_antisymm
  · apply (weight_le_iff wt _ _).2
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
    exact (show wt x ≤ weightSup wt (S i) from le_sSup ⟨x,hi,rfl⟩).trans (le_iSup (fun i => weightSup wt (S i)) i)
  · apply iSup_le
    intro i
    exact weight_mono wt (Set.subset_iUnion S i)

def realizedHull (t : Q) : Q := weightSup wt (cutSet wt t)

theorem realizedHull_le (t : Q) : realizedHull wt t ≤ t :=
  (weight_cut_adjunction wt _ _).2 (by intro x hx; exact hx)

theorem realizedHull_mono : Monotone (realizedHull wt) :=
  fun _ _ h => weight_mono wt (fun _ hx => hx.trans h)

theorem realizedHull_fixes_image (S : Set X) :
    realizedHull wt (weightSup wt S) = weightSup wt S := by
  apply le_antisymm (realizedHull_le wt _)
  apply weight_mono wt
  intro x hx
  exact le_sSup ⟨x,hx,rfl⟩

theorem realizedHull_idem (t : Q) : realizedHull wt (realizedHull wt t) = realizedHull wt t :=
  realizedHull_fixes_image wt _

theorem realized_iff_fixed (t : Q) :
    (∃ S, weightSup wt S = t) ↔ realizedHull wt t = t := by
  constructor
  · rintro ⟨S,rfl⟩
    exact realizedHull_fixes_image wt S
  · intro h; exact ⟨cutSet wt t,h⟩

theorem all_weights_realized_iff :
    (∀ t, ∃ S, weightSup wt S = t) ↔ ∀ t, realizedHull wt t = t :=
  forall_congr' (realized_iff_fixed wt)

theorem weight_filter_le (S : Set X) (t : Q) :
    weightSup wt (S ∩ cutSet wt t) ≤ weightSup wt S ⊓ t := by
  apply le_inf
  · exact weight_mono wt (Set.inter_subset_left)
  · exact (weight_cut_adjunction wt _ _).2 Set.inter_subset_right

end Weight

section SupportRefinement
variable {X : Type u} {Q : Type v} [CompleteLattice Q]
variable (rel : X → X → Prop) (wt : X → Q)
variable (hrefl : ∀ x, rel x x)
variable (htrans : ∀ {x y z}, rel x y → rel y z → rel x z)
variable (hw : ∀ {x y}, rel x y → wt x ≤ wt y)

def down (S : Set X) : Set X := {x | ∃ y ∈ S, rel x y}
def IsDown (S : Set X) : Prop := ∀ {x y}, y ∈ S → rel x y → x ∈ S

include htrans in
theorem down_isDown (S : Set X) : IsDown rel (down rel S) := by
  rintro x y ⟨z,hz,hrel⟩ hxy
  exact ⟨z,hz,htrans hxy hrel⟩

include hrefl in
theorem subset_down (S : Set X) : S ⊆ down rel S :=
  fun x hx => ⟨x,hx,hrefl x⟩

include hrefl in
theorem down_fixed {S : Set X} (h : IsDown rel S) : down rel S = S := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,hxy⟩; exact h hy hxy
  · exact subset_down rel hrefl S

include hrefl hw in
theorem weight_down (S : Set X) : weightSup wt (down rel S) = weightSup wt S := by
  apply le_antisymm _ (weight_mono wt (subset_down rel hrefl S))
  apply (weight_le_iff wt _ _).2
  rintro x ⟨y,hy,hxy⟩
  exact (hw hxy).trans (le_sSup ⟨y,hy,rfl⟩)

include hw in
theorem cut_isDown (t : Q) : IsDown rel (cutSet wt t) :=
  fun hy hxy => (hw hxy).trans hy

include hrefl htrans hw in
theorem cut_recovers_all_supports_iff :
    (∀ S, IsDown rel S → cutSet wt (weightSup wt S) = S) ↔
      ∀ x S, wt x ≤ weightSup wt S → ∃ y ∈ S, rel x y := by
  constructor
  · intro H x S h
    have e := H (down rel S) (down_isDown rel htrans S)
    rw [weight_down rel wt hrefl hw S] at e
    exact (show x ∈ down rel S from e ▸ (show x ∈ cutSet wt (weightSup wt S) from h))
  · intro H S hS
    apply Set.Subset.antisymm
    · intro x h
      obtain ⟨y,hy,hxy⟩ := H x S h
      exact hS hy hxy
    · exact (weight_cut_adjunction wt S _).1 le_rfl

def LocalRefine (x : X) (t : Q) : Q :=
  weightSup wt ({v | rel v x} ∩ cutSet wt t)

include hw in
theorem local_refine_le (x : X) (t : Q) : LocalRefine rel wt x t ≤ wt x ⊓ t := by
  apply le_inf
  · apply (weight_le_iff wt _ _).2
    intro y hy; exact hw hy.1
  · exact (weight_cut_adjunction wt _ _).2 Set.inter_subset_right

theorem filter_down_union (S : Set X) (t : Q) :
    weightSup wt (down rel S ∩ cutSet wt t) =
      ⨆ x : S, LocalRefine rel wt x.val t := by
  apply le_antisymm
  · apply (weight_le_iff wt _ _).2
    rintro y ⟨⟨x,hx,hrel⟩,hcut⟩
    exact (le_sSup (show wt y ∈ wt '' ({v | rel v x} ∩ cutSet wt t) from
      ⟨y,⟨hrel,hcut⟩,rfl⟩)).trans (le_iSup (fun x : S => LocalRefine rel wt x.val t) ⟨x,hx⟩)
  · apply iSup_le
    rintro ⟨x,hx⟩
    apply weight_mono wt
    intro y h
    exact ⟨⟨x,hx,h.1⟩,h.2⟩

theorem atom_sup_eq_iSup (S : Set X) : weightSup wt S = ⨆ x : S, wt x.val := by
  apply le_antisymm
  · apply (weight_le_iff wt _ _).2
    intro x hx
    exact le_iSup (fun x : S => wt x.val) ⟨x,hx⟩
  · apply iSup_le
    intro x
    exact le_sSup ⟨x.val,x.property,rfl⟩

def ExactFilter (t : Q) : Prop :=
  ∀ S, IsDown rel S → weightSup wt (S ∩ cutSet wt t) = weightSup wt S ⊓ t

def LocalCoverage (t : Q) : Prop :=
  ∀ x, LocalRefine rel wt x t = wt x ⊓ t

def AttainableDistrib (t : Q) : Prop :=
  ∀ S : Set X, weightSup wt S ⊓ t = ⨆ x : S, (wt x.val ⊓ t)

include hrefl htrans hw in
theorem filter_exact_iff (t : Q) :
    ExactFilter rel wt t ↔ LocalCoverage rel wt t ∧ AttainableDistrib wt t := by
  constructor
  · intro H
    have hc : LocalCoverage rel wt t := by
      intro x
      have eq : down rel ({x} : Set X) = {v | rel v x} := by
        ext v; simp [down]
      have Hx := H (down rel {x}) (down_isDown rel htrans {x})
      rw [weight_down rel wt hrefl hw,weight_singleton,eq] at Hx
      exact Hx
    refine ⟨hc,?_⟩
    intro S
    have hs := H (down rel S) (down_isDown rel htrans S)
    rw [weight_down rel wt hrefl hw,filter_down_union] at hs
    rw [← hs]
    exact iSup_congr (fun i => hc i.val)
  · rintro ⟨hc,hd⟩ S hS
    have eq := filter_down_union rel wt S t
    rw [down_fixed rel hrefl hS] at eq
    rw [eq,hd]
    exact iSup_congr (fun i => hc i.val)

end SupportRefinement

-- Actual nonthin witness categories, contravariant evidence families, and natural maps.
structure WitnessCat where
  O : Type u
  Hom : O → O → Type v
  idn : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  left_id : ∀ {x y} (f : Hom x y), comp (idn x) f = f
  right_id : ∀ {x y} (f : Hom x y), comp f (idn y) = f
  assoc : ∀ {x y z w} (f : Hom x y) (g : Hom y z) (h : Hom z w),
    comp (comp f g) h = comp f (comp g h)

structure Evidence (C : WitnessCat.{u,v}) where
  D : C.O → Type w
  act : ∀ {x y}, C.Hom x y → D y → D x
  act_id : ∀ x (a : D x), act (C.idn x) a = a
  act_comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z) (a : D z),
    act (C.comp f g) a = act f (act g a)

structure EvidenceMap {C : WitnessCat.{u,v}} (P : Evidence.{u,v,w} C)
    (Q : Evidence.{u,v,z} C) where
  atO : ∀ x, P.D x → Q.D x
  nat : ∀ {x y} (f : C.Hom x y) (a : P.D y),
    Q.act f (atO y a) = atO x (P.act f a)

namespace Evidence
variable {C : WitnessCat.{u,v}}

def representable (x : C.O) : Evidence.{u,v,v} C where
  D y := C.Hom y x
  act f g := C.comp f g
  act_id _ _ := C.left_id _
  act_comp _ _ _ := C.assoc _ _ _

def yonedaMap {x y : C.O} (f : C.Hom x y) :
    EvidenceMap (representable x) (representable y) where
  atO _ a := C.comp a f
  nat g a := (C.assoc g a f).symm

theorem map_ext {P : Evidence.{u,v,w} C} {Q : Evidence.{u,v,z} C}
    {f g : EvidenceMap P Q} (h : ∀ x a, f.atO x a = g.atO x a) : f = g := by
  have hh : f.atO = g.atO := funext fun x => funext fun a => h x a
  cases f; cases g; congr

theorem yoneda_faithful {x y : C.O} :
    Function.Injective (@yonedaMap C x y) := by
  intro f g h
  have hh := congrArg (fun m => m.atO x (C.idn x)) h
  change C.comp (C.idn x) f = C.comp (C.idn x) g at hh
  rwa [C.left_id,C.left_id] at hh

theorem yoneda_full {x y : C.O} :
    Function.Surjective (@yonedaMap C x y) := by
  intro m
  refine ⟨m.atO x (C.idn x),map_ext ?_⟩
  intro z a
  have h := m.nat a (C.idn x)
  change C.comp a (m.atO x (C.idn x)) = m.atO z (C.comp a (C.idn x)) at h
  rw [C.right_id] at h
  exact h

def support (P : Evidence.{u,v,w} C) : Set C.O := {x | Nonempty (P.D x)}
def grade {Q : Type z} [CompleteLattice Q] (wt : C.O → Q)
    (P : Evidence.{u,v,w} C) : Q := weightSup wt (support P)

theorem support_actual_down (P : Evidence.{u,v,w} C) :
    IsDown (fun x y => Nonempty (C.Hom x y)) (support P) := by
  rintro x y ⟨a⟩ ⟨f⟩
  exact ⟨P.act f a⟩

theorem grade_map_mono {Q : Type z} [CompleteLattice Q] (wt : C.O → Q)
    {P : Evidence.{u,v,w} C} {R : Evidence.{u,v,r} C}
    (f : EvidenceMap P R) : grade wt P ≤ grade wt R :=
  weight_mono wt (fun x ⟨a⟩ => ⟨f.atO x a⟩)

variable {Q : Type z} [CompleteLattice Q] (wt : C.O → Q)
variable (hw : ∀ {x y}, C.Hom x y → wt x ≤ wt y)

def threshold (t : Q) : Evidence.{u,v,0} C where
  D x := PLift (wt x ≤ t)
  act f a := ⟨(hw f).trans a.down⟩
  act_id _ _ := Subsingleton.elim _ _
  act_comp _ _ _ := Subsingleton.elim _ _

theorem threshold_support (t : Q) : support (threshold wt hw t) = cutSet wt t := by
  ext x; constructor
  · rintro ⟨a⟩; exact a.down
  · intro h; exact ⟨⟨h⟩⟩

theorem threshold_map_iff (P : Evidence.{u,v,w} C) (t : Q) :
    Nonempty (EvidenceMap P (threshold wt hw t)) ↔ grade wt P ≤ t := by
  constructor
  · rintro ⟨f⟩
    apply (weight_le_iff wt _ _).2
    rintro x ⟨a⟩
    exact (f.atO x a).down
  · intro h
    refine ⟨{ atO := fun x a => ⟨(weight_le_iff wt _ _).1 h x ⟨a⟩⟩,
               nat := by intro x y f a; rfl }⟩

theorem threshold_map_unique (P : Evidence.{u,v,w} C) (t : Q)
    (f g : EvidenceMap P (threshold wt hw t)) : f = g :=
  map_ext (fun x a => by cases f.atO x a; cases g.atO x a; rfl)

include hw in
theorem grade_yoneda (x : C.O) : grade wt (representable x) = wt x := by
  apply le_antisymm
  · apply (weight_le_iff wt _ _).2
    rintro y ⟨f⟩
    exact hw f
  · exact le_sSup ⟨x,⟨C.idn x⟩,rfl⟩

def filter (P : Evidence.{u,v,w} C) (t : Q) : Evidence.{u,v,w} C where
  D x := P.D x × PLift (wt x ≤ t)
  act f a := (P.act f a.1, ⟨(hw f).trans a.2.down⟩)
  act_id _ _ := Prod.ext (P.act_id _ _) (Subsingleton.elim _ _)
  act_comp _ _ _ := Prod.ext (P.act_comp _ _ _) (Subsingleton.elim _ _)

theorem filter_support (P : Evidence.{u,v,w} C) (t : Q) :
    support (filter wt hw P t) = support P ∩ cutSet wt t := by
  ext x; constructor
  · rintro ⟨⟨a,b⟩⟩
    exact ⟨⟨a⟩,b.down⟩
  · rintro ⟨⟨a⟩,b⟩
    exact ⟨(a,⟨b⟩)⟩

theorem grade_filter_exact (P : Evidence.{u,v,w} C) (t : Q) :
    grade wt (filter wt hw P t) = weightSup wt (support P ∩ cutSet wt t) := by
  rw [grade,filter_support]

def copies (P : Evidence.{u,v,w} C) : Evidence.{u,v,w} C where
  D x := Sum (P.D x) (P.D x)
  act f a := match a with
     | .inl a => .inl (P.act f a)
     | .inr a => .inr (P.act f a)
  act_id x a := by cases a <;> simp [P.act_id]
  act_comp f g a := by cases a <;> simp [P.act_comp]

def leftCopy (P : Evidence.{u,v,w} C) : EvidenceMap P P.copies where
  atO _ a := .inl a
  nat _ _ := rfl

def rightCopy (P : Evidence.{u,v,w} C) : EvidenceMap P P.copies where
  atO _ a := .inr a
  nat _ _ := rfl

theorem copies_same_weight (P : Evidence.{u,v,w} C) :
    grade wt P.copies = grade wt P := by
  unfold grade
  congr 1
  ext x; constructor
  · rintro ⟨a|a⟩ <;> exact ⟨a⟩
  · rintro ⟨a⟩
    exact ⟨Sum.inl a⟩

theorem copies_distinct_maps (P : Evidence.{u,v,w} C)
    (h : ∃ x, Nonempty (P.D x)) : leftCopy P ≠ rightCopy P := by
  rintro eq
  obtain ⟨x,⟨a⟩⟩ := h
  have ee := congrArg (fun f => f.atO x a) eq
  cases ee

end Evidence

section Compatibility

variable {X : Type u} {Y : Type v} {Z : Type w} {A : Type z}
variable {P : Type r} {Q : Type r} {R : Type r}
variable [CompleteLattice P] [CompleteLattice Q] [CompleteLattice R]
variable (wx : X → P) (wy : Y → Q) (wz : Z → R)

structure PairChart (X : Type u) (Y : Type v) (Z : Type w) (A : Type z) where
  p : A → X
  q : A → Y
  m : A → Z

variable (ch : PairChart X Y Z A)

def compatibleOutput (S : Set X) (T : Set Y) : Set Z :=
  {z | ∃ a, ch.p a ∈ S ∧ ch.q a ∈ T ∧ ch.m a = z}

def pairWeight (S : Set X) (T : Set Y) : R :=
  weightSup wz (compatibleOutput ch S T)

theorem pairWeight_le_iff (S : Set X) (T : Set Y) (b : R) :
    pairWeight wz ch S T ≤ b ↔
      ∀ a, ch.p a ∈ S → ch.q a ∈ T → wz (ch.m a) ≤ b := by
  constructor
  · intro h a hp hq
    exact (weight_le_iff wz _ _).1 h _ ⟨a,hp,hq,rfl⟩
  · intro h
    apply (weight_le_iff wz _ _).2
    rintro z ⟨a,hp,hq,rfl⟩
    exact h a hp hq

theorem pairWeight_mono {S S' : Set X} {T T' : Set Y}
    (hs : S ⊆ S') (ht : T ⊆ T') :
    pairWeight wz ch S T ≤ pairWeight wz ch S' T' := by
  apply weight_mono
  rintro z ⟨a,hp,hq,rfl⟩
  exact ⟨a,hs hp,ht hq,rfl⟩

theorem pairWeight_bound (m : P → Q → R)
    (hm : ∀ a b, wx (ch.p a) ≤ b → wz (ch.m a) ≤ m b (wy (ch.q a)))
    (hmY : ∀ x, Monotone (m x)) (S : Set X) (T : Set Y) :
    pairWeight wz ch S T ≤ m (weightSup wx S) (weightSup wy T) := by
  apply (pairWeight_le_iff wz ch S T _).2
  intro a ha hb
  have hp : wx (ch.p a) ≤ weightSup wx S := le_sSup ⟨ch.p a,ha,rfl⟩
  have hq : wy (ch.q a) ≤ weightSup wy T := le_sSup ⟨ch.q a,hb,rfl⟩
  exact (hm a _ hp).trans (hmY _ hq)

variable (rx : X → X → Prop) (ry : Y → Y → Prop)
variable (reflx : ∀ x, rx x x) (refly : ∀ y, ry y y)
variable (transx : ∀ {a b c}, rx a b → rx b c → rx a c)
variable (transy : ∀ {a b c}, ry a b → ry b c → ry a c)
variable (mx : ∀ {a b}, rx a b → wx a ≤ wx b)
variable (my : ∀ {a b}, ry a b → wy a ≤ wy b)

def atomPair (x : X) (y : Y) : R :=
  pairWeight wz ch (down rx {x}) (down ry {y})

include reflx refly in
theorem pair_on_downsets (S : Set X) (T : Set Y)
    (hs : IsDown rx S) (ht : IsDown ry T) :
    pairWeight wz ch S T =
      ⨆ x : S, ⨆ y : T, atomPair wz ch rx ry x.val y.val := by
  apply le_antisymm
  · apply (pairWeight_le_iff wz ch S T _).2
    intro a ha hb
    have leAtom : wz (ch.m a) ≤ atomPair wz ch rx ry (ch.p a) (ch.q a) := by
      apply le_sSup
      exact ⟨ch.m a,⟨a,
        ⟨ch.p a,rfl,reflx _⟩,⟨ch.q a,rfl,refly _⟩,rfl⟩,rfl⟩
    exact leAtom.trans ((le_iSup (fun y : T => atomPair wz ch rx ry (ch.p a) y.val) ⟨ch.q a,hb⟩).trans
      (le_iSup (fun x : S => ⨆ y : T, atomPair wz ch rx ry x.val y.val) ⟨ch.p a,ha⟩))
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    apply pairWeight_mono wz ch
    · rintro a ⟨b,hb,hab⟩
      have eq : b = x.val := hb
      subst b
      exact hs x.property hab
    · rintro a ⟨b,hb,hab⟩
      have eq : b = y.val := hb
      subst b
      exact ht y.property hab

include reflx refly transx transy mx my in
theorem compatible_grade_exact_iff (m : P → Q → R)
    (hprod : ∀ S : Set X, ∀ T : Set Y,
      m (weightSup wx S) (weightSup wy T) = ⨆ x : S, ⨆ y : T, m (wx x.val) (wy y.val)) :
    (∀ S T, IsDown rx S → IsDown ry T →
      pairWeight wz ch S T = m (weightSup wx S) (weightSup wy T)) ↔
      ∀ x y, atomPair wz ch rx ry x y = m (wx x) (wy y) := by
  constructor
  · intro h x y
    unfold atomPair
    rw [h _ _ (down_isDown rx transx _) (down_isDown ry transy _),
      weight_down rx wx reflx mx,weight_down ry wy refly my,
      weight_singleton,weight_singleton]
  · intro h S T hs ht
    rw [pair_on_downsets wz ch rx ry reflx refly S T hs ht,hprod]
    exact iSup_congr (fun x => iSup_congr (fun y => h x.val y.val))

end Compatibility

section ConversionFilter
variable {X : Type u} {Y : Type v} {Q : Type w} [CompleteLattice Q]
variable (f : X → Y) (rx : X → X → Prop) (ry : Y → Y → Prop)
variable (wt : Y → Q)
variable (hx : ∀ x, rx x x) (tx : ∀ {a b c}, rx a b → rx b c → rx a c)
variable (hy : ∀ {a b}, ry a b → wt a ≤ wt b)

def imageDown (S : Set X) := down ry (f '' S)

def filterFirst (S : Set X) (t : Q) :=
  imageDown f ry (S ∩ {x | wt (f x) ≤ t})

def filterAfter (S : Set X) (t : Q) :=
  imageDown f ry S ∩ cutSet wt t

include hy in
theorem filterFirst_subset_after (S : Set X) (t : Q) :
    filterFirst f ry wt S t ⊆ filterAfter f ry wt S t := by
  rintro y ⟨z,⟨x,⟨hx,hcut⟩,rfl⟩,hr⟩
  exact ⟨⟨f x,⟨x,hx,rfl⟩,hr⟩,(hy hr).trans hcut⟩

include hx tx hy in
theorem filter_conversion_support_iff (t : Q) :
    (∀ S, IsDown rx S → filterFirst f ry wt S t = filterAfter f ry wt S t) ↔
      ∀ x y, ry y (f x) → wt y ≤ t →
        ∃ z, rx z x ∧ wt (f z) ≤ t ∧ ry y (f z) := by
  constructor
  · intro h x y hrel hcut
    have ha : y ∈ filterAfter f ry wt (down rx {x}) t :=
      ⟨⟨f x,⟨x,⟨x,rfl,hx x⟩,rfl⟩,hrel⟩,hcut⟩
    rw [← h _ (down_isDown rx tx _)] at ha
    rcases ha with ⟨z,⟨a,⟨⟨b,hb,hrel'⟩,hc⟩,rfl⟩,hy'⟩
    have e : b = x := hb
    subst b
    exact ⟨a,hrel',hc,hy'⟩
  · intro h S hs
    apply Set.Subset.antisymm (filterFirst_subset_after f ry wt hy S t)
    rintro y ⟨⟨z,⟨x,hx',rfl⟩,hrel⟩,hcut⟩
    obtain ⟨a,ha,hca,hya⟩ := h x y hrel hcut
    exact ⟨f a,⟨a,⟨hs hx' ha,hca⟩,rfl⟩,hya⟩

theorem pullback_cut_exact {P : Type z} [CompleteLattice P]
    (wu : X → P) (t : Q) (s : P)
    (h : ∀ x, wt (f x) ≤ t ↔ wu x ≤ s) :
    f ⁻¹' cutSet wt t = cutSet wu s := by
  ext x; exact h x

end ConversionFilter

end Prism.WitnessEnriched
