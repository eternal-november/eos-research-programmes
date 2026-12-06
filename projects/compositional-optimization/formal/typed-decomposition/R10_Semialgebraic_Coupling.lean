import Mathlib

namespace SemialgebraicCouplingCore

variable {A B Z W : Type*}

/-- A relation is difunctional if its three-corner completion always exists. -/
def Difunc (R : A → B → Prop) : Prop :=
  ∀ a a' b b', R a b → R a' b → R a' b' → R a b'

def RowEq (R : A → B → Prop) (a a' : A) : Prop :=
  ∀ b, R a b ↔ R a' b

def rowSetoid (R : A → B → Prop) : Setoid A where
  r := RowEq R
  iseqv := ⟨fun a b => Iff.rfl, fun h b => (h b).symm,
    fun h k b => (h b).trans (k b)⟩

def RowQ (R : A → B → Prop) := Quotient (rowSetoid R)

def rowQ (R : A → B → Prop) (a : A) : RowQ R :=
  Quotient.mk _ a

theorem rowQ_eq_iff (R : A → B → Prop) (a a' : A) :
    rowQ R a = rowQ R a' ↔ RowEq R a a' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := rowSetoid R) h⟩

theorem difunc_overlap {R : A → B → Prop} (h : Difunc R)
    {a a' : A} {b : B} (ha : R a b) (ha' : R a' b) :
    RowEq R a a' := by
  intro t
  constructor
  · exact fun ht => h a' a b t ha' ha ht
  · exact fun ht => h a a' b t ha ha' ht

theorem difunc_iff_equal_rows_or_disjoint (R : A → B → Prop) :
    Difunc R ↔ ∀ a a' b, R a b → R a' b → RowEq R a a' := by
  constructor
  · intro h a a' b ha ha'
    exact difunc_overlap h ha ha'
  · intro h a a' b b' ha ha' hb'
    exact (h a a' b ha ha' b').mpr hb'

noncomputable def colQ (R : A → B → Prop) (hb : ∀ b, ∃ a, R a b)
    (b : B) : RowQ R := rowQ R (Classical.choose (hb b))

theorem canonical_equal_tags {R : A → B → Prop} (h : Difunc R)
    (hb : ∀ b, ∃ a, R a b) (a : A) (b : B) :
    R a b ↔ rowQ R a = colQ R hb b := by
  constructor
  · intro ha
    exact (rowQ_eq_iff R _ _).mpr
      (difunc_overlap h ha (Classical.choose_spec (hb b)))
  · intro he
    exact ((rowQ_eq_iff R _ _).mp he b).mpr (Classical.choose_spec (hb b))

theorem equal_tags_difunc {R : A → B → Prop} (f : A → Z) (g : B → Z)
    (h : ∀ a b, R a b ↔ f a = g b) : Difunc R := by
  intro a a' b b' h1 h2 h3
  exact (h a b').mpr ((h a b).mp h1 |>.trans ((h a' b).mp h2).symm |>.trans ((h a' b').mp h3))

theorem equal_tags_kernel {R : A → B → Prop} (f : A → Z) (g : B → Z)
    (h : ∀ a b, R a b ↔ f a = g b) (ha : ∀ a, ∃ b, R a b)
    (a a' : A) : f a = f a' ↔ RowEq R a a' := by
  constructor
  · intro he b
    rw [h a b, h a' b, he]
  · intro he
    obtain ⟨b, hb⟩ := ha a
    exact ((h a b).mp hb).trans ((h a' b).mp ((he b).mp hb)).symm

theorem rowQ_surjective (R : A → B → Prop) : Function.Surjective (rowQ R) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ a => exact ⟨a, rfl⟩

noncomputable def equalTagsIso {R : A → B → Prop} (f : A → Z) (g : B → Z)
    (h : ∀ a b, R a b ↔ f a = g b) (ha : ∀ a, ∃ b, R a b)
    (hf : Function.Surjective f) : RowQ R ≃ Z :=
  Equiv.ofBijective
    (Quotient.lift f fun a a' hh => (equal_tags_kernel f g h ha a a').mpr hh)
    ⟨by
      intro q q' he
      induction q using Quotient.inductionOn with
      | _ a =>
        induction q' using Quotient.inductionOn with
        | _ a' => exact Quotient.sound ((equal_tags_kernel f g h ha a a').mp he),
      by
        intro z
        obtain ⟨a, rfl⟩ := hf z
        exact ⟨rowQ R a, rfl⟩⟩

theorem canonical_iso_left {R : A → B → Prop} (f : A → Z) (g : B → Z)
    (h : ∀ a b, R a b ↔ f a = g b) (ha : ∀ a, ∃ b, R a b)
    (hf : Function.Surjective f) (a : A) :
    equalTagsIso f g h ha hf (rowQ R a) = f a := rfl

theorem canonical_iso_right {R : A → B → Prop} (f : A → Z) (g : B → Z)
    (h : ∀ a b, R a b ↔ f a = g b) (ha : ∀ a, ∃ b, R a b)
    (hf : Function.Surjective f) (hb : ∀ b, ∃ a, R a b) (b : B) :
    equalTagsIso f g h ha hf (colQ R hb b) = g b := by
  exact (h _ b).mp (Classical.choose_spec (hb b))

abbrev Edge (R : A → B → Prop) := {p : A × B // R p.1 p.2}

def rowLabel (R : A → B → Prop) (e : Edge R) : A := e.1.1

def colLabel (R : A → B → Prop) (e : Edge R) : B := e.1.2

def canonLabel (R : A → B → Prop) (e : Edge R) : RowQ R := rowQ R e.1.1

def Coarser {R : A → B → Prop} (q : Edge R → Z) (p : Edge R → W) : Prop :=
  ∀ e f, p e = p f → q e = q f

/-- Unique edge labels, with genuine rectangular label fibers. -/
def Rect {R : A → B → Prop} (q : Edge R → Z) : Prop :=
  ∀ e f, q e = q f →
    ∃ (h1 : R e.1.1 f.1.2) (h2 : R f.1.1 e.1.2),
      q ⟨(e.1.1, f.1.2), h1⟩ = q e ∧
      q ⟨(f.1.1, e.1.2), h2⟩ = q e

def CostRect {R : A → B → Prop} (c : A → B → ℝ) (q : Edge R → Z) : Prop :=
  ∀ e f, q e = q f →
    c e.1.1 e.1.2 + c f.1.1 f.1.2 =
      c e.1.1 f.1.2 + c f.1.1 e.1.2

def Mixed (R : A → B → Prop) (c : A → B → ℝ) : Prop :=
  ∀ a a' b b', R a b → R a' b → R a b' → R a' b' →
    c a b + c a' b' = c a b' + c a' b

theorem row_is_rect (R : A → B → Prop) : Rect (rowLabel R) := by
  intro e f h
  have h' : e.1.1 = f.1.1 := h
  exact ⟨h' ▸ f.2, h' ▸ e.2, rfl, h'.symm⟩

theorem col_is_rect (R : A → B → Prop) : Rect (colLabel R) := by
  intro e f h
  have h' : e.1.2 = f.1.2 := h
  exact ⟨h' ▸ e.2, h' ▸ f.2, h'.symm, rfl⟩

theorem row_is_cost_rect (R : A → B → Prop) (c : A → B → ℝ) :
    CostRect c (rowLabel R) := by
  intro e f h
  have h' : e.1.1 = f.1.1 := h
  rw [h']
  exact add_comm _ _

theorem col_is_cost_rect (R : A → B → Prop) (c : A → B → ℝ) :
    CostRect c (colLabel R) := by
  intro e f h
  have h' : e.1.2 = f.1.2 := h
  rw [h']

theorem canon_is_rect {R : A → B → Prop} (h : Difunc R) :
    Rect (canonLabel R) := by
  intro e f hq
  have hr : RowEq R e.1.1 f.1.1 := (rowQ_eq_iff R _ _).mp hq
  exact ⟨(hr _).mpr f.2, (hr _).mp e.2, rfl, hq.symm⟩

theorem canon_is_cost_rect {R : A → B → Prop} {c : A → B → ℝ}
    (hm : Mixed R c) : CostRect c (canonLabel R) := by
  intro e f hq
  have hr : RowEq R e.1.1 f.1.1 := (rowQ_eq_iff R _ _).mp hq
  exact hm _ _ _ _ e.2 ((hr _).mp e.2) ((hr _).mpr f.2) f.2

theorem canon_coarser_all {R : A → B → Prop} (h : Difunc R)
    {q : Edge R → Z} (hq : Rect q) : Coarser (canonLabel R) q := by
  intro e f he
  obtain ⟨h1, h2, _, _⟩ := hq e f he
  exact (rowQ_eq_iff R _ _).mpr (difunc_overlap h e.2 h2)

theorem coarser_both_forces_difunc {R : A → B → Prop} {q : Edge R → Z}
    (hq : Rect q) (hr : Coarser q (rowLabel R)) (hc : Coarser q (colLabel R)) :
    Difunc R := by
  intro a a' b b' h1 h2 h3
  let e : Edge R := ⟨(a,b),h1⟩
  let f : Edge R := ⟨(a',b),h2⟩
  let g : Edge R := ⟨(a',b'),h3⟩
  have he : q e = q g := (hc e f rfl).trans (hr f g rfl)
  exact (hq e g he).choose

theorem coarser_both_forces_mixed {R : A → B → Prop} {c : A → B → ℝ}
    {q : Edge R → Z} (hq : CostRect c q) (hr : Coarser q (rowLabel R))
    (hc : Coarser q (colLabel R)) : Mixed R c := by
  intro a a' b b' h1 h2 h3 h4
  let e : Edge R := ⟨(a,b),h1⟩
  let f : Edge R := ⟨(a',b),h2⟩
  let g : Edge R := ⟨(a',b'),h4⟩
  exact hq e g ((hc e f rfl).trans (hr f g rfl))

theorem weighted_canonical_criterion (R : A → B → Prop) (c : A → B → ℝ) :
    (∃ q : Edge R → RowQ R, Rect q ∧ CostRect c q ∧
      Coarser q (rowLabel R) ∧ Coarser q (colLabel R)) ↔
      Difunc R ∧ Mixed R c := by
  constructor
  · rintro ⟨q, hq, hw, hr, hc⟩
    exact ⟨coarser_both_forces_difunc hq hr hc,
      coarser_both_forces_mixed hw hr hc⟩
  · rintro ⟨hd, hm⟩
    exact ⟨canonLabel R, canon_is_rect hd, canon_is_cost_rect hm,
      canon_coarser_all hd (row_is_rect R), canon_coarser_all hd (col_is_rect R)⟩

/-- A nonunique rectangular label family, including costs. -/
def Cover (R : A → B → Prop) (c : A → B → ℝ)
    (L : Z → A → Prop) (K : Z → B → Prop) (u : Z → A → ℝ) (v : Z → B → ℝ) : Prop :=
  (∀ a b, R a b ↔ ∃ z, L z a ∧ K z b) ∧
  ∀ z a b, L z a → K z b → c a b = u z a + v z b

def Incompatible (R : A → B → Prop) (c : A → B → ℝ) (e f : Edge R) : Prop :=
  ¬ R e.1.1 f.1.2 ∨ ¬ R f.1.1 e.1.2 ∨
    c e.1.1 e.1.2 + c f.1.1 f.1.2 ≠ c e.1.1 f.1.2 + c f.1.1 e.1.2

theorem one_label_not_incompatible {R : A → B → Prop} {c : A → B → ℝ}
    {L : Z → A → Prop} {K : Z → B → Prop} {u : Z → A → ℝ} {v : Z → B → ℝ}
    (h : Cover R c L K u v) (z : Z) (e f : Edge R)
    (he : L z e.1.1 ∧ K z e.1.2) (hf : L z f.1.1 ∧ K z f.1.2) :
    ¬ Incompatible R c e f := by
  rintro (h1 | h2 | h3)
  · exact h1 ((h.1 _ _).mpr ⟨z, he.1, hf.2⟩)
  · exact h2 ((h.1 _ _).mpr ⟨z, hf.1, he.2⟩)
  · apply h3
    rw [h.2 z _ _ he.1 he.2, h.2 z _ _ hf.1 hf.2,
      h.2 z _ _ he.1 hf.2, h.2 z _ _ hf.1 he.2]
    ring

theorem fooling_label_injective {R : A → B → Prop} {c : A → B → ℝ}
    {L : Z → A → Prop} {K : Z → B → Prop} {u : Z → A → ℝ} {v : Z → B → ℝ}
    (h : Cover R c L K u v) (F : W → Edge R)
    (hf : ∀ x y, x ≠ y → Incompatible R c (F x) (F y))
    (lab : W → Z) (hl : ∀ x, L (lab x) (F x).1.1 ∧ K (lab x) (F x).1.2) :
    Function.Injective lab := by
  intro x y he
  by_contra hne
  exact one_label_not_incompatible h (lab x) (F x) (F y) (hl x) (he ▸ hl y) (hf x y hne)

theorem every_fooling_family_embeds {R : A → B → Prop} {c : A → B → ℝ}
    {L : Z → A → Prop} {K : Z → B → Prop} {u : Z → A → ℝ} {v : Z → B → ℝ}
    (h : Cover R c L K u v) (F : W → Edge R)
    (hf : ∀ x y, x ≠ y → Incompatible R c (F x) (F y)) :
    ∃ lab : W → Z, Function.Injective lab := by
  classical
  have hex : ∀ x, ∃ z, L z (F x).1.1 ∧ K z (F x).1.2 :=
    fun x => (h.1 _ _).mp (F x).2
  choose lab hl using hex
  exact ⟨lab, fooling_label_injective h F hf lab hl⟩

theorem fooling_finite_bound {R : A → B → Prop} {c : A → B → ℝ}
    {L : Z → A → Prop} {K : Z → B → Prop} {u : Z → A → ℝ} {v : Z → B → ℝ}
    [Fintype W] [Fintype Z] (h : Cover R c L K u v) (F : W → Edge R)
    (hf : ∀ x y, x ≠ y → Incompatible R c (F x) (F y)) :
    Fintype.card W ≤ Fintype.card Z := by
  obtain ⟨_, hinj⟩ := every_fooling_family_embeds h F hf
  exact Fintype.card_le_of_injective _ hinj

end SemialgebraicCouplingCore

namespace WeightedPathCore

variable {V : Type*} (adj : V → V → Prop)

inductive Walk : V → V → Type _
  | nil (x : V) : Walk x x
  | cons {x y z : V} : adj x y → Walk y z → Walk x z

variable {adj}

def Walk.len {x y : V} : Walk adj x y → ℕ
  | .nil _ => 0
  | .cons _ p => p.len + 1

def Walk.sum (w : V → V → ℝ) {x y : V} : Walk adj x y → ℝ
  | .nil _ => 0
  | @Walk.cons _ _ x y z _ p => w x y + p.sum w

def Walk.append {x y z : V} (p : Walk adj x y) (q : Walk adj y z) :
    Walk adj x z :=
  match p with
  | .nil _ => q
  | .cons h p' => .cons h (p'.append q)

def Walk.single {x y : V} (h : adj x y) : Walk adj x y :=
  .cons h (.nil y)

def Walk.reverse (hs : Symmetric adj) {x y : V} (p : Walk adj x y) :
    Walk adj y x :=
  match p with
  | .nil x => .nil x
  | .cons h p' => (p'.reverse hs).append (Walk.single (hs h))

def AntisymWeight (adj : V → V → Prop) (w : V → V → ℝ) : Prop :=
  ∀ x y, adj x y → w y x = - w x y

theorem append_len {x y z : V} (p : Walk adj x y) (q : Walk adj y z) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil x => simp [Walk.append, Walk.len]
  | cons h p ih => simp [Walk.append, Walk.len, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem append_sum {x y z : V} (p : Walk adj x y) (q : Walk adj y z)
    (w : V → V → ℝ) :
    (p.append q).sum w = p.sum w + q.sum w := by
  induction p with
  | nil x => simp [Walk.append, Walk.sum]
  | cons h p ih => simp [Walk.append, Walk.sum, ih, add_assoc]

theorem single_len {x y : V} (h : adj x y) : (Walk.single h).len = 1 := rfl

theorem single_sum {x y : V} (h : adj x y) (w : V → V → ℝ) :
    (Walk.single h).sum w = w x y := by simp [Walk.single, Walk.sum]

theorem reverse_len (hs : Symmetric adj) {x y : V} (p : Walk adj x y) :
    (p.reverse hs).len = p.len := by
  induction p with
  | nil x => rfl
  | cons h p ih => simp [Walk.reverse, append_len, single_len, Walk.len, ih]

theorem reverse_sum (hs : Symmetric adj) {w : V → V → ℝ}
    (hw : AntisymWeight adj w) {x y : V} (p : Walk adj x y) :
    (p.reverse hs).sum w = -p.sum w := by
  induction p with
  | nil x => simp [Walk.reverse, Walk.sum]
  | cons h p ih =>
    rw [Walk.reverse, append_sum, single_sum, ih, hw _ _ h]
    simp [Walk.sum]

theorem cast_start_sum {x x' y : V} (h : x = x') (p : Walk adj x y)
    (w : V → V → ℝ) : (h ▸ p).sum w = p.sum w := by
  subst x'
  rfl

theorem cast_start_len {x x' y : V} (h : x = x') (p : Walk adj x y) :
    (h ▸ p).len = p.len := by
  subst x'
  rfl

def Connected (adj : V → V → Prop) (x y : V) : Prop := Nonempty (Walk adj x y)

def connectedSetoid (hs : Symmetric adj) : Setoid V where
  r := Connected adj
  iseqv :=
    ⟨fun x => ⟨.nil x⟩, fun ⟨p⟩ => ⟨p.reverse hs⟩,
      fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩

def Potential (adj : V → V → Prop) (w : V → V → ℝ) (f : V → ℝ) : Prop :=
  ∀ x y, adj x y → w x y = f y - f x

def CycleZero (adj : V → V → Prop) (w : V → V → ℝ) : Prop :=
  ∀ (x : V) (p : Walk adj x x), p.sum w = 0

def ShortCycleZero (adj : V → V → Prop) (w : V → V → ℝ) (D : ℕ) : Prop :=
  ∀ (x : V) (p : Walk adj x x), p.len ≤ D → p.sum w = 0

theorem potential_path {w : V → V → ℝ} {f : V → ℝ}
    (hf : Potential adj w f) {x y : V} (p : Walk adj x y) :
    p.sum w = f y - f x := by
  induction p with
  | nil x => simp [Walk.sum]
  | cons h p ih =>
    rw [Walk.sum, hf _ _ h, ih]
    ring

theorem potential_cycle_zero {w : V → V → ℝ} {f : V → ℝ}
    (hf : Potential adj w f) : CycleZero adj w := by
  intro x p
  rw [potential_path hf p, sub_self]

theorem cycle_zero_path_independent (hs : Symmetric adj) {w : V → V → ℝ}
    (hw : AntisymWeight adj w) (hc : CycleZero adj w)
    {x y : V} (p q : Walk adj x y) : p.sum w = q.sum w := by
  have h := hc x (p.append (q.reverse hs))
  rwa [append_sum, reverse_sum hs hw, ← sub_eq_add_neg, sub_eq_zero] at h

noncomputable def base (hs : Symmetric adj) (x : V) : V :=
  Quotient.out (Quotient.mk (connectedSetoid hs) x)

theorem base_connected (hs : Symmetric adj) (x : V) : Connected adj (base hs x) x := by
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (connectedSetoid hs) x))

theorem base_eq_of_connected (hs : Symmetric adj) {x y : V}
    (h : Connected adj x y) : base hs x = base hs y := by
  unfold base
  rw [Quotient.sound (s := connectedSetoid hs) h]

theorem based_short_cycles_suffice (hs : Symmetric adj) {w : V → V → ℝ}
    (hw : AntisymWeight adj w) (b : V → V)
    (hb : ∀ x y, adj x y → b x = b y) (p : ∀ x, Walk adj (b x) x)
    (D : ℕ) (hp : ∀ x, (p x).len ≤ D) (hc : ShortCycleZero adj w (2*D+1)) :
    Potential adj w (fun x => (p x).sum w) := by
  intro x y hxy
  have he := hb x y hxy
  let hy : Walk adj (b x) y := he.symm ▸ p y
  have hysum : hy.sum w = (p y).sum w := cast_start_sum he.symm (p y) w
  have hylen : hy.len = (p y).len := cast_start_len he.symm (p y)
  have hcy := hc (b x) (((p x).append (Walk.single hxy)).append (hy.reverse hs)) (by
    rw [append_len, append_len, single_len, reverse_len, hylen]
    have hx := hp x
    have hy' := hp y
    omega)
  rw [append_sum, append_sum, single_sum, reverse_sum hs hw, hysum] at hcy
  linarith

theorem bounded_diameter_criterion (hs : Symmetric adj) (w : V → V → ℝ)
    (hw : AntisymWeight adj w) (D : ℕ)
    (hd : ∀ x y, Connected adj x y → ∃ p : Walk adj x y, p.len ≤ D) :
    (∃ f, Potential adj w f) ↔ ShortCycleZero adj w (2*D+1) := by
  constructor
  · rintro ⟨f, hf⟩ x p hp
    exact potential_cycle_zero hf x p
  · intro hc
    classical
    have hex : ∀ x, ∃ p : Walk adj (base hs x) x, p.len ≤ D :=
      fun x => hd _ _ (base_connected hs x)
    choose paths hpaths using hex
    exact ⟨_, based_short_cycles_suffice hs hw (base hs)
      (fun _ _ hx => base_eq_of_connected hs ⟨Walk.single hx⟩) paths D hpaths hc⟩

theorem arbitrary_cycle_criterion (hs : Symmetric adj) (w : V → V → ℝ)
    (hw : AntisymWeight adj w) :
    (∃ f, Potential adj w f) ↔ CycleZero adj w := by
  constructor
  · rintro ⟨f, hf⟩
    exact potential_cycle_zero hf
  · intro hc
    classical
    let p (x : V) : Walk adj (base hs x) x := Classical.choice (base_connected hs x)
    refine ⟨fun x => (p x).sum w, ?_⟩
    intro x y hxy
    have he := base_eq_of_connected hs (show Connected adj x y from ⟨Walk.single hxy⟩)
    let hy : Walk adj (base hs x) y := he.symm ▸ p y
    have hysum : hy.sum w = (p y).sum w := cast_start_sum he.symm (p y) w
    have h := cycle_zero_path_independent hs hw hc ((p x).append (Walk.single hxy)) hy
    rw [append_sum, single_sum, hysum] at h
    linarith

theorem potentials_differ_constant {w : V → V → ℝ} {f g : V → ℝ}
    (hf : Potential adj w f) (hg : Potential adj w g)
    {x y : V} (hxy : Connected adj x y) : f x - g x = f y - g y := by
  obtain ⟨p⟩ := hxy
  have h := (potential_path hf p).symm.trans (potential_path hg p)
  linarith

end WeightedPathCore

namespace SemialgebraicCouplingCore

variable {A B Z W : Type*}

theorem additive_implies_mixed {R : A → B → Prop} {c : A → B → ℝ}
    (u : A → ℝ) (v : B → ℝ)
    (h : ∀ a b, R a b → c a b = u a + v b) : Mixed R c := by
  intro a a' b b' h1 h2 h3 h4
  rw [h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4]
  ring

noncomputable def aAnchor (R : A → B → Prop) (a : A) : A :=
  Quotient.out (rowQ R a)

theorem aAnchor_row {R : A → B → Prop} (a : A) :
    RowEq R (aAnchor R a) a := by
  exact Quotient.exact (Quotient.out_eq (rowQ R a))

theorem aAnchor_eq {R : A → B → Prop} {a a' : A} (h : RowEq R a a') :
    aAnchor R a = aAnchor R a' := by
  unfold aAnchor
  rw [(rowQ_eq_iff R a a').mpr h]

theorem difunc_mixed_additive {R : A → B → Prop} {c : A → B → ℝ}
    (hd : Difunc R) (hm : Mixed R c)
    (ha : ∀ a, ∃ b, R a b) (hb : ∀ b, ∃ a, R a b) :
    ∃ (u : A → ℝ) (v : B → ℝ), ∀ a b, R a b → c a b = u a + v b := by
  let bb (a : A) : B := Classical.choose (ha a)
  let aa (b : B) : A := Classical.choose (hb b)
  let ar (a : A) : A := aAnchor R a
  refine ⟨fun a => c a (bb (ar a)), fun b => c (ar (aa b)) b -
    c (ar (aa b)) (bb (ar (aa b))), ?_⟩
  intro a b h
  have h1 : R (aa b) b := Classical.choose_spec (hb b)
  have he : ar a = ar (aa b) := aAnchor_eq (difunc_overlap hd h h1)
  have h2 : R (ar a) b := (aAnchor_row a b).mpr h
  have h3 : R (ar a) (bb (ar a)) := Classical.choose_spec (ha (ar a))
  have h4 : R a (bb (ar a)) := (aAnchor_row a _).mp h3
  have hc := hm a (ar a) b (bb (ar a)) h h2 h4 h3
  change c a b = c a (bb (ar a)) + (c (ar (aa b)) b - c (ar (aa b)) (bb (ar (aa b))))
  rw [← he]
  linarith

theorem full_rectangle_bilinear_fooling {n : ℕ} (x y : Fin n → ℝ) (hxy : x ≠ y) :
    (∑ i, x i * x i) + (∑ i, y i * y i) ≠
      (∑ i, x i * y i) + (∑ i, y i * x i) := by
  classical
  have hex : ∃ i, x i ≠ y i := by
    by_contra! he
    exact hxy (funext he)
  obtain ⟨j, hj⟩ := hex
  have hs : 0 < ∑ i, (x i - y i)^2 := by
    apply Finset.sum_pos'
    · intro i hi
      positivity
    · exact ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
  have hid : (∑ i, (x i - y i)^2) =
      (∑ i, x i * x i) + (∑ i, y i * y i) -
        ((∑ i, x i * y i) + (∑ i, y i * x i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hid] at hs
  linarith

theorem full_rectangle_bilinear_cover {n : ℕ} (S : Set (Fin n → ℝ))
    (L K : Z → S → Prop) (u v : Z → S → ℝ)
    (hc : Cover (fun (_ _ : S) => True) (fun x y => ∑ i, x.1 i * y.1 i) L K u v) :
    ∃ lab : S → Z, Function.Injective lab := by
  let F (x : S) : Edge (fun (_ _ : S) => True) := ⟨(x,x),trivial⟩
  apply every_fooling_family_embeds hc F
  intro x y hxy
  apply Or.inr
  apply Or.inr
  exact full_rectangle_bilinear_fooling x.1 y.1 (fun h => hxy (Subtype.ext h))

end SemialgebraicCouplingCore

namespace DiscreteJumpCore

variable {G : Type*} [AddCommGroup G]

/-- Cumulative increments on an orbit after conjugating the shifts. -/
def primitive (g : ℕ → G) (n : ℕ) : G := ∑ i ∈ Finset.range n, g i

theorem primitive_zero (g : ℕ → G) : primitive g 0 = 0 := by simp [primitive]

theorem primitive_succ (g : ℕ → G) (n : ℕ) :
    primitive g (n+1) = primitive g n + g n := by
  simp [primitive, Finset.sum_range_succ]

theorem primitive_diff (g : ℕ → G) (n : ℕ) :
    primitive g (n+1) - primitive g n = g n := by
  rw [primitive_succ]
  abel

theorem primitive_unique (g h : ℕ → G) (h0 : h 0 = 0)
    (hd : ∀ n, h (n+1) - h n = g n) (n : ℕ) : h n = primitive g n := by
  induction n with
  | zero => rw [h0, primitive_zero]
  | succ n ih =>
    rw [primitive_succ, ← ih, ← hd]
    abel

theorem support_interval_primitive {g : ℕ → G} {N : ℕ}
    (hstop : ∀ n, N ≤ n → g n = 0) (hzero : primitive g N = 0)
    (n : ℕ) (hn : N ≤ n) : primitive g n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact hzero
  | succ n hn ih => rw [primitive_succ, ih, hstop n hn, add_zero]

theorem bounded_jump_iff (g : ℕ → G) (N : ℕ) (hstop : ∀ n, N ≤ n → g n = 0) :
    (∃ h : ℕ → G, h 0 = 0 ∧ (∀ n, N ≤ n → h n = 0) ∧
      ∀ n, h (n+1) - h n = g n) ↔ primitive g N = 0 := by
  constructor
  · rintro ⟨h,h0,hz,hd⟩
    rw [← primitive_unique g h h0 hd N]
    exact hz N le_rfl
  · intro hz
    exact ⟨primitive g, primitive_zero _, fun n hn =>
      support_interval_primitive hstop hz n hn, primitive_diff g⟩

theorem single_nonzero_jump_obstructs (g : ℕ → G) (N k : ℕ) (hk : k < N)
    (hne : g k ≠ 0) (hz : ∀ i, i ≠ k → g i = 0) :
    ¬ ∃ h : ℕ → G, h 0 = 0 ∧ h N = 0 ∧
      ∀ n, h (n+1) - h n = g n := by
  rintro ⟨h,h0,hn,hd⟩
  have hs : primitive g N = g k := by
    unfold primitive
    rw [Finset.sum_eq_single k]
    · intro i hi hik
      exact hz i hik
    · intro hn'
      exact False.elim (hn' (Finset.mem_range.mpr hk))
  exact hne (hs.symm.trans ((primitive_unique g h h0 hd N).symm.trans hn))

/-- A finite regularity defect cannot have one isolated transition. -/
theorem single_transition_impossible (b : ℕ → Prop) (k N : ℕ)
    (hk : k < N) (h0 : ¬ b 0) (hN : ¬ b N)
    (h : ∀ n, n ≠ k → (b n ↔ b (n+1))) :
    ¬ b k ∧ ¬ b (k+1) := by
  have hl (n : ℕ) (hn : n ≤ k) : ¬ b n := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact fun hb => ih (by omega) ((h n (by omega)).mpr hb)
  have hd (i j : ℕ) (hik : k+1 ≤ i) (hij : i ≤ j) : b i → b j := by
    intro hi
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ j hj ih => exact (h j (by omega)).mp ih
  exact ⟨hl k le_rfl, fun hb => hN (hd (k+1) N le_rfl (by omega) hb)⟩

theorem iterate_constant_discrepancy {X : Type*} (T : X → X) (u : X → ℝ) (c : ℝ)
    (h : ∀ x, u (T x) - u x = c) (n : ℕ) (x : X) :
    u (T^[n] x) - u x = (n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    have hn := h (T^[n] x)
    linarith

theorem nonzero_constant_no_bounded_potential {X : Type*} (T : X → X) (u : X → ℝ)
    (c C : ℝ) (hpos : 0 < c) (x : X)
    (h : ∀ x, u (T x) - u x = c) (hb : ∀ x, |u x| ≤ C) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*C)/c)
  have he := iterate_constant_discrepancy T u c h n x
  have hx := (abs_le.mp (hb x)).1
  have hnx := (abs_le.mp (hb (T^[n] x))).2
  have hn' := (div_lt_iff₀ hpos).mp hn
  linarith

end DiscreteJumpCore
