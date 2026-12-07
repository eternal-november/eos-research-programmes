import Mathlib

namespace NativeComposite
set_option autoImplicit false
universe u v w

-- Ranks are mathematical values on native features. The row index X and
-- membership relation A include the actual source contexts.
def Fits {B : Type u} {X : Type v} (A L F : X → B → Prop) (r : B → ℕ) : Prop :=
  (∀ x a b, L x a → A x b → r a ≤ r b) ∧
  (∀ x b, F x b → ∃ a, A x a ∧ r a < r b)

def Winner {B : Type u} (A : B → Prop) (r : B → ℕ) (a : B) : Prop :=
  A a ∧ ∀ b, A b → r a ≤ r b

def Good {B : Type u} (bad : B → Prop) (dep : B → B → Prop)
    (s : B → Prop) : Prop :=
  (∀ b, s b → ¬ bad b) ∧ (∀ a b, s a → dep a b → s b)

inductive Reach {B : Type u} (dep : B → B → Prop) : B → B → Prop where
  | refl (a) : Reach dep a a
  | step {a b c} : Reach dep a b → dep b c → Reach dep a c

def Safe {B : Type u} (bad : B → Prop) (dep : B → B → Prop) (a : B) : Prop :=
  ∀ b, Reach dep a b → ¬ bad b

def Swap {D : Type u} {E : Type v} {V : Type w}
    (p : (D → V) → V) (q : (E → V) → V) : Prop :=
  ∀ z : D → E → V, p (fun d => q (z d)) = q (fun e => p (fun d => z d e))

def Row {E X : Type u} (l : E → X) (s : E → Prop) : Prop :=
  ∀ x, ∃ e, l e = x ∧ s e

def Col {E Y : Type u} (r : E → Y) (s : E → Prop) : Prop :=
  ∃ y, ∀ e, r e = y → s e

def Test {S T : Type u} (a b : S → T) (probe : (T → Bool) → Prop) : Prop :=
  ∀ h, probe h → ∀ s, h (a s) = h (b s)

theorem winner_iff_no_better {B : Type u} (A : B → Prop) (r : B → ℕ) (a : B) :
    Winner A r a ↔ A a ∧ ¬ ∃ b, A b ∧ r b < r a := by
  simp [Winner, not_exists, not_and]

theorem fits_iff_winners {B : Type u} {X : Type v} (A L F : X → B → Prop)
    (r : B → ℕ) (hl : ∀ x b, L x b → A x b) (hf : ∀ x b, F x b → A x b) :
    Fits A L F r ↔ (∀ x b, L x b → Winner (A x) r b) ∧
      (∀ x b, F x b → ¬ Winner (A x) r b) := by
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨fun x b h => ⟨hl x b h, fun z hz => hm x b z h hz⟩, ?_⟩
    intro x b h win
    obtain ⟨z, hz, hlt⟩ := hb x b h
    exact (Nat.not_lt_of_ge (win.2 z hz)) hlt
  · rintro ⟨hm, hb⟩
    refine ⟨fun x a b ha h => (hm x a ha).2 b h, ?_⟩
    intro x b h
    by_contra hn
    exact hb x b h ((winner_iff_no_better _ _ _).2 ⟨hf x b h, hn⟩)

theorem fits_pointwise_min {B : Type u} {X : Type v} {A L F : X → B → Prop}
    {r t : B → ℕ} (hr : Fits A L F r) (ht : Fits A L F t) :
    Fits A L F (fun b => min (r b) (t b)) := by
  constructor
  · intro x a b ha hb
    exact min_le_min (hr.1 x a b ha hb) (ht.1 x a b ha hb)
  · intro x b h
    by_cases hb : r b ≤ t b
    · obtain ⟨a, ha, hlt⟩ := hr.2 x b h
      exact ⟨a, ha, by simpa [min_eq_left hb] using lt_of_le_of_lt (min_le_left (r a) (t a)) hlt⟩
    · obtain ⟨a, ha, hlt⟩ := ht.2 x b h
      exact ⟨a, ha, by simpa [min_eq_right (le_of_not_ge hb)] using lt_of_le_of_lt (min_le_right (r a) (t a)) hlt⟩

theorem fits_attained_inf {B : Type u} {X : Type v} {I : Type w} {A L F : X → B → Prop}
    (rr : I → B → ℕ) (r : B → ℕ) (hr : ∀ i, Fits A L F (rr i))
    (hle : ∀ b i, r b ≤ rr i b) (hwin : ∀ b, ∃ i, rr i b = r b) :
    Fits A L F r := by
  constructor
  · intro x a b ha hb
    obtain ⟨i, hi⟩ := hwin b
    exact (hle a i).trans ((hr i).1 x a b ha hb) |>.trans hi.le
  · intro x b hb
    obtain ⟨i, hi⟩ := hwin b
    obtain ⟨a, ha, hz⟩ := (hr i).2 x b hb
    exact ⟨a, ha, (lt_of_le_of_lt (hle a i) hz).trans_le hi.le⟩

theorem fits_map_strict {B : Type u} {X : Type v} {A L F : X → B → Prop}
    {r : B → ℕ} (h : Fits A L F r) (f : ℕ → ℕ) (hf : StrictMono f) :
    Fits A L F (f ∘ r) := by
  exact ⟨fun x a b ha hb => hf.monotone (h.1 x a b ha hb), fun x b hb => by
    obtain ⟨a, ha, hh⟩ := h.2 x b hb
    exact ⟨a, ha, hf hh⟩⟩

theorem reach_trans {B : Type u} {dep : B → B → Prop} {a b c : B}
    (h : Reach dep a b) (k : Reach dep b c) : Reach dep a c := by
  induction k with
  | refl => exact h
  | step _ e ih => exact .step ih e

theorem safe_good {B : Type u} (bad : B → Prop) (dep : B → B → Prop) :
    Good bad dep (Safe bad dep) := by
  refine ⟨fun b hb => hb b (.refl b), ?_⟩
  intro a b ha e c hc
  exact ha c (reach_trans (.step (.refl a) e) hc)

theorem good_subset_safe {B : Type u} {bad : B → Prop} {dep : B → B → Prop}
    {s : B → Prop} (h : Good bad dep s) {a : B} (ha : s a) : Safe bad dep a := by
  intro b hb
  have aux : s b := by
    induction hb with
    | refl => exact ha
    | step _ e ih => exact h.2 _ _ ih e
  exact h.1 _ aux

theorem good_union {B : Type u} {I : Type v} {bad : B → Prop} {dep : B → B → Prop}
    (S : I → B → Prop) (h : ∀ i, Good bad dep (S i)) :
    Good bad dep (fun b => ∃ i, S i b) := by
  refine ⟨?_, ?_⟩
  · rintro b ⟨i, hi⟩
    exact (h i).1 b hi
  · rintro a b ⟨i, hi⟩ e
    exact ⟨i, (h i).2 a b hi e⟩

theorem zero_block_good {B : Type u} {X : Type v} {A L F : X → B → Prop}
    {r : B → ℕ} (h : Fits A L F r) :
    Good (fun b => ∃ x, F x b) (fun a b => ∃ x, A x a ∧ L x b) (fun b => r b = 0) := by
  refine ⟨?_, ?_⟩
  · rintro b hb ⟨x, hx⟩
    obtain ⟨a, _, hlt⟩ := h.2 x b hx
    omega
  · rintro a b ha ⟨x, hx, hy⟩
    have v := h.1 x b a hy hx
    omega

theorem swap_symm {D : Type u} {E : Type v} {V : Type w}
    {p : (D → V) → V} {q : (E → V) → V} (h : Swap p q) : Swap q p := by
  intro z
  exact (h (fun d e => z e d)).symm

theorem swap_projection_left {D : Type u} {E : Type v} {V : Type w}
    (d : D) (q : (E → V) → V) : Swap (fun f => f d) q := by
  intro z
  rfl

theorem swap_context {D : Type u} {E : Type v} {V : Type w}
    {p : (D → V) → V} {q : (E → V) → V} (h : Swap p q)
    (z : D → E → V) (k : V → V) :
    k (p (fun d => q (z d))) = k (q (fun e => p (fun d => z d e))) := by
  exact congrArg k (h z)

theorem row_not_col_iff {E X Y : Type u} (l : E → X) (r : E → Y) (s : E → Prop) :
    (Row l s ∧ ¬ Col r s) ↔
    (∀ x, ∃ e, l e = x ∧ s e) ∧ (∀ y, ∃ e, r e = y ∧ ¬ s e) := by
  classical
  simp [Row, Col, not_exists, not_forall, Classical.not_imp]

theorem reverse_cover_iff {E X Y : Type u} (l : E → X) (r : E → Y) :
    (∀ s, Col r s → Row l s) ↔ ∀ y x, ∃ e, r e = y ∧ l e = x := by
  constructor
  · intro h y x
    obtain ⟨e, he, hs⟩ := h (fun e => r e = y) ⟨y, fun _ he => he⟩ x
    exact ⟨e, hs, he⟩
  · rintro h s ⟨y, hy⟩ x
    obtain ⟨e, he, he'⟩ := h y x
    exact ⟨e, he', hy e he⟩

theorem row_obstruction_iff {E X Y : Type u} (l : E → X) (r : E → Y) :
    (∃ s, Row l s ∧ ¬ Col r s) ↔
    ∃ (a : X → E) (b : Y → E), (∀ x, l (a x) = x) ∧
      (∀ y, r (b y) = y) ∧ (∀ x y, a x ≠ b y) := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hx, hy⟩ := (row_not_col_iff l r s).1 hs
    choose a ha ha' using hx
    choose b hb hb' using hy
    exact ⟨a, b, ha, hb, fun x y h => hb' y (h ▸ ha' x)⟩
  · rintro ⟨a, b, ha, hb, dis⟩
    refine ⟨fun e => ∃ x, a x = e, (row_not_col_iff l r _).2 ⟨?_, ?_⟩⟩
    · exact fun x => ⟨a x, ha x, x, rfl⟩
    · exact fun y => ⟨b y, hb y, fun ⟨x, h⟩ => dis x y h⟩

theorem test_all_bool {S T : Type u} (a b : S → T) :
    Test a b (fun _ => True) ↔ a = b := by
  classical
  constructor
  · intro h
    funext s
    by_contra hn
    have eq := h (fun t => decide (t = a s)) trivial s
    simp [Ne.symm hn] at eq
  · rintro rfl h _ s
    rfl

theorem test_code_iff {S T : Type u} (a b : S → T) (H : (T → Bool) → Prop) :
    Test a b H ↔ ∀ s h, H h → h (a s) = h (b s) := by
  constructor <;> intro ht
  · exact fun s h hh => ht h hh s
  · exact fun h hh s => ht s h hh

theorem separating_code {S T : Type u} (a b : S → T) (H : (T → Bool) → Prop)
    (sep : ∀ u v : T, (∀ h, H h → h u = h v) → u = v)
    (h : Test a b H) : a = b := by
  funext s
  exact sep (a s) (b s) ((test_code_iff a b H).1 h s)

theorem two_records_same_value_distinct_winners :
    (∃ f : Bool → ℕ, Winner (fun _ => True) f true ∧ ¬ Winner (fun _ => True) f false) ∧
      (∃ g : Bool → ℕ, Winner (fun _ => True) g true ∧ Winner (fun _ => True) g false) := by
  exact ⟨⟨fun b => if b then 0 else 1, by unfold Winner; decide⟩,
    ⟨fun _ => 0, by unfold Winner; decide⟩⟩

theorem exists_least_fitting_rank {B : Type u} {X : Type v}
    {A L F : X → B → Prop} (h : ∃ r, Fits A L F r) :
    ∃ r, Fits A L F r ∧ ∀ t, Fits A L F t → ∀ b, r b ≤ t b := by
  classical
  let ex : ∀ b : B, ∃ n : ℕ, ∃ r, Fits A L F r ∧ r b = n := by
    intro b
    obtain ⟨r, hr⟩ := h
    exact ⟨r b, r, hr, rfl⟩
  let r : B → ℕ := fun b => Nat.find (ex b)
  have least : ∀ t, Fits A L F t → ∀ b, r b ≤ t b :=
    fun t ht b => Nat.find_min' (ex b) ⟨t, ht, rfl⟩
  have att : ∀ b, ∃ t, Fits A L F t ∧ t b = r b := fun b => Nat.find_spec (ex b)
  refine ⟨r, ?_, least⟩
  apply fits_attained_inf (I := {t : B → ℕ // Fits A L F t}) (fun i => i.val) r
  · exact fun i => i.property
  · exact fun b i => least i.val i.property b
  · intro b
    obtain ⟨t, ht, he⟩ := att b
    exact ⟨⟨t, ht⟩, he⟩

theorem follower_context_separation {B : Type u} (s t : B → Prop) :
    (∀ P : B → Prop, (∃ b, s b ∧ P b) ↔ ∃ b, t b ∧ P b) ↔
      ∀ b, s b ↔ t b := by
  constructor
  · intro h b
    constructor
    · intro hb
      obtain ⟨z, hz, rfl⟩ := (h (fun z => z = b)).1 ⟨b, hb, rfl⟩
      exact hz
    · intro hb
      obtain ⟨z, hz, rfl⟩ := (h (fun z => z = b)).2 ⟨b, hb, rfl⟩
      exact hz
  · intro h P
    simp_rw [h]

theorem universal_context_separation {B : Type u} (s t : B → Prop) :
    (∀ P : B → Prop, (∀ b, s b → P b) ↔ ∀ b, t b → P b) ↔
      ∀ b, s b ↔ t b := by
  constructor
  · intro h b
    exact ⟨fun hb => ((h t).2 (fun _ ht => ht)) b hb,
      fun hb => ((h s).1 (fun _ hs => hs)) b hb⟩
  · intro h P
    simp_rw [h]

theorem nested_retains_tie_iff {A : Type u} {B : Type v} (s t : A → B → Prop) :
    (∀ a, ∀ P : B → Prop, (∃ b, s a b ∧ P b) ↔ ∃ b, t a b ∧ P b) ↔
      ∀ a b, s a b ↔ t a b := by
  exact ⟨fun h a => (follower_context_separation _ _).1 (h a),
    fun h a => (follower_context_separation _ _).2 (h a)⟩

theorem reach_bad_excludes {B : Type u} {bad : B → Prop} {dep : B → B → Prop}
    {s : B → Prop} (h : Good bad dep s) {a b : B} (p : Reach dep a b)
    (e : bad b) : ¬ s a := by
  exact fun ha => good_subset_safe h ha b p e

theorem nonempty_constant_elim {D : Type u} {V : Type v} (p : (D → V) → V)
    (idem : ∀ v, p (fun _ => v) = v) (v : V) : p (fun _ => v) = v := by
  exact idem v

theorem pinned_pair_cylinder {D E C V : Type u} (p : (D → V) → V)
    (q : (E → V) → V) (t : (C → V) → V) (ht : ∀ v, t (fun _ => v) = v)
    (z : D → E → V) :
    p (fun d => t (fun _ => q (z d))) = p (fun d => q (z d)) := by
  simp_rw [ht]

theorem probe_bound_shape {I : Type u} {P : Type v} {Q : Type w}
    (code : P → I → Q) (sep : Function.Injective code)
    {a b : P} (h : ∀ i, code a i = code b i) : a = b := by
  exact sep (funext h)

end NativeComposite
