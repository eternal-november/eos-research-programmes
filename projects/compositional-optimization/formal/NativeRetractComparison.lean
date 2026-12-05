import Mathlib

open CategoryTheory
universe u v

namespace MeridianRetract

variable {C : Type u} [Category.{v} C]

-- N selects native objects. All arrows between them are admitted (fullness).
structure Cover (N : C → Prop) (x : C) where
  a : C
  native : N a
  i : x ⟶ a
  p : a ⟶ x
  ip : i ≫ p = 𝟙 x

variable {N : C → Prop} {x y z : C}
variable (s : Cover N x) (t : Cover N y) (r : Cover N z)

def e : s.a ⟶ s.a := s.p ≫ s.i

theorem cancel (f : x ⟶ y) : s.i ≫ s.p ≫ f = f := by
  rw [← Category.assoc, s.ip, Category.id_comp]

theorem idempotent : e s ≫ e s = e s := by
  simp only [e, Category.assoc, cancel]

def lift (f : x ⟶ y) : s.a ⟶ t.a := s.p ≫ f ≫ t.i

def lower (h : s.a ⟶ t.a) : x ⟶ y := s.i ≫ h ≫ t.p

def Supported (h : s.a ⟶ t.a) : Prop := e s ≫ h ≫ e t = h

theorem lower_lift (f : x ⟶ y) : lower s t (lift s t f) = f := by
  simp only [lift, lower, Category.assoc, t.ip, cancel, Category.comp_id]

theorem lift_lower (h : s.a ⟶ t.a) :
    lift s t (lower s t h) = e s ≫ h ≫ e t := by
  simp only [lift, lower, e, Category.assoc]

theorem supported_lift (f : x ⟶ y) : Supported s t (lift s t f) := by
  unfold Supported
  rw [← lift_lower, lower_lift]

theorem lift_unique_iff (h : s.a ⟶ t.a) :
    (∃! f : x ⟶ y, lift s t f = h) ↔ Supported s t h := by
  constructor
  · rintro ⟨f, rfl, _⟩
    exact supported_lift s t f
  · intro hh
    refine ⟨lower s t h, (lift_lower s t h).trans hh, ?_⟩
    intro f hf
    rw [← hf, lower_lift]

theorem lift_id : lift s s (𝟙 x) = e s := by
  simp only [lift, e, Category.id_comp]

theorem lift_comp (f : x ⟶ y) (g : y ⟶ z) :
    lift s r (f ≫ g) = lift s t f ≫ lift t r g := by
  simp only [lift, Category.assoc, cancel]

theorem split_at (b : C) :
    Nonempty (x ≅ b) ↔
    ∃ (d : s.a ⟶ b) (j : b ⟶ s.a), d ≫ j = e s ∧ j ≫ d = 𝟙 b := by
  constructor
  · rintro ⟨k⟩
    refine ⟨s.p ≫ k.hom, k.inv ≫ s.i, ?_, ?_⟩
    · simp only [e, Category.assoc, Iso.hom_inv_id_assoc]
    · simp only [Category.assoc, cancel, Iso.inv_hom_id]
  · rintro ⟨d, j, hd, hj⟩
    refine ⟨{ hom := s.i ≫ d, inv := j ≫ s.p,
              hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · rw [Category.assoc, ← Category.assoc d j, hd]
      simp only [e, Category.assoc, s.ip, Category.comp_id]
    · rw [Category.assoc, ← Category.assoc s.p s.i, ← e, ← hd]
      simp only [Category.assoc, hj, Category.comp_id]

def Reifiable (N : C → Prop) (x : C) : Prop :=
  ∃ b, N b ∧ Nonempty (x ≅ b)

def NativeSplit : Prop :=
  ∃ b, N b ∧ ∃ (d : s.a ⟶ b) (j : b ⟶ s.a),
    d ≫ j = e s ∧ j ≫ d = 𝟙 b

theorem reifiable_iff : Reifiable N x ↔ NativeSplit s := by
  unfold Reifiable NativeSplit
  simp only [split_at s]

theorem independent (s' : Cover N x) : NativeSplit s ↔ NativeSplit s' :=
  (reifiable_iff s).symm.trans (reifiable_iff s')

def Terminal (b : C) : Prop := ∀ y : C, ∃! _f : y ⟶ b, True

def NativeTerminal (N : C → Prop) (b : C) : Prop :=
  N b ∧ ∀ y : C, N y → ∃! _f : y ⟶ b, True

theorem terminal_equal (hx : Terminal x) (f g : y ⟶ x) : f = g := by
  obtain ⟨_, _, eq⟩ := hx y
  exact (eq f trivial).trans (eq g trivial).symm

theorem terminal_iso (hx : Terminal x) (hy : Terminal y) :
    Nonempty (x ≅ y) := by
  obtain ⟨f, _, _⟩ := hy x
  obtain ⟨g, _, _⟩ := hx y
  exact ⟨{ hom := f, inv := g,
            hom_inv_id := terminal_equal hx _ _,
            inv_hom_id := terminal_equal hy _ _ }⟩

theorem terminal_transfer (hx : Terminal x) (k : x ≅ y) : Terminal y := by
  intro a
  obtain ⟨f, _, _⟩ := hx a
  refine ⟨f ≫ k.hom, trivial, ?_⟩
  intro g _
  rw [← terminal_equal hx (g ≫ k.inv) f, Category.assoc,
      k.inv_hom_id, Category.comp_id]

def Covered (N : C → Prop) : Prop := ∀ a : C, Nonempty (Cover N a)

theorem native_terminal_iff (cov : Covered N) :
    NativeTerminal N x ↔ N x ∧ Terminal x := by
  constructor
  · rintro ⟨nx, ht⟩
    refine ⟨nx, ?_⟩
    intro a
    obtain ⟨c⟩ := cov a
    obtain ⟨f, _, eq⟩ := ht c.a c.native
    refine ⟨c.i ≫ f, trivial, ?_⟩
    intro g _
    rw [← eq (c.p ≫ g) trivial, cancel]
  · rintro ⟨nx, ht⟩
    exact ⟨nx, fun a _ => ht a⟩

theorem terminal_recovery (cov : Covered N) (hx : Terminal x) :
    (∃ b, NativeTerminal N b) ↔ NativeSplit s := by
  rw [← reifiable_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨nb, ht⟩ := (native_terminal_iff cov).mp hb
    exact ⟨b, nb, terminal_iso hx ht⟩
  · rintro ⟨b, nb, ⟨k⟩⟩
    exact ⟨b, (native_terminal_iff cov).mpr ⟨nb, terminal_transfer hx k⟩⟩

-- A sieve on x is a predicate stable under substitution on its input.
def Via (N : C → Prop) {a b : C} (f : a ⟶ b) : Prop :=
  ∃ c, N c ∧ ∃ (g : a ⟶ c) (h : c ⟶ b), g ≫ h = f

theorem via_precomp {f : y ⟶ x} (hf : Via N f) (k : z ⟶ y) :
    Via N (k ≫ f) := by
  obtain ⟨c, nc, g, h, egh⟩ := hf
  exact ⟨c, nc, k ≫ g, h, by rw [Category.assoc, egh]⟩

theorem via_native (ny : N y) (f : y ⟶ x) : Via N f :=
  ⟨y, ny, 𝟙 y, f, Category.id_comp f⟩

theorem via_id_iff : Via N (𝟙 x) ↔ Nonempty (Cover N x) := by
  constructor
  · rintro ⟨a, na, i, p, ip⟩
    exact ⟨⟨a, na, i, p, ip⟩⟩
  · rintro ⟨c⟩
    exact ⟨c.a, c.native, c.i, c.p, c.ip⟩

def Detected (N : C → Prop) (x : C) : Prop :=
  ∀ L : (a : C) → (a ⟶ x) → Prop,
    (∀ a b (f : a ⟶ x) (k : b ⟶ a), L a f → L b (k ≫ f)) →
    (∀ a, N a → ∀ f : a ⟶ x, L a f) → L x (𝟙 x)

theorem detectable_iff : Detected N x ↔ Nonempty (Cover N x) := by
  constructor
  · intro test
    apply via_id_iff.mp
    exact test (fun _ f => Via N f)
      (fun _ _ _ k h => via_precomp h k)
      (fun _ na f => via_native na f)
  · rintro ⟨c⟩ L stable native
    rw [← c.ip]
    exact stable c.a x c.p c.i (native _ c.native c.p)

-- Admissibility at a budget need not assign a unique price to an arrow.
structure Budgets (C : Type u) [Category.{v} C] where
  has : {a b : C} → (a ⟶ b) → ℕ → Prop
  add : ∀ {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {m n : ℕ},
    has f m → has g n → has (f ≫ g) (m + n)

variable (q : Budgets C)

theorem lift_price {f : x ⟶ y} {a b c : ℕ}
    (hp : q.has s.p a) (hf : q.has f b) (hi : q.has t.i c) :
    q.has (lift s t f) (a + (b + c)) :=
  q.add hp (q.add hf hi)

theorem lower_price {h : s.a ⟶ t.a} {a b c : ℕ}
    (hi : q.has s.i a) (hh : q.has h b) (hp : q.has t.p c) :
    q.has (lower s t h) (a + (b + c)) :=
  q.add hi (q.add hh hp)

def FreeCover : Prop := q.has s.i 0 ∧ q.has s.p 0

theorem supported_budget (hs : FreeCover s q) (ht : FreeCover t q)
    (h : s.a ⟶ t.a) (n : ℕ) :
    (∃! f : x ⟶ y, q.has f n ∧ lift s t f = h) ↔
      Supported s t h ∧ q.has h n := by
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, _⟩
    refine ⟨supported_lift s t f, ?_⟩
    simpa using lift_price s t q hs.2 hf ht.1
  · rintro ⟨ok, hh⟩
    refine ⟨lower s t h, ⟨?_, (lift_lower s t h).trans ok⟩, ?_⟩
    · simpa using lower_price s t q hs.1 hh ht.2
    · rintro f ⟨_, he⟩
      rw [← he, lower_lift]

def FreeReifiable (N : C → Prop) (x : C) : Prop :=
  ∃ b, N b ∧ ∃ k : x ≅ b, q.has k.hom 0 ∧ q.has k.inv 0

def FreeSplit : Prop :=
  ∃ b, N b ∧ ∃ (d : s.a ⟶ b) (j : b ⟶ s.a),
    d ≫ j = e s ∧ j ≫ d = 𝟙 b ∧ q.has d 0 ∧ q.has j 0

theorem free_reifiable_iff (hs : FreeCover s q) :
    FreeReifiable q N x ↔ FreeSplit s q := by
  constructor
  · rintro ⟨b, nb, k, hk, lk⟩
    refine ⟨b, nb, s.p ≫ k.hom, k.inv ≫ s.i, ?_, ?_, q.add hs.2 hk, q.add lk hs.1⟩
    · simp only [e, Category.assoc, Iso.hom_inv_id_assoc]
    · simp only [Category.assoc, cancel, Iso.inv_hom_id]
  · rintro ⟨b, nb, d, j, hd, hj, bd, bj⟩
    have h : (s.i ≫ d) ≫ (j ≫ s.p) = 𝟙 x := by
      rw [Category.assoc, ← Category.assoc d j, hd]
      simp only [e, Category.assoc, s.ip, Category.comp_id]
    have g : (j ≫ s.p) ≫ (s.i ≫ d) = 𝟙 b := by
      rw [Category.assoc, ← Category.assoc s.p s.i, ← e, ← hd]
      simp only [Category.assoc, hj, Category.comp_id]
    let k : x ≅ b := ⟨s.i ≫ d, j ≫ s.p, h, g⟩
    exact ⟨b, nb, k, q.add hs.1 bd, q.add bj hs.2⟩

end MeridianRetract
