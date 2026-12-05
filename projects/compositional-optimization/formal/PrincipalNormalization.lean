import Mathlib

open CategoryTheory

namespace MeridianNormal

universe u v
variable {C : Type u} [Category.{v} C]

def TerminalAt (T : C) : Prop :=
  ∀ X : C, ∃ t : X ⟶ T, ∀ f : X ⟶ T, f = t

def Normal {W : C} (p : ∀ X : C, X ⟶ W) (e : W ⟶ W) : Prop :=
  ∀ (X Y : C) (f : X ⟶ Y), f ≫ p Y ≫ e = p X ≫ e

def Equalizes {W : C} (e : W ⟶ W) : Prop :=
  ∀ (X : C) (a b : X ⟶ W), a ≫ e = b ≫ e

def SplitsAt {W : C} (e : W ⟶ W) (T : C) : Prop :=
  ∃ (i : T ⟶ W) (q : W ⟶ T), i ≫ q = 𝟙 T ∧ q ≫ i = e

inductive Word (G : ∀ X Y : C, (X ⟶ Y) → Prop) :
    ∀ X Y : C, (X ⟶ Y) → Prop where
  | unit (X : C) : Word G X X (𝟙 X)
  | letter {X Y : C} (f : X ⟶ Y) (h : G X Y f) : Word G X Y f
  | join {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (a : Word G X Y f) (b : Word G Y Z g) : Word G X Z (f ≫ g)

def Generates (G : ∀ X Y : C, (X ⟶ Y) → Prop) : Prop :=
  ∀ (X Y : C) (f : X ⟶ Y), Word G X Y f

def OnGenerators (G : ∀ X Y : C, (X ⟶ Y) → Prop) {W : C}
    (p : ∀ X : C, X ⟶ W) (e : W ⟶ W) : Prop :=
  ∀ (X Y : C) (f : X ⟶ Y), G X Y f → f ≫ p Y ≫ e = p X ≫ e

variable {W T : C} (p : ∀ X : C, X ⟶ W) (e : W ⟶ W)

theorem terminal_unique (h : TerminalAt T) {X : C} (a b : X ⟶ T) :
    a = b := by
  obtain ⟨t, ht⟩ := h X
  exact (ht a).trans (ht b).symm

theorem normal_iff (hp : p W = 𝟙 W) :
    Normal p e ↔ Equalizes e := by
  constructor
  · intro h X a b
    have ha := h X W a
    have hb := h X W b
    rw [hp, Category.id_comp] at ha hb
    exact ha.trans hb.symm
  · intro h X Y f
    rw [← Category.assoc]
    exact h X (f ≫ p Y) (p X)

theorem choice_independence (p' : ∀ X : C, X ⟶ W)
    (hp : p W = 𝟙 W) (hp' : p' W = 𝟙 W) :
    Normal p e ↔ Normal p' e := by
  exact (normal_iff p e hp).trans (normal_iff p' e hp').symm

theorem idempotent (hp : p W = 𝟙 W) (h : Normal p e) :
    e ≫ e = e := by
  have he := (normal_iff p e hp).mp h W e (𝟙 W)
  simpa only [Category.id_comp] using he

theorem terminal_gives (h : TerminalAt T) :
    ∃ e : W ⟶ W, Normal p e ∧ SplitsAt e T := by
  obtain ⟨q, _⟩ := h W
  refine ⟨q ≫ p T, ?_, p T, q, terminal_unique h _ _, rfl⟩
  intro X Y f
  have hh := terminal_unique h (f ≫ p Y ≫ q) (p X ≫ q)
  simpa only [Category.assoc] using congrArg (fun a : X ⟶ T => a ≫ p T) hh

theorem terminal_of_split (hp : p W = 𝟙 W) (h : Normal p e)
    (hs : SplitsAt e T) : TerminalAt T := by
  obtain ⟨i, q, hi, he⟩ := hs
  intro X
  refine ⟨p X ≫ q, ?_⟩
  intro g
  have hh := (normal_iff p e hp).mp h X (g ≫ i) (p X)
  have hq : e ≫ q = q := by rw [← he, Category.assoc, hi, Category.comp_id]
  simpa only [Category.assoc, hq, hi, Category.comp_id] using
    congrArg (fun a : X ⟶ W => a ≫ q) hh

theorem terminal_at_iff (hp : p W = 𝟙 W) :
    TerminalAt T ↔ ∃ e : W ⟶ W, Normal p e ∧ SplitsAt e T := by
  constructor
  · exact terminal_gives p
  · rintro ⟨e, he, hs⟩
    exact terminal_of_split p e hp he hs

theorem criterion (hp : p W = 𝟙 W) :
    (∃ T : C, TerminalAt T) ↔
      ∃ e : W ⟶ W, Normal p e ∧ ∃ T : C, SplitsAt e T := by
  constructor
  · rintro ⟨T, h⟩
    obtain ⟨e, he, hs⟩ := terminal_gives p h
    exact ⟨e, he, T, hs⟩
  · rintro ⟨e, he, T, hs⟩
    exact ⟨T, terminal_of_split p e hp he hs⟩

def FixedArrow {X W : C} (r : X ⟶ X) (e : W ⟶ W) (f : X ⟶ W) : Prop :=
  r ≫ f = f ∧ f ≫ e = f

def FormalTerminal {W : C} (e : W ⟶ W) : Prop :=
  e ≫ e = e ∧ ∀ (X : C) (r : X ⟶ X), r ≫ r = r →
    ∃! f : X ⟶ W, FixedArrow r e f

theorem formal_iff (hp : p W = 𝟙 W) : FormalTerminal e ↔ Normal p e := by
  constructor
  · rintro ⟨he, h⟩
    apply (normal_iff p e hp).mpr
    intro X a b
    obtain ⟨t, _, ht⟩ := h X (𝟙 X) (Category.id_comp _)
    have hx (g : X ⟶ W) : FixedArrow (𝟙 X) e (g ≫ e) := by
      exact ⟨Category.id_comp _, by rw [Category.assoc, he]⟩
    exact (ht _ (hx a)).trans (ht _ (hx b)).symm
  · intro h
    have he := idempotent p e hp h
    refine ⟨he, ?_⟩
    intro X r _
    refine ⟨p X ≫ e, ⟨h X X r, by rw [Category.assoc, he]⟩, ?_⟩
    intro f hf
    exact hf.2.symm.trans ((normal_iff p e hp).mp h X f (p X))

theorem absorption (hp : p W = 𝟙 W) (h : Normal p e) (g : W ⟶ W) :
    g ≫ e = e := by
  have hh := (normal_iff p e hp).mp h W g (𝟙 W)
  simpa only [Category.id_comp] using hh

variable (G : ∀ X Y : C, (X ⟶ Y) → Prop)

theorem word_law (h : OnGenerators G p e) {X Y : C} {f : X ⟶ Y}
    (hf : Word G X Y f) : f ≫ p Y ≫ e = p X ≫ e := by
  induction hf with
  | unit X => exact Category.id_comp _
  | letter a ha => exact h _ _ a ha
  | join a b ia ib => rw [Category.assoc, ib, ia]

theorem generators_iff (hg : Generates G) :
    OnGenerators G p e ↔ Normal p e := by
  constructor
  · intro h X Y f
    exact word_law p e G h (hg X Y f)
  · intro h X Y f _
    exact h X Y f

theorem generator_criterion (hp : p W = 𝟙 W) (hg : Generates G) :
    (∃ T : C, TerminalAt T) ↔
      ∃ e : W ⟶ W, OnGenerators G p e ∧ ∃ T : C, SplitsAt e T := by
  constructor
  · intro h
    obtain ⟨e, he, hs⟩ := (criterion p hp).mp h
    exact ⟨e, (generators_iff p e G hg).mpr he, hs⟩
  · rintro ⟨e, he, hs⟩
    exact (criterion p hp).mpr ⟨e, (generators_iff p e G hg).mp he, hs⟩

end MeridianNormal
