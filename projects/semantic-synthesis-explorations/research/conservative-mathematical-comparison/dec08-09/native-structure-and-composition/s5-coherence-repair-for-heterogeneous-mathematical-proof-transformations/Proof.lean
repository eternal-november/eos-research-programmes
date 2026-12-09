import Mathlib
namespace ProofTransport
variable {X A : Type*}
def Stable (M : Set (X → X)) (S : Set X) : Prop := ∀ f ∈ M, ∀ x ∈ S, f x ∈ S
def Coherent (M : Set (X → X)) (l r : A → X → X) (x : X) : Prop :=
  ∀ f ∈ M, ∀ a, l a (f x) = r a (f x)
theorem coherent_stable (M : Set (X → X)) (l r : A → X → X)
    (hc : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M) :
    Stable M {x | Coherent M l r x} := by
  intro g hg x hx f hf a
  exact hx (f ∘ g) (hc f hf g hg) a
theorem coherent_largest (M : Set (X → X)) (l r : A → X → X) (S : Set X)
    (stable : Stable M S) (h : ∀ x ∈ S, ∀ a, l a x = r a x) :
    S ⊆ {x | Coherent M l r x} := by
  intro x hx f hf a
  exact h (f x) (stable f hf x hx) a
theorem coherent_equations (M : Set (X → X)) (l r : A → X → X) (hi : id ∈ M)
    (x : X) (hx : Coherent M l r x) : ∀ a, l a x = r a x := by
  exact hx id hi
def Seed (M : Set (X → X)) (l r : A → X → X) (S : Set X) (x y : X) : Prop :=
  ∃ f ∈ M, ∃ a, ∃ z ∈ S, x = f (l a z) ∧ y = f (r a z)
def Forced (M : Set (X → X)) (l r : A → X → X) (S : Set X) :=
  Relation.EqvGen (Seed M l r S)
theorem forced_mono (M : Set (X → X)) (l r : A → X → X) (S T : Set X)
    (h : S ⊆ T) (x y : X) (e : Forced M l r S x y) : Forced M l r T x y := by
  induction e with
  | rel a b e =>
    obtain ⟨f,hf,i,z,hz,he1,he2⟩ := e
    exact Relation.EqvGen.rel _ _ ⟨f,hf,i,z,h hz,he1,he2⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
theorem forced_context (M : Set (X → X)) (l r : A → X → X) (S : Set X)
    (hc : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M) (g : X → X) (hg : g ∈ M)
    (x y : X) (e : Forced M l r S x y) : Forced M l r S (g x) (g y) := by
  induction e with
  | rel a b e =>
    obtain ⟨f,hf,i,z,hz,he1,he2⟩ := e
    exact Relation.EqvGen.rel _ _ ⟨g ∘ f,hc g hg f hf,i,z,hz,congrArg g he1,congrArg g he2⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
theorem forced_contains_equations (M : Set (X → X)) (l r : A → X → X) (S : Set X)
    (hi : id ∈ M) (a : A) (x : X) (hx : x ∈ S) : Forced M l r S (l a x) (r a x) := by
  exact Relation.EqvGen.rel _ _ ⟨id,hi,a,x,hx,rfl,rfl⟩
theorem forced_minimal (M : Set (X → X)) (l r : A → X → X) (S : Set X)
    (E : X → X → Prop) (he : Equivalence E)
    (stable : ∀ f ∈ M, ∀ x y, E x y → E (f x) (f y))
    (eqs : ∀ a x, x ∈ S → E (l a x) (r a x))
    (x y : X) (h : Forced M l r S x y) : E x y := by
  induction h with
  | rel a b h =>
    obtain ⟨f,hf,i,z,hz,he1,he2⟩ := h
    rw [he1,he2]
    exact stable f hf _ _ (eqs i z hz)
  | refl a => exact he.refl a
  | symm a b _ ih => exact he.symm ih
  | trans a b c _ _ ih1 ih2 => exact he.trans ih1 ih2
theorem protected_repair_iff (M : Set (X → X)) (l r : A → X → X) (S : Set X)
    (hi : id ∈ M) (hc : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M) (P : X → X → Prop) :
    (∃ E : X → X → Prop, Equivalence E ∧
      (∀ f ∈ M, ∀ x y, E x y → E (f x) (f y)) ∧
      (∀ a x, x ∈ S → E (l a x) (r a x)) ∧
      (∀ x y, P x y → ¬ E x y)) ↔
      (∀ x y, P x y → ¬ Forced M l r S x y) := by
  constructor
  · rintro ⟨E,he,hs,eqs,hp⟩ x y hxy hf
    exact hp x y hxy (forced_minimal M l r S E he hs eqs x y hf)
  · intro h
    exact ⟨Forced M l r S, ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _, Relation.EqvGen.trans _ _ _⟩,
      forced_context M l r S hc, fun a x hx => forced_contains_equations M l r S hi a x hx, h⟩
end ProofTransport
