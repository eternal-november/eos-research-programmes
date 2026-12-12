module
public import ContextualComposition.FiniteProbabilityLaws

/-! The additive Day convolution of mass-indexed sets on the discrete nonnegative reals,
and augmented families with opposite, whole-fibre coefficient maps. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.SelectedLawEnvelope
open CategoryTheory FiniteProbabilityLaws

universe u v
abbrev Mass := {s : ℝ // 0 ≤ s}
def one : Mass := ⟨1, zero_le_one⟩
abbrev Coefficient := Mass → Type v
abbrev Entry (F : Coefficient.{v}) := Σ s, F s
abbrev Copresheaf (F : Coefficient.{v}) := Discrete.functor (C := Type v) F

/-- Evaluation at the singleton generator of the actual covariant representable. -/
def represent (s : Mass) : Coefficient.{v} := fun t => ULift.{v} (PLift (s = t))

def representAt (s : Mass) (F : Coefficient.{v}) :
    (Copresheaf (represent.{v} s) ⟶ Copresheaf F) ≃ F s where
  toFun h := h.app ⟨s⟩ ⟨⟨rfl⟩⟩
  invFun a := Discrete.natTrans fun t => TypeCat.ofHom fun e => cast (congrArg F e.down.down) a
  left_inv h := by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨h'⟩⟩
    obtain ⟨t⟩ := t
    cases h'
    rfl
  right_inv _ := rfl

/-- An element of the full additive Day convolution at grade s. The product includes
a chosen element in each coefficient, including at a zero-mass position. -/
structure Day {X : Type u} [Fintype X] (F : X → Coefficient.{v}) (s : Mass) where
  entry : ∀ x, Entry (F x)
  total : ∑ x, (entry x).1.val = s.val

/-- An actual natural transformation in the co-presheaf direction. -/
structure Context where
  carrier : Type u
  finite : Fintype carrier
  coeff : carrier → Coefficient.{v}
  augmentation : Copresheaf (represent.{max u v} one) ⟶ Copresheaf (@Day carrier finite coeff)

attribute [instance] Context.finite

def Context.chosen (A : Context.{u,v}) : Day A.coeff one :=
  representAt _ _ A.augmentation

def Context.law (A : Context.{u,v}) : Law A.carrier :=
  ofFinite (fun x => (A.chosen.entry x).1.val) (fun x => (A.chosen.entry x).1.property) A.chosen.total

def weights {X : Type u} [Fintype X] {F : X → Coefficient.{v}} (v : ∀ x, Entry (F x)) : X →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun x => (v x).1.val

/-- A raw map and the contravariant coefficient operations on a whole fibre. The mass
equation is tested on every (unnormalized) tuple of coefficient entries. -/
structure Native (A B : Context.{u,v}) where
  addr : A.carrier → B.carrier
  read : ∀ x, Entry (B.coeff (addr x)) → Entry (A.coeff x)
  grades : ∀ k : ∀ y, Entry (B.coeff y), (weights (fun x => read x (k (addr x)))).mapDomain addr = weights k
  augmentation : ∀ x, read x (B.chosen.entry (addr x)) = A.chosen.entry x

@[ext] theorem Native.ext {A B : Context.{u,v}} {f g : Native A B}
    (h : f.addr = g.addr) (k : HEq f.read g.read) : f = g := by
  cases f; cases g; cases h; cases k; rfl

def Native.ident (A : Context.{u,v}) : Native A A where
  addr := id
  read _ := id
  grades _ := Finsupp.mapDomain_id
  augmentation _ := rfl

def Native.comp {A B C : Context.{u,v}} (f : Native A B) (g : Native B C) : Native A C where
  addr := g.addr ∘ f.addr
  read x z := f.read x (g.read (f.addr x) z)
  grades k := Finsupp.mapDomain_comp.trans ((congrArg (Finsupp.mapDomain g.addr) (f.grades (fun y => g.read y (k (g.addr y))))).trans (g.grades k))
  augmentation x := (congrArg (f.read x) (g.augmentation (f.addr x))).trans (f.augmentation x)

instance : Category (Context.{u,v}) where
  Hom := Native
  id := Native.ident
  comp := Native.comp
  id_comp _ := Native.ext rfl HEq.rfl
  comp_id _ := Native.ext rfl HEq.rfl
  assoc _ _ _ := Native.ext rfl HEq.rfl

/-- Pushing forward the selected source law along the raw arrow recovers the target law. -/
theorem selected_image {A B : Context.{u,v}} (f : A ⟶ B) : image f.addr A.law = B.law := by
  apply Law.ext
  intro y
  have eq := f.grades B.chosen.entry
  have es : (fun x => f.read x (B.chosen.entry (f.addr x))) = A.chosen.entry := funext f.augmentation
  rw [es] at eq
  exact DFunLike.congr_fun eq y

end ContextualComposition.SelectedLawEnvelope
