module
public import ContextualComposition.RetainedScopeUnitWord

@[expose] public section
namespace ContextualComposition.RetainedScope.Native
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : C}
local notation "𝒮" => binary (Additive.sum (Additive.ofBraided (C:=C)))
local notation "Zₐ" => 𝟙_ C
noncomputable section

abbrev singletonPair (A : Aug (standardPush (C:=C)) I) : NativeDependentPair I :=
  ⟨A,fun _ => AugHom.unit (S:=standardPush (C:=C)) I⟩

def singletonTag (A : Aug (standardPush (C:=C)) I) (x : (singletonPair A).ParentTag) : (singletonPair A).ChildTag :=
  (singletonPair A).childTag x.down (0 : Fin 1)

theorem singleton_tags (A : Aug (standardPush (C:=C)) I) (x : (singletonPair A).ParentTag) :
    (singletonPair A).ordered.us x = [singletonTag A x] := rfl

theorem singleton_labels (A : Aug (standardPush (C:=C)) I) (x : (singletonPair A).ParentTag) (z : (singletonPair A).ChildTag) :
    (singletonPair A).ordered.A x z = I := by
  rcases z with ⟨_ | ⟨r,i⟩⟩ <;> rfl

/-- The child augmentation is the actual singleton's original fold arrow, including its
domain transport, not an unconstrained scalar. -/
theorem singleton_cell (A : Aug (standardPush (C:=C)) I) (x : (singletonPair A).ParentTag) :
    HEq ((singletonPair A).ordered.δ x) (ρ_ I).hom := by
  let D := (singletonPair A).ordered
  have canonical := wordAug_read_augmentation (D.A x) (D.us x) (D.δ x) ((singletonPair A).child_recovers x)
  have original := wordAug_read_augmentation (fun _ : PUnit.{u+1} => I) [PUnit.unit] (ρ_ I).hom (unit_wordAug (I:=I)).symm
  exact canonical.trans original.symm

variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)

private theorem reduceSingleton {X U : Type u} (tag : X → U) (xs : List X) (V : X → C)
    (ε : fold 𝒮 Zₐ V xs ⟶ I) (us : X → List U) (W : X → U → C) (δ : ∀ x, fold 𝒮 Zₐ (W x) (us x) ⟶ I)
    (ht : us = fun x => [tag x]) (hW : W = fun _ _ => I) (hδ : ∀ x, HEq (δ x) (ρ_ I).hom)
    [∀ x, (leftFactor T (V x)).LaxBraided] (hl : ∀ x, SameLeftGather T (V x) L) :
    dependentWordAug R L J xs us V W (indexedAugmentation δ) ε =
      wordAug (fun x => T.obj (V x) I) xs (act 𝒮 Zₐ (fun x => J.ρ (V x)) xs ≫ ε) := by
  subst us
  subst W
  have eq : δ = fun _ => (ρ_ I).hom := funext fun x => eq_of_heq (hδ x)
  subst δ
  have fix (x : X) : indexedAugmentation (us := fun x => [tag x]) (B := fun _ (_ : U) => I) (fun _ => (ρ_ I).hom) x = (ρ_ I).hom := by
    change eqToHom _ ≫ (ρ_ I).hom = (ρ_ I).hom
    rw [eqToHom_refl,Category.id_comp]
  exact (congrArg (fun k => dependentWordAug R L J xs (fun x => [tag x]) V (fun _ (_ : U) => I) k ε) (funext fix)).trans
    (singletonChart tag R L J xs V ε hl)

variable [∀ a : C, (leftFactor T a).LaxBraided] (hl : ∀ a : C, SameLeftGather T a L)

include hl in
theorem unit_augmented_word (A : Aug (standardPush (C:=C)) I) :
    let D := (singletonPair A).ordered
    (singletonPair A).accumulate R L J = wordAug (fun x => T.obj (D.V x) I) D.xs (act 𝒮 Zₐ (fun x => J.ρ (D.V x)) D.xs ≫ D.ε) := by
  intro D
  let (x : D.X) : (leftFactor T (D.V x)).LaxBraided := inferInstanceAs ((leftFactor T (D.V x)).LaxBraided)
  exact reduceSingleton R L J (singletonTag A) D.xs D.V D.ε D.us D.A D.δ (funext (singleton_tags A))
    (funext fun x => funext (singleton_labels A x)) (singleton_cell A) (fun x => hl (D.V x))

variable (iρ : ∀ a : C, IsIso (J.ρ a))

/-- Integration of the actual native constant unit family is isomorphic to its retained parent.
The comparison uses the dependent right-unit chart after recovering the full augmentation. -/
def singletonRecovery (A : Aug (standardPush (C:=C)) I) :
    NativeAugmentedIso ((singletonPair A).accumulate R L J) A := by
  let D := (singletonPair A).ordered
  letI (x : D.X) : (leftFactor T (D.V x)).LaxBraided := inferInstanceAs ((leftFactor T (D.V x)).LaxBraided)
  let iso := dependentRightUnitIso R L J D.xs D.V D.ε (fun x => hl (D.V x)) iρ D.xs_unique
  exact iso.retarget ((dependentWordAug_rightUnit_chart R L J D.xs D.V D.ε (fun x => hl (D.V x))).trans
    (unit_augmented_word R L J hl A).symm) (singletonPair A).parent_recovers

variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ b : C, (rightFactor (T:=T) b).LaxBraided] (hr : ∀ b : C, SameRightGather R b)

/-- The unit comparison on precisely the fixed-scope functor used by the binary splitter. -/
def integrationUnit (A : Aug (standardPush (C:=C)) I) :
    (integrate R L J N NR NL hl hr A).obj (fun _ => AugHom.unit (S:=standardPush (C:=C)) I) ≅ A where
  hom := (singletonRecovery R L J hl iρ A).hom
  inv := (singletonRecovery R L J hl iρ A).inv
  hom_inv_id := (singletonRecovery R L J hl iρ A).hom_inv
  inv_hom_id := (singletonRecovery R L J hl iρ A).inv_hom

/-- The forward comparison preserves the actual augmentation of the integrated family. -/
theorem integrationUnit_hom_augmentation (A : Aug (standardPush (C:=C)) I) :
    (integrationUnit R L J hl iρ N NR NL hr A).hom.native.comp A.ε = ((singletonPair A).accumulate R L J).ε :=
  (integrationUnit R L J hl iρ N NR NL hr A).hom.preserves

/-- The inverse comparison explicitly recovers the original chosen augmentation, including all
native coefficient data. -/
theorem integrationUnit_inv_augmentation (A : Aug (standardPush (C:=C)) I) :
    (integrationUnit R L J hl iρ N NR NL hr A).inv.native.comp ((singletonPair A).accumulate R L J).ε = A.ε :=
  (integrationUnit R L J hl iρ N NR NL hr A).inv.preserves

end
end ContextualComposition.RetainedScope.Native
