module
public import ContextualComposition.RetainedScopeScalarCoherence
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush CategoryTheory MonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
variable {S : Type u} [CommSemiring S]
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

instance scalarMonoidalStruct : MonoidalCategoryStruct (Scope S) where
  tensorObj := independent
  tensorHom := independentMap
  whiskerLeft A _ _ f := independentMap (AugHom.ident A) f
  whiskerRight f B := independentMap f (AugHom.ident B)
  tensorUnit := AugHom.unit (S := push S) (1 : S)
  associator := independentAssociator
  leftUnitor := independentLeftUnitor
  rightUnitor := independentRightUnitor

private theorem extPair {A B T : Scope S} (f g : AugHom (push S) (independent A B) T)
    (h : ∀ (x : Fin A.base.n) (y : Fin B.base.n), f.native.addr (finProdFinEquiv (x,y)) = g.native.addr (finProdFinEquiv (x,y))) : f = g := by
  apply aug_ext
  intro i
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact h x y

private theorem extTriple {A B C T : Scope S} (f g : AugHom (push S) (independent (independent A B) C) T)
    (h : ∀ (x : Fin A.base.n) (y : Fin B.base.n) (z : Fin C.base.n), f.native.addr (finProdFinEquiv (finProdFinEquiv (x,y),z)) = g.native.addr (finProdFinEquiv (finProdFinEquiv (x,y),z))) : f = g := by
  apply aug_ext
  intro i
  obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩ := (leftCode A.base.n B.base.n C.base.n).surjective i
  exact h x y z

theorem assocNat {A B C A' B' C' : Scope S} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (independentMap (independentMap f g) h).comp (independentAssociator A' B' C').hom =
      (independentAssociator A B C).hom.comp (independentMap f (independentMap g h)) := by
  apply extTriple
  intro x y z
  rw [comp_addr,comp_addr,independentMap_addr (independentMap f g) h,independentMap_addr f g,
    assoc_coord A' B' C',assoc_coord A B C,independentMap_addr f (independentMap g h),independentMap_addr g h]

local notation "𝕌" => (AugHom.unit (S := push S) (1 : S))

theorem leftNat {A B : Scope S} (f : A ⟶ B) :
    (independentMap (AugHom.ident 𝕌) f).comp (independentLeftUnitor B).hom = (independentLeftUnitor A).hom.comp f := by
  apply extPair
  intro i x
  rw [comp_addr,comp_addr,independentMap_addr (AugHom.ident 𝕌) f,leftUnitor_coord B,leftUnitor_coord A]

theorem rightNat {A B : Scope S} (f : A ⟶ B) :
    (independentMap f (AugHom.ident 𝕌)).comp (independentRightUnitor B).hom = (independentRightUnitor A).hom.comp f := by
  apply extPair
  intro x i
  rw [comp_addr,comp_addr,independentMap_addr f (AugHom.ident 𝕌),rightUnitor_coord B,rightUnitor_coord A]

theorem prodPentagon (A B C D : Scope S) :
    (independentMap (independentAssociator A B C).hom (AugHom.ident D)).comp
      ((independentAssociator A (independent B C) D).hom.comp (independentMap (AugHom.ident A) (independentAssociator B C D).hom)) =
      (independentAssociator (independent A B) C D).hom.comp (independentAssociator A B (independent C D)).hom := by
  apply extTriple (A := independent A B)
  intro xy z w
  obtain ⟨⟨x,y⟩,rfl⟩ := (finProdFinEquiv : Fin A.base.n × Fin B.base.n ≃ _).surjective xy
  simp only [comp_addr]
  rw [independentMap_addr (independentAssociator A B C).hom (AugHom.ident D),assoc_coord A B C,ident_addr,
    assoc_coord A (independent B C) D,independentMap_addr (AugHom.ident A) (independentAssociator B C D).hom,ident_addr,assoc_coord B C D,
    assoc_coord (independent A B) C D,assoc_coord A B (independent C D)]

theorem prodTriangle (A B : Scope S) :
    (independentAssociator A 𝕌 B).hom.comp (independentMap (AugHom.ident A) (independentLeftUnitor B).hom) =
      independentMap (independentRightUnitor A).hom (AugHom.ident B) := by
  apply extTriple
  intro x e y
  rw [comp_addr,assoc_coord A 𝕌 B,independentMap_addr (AugHom.ident A) (independentLeftUnitor B).hom,ident_addr,leftUnitor_coord B,
    independentMap_addr (independentRightUnitor A).hom (AugHom.ident B),rightUnitor_coord A,ident_addr]

/-- Finite normalized scalar families form a monoidal category under the original independent product. -/
instance scalarMonoidal : MonoidalCategory (Scope S) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := independentMap_id) (id_tensorHom := by intros; rfl)
    (tensorHom_id := fun _ _ => rfl) (tensorHom_comp_tensorHom := fun f h g i => (independentMap_comp f g h i).symm)
    (associator_naturality := fun f g h => assocNat f g h) (leftUnitor_naturality := fun f => leftNat f)
    (rightUnitor_naturality := fun f => rightNat f) (pentagon := prodPentagon) (triangle := prodTriangle)

theorem symmetryNat {A B C D : Scope S} (f : A ⟶ B) (g : C ⟶ D) :
    (independentMap f g).comp (independentSymmetry B D).hom = (independentSymmetry A C).hom.comp (independentMap g f) := by
  apply extPair
  intro x y
  rw [comp_addr,comp_addr,independentMap_addr f g,symmetry_coord B D,symmetry_coord A C,independentMap_addr g f]

private theorem assocInvCoord (A B C : Scope S) (x : Fin A.base.n) (y : Fin B.base.n) (z : Fin C.base.n) :
    (independentAssociator A B C).inv.native.addr (finProdFinEquiv (x,finProdFinEquiv (y,z))) = finProdFinEquiv (finProdFinEquiv (x,y),z) := by
  apply (assocAddr A.base.n B.base.n C.base.n).injective
  exact ((assocAddr A.base.n B.base.n C.base.n).apply_symm_apply _).trans (assocAddr_apply x y z).symm

theorem prodHexagon (A B C : Scope S) :
    (independentAssociator A B C).hom.comp ((independentSymmetry A (independent B C)).hom.comp (independentAssociator B C A).hom) =
    (independentMap (independentSymmetry A B).hom (AugHom.ident C)).comp
      ((independentAssociator B A C).hom.comp (independentMap (AugHom.ident B) (independentSymmetry A C).hom)) := by
  apply extTriple
  intro x y z
  simp only [comp_addr]
  rw [assoc_coord A B C,symmetry_coord A (independent B C),assoc_coord B C A,
    independentMap_addr (independentSymmetry A B).hom (AugHom.ident C),symmetry_coord A B,ident_addr,assoc_coord B A C,
    independentMap_addr (AugHom.ident B) (independentSymmetry A C).hom,ident_addr,symmetry_coord A C]

theorem prodHexagonInv (A B C : Scope S) :
    (independentAssociator A B C).inv.comp ((independentSymmetry (independent A B) C).hom.comp (independentAssociator C A B).inv) =
    (independentMap (AugHom.ident A) (independentSymmetry B C).hom).comp
      ((independentAssociator A C B).inv.comp (independentMap (independentSymmetry A C).hom (AugHom.ident B))) := by
  apply extPair
  intro x yz
  obtain ⟨⟨y,z⟩,rfl⟩ := (finProdFinEquiv : Fin B.base.n × Fin C.base.n ≃ _).surjective yz
  simp only [comp_addr]
  rw [assocInvCoord A B C,symmetry_coord (independent A B) C,assocInvCoord C A B,
    independentMap_addr (AugHom.ident A) (independentSymmetry B C).hom,ident_addr,symmetry_coord B C,assocInvCoord A C B,
    independentMap_addr (independentSymmetry A C).hom (AugHom.ident B),symmetry_coord A C,ident_addr]

theorem swapTwice (A B : Scope S) : (independentSymmetry A B).hom.comp (independentSymmetry B A).hom = AugHom.ident (independent A B) := by
  apply extPair
  intro x y
  rw [comp_addr,symmetry_coord A B,symmetry_coord B A,ident_addr]

instance scalarSymmetric : SymmetricCategory (Scope S) where
  braiding := independentSymmetry
  braiding_naturality_right := by intros A Y Z f; exact symmetryNat (AugHom.ident A) f
  braiding_naturality_left f C := symmetryNat f (AugHom.ident C)
  hexagon_forward := prodHexagon
  hexagon_reverse := prodHexagonInv
  symmetry := swapTwice

end
end ContextualComposition.RetainedScope.Scalar
