module
public import ContextualComposition.RetainedScopeScalarMaps
public import Mathlib.CategoryTheory.Iso

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush CategoryTheory
noncomputable section
universe u
variable {S : Type u} [CommSemiring S]
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- A weight-preserving bijection of all raw positions gives an isomorphism of the original augmented scopes. -/
def reindexIso {A B : Scope S} (e : Fin A.base.n ≃ Fin B.base.n) (w : ∀ i, A.base.val i = B.base.val (e i)) : A ≅ B where
  hom := nativeMap e (fun j => by
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (coefficient_in_range (A := A) (B := B) e e.injective i).trans (w i))
  inv := nativeMap e.symm (fun i => by
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    exact (coefficient_in_range (A := B) (B := A) e.symm e.symm.injective j).trans (by simpa using (w (e.symm j)).symm))
  hom_inv_id := by apply aug_ext; intro i; exact e.symm_apply_apply i
  inv_hom_id := by apply aug_ext; intro j; exact e.apply_symm_apply j

abbrev leftCode (n m k : Nat) : (Fin n × Fin m) × Fin k ≃ Fin ((n*m)*k) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
abbrev rightCode (n m k : Nat) : Fin n × (Fin m × Fin k) ≃ Fin (n*(m*k)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def assocAddr (n m k : Nat) : Fin ((n*m)*k) ≃ Fin (n*(m*k)) :=
  (leftCode n m k).symm.trans ((Equiv.prodAssoc _ _ _).trans (rightCode n m k))

@[simp] theorem assocAddr_apply {n m k} (x : Fin n) (y : Fin m) (z : Fin k) :
    assocAddr n m k (finProdFinEquiv (finProdFinEquiv (x,y),z)) = finProdFinEquiv (x,finProdFinEquiv (y,z)) := by
  change (rightCode n m k) (Equiv.prodAssoc _ _ _ ((leftCode n m k).symm ((leftCode n m k) ((x,y),z)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The original weighted product reassociates by the ordinary associator on triples of raw addresses. -/
def independentAssociator (A B C : Scope S) : independent (independent A B) C ≅ independent A (independent B C) :=
  reindexIso (assocAddr _ _ _) (fun j => by
    obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩ := (leftCode A.base.n B.base.n C.base.n).surjective j
    change (independent (independent A B) C).base.val (finProdFinEquiv (finProdFinEquiv (x,y),z)) =
      (independent A (independent B C)).base.val (assocAddr A.base.n B.base.n C.base.n (finProdFinEquiv (finProdFinEquiv (x,y),z)))
    rw [assocAddr_apply,independent_weight,independent_weight,independent_weight,independent_weight,mul_assoc])

@[simp] theorem assoc_coord (A B C : Scope S) (x : Fin A.base.n) (y : Fin B.base.n) (z : Fin C.base.n) :
    (independentAssociator A B C).hom.native.addr (finProdFinEquiv (finProdFinEquiv (x,y),z)) = finProdFinEquiv (x,finProdFinEquiv (y,z)) :=
  assocAddr_apply x y z

def swapAddr (n m : Nat) : Fin (n*m) ≃ Fin (m*n) := finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)

@[simp] theorem swapAddr_apply {n m} (x : Fin n) (y : Fin m) :
    swapAddr n m (finProdFinEquiv (x,y)) = finProdFinEquiv (y,x) := by simp [swapAddr]

/-- The symmetry swaps the two positions in the ordered product, retaining both coefficients. -/
def independentSymmetry (A B : Scope S) : independent A B ≅ independent B A :=
  reindexIso (swapAddr _ _) (fun j => by
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [swapAddr_apply,independent_weight,independent_weight,mul_comm])

@[simp] theorem symmetry_coord (A B : Scope S) (x : Fin A.base.n) (y : Fin B.base.n) :
    (independentSymmetry A B).hom.native.addr (finProdFinEquiv (x,y)) = finProdFinEquiv (y,x) := swapAddr_apply x y

local notation "𝕌" => (AugHom.unit (S := push S) (1 : S))

/-- The left occurrence unitor removes the unique coordinate of the native terminal unit. -/
def independentLeftUnitor (A : Scope S) : independent 𝕌 A ≅ A :=
  reindexIso (finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin A.base.n) (Fin 1))) (fun j => by
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [independent_weight]
    change 1 * A.base.val y = A.base.val ((Equiv.uniqueProd (Fin A.base.n) (Fin 1)) (finProdFinEquiv.symm (finProdFinEquiv (x,y))))
    rw [Equiv.symm_apply_apply,one_mul]
    rfl)

/-- The right occurrence unitor removes the unique coordinate of the native terminal unit. -/
def independentRightUnitor (A : Scope S) : independent A 𝕌 ≅ A :=
  reindexIso (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin A.base.n) (Fin 1))) (fun j => by
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [independent_weight]
    change A.base.val x * 1 = A.base.val ((Equiv.prodUnique (Fin A.base.n) (Fin 1)) (finProdFinEquiv.symm (finProdFinEquiv (x,y))))
    rw [Equiv.symm_apply_apply,mul_one]
    rfl)

@[simp] theorem leftUnitor_coord (A : Scope S) (e : Fin 1) (x : Fin A.base.n) :
    (independentLeftUnitor A).hom.native.addr (finProdFinEquiv (e,x)) = x := by
  change (finProdFinEquiv.symm (finProdFinEquiv (e,x))).2 = x
  rw [Equiv.symm_apply_apply]

@[simp] theorem rightUnitor_coord (A : Scope S) (x : Fin A.base.n) (e : Fin 1) :
    (independentRightUnitor A).hom.native.addr (finProdFinEquiv (x,e)) = x := by
  change (finProdFinEquiv.symm (finProdFinEquiv (x,e))).1 = x
  rw [Equiv.symm_apply_apply]

end
end ContextualComposition.RetainedScope.Scalar
