module
public import ContextualComposition.RetainedScopeScalarIntegration
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush
open scoped BigOperators
noncomputable section
universe u
variable {S : Type u} [CommSemiring S]
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- In the discrete scalar category, equality on the original raw addresses determines the entire augmented arrow. -/
theorem aug_ext {A B : Scope S} {f g : AugHom (push S) A B} (h : ∀ i, f.native.addr i = g.native.addr i) : f = g :=
  AugHom.ext (native_ext (funext h))

/-- The scalar scopes inherit composition and identities from the original augmented category. -/
instance scopeCategory : CategoryTheory.Category (Scope S) where
  Hom := AugHom (push S)
  id := AugHom.ident
  comp := AugHom.comp
  id_comp := AugHom.ident_comp
  comp_id := AugHom.comp_ident
  assoc := AugHom.comp_assoc

open CategoryTheory

def total (A : Scope S) (t : Fin A.base.n → S) : S := ∑ i, A.base.val i * t i

theorem total_map {A B : Scope S} (f : AugHom (push S) A B) (t : Fin B.base.n → S) :
    total A (fun i => t (f.native.addr i)) = total B t := by
  classical
  unfold total
  calc
    _ = ∑ i : Fin A.base.n, ∑ j : Fin B.base.n, if f.native.addr i = j then A.base.val i * t j else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have cell := (f.native.cell j).down
      change fibreSum S f.native.addr A.base.val j = B.base.val j at cell
      rw [← cell]
      simp only [fibreSum, Finset.sum_mul, ite_mul, zero_mul]

def mapOfTotal {A B : Scope S} (f : Fin A.base.n → Fin B.base.n)
    (h : ∀ t, total A (fun i => t (f i)) = total B t) : AugHom (push S) A B :=
  nativeMap f (fun j => by
    have eq := h (fun k => if k = j then 1 else 0)
    simpa [total,fibreSum,mul_ite] using eq)

theorem total_product (A B : Scope S) (t : Fin (independent A B).base.n → S) :
    total (independent A B) t = total A (fun x => total B (fun y => t (finProdFinEquiv (x,y)))) := by
  unfold total
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type,Equiv.symm_apply_apply,Finset.mul_sum,mul_assoc]

theorem total_integrate (L : Scope S) (P : Fin L.base.n → Scope S) (t : Fin (integrateScope L P).base.n → S) :
    total (integrateScope L P) t = total L (fun r => total (P r) (fun x => t (number L P ⟨r,x⟩))) := by
  unfold total
  rw [← Equiv.sum_comp (number L P), Fintype.sum_sigma]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  exact (congrArg (· * t (number L P ⟨r,x⟩)) (integrate_weight L P r x)).trans (mul_assoc _ _ _)

/-- Independent action on arbitrary augmented arrows, including maps that identify raw addresses. -/
def independentMap {A A' B B' : Scope S} (f : AugHom (push S) A A') (g : AugHom (push S) B B') :
    AugHom (push S) (independent A B) (independent A' B') := by
  let e := (finProdFinEquiv : Fin A.base.n × Fin B.base.n ≃ _)
  let addr := fun k => finProdFinEquiv (f.native.addr (e.symm k).1, g.native.addr (e.symm k).2)
  apply mapOfTotal addr
  intro t
  rw [total_product,total_product]
  simp only [addr,e,Equiv.symm_apply_apply]
  let k := fun x : Fin A'.base.n => total B' (fun y => t (finProdFinEquiv (x,y)))
  calc
    _ = total A (fun x => k (f.native.addr x)) :=
      congrArg (total A) (funext fun x => total_map g (fun y => t (finProdFinEquiv (f.native.addr x,y))))
    _ = _ := total_map f k

@[simp] theorem independentMap_addr {A A' B B' : Scope S} (f : AugHom (push S) A A') (g : AugHom (push S) B B') (x : Fin A.base.n) (y : Fin B.base.n) :
    (independentMap f g).native.addr (finProdFinEquiv (x,y)) = finProdFinEquiv (f.native.addr x,g.native.addr y) := by
  change finProdFinEquiv (f.native.addr (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1, g.native.addr (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2) = _
  rw [Equiv.symm_apply_apply]

def branchMap (L : Scope S) {P Q : Fin L.base.n → Scope S} (f : ∀ r, AugHom (push S) (P r) (Q r)) (z : Branch L P) : Branch L Q := ⟨z.1,(f z.1).native.addr z.2⟩

/-- Fixed-scope integration of a pointwise family of original scalar arrows. -/
def integrateMap (L : Scope S) {P Q : Fin L.base.n → Scope S} (f : ∀ r, AugHom (push S) (P r) (Q r)) :
    AugHom (push S) (integrateScope L P) (integrateScope L Q) := by
  let addr := fun k => number L Q (branchMap L f ((number L P).symm k))
  apply mapOfTotal addr
  intro t
  rw [total_integrate,total_integrate]
  have coord (r : Fin L.base.n) (x : Fin (P r).base.n) : addr (number L P ⟨r,x⟩) = number L Q ⟨r,(f r).native.addr x⟩ :=
    congrArg (fun z => number L Q (branchMap L f z)) ((number L P).symm_apply_apply ⟨r,x⟩)
  simp only [coord]
  apply congrArg (total L)
  funext r
  exact total_map (f r) (fun y => t (number L Q ⟨r,y⟩))

@[simp] theorem integrateMap_addr (L : Scope S) {P Q : Fin L.base.n → Scope S} (f : ∀ r, AugHom (push S) (P r) (Q r)) (r : Fin L.base.n) (x : Fin (P r).base.n) :
    (integrateMap L f).native.addr (number L P ⟨r,x⟩) = number L Q ⟨r,(f r).native.addr x⟩ := by
  exact congrArg (fun z => number L Q (branchMap L f z)) ((number L P).symm_apply_apply ⟨r,x⟩)

@[simp] theorem ident_addr (A : Scope S) (x : Fin A.base.n) : (AugHom.ident A).native.addr x = x := rfl

@[simp] theorem comp_addr {A B C : Scope S} (f : AugHom (push S) A B) (g : AugHom (push S) B C) (x : Fin A.base.n) :
    (f.comp g).native.addr x = g.native.addr (f.native.addr x) := rfl

theorem independentMap_id (A B : Scope S) : independentMap (AugHom.ident A) (AugHom.ident B) = AugHom.ident (independent A B) := by
  apply aug_ext
  intro i
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp

theorem independentMap_comp {A B C U V W : Scope S} (f : AugHom (push S) A B) (g : AugHom (push S) B C)
    (h : AugHom (push S) U V) (i : AugHom (push S) V W) :
    independentMap (f.comp g) (h.comp i) = (independentMap f h).comp (independentMap g i) := by
  apply aug_ext
  intro j
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp

theorem integrateMap_id (L : Scope S) (P : Fin L.base.n → Scope S) :
    integrateMap L (fun r => AugHom.ident (P r)) = AugHom.ident (integrateScope L P) := by
  apply aug_ext
  intro i
  obtain ⟨⟨r,x⟩,rfl⟩ := (number L P).surjective i
  simp

theorem integrateMap_comp (L : Scope S) {P Q R : Fin L.base.n → Scope S} (f : ∀ r, AugHom (push S) (P r) (Q r))
    (g : ∀ r, AugHom (push S) (Q r) (R r)) :
    integrateMap L (fun r => (f r).comp (g r)) = (integrateMap L f).comp (integrateMap L g) := by
  apply aug_ext
  intro i
  obtain ⟨⟨r,x⟩,rfl⟩ := (number L P).surjective i
  simp

@[simp] theorem splitConditional_coord (L : Scope S) (d : AugHom (push S) L (independent L L))
    (hd : d.native.addr = diagonalAddr L.base.n) (P Q : Fin L.base.n → Scope S) (r : Fin L.base.n) (x : Fin (P r).base.n) (y : Fin (Q r).base.n) :
    (splitConditional L d hd P Q).native.addr (number L (pointwiseScope P Q) ⟨r,finProdFinEquiv (x,y)⟩) =
      finProdFinEquiv (number L P ⟨r,x⟩,number L Q ⟨r,y⟩) := split_addr L P Q r x y

/-- Naturality of the prescribed split in arbitrary, possibly non-injective conditional augmented arrows. -/
theorem splitConditional_naturality (L : Scope S) (d : AugHom (push S) L (independent L L))
    (hd : d.native.addr = diagonalAddr L.base.n) {P P' Q Q' : Fin L.base.n → Scope S}
    (f : ∀ r, AugHom (push S) (P r) (P' r)) (g : ∀ r, AugHom (push S) (Q r) (Q' r)) :
    (integrateMap L (P := pointwiseScope P Q) (Q := pointwiseScope P' Q') (fun r => independentMap (f r) (g r))).comp
        (splitConditional L d hd P' Q') =
      (splitConditional L d hd P Q).comp (independentMap (integrateMap L f) (integrateMap L g)) := by
  apply aug_ext
  intro i
  obtain ⟨r,x,y,rfl⟩ := address_cases L P Q i
  simp only [comp_addr,integrateMap_addr,independentMap_addr,splitConditional_coord]
  rw [independentMap_addr (integrateMap L f) (integrateMap L g),integrateMap_addr,integrateMap_addr]

end
end ContextualComposition.RetainedScope.Scalar
