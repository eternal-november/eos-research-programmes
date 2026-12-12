module
public import ContextualComposition.RetainedScopeScalarMonoidal
public import ContextualComposition.RetainedScopeNecessity

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush CategoryTheory MonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
variable {S : Type u} [CommSemiring S]
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

private theorem unitLeftInv (L : Scope S) (x : Fin L.base.n) :
    (independentLeftUnitor L).inv.native.addr x = finProdFinEquiv ((0 : Fin 1),x) := rfl
private theorem unitRightInv (L : Scope S) (x : Fin L.base.n) :
    (independentRightUnitor L).inv.native.addr x = finProdFinEquiv (x,(0 : Fin 1)) := rfl

variable (L : Scope S) (d : AugHom (push S) L (independent L L)) (hd : d.native.addr = diagonalAddr L.base.n)

/-- The two counit equations and coassociativity for the given actual diagonal arrow on the original scalar scope. -/
@[instance_reducible] def diagonalComonoid : ComonObj L where
  counit := AugHom.terminate L
  comul := d
  counit_comul := by
    apply aug_ext
    intro r
    change (independentMap (AugHom.terminate L) (AugHom.ident L)).native.addr (d.native.addr r) = (independentLeftUnitor L).inv.native.addr r
    rw [congrFun hd r]
    change (independentMap (AugHom.terminate L) (AugHom.ident L)).native.addr (finProdFinEquiv (r,r)) = _
    rw [independentMap_addr,ident_addr,unitLeftInv]
    exact congrArg (fun i : Fin 1 => finProdFinEquiv (i,r)) (Subsingleton.elim _ _)
  comul_counit := by
    apply aug_ext
    intro r
    change (independentMap (AugHom.ident L) (AugHom.terminate L)).native.addr (d.native.addr r) = (independentRightUnitor L).inv.native.addr r
    rw [congrFun hd r]
    change (independentMap (AugHom.ident L) (AugHom.terminate L)).native.addr (finProdFinEquiv (r,r)) = _
    rw [independentMap_addr,ident_addr,unitRightInv]
    exact congrArg (fun i : Fin 1 => finProdFinEquiv (r,i)) (Subsingleton.elim _ _)
  comul_assoc := by
    apply aug_ext
    intro r
    change (independentMap (AugHom.ident L) d).native.addr (d.native.addr r) =
      (independentAssociator L L L).hom.native.addr ((independentMap d (AugHom.ident L)).native.addr (d.native.addr r))
    rw [congrFun hd r]
    change (independentMap (AugHom.ident L) d).native.addr (finProdFinEquiv (r,r)) =
      (independentAssociator L L L).hom.native.addr ((independentMap d (AugHom.ident L)).native.addr (finProdFinEquiv (r,r)))
    rw [independentMap_addr (AugHom.ident L) d,independentMap_addr d (AugHom.ident L),ident_addr,congrFun hd r]
    exact (assoc_coord L L L r r r).symm

theorem diagonalComonoid_comm :
    let := diagonalComonoid L d hd
    IsCommComonObj L := by
  let := diagonalComonoid L d hd
  constructor
  apply aug_ext
  intro r
  change (independentSymmetry L L).hom.native.addr (d.native.addr r) = d.native.addr r
  rw [congrFun hd r]
  exact symmetry_coord L L r r

/-- The two native counit equations force the carrier function of every comultiplication on this scope. -/
theorem comonoid_addr (c : ComonObj L) : c.comul.native.addr = diagonalAddr L.base.n := by
  funext x
  obtain ⟨⟨a,b⟩,h⟩ := (finProdFinEquiv : Fin L.base.n × Fin L.base.n ≃ _).surjective (c.comul.native.addr x)
  have left := congrArg (fun f : AugHom (push S) L (independent (AugHom.unit (1 : S)) L) => (finProdFinEquiv.symm (f.native.addr x)).2) c.counit_comul
  have right := congrArg (fun f : AugHom (push S) L (independent L (AugHom.unit (1 : S))) => (finProdFinEquiv.symm (f.native.addr x)).1) c.comul_counit
  change (finProdFinEquiv.symm ((independentMap c.counit (AugHom.ident L)).native.addr (c.comul.native.addr x))).2 =
    (finProdFinEquiv.symm ((independentLeftUnitor L).inv.native.addr x)).2 at left
  change (finProdFinEquiv.symm ((independentMap (AugHom.ident L) c.counit).native.addr (c.comul.native.addr x))).1 =
    (finProdFinEquiv.symm ((independentRightUnitor L).inv.native.addr x)).1 at right
  rw [← h,independentMap_addr c.counit (AugHom.ident L),ident_addr,unitLeftInv,Equiv.symm_apply_apply] at left
  change b = (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 1),x))).2 at left
  rw [Equiv.symm_apply_apply] at left
  rw [← h,independentMap_addr (AugHom.ident L) c.counit,ident_addr,unitRightInv,Equiv.symm_apply_apply] at right
  change a = (finProdFinEquiv.symm (finProdFinEquiv (x,(0 : Fin 1)))).1 at right
  rw [Equiv.symm_apply_apply] at right
  exact h.symm.trans (congrArg finProdFinEquiv (Prod.ext right left))

end
end ContextualComposition.RetainedScope.Scalar
