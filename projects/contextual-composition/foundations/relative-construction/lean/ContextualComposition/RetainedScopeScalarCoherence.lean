module
public import ContextualComposition.RetainedScopeScalarReindex

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush CategoryTheory
noncomputable section
universe u
variable {S : Type u} [CommSemiring S] (L : Scope S) (d : AugHom (push S) L (independent L L))
variable (hd : d.native.addr = diagonalAddr L.base.n)
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- The two three-fold split maps agree as augmented arrows after reindexing nested pairs on source and target. -/
theorem splitConditional_coassoc (P Q R : Fin L.base.n → Scope S) :
    ((splitConditional L d hd (pointwiseScope P Q) R).comp
      (independentMap (splitConditional L d hd P Q) (AugHom.ident (integrateScope L R)))).comp
        (independentAssociator (integrateScope L P) (integrateScope L Q) (integrateScope L R)).hom =
    ((integrateMap L (P := pointwiseScope (pointwiseScope P Q) R) (Q := pointwiseScope P (pointwiseScope Q R))
      (fun r => (independentAssociator (P r) (Q r) (R r)).hom)).comp
        (splitConditional L d hd P (pointwiseScope Q R))).comp
          (independentMap (AugHom.ident (integrateScope L P)) (splitConditional L d hd Q R)) := by
  apply aug_ext
  intro k
  obtain ⟨r,xy,z,rfl⟩ := address_cases L (pointwiseScope P Q) R k
  obtain ⟨⟨x,y⟩,rfl⟩ := (finProdFinEquiv : Fin (P r).base.n × Fin (Q r).base.n ≃ _).surjective xy
  simp only [comp_addr,integrateMap_addr]
  rw [splitConditional_coord L d hd (pointwiseScope P Q) R r (finProdFinEquiv (x,y)) z,
      independentMap_addr (splitConditional L d hd P Q) (AugHom.ident (integrateScope L R)),
      splitConditional_coord L d hd P Q r x y,ident_addr,
      assoc_coord (integrateScope L P) (integrateScope L Q) (integrateScope L R),
      assoc_coord (P r) (Q r) (R r),splitConditional_coord L d hd P (pointwiseScope Q R) r x (finProdFinEquiv (y,z)),
      independentMap_addr (AugHom.ident (integrateScope L P)) (splitConditional L d hd Q R),
      ident_addr,splitConditional_coord L d hd Q R r y z]

local notation "𝕌" => (AugHom.unit (S := push S) (1 : S))

/-- The native discharge of the integrated constant unit family is the colax unit arrow. -/
abbrev splitCounit := AugHom.terminate (integrateScope L (fun _ => 𝕌))

/-- After splitting off a left unit occurrence and discharging it, the original conditional argument survives. -/
theorem splitConditional_left_counit (P : Fin L.base.n → Scope S) :
    ((splitConditional L d hd (fun _ => 𝕌) P).comp
      (independentMap (splitCounit L) (AugHom.ident (integrateScope L P)))).comp (independentLeftUnitor (integrateScope L P)).hom =
      integrateMap L (P := pointwiseScope (fun _ => 𝕌) P) (Q := P) (fun r => (independentLeftUnitor (P r)).hom) := by
  apply aug_ext
  intro k
  obtain ⟨r,e,x,rfl⟩ := address_cases L (fun _ => 𝕌) P k
  simp only [comp_addr,splitConditional_coord,integrateMap_addr,leftUnitor_coord]
  rw [independentMap_addr (splitCounit L) (AugHom.ident (integrateScope L P)),leftUnitor_coord,ident_addr]

/-- After splitting off and discharging a right unit occurrence, the same original conditional argument survives. -/
theorem splitConditional_right_counit (P : Fin L.base.n → Scope S) :
    ((splitConditional L d hd P (fun _ => 𝕌)).comp
      (independentMap (AugHom.ident (integrateScope L P)) (splitCounit L))).comp (independentRightUnitor (integrateScope L P)).hom =
      integrateMap L (P := pointwiseScope P (fun _ => 𝕌)) (Q := P) (fun r => (independentRightUnitor (P r)).hom) := by
  apply aug_ext
  intro k
  obtain ⟨r,x,e,rfl⟩ := address_cases L P (fun _ => 𝕌) k
  simp only [comp_addr,splitConditional_coord,integrateMap_addr,rightUnitor_coord]
  rw [independentMap_addr (AugHom.ident (integrateScope L P)) (splitCounit L),rightUnitor_coord,ident_addr]

/-- Swapping separate integrals after splitting agrees with integrating the conditional swap before splitting. -/
theorem splitConditional_symmetry (P Q : Fin L.base.n → Scope S) :
    (splitConditional L d hd P Q).comp (independentSymmetry (integrateScope L P) (integrateScope L Q)).hom =
      (integrateMap L (P := pointwiseScope P Q) (Q := pointwiseScope Q P) (fun r => (independentSymmetry (P r) (Q r)).hom)).comp
        (splitConditional L d hd Q P) := by
  apply aug_ext
  intro k
  obtain ⟨r,x,y,rfl⟩ := address_cases L P Q k
  simp only [comp_addr,splitConditional_coord,integrateMap_addr,symmetry_coord]
  exact symmetry_coord (integrateScope L P) (integrateScope L Q) _ _

end
end ContextualComposition.RetainedScope.Scalar
