module
public import ContextualComposition.RetainedScopeScalarComonoid
public import Mathlib.CategoryTheory.Pi.Monoidal

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar
open ContextualComposition.NativeFinitePush CategoryTheory MonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
variable {S : Type u} [CommSemiring S]
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Fixed-scope scalar integration on the original augmented arrows at every branch. -/
def integrationFunctor (L : Scope S) : (Fin L.base.n → Scope S) ⥤ Scope S where
  obj P := integrateScope L P
  map f := integrateMap L f
  map_id P := integrateMap_id L P
  map_comp f g := integrateMap_comp L f g

local notation "𝕌" => (AugHom.unit (S := push S) (1 : S))

/-- The integrated constant unit family is the original scope on its entire finite carrier. -/
def integrationUnitIso (L : Scope S) : (integrationFunctor L).obj (𝟙_ (Fin L.base.n → Scope S)) ≅ L := by
  let P := fun _ : Fin L.base.n => 𝕌
  let e : Branch L P ≃ Fin L.base.n := Equiv.sigmaUnique (Fin L.base.n) (fun _ => Fin 1)
  apply reindexIso ((number L P).symm.trans e)
  intro k
  obtain ⟨⟨r,x⟩,rfl⟩ := (number L P).surjective k
  change (integrateScope L P).base.val (number L P ⟨r,x⟩) = L.base.val (e ((number L P).symm (number L P ⟨r,x⟩)))
  rw [integrate_weight,Equiv.symm_apply_apply]
  exact mul_one _

theorem integrationUnitIso_addr (L : Scope S) (r : Fin L.base.n) (i : Fin 1) :
    (integrationUnitIso L).hom.native.addr (number L (fun _ => 𝕌) ⟨r,i⟩) = r := by
  change ((number L (fun _ => 𝕌)).symm (number L (fun _ => 𝕌) ⟨r,i⟩)).1 = r
  rw [Equiv.symm_apply_apply]

private theorem invertUnit {C : Type*} [Category* C] {A B D : C} (i : A ≅ D) (j : B ≅ D) (u : A ⟶ B)
    (h : u ≫ j.hom = i.hom) : j.inv = i.inv ≫ u := by
  apply (cancel_mono j.hom).mp
  rw [j.inv_hom_id,Category.assoc,h,i.inv_hom_id]

variable (L : Scope S) (d : AugHom (push S) L (independent L L)) (hd : d.native.addr = diagonalAddr L.base.n)

/-- The computed split and the original terminal augmentation form an oplax monoidal structure. -/
@[instance_reducible] def splitOplax : (integrationFunctor L).OplaxMonoidal where
  η := splitCounit L
  δ := splitConditional L d hd
  δ_natural_left {P Q} f R := by
    have h := (splitConditional_naturality L d hd f (fun i => AugHom.ident (R i))).symm
    rw [integrateMap_id] at h
    exact h
  δ_natural_right := by
    intro Q R P g
    have h := (splitConditional_naturality L d hd (fun i => AugHom.ident (P i)) g).symm
    rw [integrateMap_id] at h
    exact h
  oplax_associativity P Q R := by
    have h := splitConditional_coassoc L d hd P Q R
    rw [AugHom.comp_assoc,AugHom.comp_assoc] at h
    exact h
  oplax_left_unitality P := by
    let F := integrationFunctor L
    let u := (splitConditional L d hd (fun _ => 𝕌) P).comp (independentMap (splitCounit L) (AugHom.ident (integrateScope L P)))
    have h := invertUnit (F.mapIso (λ_ P)) (independentLeftUnitor (integrateScope L P)) u (splitConditional_left_counit L d hd P)
    exact h
  oplax_right_unitality P := by
    let F := integrationFunctor L
    let u := (splitConditional L d hd P (fun _ => 𝕌)).comp (independentMap (AugHom.ident (integrateScope L P)) (splitCounit L))
    have h := invertUnit (F.mapIso (ρ_ P)) (independentRightUnitor (integrateScope L P)) u (splitConditional_right_counit L d hd P)
    exact h

theorem splitOplax_braided :
    letI := splitOplax L d hd
    PreservesOplaxBraiding (integrationFunctor L) := by
  intro P Q
  exact (splitConditional_symmetry L d hd P Q).symm

/-- The actual choice of symmetric colax splitting on scalar integration with its prescribed raw binary carriers. -/
structure ColaxSplit (L : Scope S) where
  oplax : (integrationFunctor L).OplaxMonoidal
  braided : letI := oplax; PreservesOplaxBraiding (integrationFunctor L)
  carrier : ∀ P Q, (oplax.δ P Q).native.addr = splitAddr L P Q

/-- Construction from a native diagonal, with the full mathlib oplax structure. -/
def colaxOfDiagonal : ColaxSplit L where
  oplax := splitOplax L d hd
  braided := splitOplax_braided L d hd
  carrier := splitConditional_addr L d hd

/-- Read the native cocommutative comonoid from any actual symmetric oplax structure by evaluating at the unit family. -/
def comonoidOfColax (d : ColaxSplit L) : Σ' c : ComonObj L, @IsCommComonObj _ _ _ _ L c := by
  letI := d.oplax
  exact necessary (integrationFunctor L) (integrationUnitIso L) d.braided

/-- The exact scalar instance of the source existence criterion, with the specified carrier on both sides. -/
theorem colax_iff_comonoid :
    Nonempty (ColaxSplit L) ↔ ∃ c : ComonObj L, @IsCommComonObj _ _ _ _ L c ∧ c.comul.native.addr = diagonalAddr L.base.n := by
  constructor
  · rintro ⟨k⟩
    let pair := comonoidOfColax L k
    exact ⟨pair.1,pair.2,comonoid_addr L pair.1⟩
  · rintro ⟨c,_,h⟩
    exact ⟨colaxOfDiagonal L c.comul h⟩

/-- A compatible colax splitting exists exactly for idempotent scalar weights with pairwise zero products on the original carrier. -/
theorem colax_iff_weights :
    Nonempty (ColaxSplit L) ↔ (∀ i, L.base.val i = L.base.val i * L.base.val i) ∧
      (∀ i j, i ≠ j → (0 : S) = L.base.val i * L.base.val j) := by
  constructor
  · intro h
    obtain ⟨c,_,h⟩ := (colax_iff_comonoid L).mp h
    exact (diagonal_native_iff L).mp ⟨c.comul,h⟩
  · intro h
    obtain ⟨d,hd⟩ := (diagonal_native_iff L).mpr h
    exact ⟨colaxOfDiagonal L d hd⟩

theorem colax_iff_diagonal :
    Nonempty (ColaxSplit L) ↔ ∃ d : AugHom (push S) L (independent L L), d.native.addr = diagonalAddr L.base.n :=
  (colax_iff_weights L).trans (diagonal_native_iff L).symm

/-- The fair-bit obstruction applies to every coherent colax structure with the specified raw carriers. -/
theorem fairBit_no_colax (K : Type u) [Field K] [CharZero K] : ¬ Nonempty (ColaxSplit (fairBit K)) :=
  fun h => fairBit_no_diagonal K ((colax_iff_diagonal (fairBit K)).mp h)

end
end ContextualComposition.RetainedScope.Scalar
