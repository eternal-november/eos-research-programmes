module
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_

@[expose] public section
namespace ContextualComposition.RetainedScope
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory ComonObj
universe u v w t

/-- The braid square for an oplax functor, in the direction of the native split map. -/
def PreservesOplaxBraiding {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
    {C : Type w} [Category.{t} C] [MonoidalCategory C] [BraidedCategory C]
    (F : A ⥤ C) [F.OplaxMonoidal] : Prop :=
  ∀ P Q : A, F.map (β_ P Q).hom ≫ Functor.OplaxMonoidal.δ F Q P =
    Functor.OplaxMonoidal.δ F P Q ≫ (β_ (F.obj P) (F.obj Q)).hom

section Transport
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Transport a comonoid along the actual identification between integrated unit family and scope. -/
@[instance_reducible] def transportCopy {A L : C} [ComonObj A] (e : A ≅ L) : ComonObj L :=
  letI : MonObj (Opposite.op A) := Comon.ComonToMonOpOpObjMon (Comon.mk A)
  letI : MonObj (Opposite.op L) := MonObj.ofIso e.symm.op
  Comon.MonOpOpToComonObjComon (Mon.mk (Opposite.op L))

theorem transport_copy_map {A L : C} [ComonObj A] (e : A ≅ L) :
    (transportCopy e).comul = e.inv ≫ ComonObj.comul (X := A) ≫ (e.hom ⊗ₘ e.hom) := by
  change ((e.hom.op ⊗ₘ e.hom.op) ≫ (ComonObj.comul (X := A)).op ≫ e.inv.op).unop = _
  simp [Category.assoc]

theorem transport_delete_map {A L : C} [ComonObj A] (e : A ≅ L) :
    (transportCopy e).counit = e.inv ≫ ComonObj.counit (X := A) := by
  change ((ComonObj.counit (X := A)).op ≫ e.inv.op).unop = _
  rfl

theorem transport_cocomm [BraidedCategory C] {A L : C} [ComonObj A] [IsCommComonObj A] (e : A ≅ L) :
    letI := transportCopy e
    IsCommComonObj L := by
  let := transportCopy e
  constructor
  change (transportCopy e).comul ≫ (β_ L L).hom = (transportCopy e).comul
  rw [transport_copy_map]
  simp only [Category.assoc, BraidedCategory.braiding_naturality, IsCommComonObj.comul_comm_assoc]
end Transport

section Necessity
variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
variable {C : Type w} [Category.{t} C] [MonoidalCategory C] [BraidedCategory C]
variable (F : P ⥤ C) [F.OplaxMonoidal]

/-- At the unit family the original colax structure gives a comonoid, including both counit equations. -/
@[instance_reducible] def integratedUnitCopy : ComonObj (F.obj (𝟙_ P)) :=
  letI := ComonObj.instTensorUnit P
  Functor.obj.instComonObj (𝟙_ P) F

omit [BraidedCategory P] [BraidedCategory C] in
theorem integratedUnit_comul :
    (integratedUnitCopy F).comul = F.map (λ_ (𝟙_ P)).inv ≫ Functor.OplaxMonoidal.δ F _ _ := rfl

omit [BraidedCategory P] [BraidedCategory C] in
theorem integratedUnit_counit :
    (integratedUnitCopy F).counit = Functor.OplaxMonoidal.η F := by
  change F.map (𝟙 (𝟙_ P)) ≫ Functor.OplaxMonoidal.η F = _
  simp

theorem integratedUnit_comm (h : PreservesOplaxBraiding F) :
    letI := integratedUnitCopy F
    IsCommComonObj (F.obj (𝟙_ P)) := by
  let := integratedUnitCopy F
  constructor
  change (integratedUnitCopy F).comul ≫ _ = (integratedUnitCopy F).comul
  rw [integratedUnit_comul, Category.assoc, ← h, ← F.map_comp_assoc]
  congr 2
  rw [leftUnitor_inv_braiding]
  monoidal_coherence

/-- Existence of a colax symmetric structure on the integration functor forces an actual
cocommutative comonoid on the represented scope after the unit-family isomorphism. -/
def necessary {L : C} (e : F.obj (𝟙_ P) ≅ L) (h : PreservesOplaxBraiding F) :
    Σ' c : ComonObj L, @IsCommComonObj C _ _ _ L c :=
  letI := integratedUnitCopy F
  letI := integratedUnit_comm F h
  ⟨transportCopy e, transport_cocomm e⟩

theorem necessary_comul {L : C} (e : F.obj (𝟙_ P) ≅ L) (h : PreservesOplaxBraiding F) :
    (necessary F e h).1.comul =
      e.inv ≫ (F.map (λ_ (𝟙_ P)).inv ≫ Functor.OplaxMonoidal.δ F _ _) ≫ (e.hom ⊗ₘ e.hom) := by
  let := integratedUnitCopy F
  exact transport_copy_map e

theorem necessary_counit {L : C} (e : F.obj (𝟙_ P) ≅ L) (h : PreservesOplaxBraiding F) :
    (necessary F e h).1.counit = e.inv ≫ Functor.OplaxMonoidal.η F := by
  let := integratedUnitCopy F
  exact (transport_delete_map e).trans (congrArg (e.inv ≫ ·) (integratedUnit_counit F))

end Necessity

/-- A strong carrier functor to a Cartesian category forces the represented copying map to be
the diagonal. This uses the two native counit equations, without requiring carrier faithfulness. -/
theorem forcedDiagonal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {E : Type w} [Category.{t} E] [CartesianMonoidalCategory E] (U : C ⥤ E) [U.Monoidal]
    (L : C) [ComonObj L] :
    U.map (ComonObj.comul (X := L)) ≫ Functor.OplaxMonoidal.δ U L L =
      CartesianMonoidalCategory.lift (𝟙 (U.obj L)) (𝟙 (U.obj L)) := by
  let := Functor.obj.instComonObj L U
  exact comul_eq_lift (U.obj L)

/-- In a category with terminal tensor unit, the native augmentation is forced. -/
theorem delete_unique {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (terminal : Limits.IsTerminal (𝟙_ C)) (L : C) [ComonObj L] :
    ComonObj.counit (X := L) = terminal.from L :=
  terminal.hom_ext _ _

end ContextualComposition.RetainedScope
