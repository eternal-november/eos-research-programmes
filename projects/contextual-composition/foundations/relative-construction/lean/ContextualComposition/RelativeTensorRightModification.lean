module
public import ContextualComposition.RelativeTensorEvaluateRightModule
public import ContextualComposition.RelativeTensorSectionModification
public import ContextualComposition.RelativeTensorMixedPureRightAction

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 550000
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- Chosen crossing and right-absorption comparisons compatible with the internal middle actions. -/
structure RightUnitChoices where
  contact : ∀ i d, rightContactDomain.{v,u} M N jM s i d ≅ rightContactCodomain.{v,u} M N jM i d
  first : ∀ a i, rightNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _
  second : ∀ i d, rightNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _
  laws : ∀ a d, RightAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) (fun i => contact i d) (first a) (fun i => second i d)

variable (data : RightUnitChoices.{v,u} M N jM jN s m n)

/-- The previously proved fibre comparison, transported along the verified right-unitor evaluation component. -/
noncomputable def rightComparisonFamily (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) :
    (((mixedPureRightStrong.{v,u} M N jM jN s m n).app d).app a).toFunctor ≅ (((evaluateRightModule.{v,u} H).app d).app a).toFunctor :=
  mixedPureRightComponentIso.{v,u} M N jM jN s m n (a := a.as.unop) (d := d.as)
    (fun i => data.contact i d.as) (data.first a.as.unop) (fun i => data.second i d.as) (data.laws a.as.unop d.as) ≪≫
    eqToIso (pureRightUnitorRow_app.{v,u} H a.as.unop d.as)

/-- Both endpoint comparison equations, tested on arbitrary payloads with identity right label. -/
def RightUnitSectionLaws : Prop :=
  SectionComparisons (F := middleComposite H (unitModule B)) (G := H) (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => RightUnit.sectionFunctor d.as (row H a.as.unop)) (mixedPureRightStrong.{v,u} M N jM jN s m n) (evaluateRightModule.{v,u} H) (rightComparisonFamily.{v,u} M N jM jN s m n data)

theorem rightUnitSection_isEquivalence (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) :
    (RightUnit.sectionFunctor d.as (row H a.as.unop)).IsEquivalence := pureRightSection_isEquivalence _ _

/-- The two section equations assemble the chosen comparison into an invertible modification. -/
noncomputable def rightUnitModification (h : RightUnitSectionLaws.{v,u} M N jM jN s m n data) : (mixedPureRightStrong.{v,u} M N jM jN s m n) ≅ (evaluateRightModule.{v,u} H) := by
  let : ∀ (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ), (RightUnit.sectionFunctor d.as (row H a.as.unop)).IsEquivalence := rightUnitSection_isEquivalence.{v,u} M N
  unfold RightUnitSectionLaws at h
  exact sectionModification (F := middleComposite H (unitModule B)) (G := H) (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => RightUnit.sectionFunctor d.as (row H a.as.unop)) (mixedPureRightStrong.{v,u} M N jM jN s m n) (evaluateRightModule.{v,u} H) (rightComparisonFamily.{v,u} M N jM jN s m n data) h

/-- Exactly the two restricted equations are necessary and sufficient for a modification with the prescribed complete fibre comparisons. -/
theorem rightUnitModification_iff :
    RightUnitSectionLaws.{v,u} M N jM jN s m n data ↔ ∃ η : (mixedPureRightStrong.{v,u} M N jM jN s m n) ≅ (evaluateRightModule.{v,u} H), ∀ d a,
      (η.hom.as.app d).as.app a = (rightComparisonFamily.{v,u} M N jM jN s m n data d a).hom.toCatHom₂ := by
  let : ∀ (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ), (RightUnit.sectionFunctor d.as (row H a.as.unop)).IsEquivalence := rightUnitSection_isEquivalence.{v,u} M N
  exact sectionModification_iff (F := middleComposite H (unitModule B)) (G := H) (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => RightUnit.sectionFunctor d.as (row H a.as.unop)) (mixedPureRightStrong.{v,u} M N jM jN s m n) (evaluateRightModule.{v,u} H) (rightComparisonFamily.{v,u} M N jM jN s m n data)

end ContextualComposition.RelativeTensor.Iterated
