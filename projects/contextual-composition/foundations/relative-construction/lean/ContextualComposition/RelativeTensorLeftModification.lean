module
public import ContextualComposition.RelativeTensorSectionModification
public import ContextualComposition.RelativeTensorEvaluateLeftModule
public import ContextualComposition.RelativeTensorMixedLeftAction

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- The prescribed fibre comparisons for all endpoints, before checking their compatibility under changes of the endpoints. -/
structure LeftUnitChoices where
  contact : ∀ a i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i
  first : ∀ a i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _
  second : ∀ i d, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _
  laws : ∀ a d, LeftAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) (contact a) (first a) (fun i => second i d)

variable (data : LeftUnitChoices.{v,u} M N jM jN s m n)

noncomputable def leftComparisonFamily (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) :
    (((mixedLeftAction.{v,u} M N jM jN s m n).app d).app a).toFunctor ≅ (((evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H).app d).app a).toFunctor :=
  mixedLeftActionIso.{v,u} M N jM jN s m n (a := a.as.unop) (d := d.as)
    (data.contact a.as.unop) (data.first a.as.unop) (fun i => data.second i d.as) (data.laws a.as.unop d.as)

/-- The endpoint equations tested only on objects labelled by the identity pure arrow. -/
def LeftUnitSectionLaws : Prop :=
  SectionComparisons (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => pureLeftSection a.as.unop ((middleComposite M N).obj d)) (mixedLeftAction.{v,u} M N jM jN s m n) (evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H)
    (leftComparisonFamily.{v,u} M N jM jN s m n data)

theorem leftUnitSection_isEquivalence (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) :
    (pureLeftSection a.as.unop ((middleComposite M N).obj d)).IsEquivalence :=
  pureLeftSection_isEquivalence _ _

/-- The section laws suffice for an invertible modification whose components are the specified fibre comparisons. -/
noncomputable def leftUnitModification (h : LeftUnitSectionLaws.{v,u} M N jM jN s m n data) : (mixedLeftAction.{v,u} M N jM jN s m n) ≅ (evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H) := by
  let : ∀ (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ), (pureLeftSection a.as.unop ((middleComposite M N).obj d)).IsEquivalence := leftUnitSection_isEquivalence.{v,u} M N
  unfold LeftUnitSectionLaws at h
  exact sectionModification (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => pureLeftSection a.as.unop ((middleComposite M N).obj d)) (mixedLeftAction.{v,u} M N jM jN s m n) (evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H)
    (leftComparisonFamily.{v,u} M N jM jN s m n data) h

/-- Necessity and sufficiency with the choice of component isomorphisms fixed. -/
theorem leftUnitModification_iff :
    LeftUnitSectionLaws.{v,u} M N jM jN s m n data ↔
      ∃ η : (mixedLeftAction.{v,u} M N jM jN s m n) ≅ (evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H), ∀ d a, (η.hom.as.app d).as.app a =
        (leftComparisonFamily.{v,u} M N jM jN s m n data d a).hom.toCatHom₂ := by
  let : ∀ (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ), (pureLeftSection a.as.unop ((middleComposite M N).obj d)).IsEquivalence := leftUnitSection_isEquivalence.{v,u} M N
  exact sectionModification_iff (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => ((middleComposite M N).obj d).obj a)
    (fun (d : LocallyDiscrete B) (a : LocallyDiscrete Bᵒᵖ) => pureLeftSection a.as.unop ((middleComposite M N).obj d)) (mixedLeftAction.{v,u} M N jM jN s m n) (evaluateLeftModule.{max u v,u,max u v,u,max u v,max u v} H)
    (leftComparisonFamily.{v,u} M N jM jN s m n data)

end ContextualComposition.RelativeTensor.Iterated
