module
public import ContextualComposition.NativeCoefficientLimits
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

@[expose] public section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeCoefficientLimits
set_option backward.isDefEq.respectTransparency false

universe u v
variable (V : Type u) [Category.{v} V]

/-- All raw addresses of a family form a finite type, with no quotient by its coefficient values. -/
def finiteAddresses : ObjectProperty (FormalCoproduct.{0} V) := fun X => Finite X.I

abbrev Fam := (finiteAddresses V).FullSubcategory

/-- The raw address of every branch is retained, including repeated and initial coefficients. -/
def carrier : Fam V ⥤ Type := (finiteAddresses V).ι ⋙ NativeMultilimits.raw V

variable {V} {J : Type} [SmallCategory J] [FinCategory J] (D : J ⥤ Fam V)
abbrev underlying := D ⋙ (finiteAddresses V).ι

theorem finiteTuples : Finite (Tuple (underlying D)) := by
  classical
  let : ∀ j, Fintype (((underlying D).obj j).I) := fun j => @Fintype.ofFinite _ (D.obj j).property
  exact Finite.of_injective (fun z : Tuple (underlying D) => z.val) Subtype.val_injective

variable [HasFiniteLimits V]

/-- Take every compatible tuple of addresses and the actual limit of its coefficient diagram. -/
noncomputable def familyCone : Cone D where
  pt := ⟨(baseCone (underlying D)).pt, finiteTuples D⟩
  π := {
    app := fun j => ObjectProperty.homMk ((baseCone (underlying D)).π.app j)
    naturality := by
      intro i j f
      apply ObjectProperty.hom_ext
      exact (baseCone (underlying D)).π.naturality f }

/-- Both the tuple of addresses and each coefficient arrow are forced by the cone. -/
noncomputable def familyIsLimit : IsLimit (familyCone D) where
  lift s := ObjectProperty.homMk ((baseIsLimit (underlying D)).lift ((finiteAddresses V).ι.mapCone s))
  fac s i := ObjectProperty.hom_ext _ ((baseIsLimit (underlying D)).fac ((finiteAddresses V).ι.mapCone s) i)
  uniq s m hm := by
    apply ObjectProperty.hom_ext
    exact (baseIsLimit (underlying D)).uniq ((finiteAddresses V).ι.mapCone s) m.hom
      (fun i => congrArg (fun f => (finiteAddresses V).ι.map f) (hm i))

/-- The limiting family projects to the ordinary limit of its raw address sets. -/
noncomputable def carrierIsLimit : IsLimit ((carrier V).mapCone (familyCone D)) where
  lift s := TypeCat.ofHom fun x => (⟨fun j => s.π.app j x, fun f => ConcreteCategory.congr_hom (s.w f) x⟩ : Tuple (underlying D))
  fac s j := by rfl
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    exact ConcreteCategory.congr_hom (hm i) x

instance familyFiniteLimits : HasFiniteLimits (Fam V) where
  out _ _ _ := ⟨fun D => ⟨⟨familyCone D, familyIsLimit D⟩⟩⟩

instance preservesFiniteLimits : PreservesFiniteLimits (carrier V) where
  preservesFiniteLimits _ _ _ := ⟨fun {D} => preservesLimit_of_preserves_limit_cone (familyIsLimit D) (carrierIsLimit D)⟩

/-- Apply the construction to coefficient arrows over the augmentation object. -/
theorem sliceFamiliesHaveFiniteLimits (I : V) : HasFiniteLimits (Fam (Over I)) := inferInstance

theorem sliceCarrierPreservesFiniteLimits (I : V) : PreservesFiniteLimits (carrier (Over I)) := inferInstance

end ContextualComposition.FiniteCoefficientFamilies
