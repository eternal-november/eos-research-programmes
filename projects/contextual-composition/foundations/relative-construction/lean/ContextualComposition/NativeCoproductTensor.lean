module
public import ContextualComposition.StandardNativePush
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

@[expose] public section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Canonical left coprojection for the given monoidal tensor and initial unit. -/
def inl (z : IsInitial (𝟙_ C)) (A B : C) : A ⟶ A ⊗ B := (ρ_ A).inv ≫ A ◁ z.to B

/-- Canonical right coprojection for the given monoidal tensor and initial unit. -/
def inr (z : IsInitial (𝟙_ C)) (A B : C) : B ⟶ A ⊗ B := (λ_ B).inv ≫ z.to A ▷ B

/-- The existing additive monoidal structure exhibits categorical finite coproducts. The legs are determined by its unitors and initial unit. -/
structure CocartesianTensor (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  initial : IsInitial (𝟙_ C)
  binary (A B : C) : IsColimit (BinaryCofan.mk (inl initial A B) (inr initial A B))

variable (c : CocartesianTensor C)

def copair {A B T : C} (f : A ⟶ T) (g : B ⟶ T) : A ⊗ B ⟶ T := (BinaryCofan.IsColimit.desc' (c.binary A B) f g).1

@[reassoc (attr := simp)] theorem inl_copair {A B T : C} (f : A ⟶ T) (g : B ⟶ T) : inl c.initial A B ≫ copair c f g = f :=
  (BinaryCofan.IsColimit.desc' (c.binary A B) f g).2.1

@[reassoc (attr := simp)] theorem inr_copair {A B T : C} (f : A ⟶ T) (g : B ⟶ T) : inr c.initial A B ≫ copair c f g = g :=
  (BinaryCofan.IsColimit.desc' (c.binary A B) f g).2.2

theorem hom_ext {A B T : C} {f g : A ⊗ B ⟶ T} (l : inl c.initial A B ≫ f = inl c.initial A B ≫ g)
    (r : inr c.initial A B ≫ f = inr c.initial A B ≫ g) : f = g := BinaryCofan.IsColimit.hom_ext (c.binary A B) l r

@[instance_reducible] private def dual : CartesianMonoidalCategory Cᵒᵖ where
  toMonoidalCategory := monoidalCategoryOp
  isTerminalTensorUnit := c.initial.op
  fst A B := (inl c.initial A.unop B.unop).op
  snd A B := (inr c.initial A.unop B.unop).op
  fst_def A B := by
    apply Quiver.Hom.unop_inj
    change (ρ_ A.unop).inv ≫ A.unop ◁ c.initial.to B.unop = (ρ_ A.unop).inv ≫ A.unop ◁ _
    rw [c.initial.hom_ext (c.initial.to B.unop) ((c.initial.op.from B).unop)]
  snd_def A B := by
    apply Quiver.Hom.unop_inj
    change (λ_ B.unop).inv ≫ c.initial.to A.unop ▷ B.unop = (λ_ B.unop).inv ≫ _ ▷ B.unop
    rw [c.initial.hom_ext (c.initial.to A.unop) ((c.initial.op.from A).unop)]
  tensorProductIsBinaryProduct A B := BinaryFan.IsLimit.mk _ (fun f g => (copair c f.unop g.unop).op)
    (fun f g => Quiver.Hom.unop_inj (inl_copair c f.unop g.unop))
    (fun f g => Quiver.Hom.unop_inj (inr_copair c f.unop g.unop))
    (by
      intro T f g m hl hr
      apply Quiver.Hom.unop_inj
      apply hom_ext c
      · exact (congrArg Quiver.Hom.unop hl).trans (inl_copair c f.unop g.unop).symm
      · exact (congrArg Quiver.Hom.unop hr).trans (inr_copair c f.unop g.unop).symm)

section
private theorem op_copair {A B T : C} (f : A ⟶ T) (g : B ⟶ T) :
    letI := dual c
    (copair c f g).op = CartesianMonoidalCategory.lift f.op g.op := by
  let := dual c
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    exact Quiver.Hom.unop_inj (inl_copair c f g)
  · rw [CartesianMonoidalCategory.lift_snd]
    exact Quiver.Hom.unop_inj (inr_copair c f g)

theorem tensor_copair {A B A' B' T : C} (f : A ⟶ A') (g : B ⟶ B') (p : A' ⟶ T) (q : B' ⟶ T) :
    (f ⊗ₘ g) ≫ copair c p q = copair c (f ≫ p) (g ≫ q) := by
  let := dual c
  apply Quiver.Hom.op_inj
  change (copair c p q).op ≫ (f.op ⊗ₘ g.op) = (copair c (f ≫ p) (g ≫ q)).op
  rw [op_copair,op_copair]
  exact CartesianMonoidalCategory.lift_map p.op q.op f.op g.op

theorem assoc_copair {A B D T : C} (f : A ⟶ T) (g : B ⟶ T) (h : D ⟶ T) :
    (α_ A B D).inv ≫ copair c (copair c f g) h = copair c f (copair c g h) := by
  let := dual c
  apply Quiver.Hom.op_inj
  change (copair c (copair c f g) h).op ≫ (α_ (op A) (op B) (op D)).hom = (copair c f (copair c g h)).op
  simp only [op_copair,CartesianMonoidalCategory.lift_lift_associator_hom]

theorem unassoc_copair {A B D T : C} (f : A ⟶ T) (g : B ⟶ T) (h : D ⟶ T) :
    (α_ A B D).hom ≫ copair c f (copair c g h) = copair c (copair c f g) h := by
  rw [← assoc_copair c f g h,Iso.hom_inv_id_assoc]

theorem swap_copair [BraidedCategory C] {A B T : C} (f : A ⟶ T) (g : B ⟶ T) :
    (β_ A B).hom ≫ copair c g f = copair c f g := by
  let := dual c
  apply Quiver.Hom.op_inj
  change (copair c g f).op ≫ (β_ (op B) (op A)).hom = (copair c f g).op
  simp only [op_copair,CartesianMonoidalCategory.lift_braiding_hom]
end

theorem leftUnit_copair {T A : C} (f : A ⟶ T) :
    (λ_ A).inv ≫ copair c (c.initial.to T) f = f := by
  have h : inr c.initial (𝟙_ C) A = (λ_ A).inv := by
    unfold inr
    rw [c.initial.hom_ext (c.initial.to (𝟙_ C)) (𝟙 _)]
    simp
  exact h ▸ inr_copair c (c.initial.to T) f

theorem rightUnit_copair {T A : C} (f : A ⟶ T) :
    (ρ_ A).inv ≫ copair c f (c.initial.to T) = f := by
  have h : inl c.initial A (𝟙_ C) = (ρ_ A).inv := by
    unfold inl
    rw [c.initial.hom_ext (c.initial.to (𝟙_ C)) (𝟙 _)]
    simp
  exact h ▸ inl_copair c f (c.initial.to T)

theorem copair_post {A B T Z : C} (f : A ⟶ T) (g : B ⟶ T) (h : T ⟶ Z) :
    copair c f g ≫ h = copair c (f ≫ h) (g ≫ h) := by apply hom_ext c <;> simp

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
