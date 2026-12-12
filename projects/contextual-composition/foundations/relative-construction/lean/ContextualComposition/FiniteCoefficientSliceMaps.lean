module
public import ContextualComposition.FiniteCoefficientFamilyLimits
public import ContextualComposition.NativeDependentPairFunctoriality

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)

/-- Restriction of a whole fibre arrow to its summands, with the native singleton and split equations. -/
structure Components (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  cells (A B : Family C) (f : Fin A.n → Fin B.n) :
    (∀ j, (standardPush (C:=C)).obj f A.val j ⟶ B.val j) ≃ (∀ i, A.val i ⟶ B.val (f i))
  single (A : Family C) (i : Fin A.n) : cells A A id ((standardPush (C:=C)).single A.val) i = 𝟙 _
  split {A B D : Family C} (p : Hom (standardPush (C:=C)) A B) (q : Hom (standardPush (C:=C)) B D) (i : Fin A.n) :
    cells A D (q.addr ∘ p.addr) (p.comp q).cell i = cells A B p.addr p.cell i ≫ cells B D q.addr q.cell (p.addr i)

variable (k : Components C) {I : C}

def summand {X Y : Family C} (h : Hom ℙ X Y) (i : Fin X.n) : X.val i ⟶ Y.val (h.addr i) :=
  k.cells X Y h.addr h.cell i

def assemble {X Y : Family C} (f : Fin X.n → Fin Y.n) (p : ∀ i, X.val i ⟶ Y.val (f i)) : Hom ℙ X Y :=
  ⟨f, (k.cells X Y f).symm p⟩

theorem summand_assemble {X Y : Family C} (f : Fin X.n → Fin Y.n) (p : ∀ i, X.val i ⟶ Y.val (f i)) (i : Fin X.n) :
    summand k (assemble k (X:=X) (Y:=Y) f p) i = p i :=
  congrFun ((k.cells X Y f).apply_symm_apply p) i

theorem assemble_summand {X Y : Family C} (h : Hom ℙ X Y) :
    assemble k (X:=X) (Y:=Y) h.addr (summand k h) = h :=
  congrArg (Hom.mk h.addr) ((k.cells X Y h.addr).symm_apply_apply h.cell)

theorem summand_over {A B : Aug ℙ I} (h : AugHom ℙ A B) (i : Fin A.base.n) :
    summand k h.native i ≫ summand k B.ε (h.native.addr i) = summand k A.ε i :=
  by
    refine (k.split h.native B.ε i).symm.trans ?_
    change summand k (h.native.comp B.ε) i = summand k A.ε i
    rw [h.preserves]

def sliced (A : Aug ℙ I) : Fam (Over I) :=
  ⟨⟨Fin A.base.n, fun i => Over.mk (summand k A.ε i)⟩, inferInstanceAs (Finite (Fin A.base.n))⟩

def slicedMap {A B : Aug ℙ I} (h : AugHom ℙ A B) : sliced k A ⟶ sliced k B :=
  ObjectProperty.homMk ⟨h.native.addr, fun i => Over.homMk (summand k h.native i) (summand_over k h i)⟩

/-- Every coefficient map is retained as an actual arrow in the slice over the augmentation object. -/
def comparison (I : C) : Aug ℙ I ⥤ Fam (Over I) where
  obj := sliced k
  map := slicedMap k
  map_id A := by
    apply ObjectProperty.hom_ext
    refine FormalCoproduct.hom_ext ?_ ?_
    · rfl
    intro i
    rw [eqToHom_refl, Category.comp_id]
    apply Over.OverMorphism.ext
    exact (k.single A.base i)
  map_comp h q := by
    apply ObjectProperty.hom_ext
    refine FormalCoproduct.hom_ext ?_ ?_
    · rfl
    intro i
    rw [eqToHom_refl, Category.comp_id]
    apply Over.OverMorphism.ext
    exact (k.split h.native q.native i)

end ContextualComposition.FiniteCoefficientFamilies
