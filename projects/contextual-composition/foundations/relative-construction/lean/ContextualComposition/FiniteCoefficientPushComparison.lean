module
public import ContextualComposition.FiniteCoefficientPushBase

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open NativeFinitePush NativeFinitePush.DependentFibre NativeFinitePush.DependentFibre.RigGridNativeAdapter CoproductPush
open CategoryTheory.BraidedCategory
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
variable (F : C ⥤ D) [F.Braided]
variable {X Y : Type} {n m l : ℕ}

section Tensor
variable {A B E A' B' : C} {U V W U' V' : D}

/-- Combine comparisons at two subwords before applying the tensorator. -/
private def pairComparison (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) :=
  (a ⊗ₘ b) ≫ μ F A B

private theorem pair_pre (f : U' ⟶ U) (g : V' ⟶ V) (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) :
    (f ⊗ₘ g) ≫ pairComparison F a b = pairComparison F (f ≫ a) (g ≫ b) := by
  unfold pairComparison
  rw [tensorHom_comp_tensorHom_assoc]

private theorem pair_post (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) (f : A ⟶ A') (g : B ⟶ B') :
    pairComparison F a b ≫ F.map (f ⊗ₘ g) = pairComparison F (a ≫ F.map f) (b ≫ F.map g) := by
  unfold pairComparison
  rw [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc]

private theorem pair_associator_inv (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) (c : W ⟶ F.obj E) :
    pairComparison F a (pairComparison F b c) ≫ F.map (α_ A B E).inv =
      (α_ U V W).inv ≫ pairComparison F (pairComparison F a b) c := by
  unfold pairComparison
  rw [← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight, Category.assoc,
    Category.assoc, associativity_inv, associator_inv_naturality_assoc, Category.assoc]

private theorem pair_associator (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) (c : W ⟶ F.obj E) :
    pairComparison F (pairComparison F a b) c ≫ F.map (α_ A B E).hom =
      (α_ U V W).hom ≫ pairComparison F a (pairComparison F b c) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← pair_associator_inv, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

private theorem pair_braiding (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) :
    pairComparison F a b ≫ F.map (β_ A B).hom = (β_ U V).hom ≫ pairComparison F b a := by
  unfold pairComparison
  rw [Category.assoc, Functor.LaxBraided.braided, braiding_naturality_assoc]

private theorem pair_unit_inv (a : U ⟶ F.obj A) :
    a ≫ F.map (λ_ A).inv = (λ_ U).inv ≫ pairComparison F (ε F) a := by
  unfold pairComparison
  rw [leftUnitor_inv_comp_tensorHom_assoc]
  rw [left_unitality_inv]

private theorem pair_swap (a : U ⟶ F.obj A) (b : V ⟶ F.obj B) (c : W ⟶ F.obj E) :
    pairComparison F a (pairComparison F b c) ≫
        F.map ((α_ A B E).inv ≫ ((β_ A B).hom ⊗ₘ 𝟙 E) ≫ (α_ B A E).hom) =
      ((α_ U V W).inv ≫ ((β_ U V).hom ⊗ₘ 𝟙 W) ≫ (α_ V U W).hom) ≫
        pairComparison F b (pairComparison F a c) := by
  rw [F.map_comp, F.map_comp, ← Category.assoc, pair_associator_inv, Category.assoc,
    ← Category.assoc (pairComparison F (pairComparison F a b) c), pair_post,
    pair_braiding, F.map_id, Category.comp_id,
    Category.assoc, Category.assoc, ← pair_associator, ← Category.assoc ((β_ U V).hom ⊗ₘ 𝟙 W),
    pair_pre, Category.id_comp]

end Tensor

local notation "sumD" => binary (RigGrid.Additive.sum (RigGrid.Additive.ofBraided (C := D)))
local notation "sumC" => binary (RigGrid.Additive.sum (RigGrid.Additive.ofBraided (C := C)))

theorem wordComparison_map {A B : X → C} (p : ∀ x, A x ⟶ B x) (xs : List X) :
    act sumD (𝟙_ D) (fun i => F.map (p i)) xs ≫ wordComparison F B xs =
      wordComparison F A xs ≫ F.map (act sumC (𝟙_ C) p xs) := by
  induction xs with
  | nil =>
    change 𝟙 (𝟙_ D) ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ C))
    rw [Category.id_comp, F.map_id, Category.comp_id]
  | cons x xs ih =>
    change (F.map (p x) ⊗ₘ act sumD (𝟙_ D) (fun i => F.map (p i)) xs) ≫
      pairComparison F (𝟙 (F.obj (B x))) (wordComparison F B xs) =
        pairComparison F (𝟙 (F.obj (A x))) (wordComparison F A xs) ≫
          F.map (p x ⊗ₘ act sumC (𝟙_ C) p xs)
    rw [pair_pre, pair_post, Category.id_comp, Category.comp_id, ih]

theorem pushComparison_map (f : Fin n → Fin m) {A B : Fin n → C} (p : ∀ i, A i ⟶ B i) (j : Fin m) :
    standardPushMap f (fun i => F.map (p i)) j ≫ pushComparison F f B j =
      pushComparison F f A j ≫ F.map (standardPushMap f p j) :=
  wordComparison_map F p (fibreList f j)

theorem pushComparison_single (A : Fin n → C) (j : Fin n) :
    pushComparison F id A j ≫ F.map (standardPushSingle A j) =
      standardPushSingle (fun i => F.obj (A i)) j := by
  have aux (xs : List (Fin n)) (e : xs = [j]) :
      wordComparison F A xs ≫ F.map (eqToHom (congrArg (CoproductPush.word A) e) ≫ (ρ_ (A j)).hom) =
        eqToHom (congrArg (CoproductPush.word fun i => F.obj (A i)) e) ≫ (ρ_ (F.obj (A j))).hom := by
    subst xs
    simp only [eqToHom_refl, Category.id_comp, wordComparison, id_tensorHom, Category.assoc]
    exact (right_unitality F (A j)).symm
  exact aux _ (fibreList_id j)

/-- Each address circuit is respected, including swaps of occurrences with equal coefficients. -/
theorem wordComparison_order (A : X → C) {xs ys : List X} (r : AddressOrder X xs ys) :
    wordComparison F A xs ≫ F.map (AddressOrder.mapSum additiveStructure A r) =
      AddressOrder.mapSum additiveStructure (fun i => F.obj (A i)) r ≫ wordComparison F A ys := by
  induction r with
  | ident xs =>
    change wordComparison F A xs ≫ F.map (𝟙 (CoproductPush.word A xs)) = 𝟙 _ ≫ wordComparison F A xs
    rw [F.map_id, Category.comp_id, Category.id_comp]
  | swap x y xs =>
    exact pair_swap F (𝟙 (F.obj (A x))) (𝟙 (F.obj (A y))) (wordComparison F A xs)
  | keep x r ih =>
    change pairComparison F (𝟙 (F.obj (A x))) (wordComparison F A _) ≫
        F.map (𝟙 (A x) ⊗ₘ AddressOrder.mapSum additiveStructure A r) =
      (𝟙 (F.obj (A x)) ⊗ₘ AddressOrder.mapSum additiveStructure (fun i => F.obj (A i)) r) ≫
        pairComparison F (𝟙 (F.obj (A x))) (wordComparison F A _)
    rw [pair_post, pair_pre, F.map_id, ih]
  | seq r s ih jh =>
    change wordComparison F A _ ≫ F.map (AddressOrder.mapSum additiveStructure A r ≫
        AddressOrder.mapSum additiveStructure A s) =
      (AddressOrder.mapSum additiveStructure (fun i => F.obj (A i)) r ≫
        AddressOrder.mapSum additiveStructure (fun i => F.obj (A i)) s) ≫ wordComparison F A _
    rw [F.map_comp, ← Category.assoc, ih, Category.assoc, jh, Category.assoc]

/-- Splitting an ordered concatenation keeps the comparison on both words and the outer tensorator. -/
theorem wordComparison_join (A : X → C) (xs ys : List X) :
    wordComparison F A (xs ++ ys) ≫ F.map (join additiveStructure A xs ys) =
      join additiveStructure (fun i => F.obj (A i)) xs ys ≫
        (wordComparison F A xs ⊗ₘ wordComparison F A ys) ≫ μ F (CoproductPush.word A xs) (CoproductPush.word A ys) := by
  induction xs with
  | nil => exact pair_unit_inv F (wordComparison F A ys)
  | cons x xs ih =>
    let B := fun i => F.obj (A i)
    change wordComparison F A (xs ++ ys) ≫ F.map (join additiveStructure A xs ys) =
      join additiveStructure B xs ys ≫ pairComparison F (wordComparison F A xs) (wordComparison F A ys) at ih
    change pairComparison F (𝟙 (B x)) (wordComparison F A (xs ++ ys)) ≫
        F.map ((𝟙 (A x) ⊗ₘ join additiveStructure A xs ys) ≫ (α_ (A x) (CoproductPush.word A xs) (CoproductPush.word A ys)).inv) =
      ((𝟙 (B x) ⊗ₘ join additiveStructure B xs ys) ≫ (α_ (B x) (CoproductPush.word B xs) (CoproductPush.word B ys)).inv) ≫
        pairComparison F (pairComparison F (𝟙 (B x)) (wordComparison F A xs)) (wordComparison F A ys)
    rw [F.map_comp, ← Category.assoc, pair_post, F.map_id, ih, Category.assoc,
      ← pair_associator_inv, ← Category.assoc, pair_pre]

/-- A flat row chart is compared to the iterated word by comparing every row, including empty rows, and then the outer word. -/
theorem wordComparison_rows (A : X → C) (L : Y → List X) (ys : List Y) :
    wordComparison F A (ys.flatMap L) ≫ F.map (rowsChart A L ys) =
      rowsChart (fun i => F.obj (A i)) L ys ≫
        act sumD (𝟙_ D) (fun y => wordComparison F A (L y)) ys ≫
          wordComparison F (fun y => CoproductPush.word A (L y)) ys := by
  induction ys with
  | nil =>
    change ε F ≫ F.map (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ ε F
    rw [F.map_id, Category.comp_id, Category.id_comp, Category.id_comp]
  | cons y ys ih =>
    let B := fun i => F.obj (A i)
    let a := L y
    let b := ys.flatMap L
    let W := fun y => CoproductPush.word A (L y)
    let P := act sumD (𝟙_ D) (fun y => wordComparison F A (L y)) ys
    have h : wordComparison F A (a ++ b) ≫ F.map (join additiveStructure A a b) =
        join additiveStructure B a b ≫ pairComparison F (wordComparison F A a) (wordComparison F A b) :=
      wordComparison_join F A a b
    change wordComparison F A b ≫ F.map (rowsChart A L ys) =
      rowsChart B L ys ≫ P ≫ wordComparison F W ys at ih
    change wordComparison F A (a ++ b) ≫
        F.map (join additiveStructure A a b ≫ (𝟙 (CoproductPush.word A a) ⊗ₘ rowsChart A L ys)) =
      (join additiveStructure B a b ≫ (𝟙 (CoproductPush.word B a) ⊗ₘ rowsChart B L ys)) ≫
        (wordComparison F A a ⊗ₘ P) ≫ pairComparison F (𝟙 (F.obj (CoproductPush.word A a))) (wordComparison F W ys)
    rw [F.map_comp, ← Category.assoc, h, Category.assoc, pair_post, F.map_id, ih,
      Category.assoc, pair_pre, pair_pre, Category.id_comp]

/-- The native split is carried to the native split followed by the inner and outer comparisons. -/
theorem pushComparison_split (f : Fin n → Fin m) (g : Fin m → Fin l) (A : Fin n → C) (j : Fin l) :
    pushComparison F (g ∘ f) A j ≫ F.map (standardPushSplit f g A j) =
      standardPushSplit f g (fun i => F.obj (A i)) j ≫
        standardPushMap g (pushComparison F f A) j ≫ pushComparison F g (standardPushObj f A) j := by
  unfold pushComparison standardPushSplit
  rw [F.map_comp, ← Category.assoc, wordComparison_order, Category.assoc,
    wordComparison_rows, Category.assoc]
  rfl

end ContextualComposition.FiniteCoefficientFamilies
