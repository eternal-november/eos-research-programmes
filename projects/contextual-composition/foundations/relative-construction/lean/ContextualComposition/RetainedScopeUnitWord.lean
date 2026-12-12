module
public import ContextualComposition.RetainedScopeNativePair
public import ContextualComposition.NativeDependentUnitor
public import ContextualComposition.NativeIndependentRightUnit

@[expose] public section
namespace ContextualComposition.RetainedScope.Native
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "𝒮" => binary (Additive.sum (Additive.ofBraided (C:=C)))
local notation "Zₐ" => 𝟙_ C

set_option backward.isDefEq.respectTransparency false in
/-- A singleton conditional may have a different raw tag at every parent. The equality retains
the integrated augmentation and multiplicative right unitor, even over an empty parent word. -/
theorem singletonChart {X U : Type u} (tag : X → U) {T : Bi (coeff (C:=C))}
    (R : Gather 𝒮 T Zₐ) (L : LeftGather 𝒮 T Zₐ) {I : C} (J : UnitCompat R I)
    (xs : List X) (V : X → C) (ε : fold 𝒮 Zₐ V xs ⟶ I)
    [hlax : ∀ x, (leftFactor T (V x)).LaxBraided] (hl : ∀ x, SameLeftGather T (V x) L) :
    dependentWordAug R L J xs (fun x => [tag x]) V (fun _ (_ : U) => I)
      (fun _ => (ρ_ I).hom) ε =
    wordAug (fun x => T.obj (V x) I) xs (act 𝒮 Zₐ (fun x => J.ρ (V x)) xs ≫ ε) := by
  let s : X → X × U := fun x => (x, tag x)
  let B := fun x => T.obj (V x) I
  let A := B ∘ (Prod.fst : X × U → X)
  let ys : X → List U := fun x => [tag x]
  let w := dependentWord xs ys
  let q := fun x => J.ρ (V x)
  let p := dependentWordAugCell R L J xs ys V (fun _ _ => I) (fun _ => (ρ_ I).hom) ε
  have hread : w.map Prod.fst = xs := by
    change (xs.flatMap (fun x => [s x])).map Prod.fst = xs
    rw [flatMap_single_eq_map s xs, List.map_map]
    exact List.map_id xs
  change wordAug A w p = wordAug B xs (act 𝒮 Zₐ q xs ≫ ε)
  apply wordAug_read_eq B Prod.fst w xs hread
  let e : fold 𝒮 Zₐ B xs = fold 𝒮 Zₐ A w :=
    (std_fold_map A s xs).symm.trans (congrArg (fold 𝒮 Zₐ A) (flatMap_single_eq_map s xs).symm)
  suffices key : eqToHom e ≫ p = act 𝒮 Zₐ q xs ≫ ε by
    exact (hom_source_pin_heq e p).symm.trans (heq_of_eq key)
  have hraw := dependentWordAug_raw_rows R L J xs ys V (fun _ _ => I)
    (fun _ => (ρ_ I).hom) ε
  have hδ (x : X) : eqToHom (std_fold_map id (fun _ : U => I) (ys x)) ≫
      (ρ_ I).hom = (ρ_ I).hom := by simp
  rw [show (fun x => eqToHom (std_fold_map id (fun _ : U => I) (ys x)) ≫ (ρ_ I).hom) =
      (fun x => (ρ_ I).hom) from funext hδ] at hraw
  change p = taggedRaggedRows A (fun x y => (x,y)) ys xs ≫ _ at hraw
  rw [hraw]
  have hr (x : X) : (Lin.left L (V x)).collect (fun _ : U => I) (ys x) ≫
      T.map (𝟙 (V x)) (ρ_ I).hom ≫ q x = (ρ_ (B x)).hom ≫ q x := by
    have h := gatherLeft_singleton_unit L (V x) I (hl x)
    change (Lin.left L (V x)).collect id [I] ≫ T.map (𝟙 (V x)) (ρ_ I).hom = _ at h
    change (Lin.left L (V x)).collect id [I] ≫ T.map (𝟙 (V x)) (ρ_ I).hom ≫ q x = _
    rw [reassoc_of% h]
  rw [show (fun x => (Lin.left L (V x)).collect (fun _ : U => I) (ys x) ≫
       T.map (𝟙 (V x)) (ρ_ I).hom ≫ q x) = (fun x => (ρ_ (B x)).hom ≫ q x) from funext hr]
  unfold taggedRaggedRows
  let k := fun x => eqToHom (std_fold_map A (fun y => (x,y)) (ys x))
  let u := fun x => (ρ_ (B x)).hom
  rw [← act_seq 𝒮 Zₐ u q xs]
  simp only [Category.assoc]
  have hu : act 𝒮 Zₐ k xs ≫ act 𝒮 Zₐ u xs = act 𝒮 Zₐ (fun x => k x ≫ u x) xs := act_seq 𝒮 Zₐ k u xs
  rw [← Category.assoc (act 𝒮 Zₐ k xs), hu]
  have hh := rowsChart_mapped_singletons A s (fun x => (ys x).map (fun y => (x,y))) (fun _ => rfl) xs
  let e₀ := std_fold_map A s xs
  let e₁ := congrArg (fold 𝒮 Zₐ A) (flatMap_single_eq_map s xs).symm
  change eqToHom e₁ ≫ rowsChart A (fun x => (ys x).map (fun y => (x,y))) xs ≫
    act 𝒮 Zₐ (fun x => k x ≫ u x) xs = eqToHom e₀ at hh
  change eqToHom (e₀.symm.trans e₁) ≫ _ = _
  rw [← eqToHom_trans e₀.symm e₁]
  simp only [Category.assoc]
  rw [reassoc_of% hh, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-- An ordered augmentation is precisely its finite native augmentation, up to its displayed
fold-coordinate identification. -/
theorem wordAug_read_augmentation {X : Type u} {I : C} (V : X → C) (xs : List X)
    (p : fold 𝒮 Zₐ V xs ⟶ I) {A : Aug (standardPush (C:=C)) I} (h : wordAug V xs p = A) :
    HEq p (totalNativeCell A) := by
  subst A
  rw [totalNativeCell_wordAug]
  exact (hom_source_pin_heq (wordTotalPin V xs) p).symm

end ContextualComposition.RetainedScope.Native
