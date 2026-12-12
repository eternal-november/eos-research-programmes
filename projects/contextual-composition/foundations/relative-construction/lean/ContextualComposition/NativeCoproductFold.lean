module
public import ContextualComposition.NativeCoproductTensor

@[expose] public section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open CategoryTheory Limits MonoidalCategory ContextualComposition.RigGrid
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w w'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (c : CocartesianTensor C)
variable {X : Type w} {Y : Type w'}
local notation "S" => binary (Additive.sum (Additive.ofBraided (C:=C)))
local notation "Z" => 𝟙_ C

abbrev word (A : X → C) := fold S Z A

/-- Descend a family of arrows on all occurrences of the specified support. -/
def desc {T : C} (A : X → C) {P : X → Prop} (p : ∀ x, P x → (A x ⟶ T)) :
    (xs : List X) → (∀ x ∈ xs, P x) → (word A xs ⟶ T)
  | [], _ => c.initial.to T
  | x::xs, h => copair c (p x (h x List.mem_cons_self)) (desc A p xs (fun z hz => h z (List.mem_cons_of_mem x hz)))

section Addresses
variable [DecidableEq X]

/-- The inclusion of a labelled occurrence in an ordered word; on native fibres labels occur once. -/
def wordInj (A : X → C) (i : X) : (xs : List X) → i ∈ xs → (A i ⟶ word A xs)
  | [], h => False.elim (List.not_mem_nil h)
  | x::xs, h => if e : i = x then eqToHom (congrArg A e) ≫ inl c.initial (A x) (word A xs)
    else wordInj A i xs ((List.mem_cons.mp h).resolve_left e) ≫ inr c.initial (A x) (word A xs)

theorem wordInj_desc {T : C} (A : X → C) {P : X → Prop} (p : ∀ x, P x → (A x ⟶ T))
    (xs : List X) (h : ∀ x ∈ xs, P x) (i : X) (hi : i ∈ xs) :
    wordInj c A i xs hi ≫ desc c A p xs h = p i (h i hi) := by
  induction xs with
  | nil => exact (List.not_mem_nil hi).elim
  | cons x xs ih =>
    by_cases e : i = x
    · subst i
      simp [wordInj,desc]
    · simp only [wordInj,dite_eq_right e,desc,Category.assoc,inr_copair]
      exact ih _ _

theorem word_ext {T : C} (A : X → C) (xs : List X) (nd : xs.Nodup) (f g : word A xs ⟶ T)
    (h : ∀ i (hi : i ∈ xs), wordInj c A i xs hi ≫ f = wordInj c A i xs hi ≫ g) : f = g := by
  induction xs with
  | nil => exact c.initial.hom_ext f g
  | cons x xs ih =>
    apply hom_ext c
    · simpa [wordInj] using h x List.mem_cons_self
    · apply ih (List.nodup_cons.mp nd).2
      intro i hi
      have ne : i ≠ x := fun e => (List.nodup_cons.mp nd).1 (e ▸ hi)
      simpa only [wordInj,dite_eq_right ne,Category.assoc] using h i (List.mem_cons_of_mem x hi)
end Addresses

theorem desc_post {T U : C} (A : X → C) {P : X → Prop} (p : ∀ x, P x → (A x ⟶ T)) (g : T ⟶ U)
    (xs : List X) (h : ∀ x ∈ xs, P x) : desc c A p xs h ≫ g = desc c A (fun i hi => p i hi ≫ g) xs h := by
  induction xs with
  | nil => exact c.initial.hom_ext _ _
  | cons x xs ih => simp only [desc,copair_post,ih]

theorem act_desc {A A' : X → C} {T : C} (s : ∀ i, A i ⟶ A' i) {P : X → Prop}
    (p : ∀ i, P i → (A' i ⟶ T)) (xs : List X) (h : ∀ i ∈ xs, P i) :
    act S Z s xs ≫ desc c A' p xs h = desc c A (fun i hi => s i ≫ p i hi) xs h := by
  induction xs with
  | nil => exact Category.id_comp _
  | cons x xs ih =>
    change (s x ⊗ₘ act S Z s xs) ≫ copair c _ _ = copair c _ _
    rw [tensor_copair,ih]

/-- The maps to a fixed target are determined independently on the two parts of the genuine ordered sum split. -/
theorem join_desc {T : C} (A : X → C) {P : X → Prop} (p : ∀ i, P i → (A i ⟶ T))
    (xs ys : List X) (hx : ∀ i ∈ xs, P i) (hy : ∀ i ∈ ys, P i) (h : ∀ i ∈ xs ++ ys, P i) :
    join additiveStructure A xs ys ≫ copair c (desc c A p xs hx) (desc c A p ys hy) = desc c A p (xs ++ ys) h := by
  induction xs with
  | nil => exact leftUnit_copair c _
  | cons x xs ih =>
    simp only [List.cons_append,desc]
    change ((𝟙 (A x) ⊗ₘ join additiveStructure A xs ys) ≫ (α_ _ _ _).inv) ≫ copair c (copair c _ _) _ = _
    rw [Category.assoc,assoc_copair,tensor_copair,Category.id_comp]
    exact congrArg (copair c _) (ih _ _)

private theorem order_perm {xs ys : List X} (r : AddressOrder X xs ys) : xs.Perm ys := by
  induction r with
  | ident => exact List.Perm.refl _
  | keep x _ ih => exact ih.cons x
  | swap x y l => exact List.Perm.swap y x l
  | seq _ _ ih jh => exact ih.trans jh

private theorem movePast_copair {A B D T : C} (f : A ⟶ T) (g : B ⟶ T) (h : D ⟶ T) :
    movePast additiveStructure A B D ≫ copair c g (copair c f h) = copair c f (copair c g h) := by
  change ((α_ A B D).inv ≫ ((β_ A B).hom ⊗ₘ 𝟙 D) ≫ (α_ B A D).hom) ≫ _ = _
  rw [Category.assoc,Category.assoc,unassoc_copair,tensor_copair,swap_copair,Category.id_comp,assoc_copair]

/-- Every address-order circuit transports the same maps on named summands. -/
theorem order_desc {T : C} (A : X → C) {P : X → Prop} (p : ∀ i, P i → (A i ⟶ T))
    {xs ys : List X} (r : AddressOrder X xs ys) (hx : ∀ i ∈ xs, P i) (hy : ∀ i ∈ ys, P i) :
    r.mapSum additiveStructure A ≫ desc c A p ys hy = desc c A p xs hx := by
  induction r with
  | ident => exact Category.id_comp _
  | swap => exact movePast_copair c _ _ _
  | keep x r ih =>
    change (𝟙 (A x) ⊗ₘ r.mapSum additiveStructure A) ≫ copair c _ _ = _
    rw [tensor_copair,Category.id_comp]
    exact congrArg (copair c _) (ih _ _)
  | seq r s ih jh =>
    let hm := fun i hi => hx i ((order_perm r).symm.mem_iff.mp hi)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (jh hm hy)).trans (ih hx hm))

/-- Splitting into possibly empty rows takes nested coproduct descent to flat descent. -/
theorem rows_desc {T : C} (A : X → C) (L : Y → List X) {P : X → Prop}
    (p : ∀ i, P i → (A i ⟶ T)) (ys : List Y) (hy : ∀ y ∈ ys, ∀ i ∈ L y, P i)
    (h : ∀ i ∈ ys.flatMap L, P i) :
    rowsChart A L ys ≫ desc c (fun y => word A (L y)) (P := fun y => ∀ i ∈ L y, P i)
      (fun y h' => desc c A p (L y) h') ys hy = desc c A p (ys.flatMap L) h := by
  induction ys with
  | nil => exact Category.id_comp _
  | cons y ys ih =>
    change (join additiveStructure A (L y) (ys.flatMap L) ≫ (𝟙 _ ⊗ₘ rowsChart A L ys)) ≫ copair c _ _ = _
    rw [Category.assoc,tensor_copair,Category.id_comp]
    let h' := fun i (hi : i ∈ ys.flatMap L) => h i (List.mem_append_right (L y) hi)
    rw [ih _ h']
    exact join_desc c A p _ _ _ _ h

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
