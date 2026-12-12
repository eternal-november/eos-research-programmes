module
public import ContextualComposition.NativeCoproductFold

@[expose] public section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open CategoryTheory Limits MonoidalCategory ContextualComposition.RigGrid
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (c : CocartesianTensor C)
variable {n m l : Nat}

/-- The specified child's injection into its actual native fibre sum. -/
def injectAt (f : Fin n → Fin m) (A : Fin n → C) (i : Fin n) (j : Fin m) (h : f i = j) :
    A i ⟶ standardPushObj f A j := wordInj c A i (fibreList f j) (mem_fibreList.mpr h)

abbrev inject (f : Fin n → Fin m) (A : Fin n → C) (i : Fin n) := injectAt c f A i (f i) rfl

/-- The ordinary fibre coproduct universal property, including an empty fibre. -/
def fibreEquiv (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) (T : C) :
    (standardPushObj f A j ⟶ T) ≃ (∀ i, f i = j → (A i ⟶ T)) where
  toFun k i h := injectAt c f A i j h ≫ k
  invFun p := desc c A p (fibreList f j) (fun _ h => mem_fibreList.mp h)
  left_inv k := by
    apply word_ext c A _ (fibreList_nodup f j)
    intro i hi
    exact wordInj_desc c A _ _ _ i hi
  right_inv p := by
    funext i h
    exact wordInj_desc c A _ _ _ i (mem_fibreList.mpr h)

/-- Reconstruct the native coefficient cell from its child maps over the address function. -/
def collect (f : Fin n → Fin m) (A : Fin n → C) (B : Fin m → C) (p : ∀ i, A i ⟶ B (f i)) (j : Fin m) : standardPushObj f A j ⟶ B j :=
  (fibreEquiv c f A j (B j)).symm (fun i hi => p i ≫ eqToHom (congrArg B hi))

@[reassoc (attr := simp)] theorem inject_collect (f : Fin n → Fin m) (A : Fin n → C) (B : Fin m → C) (p : ∀ i, A i ⟶ B (f i)) (i : Fin n) :
    inject c f A i ≫ collect c f A B p (f i) = p i := by
  have e := (fibreEquiv c f A (f i) (B (f i))).apply_symm_apply (fun j h => p j ≫ eqToHom (congrArg B h))
  exact (congrFun (congrFun e i) rfl).trans (Category.comp_id _)

/-- The family of native whole-fibre arrows is equivalent to the family of maps at individual children. -/
def cellEquiv (f : Fin n → Fin m) (A : Fin n → C) (B : Fin m → C) :
    (∀ j, standardPushObj f A j ⟶ B j) ≃ (∀ i, A i ⟶ B (f i)) where
  toFun p i := inject c f A i ≫ p (f i)
  invFun p := collect c f A B p
  left_inv p := by
    funext j
    apply (fibreEquiv c f A j (B j)).injective
    funext i hi
    subst j
    exact inject_collect c f A B _ i
  right_inv p := funext (inject_collect c f A B p)

private theorem fibre_eta (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) {T : C} (h : standardPushObj f A j ⟶ T) :
    desc c A (P := fun i => f i = j) (fun i e => injectAt c f A i j e ≫ h) (fibreList f j) (fun _ h' => mem_fibreList.mp h') = h :=
  (fibreEquiv c f A j T).symm_apply_apply h

theorem inject_map (f : Fin n → Fin m) {A B : Fin n → C} (p : ∀ i, A i ⟶ B i) (i : Fin n) :
    inject c f A i ≫ standardPushMap f p (f i) = p i ≫ inject c f B i := by
  let j := f i
  let t := fun (k : Fin n) (h : f k = j) => injectAt c f B k j h ≫ 𝟙 _
  have e := fibre_eta c f B j (𝟙 (standardPushObj f B j))
  have m := act_desc c p t (fibreList f j) (fun _ h => mem_fibreList.mp h)
  have compute : standardPushMap f p j = desc c A (P := fun k => f k = j) (fun k h => p k ≫ t k h) (fibreList f j) (fun _ h => mem_fibreList.mp h) :=
    ((Category.comp_id _).symm.trans (congrArg ((standardPushMap f p j) ≫ ·) e.symm)).trans m
  rw [compute]
  exact (wordInj_desc c A _ _ _ i (mem_fibreList.mpr rfl)).trans (congrArg (p i ≫ ·) (Category.comp_id _))

private theorem inj_cast (A : Fin n → C) (i : Fin n) {xs ys : List (Fin n)} (e : xs = ys) (hi : i ∈ xs) :
    wordInj c A i xs hi ≫ eqToHom (congrArg (word A) e) = wordInj c A i ys (e ▸ hi) := by
  subst ys; simp

theorem inject_single (A : Fin n → C) (i : Fin n) : inject c id A i ≫ standardPushSingle A i = 𝟙 (A i) := by
  change wordInj c A i (fibreList id i) _ ≫ eqToHom (congrArg (word A) (fibreList_id i)) ≫ (ρ_ (A i)).hom = _
  rw [← Category.assoc,inj_cast c A i (fibreList_id i)]
  simp [wordInj,inl,word,fold]

private theorem rowsBound (f : Fin n → Fin m) (g : Fin m → Fin l) (j : Fin l) :
    ∀ y ∈ fibreList g j, ∀ i ∈ fibreList f y, g (f i) = j :=
  fun _ hy _ hi => (congrArg g (mem_fibreList.mp hi)).trans (mem_fibreList.mp hy)

private theorem nested_eta (f : Fin n → Fin m) (g : Fin m → Fin l) (A : Fin n → C) (j : Fin l)
    {T : C} (k : standardPushObj g (standardPushObj f A) j ⟶ T) :
    let p := fun (i : Fin n) (hi : g (f i) = j) => inject c f A i ≫ injectAt c g (standardPushObj f A) (f i) j hi ≫ k
    desc c (standardPushObj f A) (P := fun y => ∀ i ∈ fibreList f y, g (f i) = j)
      (fun y h => desc c A p (fibreList f y) h) (fibreList g j) (rowsBound f g j) = k := by
  intro p
  apply word_ext c (standardPushObj f A) _ (fibreList_nodup g j)
  intro y hy
  rw [wordInj_desc]
  apply word_ext c A _ (fibreList_nodup f y)
  intro i hi
  obtain rfl : f i = y := mem_fibreList.mp hi
  exact wordInj_desc c A p _ _ i hi

/-- Compute the native split by postcomposing it with any map out of the nested fibre sums. -/
theorem split_desc (f : Fin n → Fin m) (g : Fin m → Fin l) (A : Fin n → C) (j : Fin l)
    {T : C} (k : standardPushObj g (standardPushObj f A) j ⟶ T) :
    let p := fun (i : Fin n) (hi : g (f i) = j) => inject c f A i ≫ injectAt c g (standardPushObj f A) (f i) j hi ≫ k
    standardPushSplit f g A j ≫ k = desc c A p (fibreList (g ∘ f) j) (fun _ h => (mem_fibreList (f := g ∘ f)).mp h) := by
  intro p
  let q := fibreList g j
  let L := fibreList f
  let b := rowsBound f g j
  let b' : ∀ i ∈ q.flatMap L, g (f i) = j := fun i hi => (mem_fibreList.mp ((rowPartition_perm f g j).symm.mem_iff.mp hi) : (g ∘ f) i = j)
  have r := rows_desc c A L p q b b'
  have perm := order_desc c A p (splitOrder f g j) (fun _ h => (mem_fibreList (f := g ∘ f)).mp h) b'
  have nest := nested_eta c f g A j k
  let u := (splitOrder f g j).mapSum additiveStructure A
  let v := rowsChart A L q
  change (u ≫ v) ≫ k = _
  exact (Category.assoc u v k).trans
    ((congrArg (u ≫ ·) ((congrArg (v ≫ ·) nest.symm).trans r)).trans perm)

/-- The actual native regrouping sends each incoming summand to its two nested coprojections. -/
theorem inject_split (f : Fin n → Fin m) (g : Fin m → Fin l) (A : Fin n → C) (i : Fin n) :
    inject c (g ∘ f) A i ≫ standardPushSplit f g A (g (f i)) = inject c f A i ≫ inject c g (standardPushObj f A) (f i) := by
  let j := g (f i)
  have e := split_desc c f g A j (𝟙 (standardPushObj g (standardPushObj f A) j))
  rw [Category.comp_id] at e
  rw [e]
  exact (wordInj_desc c A _ _ _ i (mem_fibreList.mpr rfl)).trans (congrArg (inject c f A i ≫ ·) (Category.comp_id _))

/-- Holding the address map fixed, native arrows correspond exactly to component arrows. -/
def homOverEquiv {A B : Family C} (f : Fin A.n → Fin B.n) :
    {h : Hom (standardPush (C:=C)) A B // h.addr = f} ≃ (∀ i, A.val i ⟶ B.val (f i)) :=
  let e : {h : Hom (standardPush (C:=C)) A B // h.addr = f} ≃ (∀ j, standardPushObj f A.val j ⟶ B.val j) := {
    toFun := fun ⟨h,e⟩ => e ▸ h.cell
    invFun := fun p => ⟨⟨f,p⟩,rfl⟩
    left_inv := by rintro ⟨⟨g,p⟩,e⟩; change g = f at e; subst g; rfl
    right_inv := fun _ => rfl }
  e.trans (cellEquiv c f A.val B.val)

/-- Restrict a native aggregation to each source summand, retaining its address. -/
def homComponents {A B : Family C} (h : Hom (standardPush (C:=C)) A B) (i : Fin A.n) : A.val i ⟶ B.val (h.addr i) :=
  cellEquiv c h.addr A.val B.val h.cell i

def ofComponents {A B : Family C} (f : Fin A.n → Fin B.n) (p : ∀ i, A.val i ⟶ B.val (f i)) : Hom (standardPush (C:=C)) A B :=
  ⟨f,(cellEquiv c f A.val B.val).symm p⟩

@[simp] theorem components_of {A B : Family C} (f : Fin A.n → Fin B.n) (p : ∀ i, A.val i ⟶ B.val (f i)) :
    homComponents c (ofComponents c f p) = p := (cellEquiv c f A.val B.val).apply_symm_apply p

@[simp] theorem of_components {A B : Family C} (h : Hom (standardPush (C:=C)) A B) :
    ofComponents c h.addr (homComponents c h) = h := by
  cases h with
  | mk f p => exact congrArg (Hom.mk f) ((cellEquiv c f A.val B.val).symm_apply_apply p)

@[simp] theorem components_ident (A : Family C) (i : Fin A.n) :
    homComponents c (Hom.ident (S := standardPush (C:=C)) A) i = 𝟙 _ := inject_single c A.val i

@[simp] theorem components_comp {A B D : Family C} (p : Hom (standardPush (C:=C)) A B) (q : Hom (standardPush (C:=C)) B D) (i : Fin A.n) :
    homComponents c (p.comp q) i = homComponents c p i ≫ homComponents c q (p.addr i) := by
  change inject c (q.addr ∘ p.addr) A.val i ≫ standardPushSplit p.addr q.addr A.val (q.addr (p.addr i)) ≫
    standardPushMap q.addr p.cell (q.addr (p.addr i)) ≫ q.cell (q.addr (p.addr i)) = _
  rw [← Category.assoc,inject_split,Category.assoc,← Category.assoc (inject c q.addr _ (p.addr i)),inject_map]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _))

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
