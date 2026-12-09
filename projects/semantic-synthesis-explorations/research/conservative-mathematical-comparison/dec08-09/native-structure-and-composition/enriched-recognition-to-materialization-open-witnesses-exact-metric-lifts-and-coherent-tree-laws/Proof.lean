import Mathlib
namespace Materialization
section Tree
universe u v
variable {I : Type u} (X : I → Type v) (root : I)
  (parent : I → I) (depth : I → ℕ)
  (hp : ∀ i, i ≠ root → depth (parent i) < depth i)
  (step : ∀ i, i ≠ root → X (parent i) → X i) (r : X root)

include depth hp in
noncomputable def treeChoice (i : I) : X i := by
  classical
  have _ := hp
  exact if h : i = root then h.symm ▸ r
    else step i h (treeChoice (parent i))
termination_by depth i
decreasing_by exact hp i h

theorem treeChoice_root :
    treeChoice X root parent depth hp step r root = r := by
  rw [treeChoice]
  simp

theorem treeChoice_step (i : I) (h : i ≠ root) :
    treeChoice X root parent depth hp step r i =
      step i h (treeChoice X root parent depth hp step r (parent i)) := by
  rw [treeChoice]
  simp [h]

include depth hp in
theorem rooted_tree_lift (R : ∀ i, X (parent i) → X i → Prop)
    (extend : ∀ i, i ≠ root → ∀ x : X (parent i), ∃ y, R i x y) :
    ∃ w : ∀ i, X i, w root = r ∧ ∀ i, i ≠ root → R i (w (parent i)) (w i) := by
  classical
  let st : ∀ i, i ≠ root → X (parent i) → X i :=
    fun i hi x => Classical.choose (extend i hi x)
  let w := treeChoice X root parent depth hp st r
  refine ⟨w,treeChoice_root X root parent depth hp st r,?_⟩
  intro i hi
  change R i (w (parent i)) (treeChoice X root parent depth hp st r i)
  rw [treeChoice_step X root parent depth hp st r i hi]
  exact Classical.choose_spec (extend i hi (w (parent i)))

include depth hp in
theorem rooted_quotient_lift {T S : I → Type*} (q : ∀ i, T i → S i)
    (s : ∀ i, S i) (M : ∀ i, T (parent i) → T i → Prop)
    (back : ∀ i, i ≠ root → ∀ x, q (parent i) x = s (parent i) →
      ∃ y, q i y = s i ∧ M i x y)
    (rawroot : T root) (hr : q root rawroot = s root) :
    ∃ w : ∀ i, T i, w root = rawroot ∧
      (∀ i, q i (w i) = s i) ∧ ∀ i, i ≠ root → M i (w (parent i)) (w i) := by
  classical
  let F : I → Type _ := fun i => {x : T i // q i x = s i}
  let R : ∀ i, F (parent i) → F i → Prop := fun i x y => M i x.val y.val
  have ext : ∀ i, i ≠ root → ∀ x : F (parent i), ∃ y : F i, R i x y := by
    intro i hi x
    obtain ⟨y,hy,hm⟩ := back i hi x.val x.property
    exact ⟨⟨y,hy⟩,hm⟩
  obtain ⟨w,hw,hM⟩ := rooted_tree_lift F root parent depth hp
    ⟨rawroot,hr⟩ R ext
  exact ⟨fun i => (w i).val,congrArg Subtype.val hw,
    fun i => (w i).property,fun i hi => hM i hi⟩
end Tree
end Materialization

namespace EnrichedMaterialization
section FiniteCylinder
variable {X B : Type*} {I : Type*} {P : I → Type*}
  (p : ∀ i, X → P i) (r : ∀ i, P i → B) (f : X → B)

theorem cylinder_image (i : I) (hp : Function.Surjective (p i))
    (hf : f = r i ∘ p i) (V : Set (P i)) :
    f '' ((p i) ⁻¹' V) = r i '' V := by
  rw [hf,Set.image_comp,Set.image_preimage_eq V hp]

theorem union_cylinder_image (hp : ∀ i, Function.Surjective (p i))
    (hf : ∀ i, f = r i ∘ p i) (V : ∀ i, Set (P i)) :
    f '' (⋃ i, (p i) ⁻¹' V i) = ⋃ i, r i '' V i := by
  rw [Set.image_iUnion]
  congr 1
  funext i
  exact cylinder_image p r f i (hp i) (hf i) (V i)

variable [TopologicalSpace X] [TopologicalSpace B]
  [∀ i, TopologicalSpace (P i)]

theorem open_of_surjective_cylinder_cover
    (hp : ∀ i, Function.Surjective (p i))
    (hf : ∀ i, f = r i ∘ p i) (hr : ∀ i, IsOpenMap (r i))
    (hcover : ∀ U : Set X, IsOpen U →
      ∃ V : ∀ i, Set (P i), (∀ i, IsOpen (V i)) ∧
        U = ⋃ i, (p i) ⁻¹' V i) : IsOpenMap f := by
  intro U hU
  obtain ⟨V,hV,rfl⟩ := hcover U hU
  rw [union_cylinder_image p r f hp hf]
  exact isOpen_iUnion (fun i => hr i (V i) (hV i))
end FiniteCylinder

section FiberRecords
variable {X Y : Type*} (q : X → Y)
def Hit (U : Set X) : Set Y := {y | ∃ x, q x = y ∧ x ∈ U}
def Upper (U : Set X) : Set Y := {y | ∀ x, q x = y → x ∈ U}

theorem hit_image (U : Set X) : Hit q U = q '' U := by
  ext y
  constructor
  · rintro ⟨x,hx,hU⟩
    exact ⟨x,hU,hx⟩
  · rintro ⟨x,hU,hx⟩
    exact ⟨x,hx,hU⟩

theorem upper_complement_image (U : Set X) :
    Upper q U = (q '' Uᶜ)ᶜ := by
  ext y
  simp only [Upper,Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_image]
  constructor
  · rintro h ⟨x,hx,hq⟩
    exact hx (h x hq)
  · intro h x hx
    by_contra hn
    exact h ⟨x,hn,hx⟩

variable [TopologicalSpace X] [TopologicalSpace Y]
theorem lower_fiber_continuity_iff :
    (∀ U : Set X, IsOpen U → IsOpen (Hit q U)) ↔ IsOpenMap q := by
  simp only [hit_image]
  rfl

theorem upper_fiber_continuity_iff :
    (∀ U : Set X, IsOpen U → IsOpen (Upper q U)) ↔ IsClosedMap q := by
  constructor
  · intro h F hF
    have hh := h Fᶜ hF.isOpen_compl
    rw [upper_complement_image,compl_compl] at hh
    exact isOpen_compl_iff.mp hh
  · intro h U hU
    rw [upper_complement_image]
    exact (h Uᶜ hU.isClosed_compl).isOpen_compl
end FiberRecords

section ContinuousGrades
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (q : X → Y)

theorem continuous_grade_descent_iff (ho : IsOpenMap q) (hc : Continuous q)
    (hq : Function.Surjective q) (w : X → Z) (hw : Continuous w) :
    (∃ d : Y → Z, Continuous d ∧ w = d ∘ q) ↔
      ∀ x z, q x = q z → w x = w z := by
  constructor
  · rintro ⟨d,_,rfl⟩ x z h
    exact congrArg d h
  · intro h
    classical
    let d : Y → Z := fun y => w (Classical.choose (hq y))
    have hd : w = d ∘ q := by
      funext x
      exact h x (Classical.choose (hq (q x))) (Classical.choose_spec (hq (q x))).symm
    refine ⟨d,(ho.isQuotientMap hc hq).continuous_iff.mpr ?_,hd⟩
    rw [←hd]
    exact hw

theorem open_iff_exact_interiors (hc : Continuous q) :
    IsOpenMap q ↔ ∀ B : Set Y, q ⁻¹' interior B = interior (q ⁻¹' B) := by
  constructor
  · intro ho B
    exact ho.preimage_interior_eq_interior_preimage hc B
  · intro hi U hU
    apply subset_interior_iff_isOpen.mp
    rintro _ ⟨x,hx,rfl⟩
    have hsub : U ⊆ q ⁻¹' (q '' U) := by
      intro x hx
      exact ⟨x,hx,rfl⟩
    have h := interior_maximal hsub hU hx
    rw [←hi (q '' U)] at h
    exact h

theorem open_arbitrary_meet (ho : IsOpenMap q) (hc : Continuous q)
    {K : Type*} (A : K → Set Y) :
    q ⁻¹' interior (⋂ k, A k) = interior (⋂ k, q ⁻¹' A k) := by
  rw [ho.preimage_interior_eq_interior_preimage hc,Set.preimage_iInter]

theorem fat_fibre_obstruction (y : Y) (hy : ¬ IsOpen ({y} : Set Y))
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ x ∈ U, q x = y) : ¬ IsOpenMap q := by
  intro ho
  have he : q '' U = {y} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hf x hx
    · intro hz
      have hz' : z = y := hz
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,(hf x hx).trans hz'.symm⟩
  exact hy (he ▸ ho U hU)
end ContinuousGrades


section ExactGradedDescent
variable {X Y Z R : Type*} [PartialOrder R]
  (q : X → Y) (dX : X → X → R) (dY : Y → Y → R)
  (dZ : Z → Z → R) (phi : R → R)

theorem exact_modulus_descent (hq : Function.Surjective q)
    (lift : ∀ x y, ∃ z, q z = y ∧ dX x z ≤ dY (q x) y)
    (hphi : Monotone phi) (w : X → Z) (v : Y → Z)
    (he : w = v ∘ q)
    (hw : ∀ x z, dZ (w x) (w z) ≤ phi (dX x z)) :
    ∀ y y', dZ (v y) (v y') ≤ phi (dY y y') := by
  intro y y'
  obtain ⟨x,rfl⟩ := hq y
  obtain ⟨z,hz,hd⟩ := lift x y'
  have h := le_trans (hw x z) (hphi hd)
  simpa [he,Function.comp_apply,hz] using h

theorem exact_graded_quotient (hq : Function.Surjective q)
    (lift : ∀ x y, ∃ z, q z = y ∧ dX x z ≤ dY (q x) y)
    (hn : ∀ x z, dY (q x) (q z) ≤ dX x z) (y y' : Y) :
    ∃ x z, q x = y ∧ q z = y' ∧ dX x z = dY y y' := by
  obtain ⟨x,rfl⟩ := hq y
  obtain ⟨z,hz,hd⟩ := lift x y'
  refine ⟨x,z,rfl,hz,?_⟩
  apply le_antisymm hd
  simpa [hz] using hn x z
end ExactGradedDescent

section GradedTree
universe u v
variable {I : Type u} {T : I → Type v} {S : I → Type*}
  (root : I) (parent : I → I) (depth : I → ℕ)
  (hp : ∀ i, i ≠ root → depth (parent i) < depth i)
  (q : ∀ i, T i → S i) (s : ∀ i, S i) (old : ∀ i, T i)
  (R : ∀ i, T i → T i → Prop)
  (M : ∀ i, T (parent i) → T i → Prop)

include depth hp in
theorem bounded_rooted_materialization (r : T root)
    (hr : q root r = s root) (hR : R root (old root) r)
    (back : ∀ i, i ≠ root → ∀ x,
      q (parent i) x = s (parent i) → R (parent i) (old (parent i)) x →
      ∃ y, q i y = s i ∧ R i (old i) y ∧ M i x y) :
    ∃ w : ∀ i, T i, w root = r ∧
      (∀ i, q i (w i) = s i) ∧
      (∀ i, R i (old i) (w i)) ∧
      ∀ i, i ≠ root → M i (w (parent i)) (w i) := by
  classical
  let F : I → Type _ := fun i => {x : T i // q i x = s i ∧ R i (old i) x}
  let N : ∀ i, F (parent i) → F i → Prop := fun i x y => M i x.val y.val
  have hb : ∀ i, i ≠ root → ∀ x : F (parent i), ∃ y : F i, N i x y := by
    intro i hi x
    obtain ⟨y,hq,hy,hm⟩ := back i hi x.val x.property.1 x.property.2
    exact ⟨⟨y,hq,hy⟩,hm⟩
  obtain ⟨w,hw,hm⟩ := Materialization.rooted_tree_lift F root parent depth hp
    ⟨r,hr,hR⟩ N hb
  exact ⟨fun i => (w i).val,congrArg Subtype.val hw,
    fun i => (w i).property.1,fun i => (w i).property.2,hm⟩
end GradedTree

section CountableCoordinateTrace
variable {I : Type*} {T : I → Type*}
def Determined (J : Set I) (E : Set (∀ i, T i)) : Prop :=
  ∀ x y, (∀ i ∈ J, x i = y i) → (x ∈ E ↔ y ∈ E)

theorem determined_complement {J : Set I} {E : Set (∀ i, T i)}
    (h : Determined J E) : Determined J Eᶜ := by
  intro x y he
  exact not_congr (h x y he)

theorem determined_iUnion {K : Type*} (J : K → Set I)
    (E : K → Set (∀ i, T i)) (h : ∀ k, Determined (J k) (E k)) :
    Determined (⋃ k, J k) (⋃ k, E k) := by
  intro x y he
  simp only [Set.mem_iUnion]
  exact exists_congr (fun k => h k x y (fun i hi => he i (Set.mem_iUnion.mpr ⟨k,hi⟩)))

theorem determined_separator_disjoint (J : Set I) (E D Sol : Set (∀ i, T i))
    (hE : Determined J E)
    (extend : ∀ x ∈ D, ∃ z ∈ Sol, ∀ i ∈ J, x i = z i)
    (disj : Disjoint E Sol) : Disjoint E D := by
  rw [Set.disjoint_left] at disj ⊢
  intro x hx hd
  obtain ⟨z,hz,he⟩ := extend x hd
  exact disj ((hE x z he).mp hx) hz

theorem trace_difference_disjoint {X : Type*} (A B S : Set X)
    (h : A ∩ S = B ∩ S) : Disjoint (A \ B) S := by
  rw [Set.disjoint_left]
  rintro x ⟨ha,hb⟩ hs
  have : x ∈ B ∩ S := h ▸ ⟨ha,hs⟩
  exact hb this.1
end CountableCoordinateTrace
end EnrichedMaterialization
