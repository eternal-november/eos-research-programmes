import Mathlib
open Set
open scoped BigOperators
namespace TypedConvexExport
section Geometry
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
abbrev Base (I : Type*) := I → ℝ
abbrev Carrier (V : I → Type*) := Base I × ((i : I) → V i)
def asm (x : Base I) (y : (i : I) → V i) : Carrier V :=
  (x, fun i => x i • y i)
def Joint (X : Set (Base I)) (A : (i : I) → Set (V i)) : Set (Carrier V) :=
  {p | ∃ x ∈ X, ∃ y : (i : I) → V i, (∀ i, y i ∈ A i) ∧ asm x y = p}
def atY (y : (i : I) → V i) : Base I →ₗ[ℝ] Carrier V where
  toFun x := asm x y
  map_add' x x' := by
    apply Prod.ext
    · rfl
    · ext i
      change (x i + x' i) • y i = x i • y i + x' i • y i
      rw [add_smul]
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · ext i
      change (c * x i) • y i = c • (x i • y i)
      rw [mul_smul]
def scaleAt (x : Base I) : ((i : I) → V i) →ₗ[ℝ] Carrier V where
  toFun y := (0, fun i => x i • y i)
  map_add' y y' := by
    apply Prod.ext
    · simp
    · ext i
      change x i • (y i + y' i) = x i • y i + x i • y' i
      rw [smul_add]
  map_smul' c y := by
    apply Prod.ext
    · simp
    · ext i
      change x i • (c • y i) = c • (x i • y i)
      rw [smul_comm]
def atX (x : Base I) : ((i : I) → V i) →ᵃ[ℝ] Carrier V where
  toFun y := asm x y
  linear := scaleAt x
  map_vadd' p v := by
    apply Prod.ext
    · change x = 0 + x
      simp
    · ext i
      change x i • (v i + p i) = x i • v i + x i • p i
      rw [smul_add]

theorem joint_convex_right (X : Set (Base I)) (A : (i : I) → Set (V i)) :
    Joint X (fun i => convexHull ℝ (A i)) ⊆ convexHull ℝ (Joint X A) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := hp
  have hy' : y ∈ convexHull ℝ ((univ : Set I).pi A) := by
    rw [convexHull_pi]
    exact fun i _ => hy i
  have hh : atX x y ∈ (atX x) '' (convexHull ℝ ((univ : Set I).pi A)) :=
    ⟨y,hy',rfl⟩
  rw [AffineMap.image_convexHull] at hh
  apply convexHull_mono _ hh
  rintro q ⟨w,hw,rfl⟩
  exact ⟨x,hx,w,fun i => hw i (mem_univ i),rfl⟩

omit [Fintype I] in
theorem joint_convex_left (X : Set (Base I)) (A : (i : I) → Set (V i)) :
    Joint (convexHull ℝ X) A ⊆ convexHull ℝ (Joint X A) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := hp
  have hh : atY y x ∈ (atY y) '' (convexHull ℝ X) := ⟨x,hx,rfl⟩
  rw [LinearMap.image_convexHull] at hh
  apply convexHull_mono _ hh
  rintro q ⟨w,hw,rfl⟩
  exact ⟨w,hw,y,hy,rfl⟩

theorem joint_hull_inside (X : Set (Base I)) (A : (i : I) → Set (V i)) :
    Joint (convexHull ℝ X) (fun i => convexHull ℝ (A i)) ⊆
      convexHull ℝ (Joint X A) := by
  intro p hp
  have h₁ := joint_convex_left X (fun i => convexHull ℝ (A i)) hp
  exact convexHull_min (joint_convex_right X A) (convex_convexHull ℝ _) h₁

omit [Fintype I] in
theorem joint_convex (P : Set (Base I)) (Z : (i : I) → Set (V i))
    (hP : Convex ℝ P) (hZ : ∀ i, Convex ℝ (Z i))
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i) : Convex ℝ (Joint P Z) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨x,hx,y,hy,rfl⟩ := hp
  obtain ⟨u,hu,v,hv,rfl⟩ := hq
  let w := a • x + b • u
  have hw : w ∈ P := hP hx hu ha hb hab
  let Y : (i : I) → V i := fun i =>
    if w i = 0 then y i else (a * x i / w i) • y i + (b * u i / w i) • v i
  have hax : ∀ i, 0 ≤ a * x i := fun i => mul_nonneg ha (hn x hx i)
  have hbu : ∀ i, 0 ≤ b * u i := fun i => mul_nonneg hb (hn u hu i)
  have hW : ∀ i, w i = a * x i + b * u i := fun _ => rfl
  refine ⟨w,hw,Y,?_,?_⟩
  · intro i
    by_cases h : w i = 0
    · simp [Y,h,hy i]
    · have hpw : 0 < w i := lt_of_le_of_ne (hn w hw i) (Ne.symm h)
      have heq : a * x i / w i + b * u i / w i = 1 := by
        rw [← add_div,← hW i,div_self h]
      simp only [Y,if_neg h]
      exact hZ i (hy i) (hv i) (div_nonneg (hax i) hpw.le)
        (div_nonneg (hbu i) hpw.le) heq
  · apply Prod.ext
    · rfl
    · ext i
      change w i • Y i = a • (x i • y i) + b • (u i • v i)
      rw [← mul_smul,← mul_smul]
      by_cases h : w i = 0
      · have h₁ : a * x i = 0 := by linarith [hW i,hax i,hbu i]
        have h₂ : b * u i = 0 := by linarith [hW i,hax i,hbu i]
        simp [h,h₁,h₂,Y]
      · simp only [Y,if_neg h,smul_add,← mul_smul]
        have h₁ : w i * (a * x i / w i) = a * x i := by field_simp
        have h₂ : w i * (b * u i / w i) = b * u i := by field_simp
        rw [h₁,h₂]

omit [Fintype I] in
theorem hull_nonneg (X : Set (Base I)) (h : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    ∀ x ∈ convexHull ℝ X, ∀ i, 0 ≤ x i := by
  have hc : Convex ℝ {x : Base I | ∀ i, 0 ≤ x i} := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  exact convexHull_min h hc

theorem exact_perspective_hull (X : Set (Base I)) (A : (i : I) → Set (V i))
    (h : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    convexHull ℝ (Joint X A) = Joint (convexHull ℝ X) (fun i => convexHull ℝ (A i)) := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro p ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,subset_convexHull ℝ X hx,y,fun i => subset_convexHull ℝ (A i) (hy i),rfl⟩
    · exact joint_convex _ _ (convex_convexHull ℝ X) (fun i => convex_convexHull ℝ (A i))
        (hull_nonneg X h)
  · exact joint_hull_inside X A

end Geometry
section Exposed
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def Fiber {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : E →ₗ[ℝ] U) (r : U) : Set E := {p | f p = r}

theorem hull_linear_bound (S : Set E) (f : E →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ p ∈ S, f p ≤ r) : ∀ p ∈ convexHull ℝ S, f p ≤ r := by
  have hc : Convex ℝ {p | f p ≤ r} := by
    intro x hx y hy a b ha hb hab
    change f x ≤ r at hx
    change f y ≤ r at hy
    change f (a • x + b • y) ≤ r
    rw [map_add,map_smul,map_smul]
    change a * f x + b * f y ≤ r
    calc
      a * f x + b * f y ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = r := by rw [← add_mul,hab,one_mul]
  exact convexHull_min h hc

theorem fiber_convex {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : E →ₗ[ℝ] U) (r : U) : Convex ℝ (Fiber f r) := by
  intro x hx y hy a b ha hb hab
  change f x = r at hx
  change f y = r at hy
  change f (a • x + b • y) = r
  rw [map_add,map_smul,map_smul,hx,hy,← add_smul,hab,one_smul]

theorem exposed_hull (S : Set E) (f : E →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ p ∈ S, f p ≤ r) :
    convexHull ℝ (S ∩ Fiber f r) = convexHull ℝ S ∩ Fiber f r := by
  classical
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      exact ⟨subset_convexHull ℝ S hp.1,hp.2⟩
    · exact (convex_convexHull ℝ S).inter (fiber_convex f r)
  · intro p hp
    obtain ⟨hpS,hpR⟩ := hp
    change f p = r at hpR
    rw [convexHull_eq] at hpS
    obtain ⟨J,t,w,z,hw,hOne,hz,hc⟩ := hpS
    rw [Finset.centerMass_eq_of_sum_1 _ _ hOne] at hc
    have hs : (∑ j ∈ t, w j * f (z j)) = r := by
      have hh := congrArg f hc
      simpa [map_sum,map_smul,hpR] using hh
    have hzero : (∑ j ∈ t, w j * (r - f (z j))) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hOne,one_mul,hs,sub_self]
    have hterm : ∀ j ∈ t, w j * (r - f (z j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hw j hj) (sub_nonneg.mpr (h _ (hz j hj))))).mp hzero
    let t' := t.filter fun j => w j ≠ 0
    have ht : t' ⊆ t := Finset.filter_subset _ _
    have hnot : ∀ j ∈ t, j ∉ t' → w j = 0 := by
      intro j hj hn
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hj,hne⟩)
    have hsum : (∑ j ∈ t', w j) = 1 := by
      rw [Finset.sum_subset ht hnot,hOne]
    have hcs : (∑ j ∈ t', w j • z j) = p := by
      rw [Finset.sum_subset ht (fun j hj hn => by rw [hnot j hj hn,zero_smul]),hc]
    rw [convexHull_eq]
    refine ⟨J,t',w,z,fun j hj => hw j (ht hj),hsum,?_,?_⟩
    · intro j hj
      refine ⟨hz j (ht hj),?_⟩
      change f (z j) = r
      have hne := (Finset.mem_filter.mp hj).2
      have he : r - f (z j) = 0 := (mul_eq_zero.mp (hterm j (ht hj))).resolve_left hne
      linarith
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum,hcs]

theorem hull_fiber_subset {U : Type*} [AddCommGroup U] [Module ℝ U]
    (S : Set E) (f : E →ₗ[ℝ] U) (r : U) :
    convexHull ℝ (S ∩ Fiber f r) ⊆ convexHull ℝ S ∩ Fiber f r :=
  convexHull_min (fun _ hp => ⟨subset_convexHull ℝ _ hp.1,hp.2⟩)
    ((convex_convexHull ℝ _).inter (fiber_convex f r))
end Exposed
section Active
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
def ActiveJoint (X : Set (Base I)) (A : (i : I) → Set (V i)) : Set (Carrier V) :=
  {p | ∃ x ∈ X, ∃ y : (i : I) → V i, (∀ i, x i ≠ 0 → y i ∈ A i) ∧ asm x y = p}
def ValidBase (X : Set (Base I)) (A : (i : I) → Set (V i)) : Set (Base I) :=
  {x | x ∈ X ∧ ∀ i, x i ≠ 0 → (A i).Nonempty}
noncomputable def Filled (A : (i : I) → Set (V i)) (i : I) : Set (V i) := by
  classical
  exact if (A i).Nonempty then A i else {0}

omit [Fintype I] [∀ i, Module ℝ (V i)] in
theorem filled_nonempty (A : (i : I) → Set (V i)) (i : I) : (Filled A i).Nonempty := by
  classical
  by_cases h : (A i).Nonempty
  · simp [Filled,h]
  · simp [Filled,h]

omit [Fintype I] in
theorem active_as_filled (X : Set (Base I)) (A : (i : I) → Set (V i)) :
    ActiveJoint X A = Joint (ValidBase X A) (Filled A) := by
  classical
  ext p
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    let y' : (i : I) → V i := fun i =>
      if x i ≠ 0 then y i else Classical.choose (filled_nonempty A i)
    have hvalid : x ∈ ValidBase X A := ⟨hx,fun i hi => ⟨y i,hy i hi⟩⟩
    refine ⟨x,hvalid,y',?_,?_⟩
    · intro i
      by_cases hi : x i = 0
      · simpa [y',hi] using Classical.choose_spec (filled_nonempty A i)
      · have hn : (A i).Nonempty := ⟨y i,hy i hi⟩
        simpa [y',hi,Filled,hn] using hy i hi
    · apply Prod.ext
      · rfl
      · ext i
        change x i • y' i = x i • y i
        by_cases hi : x i = 0 <;> simp [y',hi]
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨x,hx.1,y,?_,rfl⟩
    intro i hi
    simpa [Filled,hx.2 i hi] using hy i

omit [Fintype I] in
theorem filled_hull (A : (i : I) → Set (V i)) (i : I) :
    convexHull ℝ (Filled A i) = Filled (fun i => convexHull ℝ (A i)) i := by
  classical
  by_cases h : (A i).Nonempty
  · simp [Filled,h,h.convexHull]
  · have hn : ¬ (convexHull ℝ (A i)).Nonempty := mt convexHull_nonempty_iff.mp h
    have hh : convexHull ℝ ({0} : Set (V i)) = {0} := (convexHull_eq_self).2 (convex_singleton 0)
    simp [Filled,h,hn,hh]

theorem valid_hull (X : Set (Base I)) (A : (i : I) → Set (V i))
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    convexHull ℝ (ValidBase X A) =
      ValidBase (convexHull ℝ X) (fun i => convexHull ℝ (A i)) := by
  classical
  let bad : Finset I := Finset.univ.filter fun i => ¬ (A i).Nonempty
  let f : Base I →ₗ[ℝ] ℝ := -(∑ i ∈ bad, (LinearMap.proj i))
  have hf : ∀ x, f x = -(∑ i ∈ bad, x i) := by
    intro x
    simp [f,LinearMap.sum_apply]
  have hzero : ∀ x : Base I, (∀ i, 0 ≤ x i) →
      ((∀ i, x i ≠ 0 → (A i).Nonempty) ↔ f x = 0) := by
    intro x hx
    rw [hf,neg_eq_zero,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)]
    constructor
    · intro h i hi
      by_contra hz
      exact (Finset.mem_filter.mp hi).2 (h i hz)
    · intro h i hi
      by_contra hn'
      have hb : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn'⟩
      exact hi (h i hb)
  have hleft : ValidBase X A = X ∩ Fiber f 0 := by
    ext x
    exact ⟨fun h => ⟨h.1,(hzero x (hn x h.1)).mp h.2⟩,
      fun h => ⟨h.1,(hzero x (hn x h.1)).mpr h.2⟩⟩
  have hright : ValidBase (convexHull ℝ X) (fun i => convexHull ℝ (A i)) =
      convexHull ℝ X ∩ Fiber f 0 := by
    ext x
    constructor
    · intro h
      refine ⟨h.1,(hzero x (hull_nonneg X hn x h.1)).mp ?_⟩
      exact fun i hi => convexHull_nonempty_iff.mp (h.2 i hi)
    · intro h
      refine ⟨h.1,?_⟩
      intro i hi
      exact ((hzero x (hull_nonneg X hn x h.1)).mpr h.2 i hi).convexHull
  rw [hleft,hright]
  apply exposed_hull
  intro x hx
  rw [hf]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => hn x hx i))

theorem exact_active_perspective_hull (X : Set (Base I)) (A : (i : I) → Set (V i))
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    convexHull ℝ (ActiveJoint X A) =
      ActiveJoint (convexHull ℝ X) (fun i => convexHull ℝ (A i)) := by
  rw [active_as_filled,active_as_filled]
  rw [exact_perspective_hull _ _ (fun x hx => hn x hx.1),valid_hull X A hn]
  congr 1
  funext i
  exact filled_hull A i

variable {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
def Pins (e : ∀ i, V i →ₗ[ℝ] U i) (b : ∀ i, U i) : Set (Carrier V) :=
  {p | ∀ i, e i (p.2 i) = p.1 i • b i}
def LocalPinned (A : ∀ i, Set (V i)) (e : ∀ i, V i →ₗ[ℝ] U i) (b : ∀ i, U i) :
    ∀ i, Set (V i) := fun i => A i ∩ Fiber (e i) (b i)

omit [Fintype I] in
theorem pins_active (X : Set (Base I)) (A : ∀ i, Set (V i))
    (e : ∀ i, V i →ₗ[ℝ] U i) (b : ∀ i, U i) :
    ActiveJoint X A ∩ Pins e b = ActiveJoint X (LocalPinned A e b) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,hpin⟩
    refine ⟨x,hx,y,?_,rfl⟩
    intro i hi
    refine ⟨hy i hi,?_⟩
    have h := hpin i
    change e i (x i • y i) = x i • b i at h
    rw [map_smul] at h
    change e i (y i) = b i
    have hh := congrArg (fun v : U i => (x i)⁻¹ • v) h
    simpa [smul_smul,inv_mul_cancel₀ hi] using hh
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨⟨x,hx,y,fun i hi => (hy i hi).1,rfl⟩,?_⟩
    intro i
    change e i (x i • y i) = x i • b i
    rw [map_smul]
    by_cases hi : x i = 0
    · simp [hi]
    · exact congrArg (fun v : U i => x i • v) (hy i hi).2

theorem conditional_pins_exact (X : Set (Base I)) (A : ∀ i, Set (V i))
    (e : ∀ i, V i →ₗ[ℝ] U i) (b : ∀ i, U i)
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (hl : ∀ i, convexHull ℝ (LocalPinned A e b i) =
      LocalPinned (fun i => convexHull ℝ (A i)) e b i) :
    convexHull ℝ (ActiveJoint X A ∩ Pins e b) =
      convexHull ℝ (ActiveJoint X A) ∩ Pins e b := by
  rw [pins_active,exact_active_perspective_hull _ _ hn,
    exact_active_perspective_hull X A hn,pins_active]
  congr 1
  funext i
  exact hl i
omit [Fintype I] in
theorem used_in_hull (X : Set (Base I)) (x : Base I) (hx : x ∈ convexHull ℝ X)
    (i : I) (hi : x i ≠ 0) : ∃ u ∈ X, u i ≠ 0 := by
  by_contra h
  push_neg at h
  have hsub : X ⊆ Fiber (LinearMap.proj i : Base I →ₗ[ℝ] ℝ) 0 := h
  exact hi (convexHull_min hsub (fiber_convex _ _) hx)

theorem conditional_pins_used_iff (X : Set (Base I)) (A : ∀ i, Set (V i))
    (e : ∀ i, V i →ₗ[ℝ] U i) (b : ∀ i, U i)
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i) :
    convexHull ℝ (ActiveJoint X A ∩ Pins e b) =
      convexHull ℝ (ActiveJoint X A) ∩ Pins e b ↔
    ∀ i, (∃ x ∈ ValidBase X (LocalPinned (fun j => convexHull ℝ (A j)) e b),
          x i ≠ 0) →
      convexHull ℝ (LocalPinned A e b i) =
        LocalPinned (fun j => convexHull ℝ (A j)) e b i := by
  classical
  rw [pins_active,exact_active_perspective_hull _ _ hn,
    exact_active_perspective_hull X A hn,pins_active]
  let R := LocalPinned (fun j => convexHull ℝ (A j)) e b
  let T := fun i => convexHull ℝ (LocalPinned A e b i)
  change ActiveJoint (convexHull ℝ X) T = ActiveJoint (convexHull ℝ X) R ↔ _
  have hsub : ∀ i, T i ⊆ R i := fun i => hull_fiber_subset (A i) (e i) (b i)
  constructor
  · intro h i ⟨x,hx,hi⟩
    apply Subset.antisymm (hsub i)
    intro y hy
    let w : (j : I) → V j := fun j =>
      if hj : j = i then hj.symm ▸ y
      else if hn' : x j ≠ 0 then Classical.choose (hx.2 j hn') else 0
    have hwi : w i = y := by simp [w]
    have hw : ∀ j, x j ≠ 0 → w j ∈ R j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [hwi]
        exact hy
      · simpa [w,hji,hj] using Classical.choose_spec (hx.2 j hj)
    have hp : asm x w ∈ ActiveJoint (convexHull ℝ X) R :=
      ⟨x,subset_convexHull ℝ X hx.1,w,hw,rfl⟩
    rw [← h] at hp
    obtain ⟨x',_,w',hw',heq⟩ := hp
    have hxx : x' = x := congrArg Prod.fst heq
    subst x'
    have hh : x i • w' i = x i • w i :=
      congrFun (congrArg Prod.snd heq) i
    have hh' := congrArg (fun v : V i => (x i)⁻¹ • v) hh
    have hwy : w' i = y := by simpa [smul_smul,inv_mul_cancel₀ hi,hwi] using hh'
    rw [← hwy]
    exact hw' i hi
  · intro h
    apply Subset.antisymm
    · rintro p ⟨x,hx,w,hw,rfl⟩
      exact ⟨x,hx,w,fun i hi => hsub i (hw i hi),rfl⟩
    · rintro p ⟨x,hx,w,hw,rfl⟩
      have hvalid : x ∈ ValidBase (convexHull ℝ X) R :=
        ⟨hx,fun j hj => ⟨w j,hw j hj⟩⟩
      -- Validity under a convex hull is unchanged by convexifying allowed local images.
      have hv : x ∈ convexHull ℝ (ValidBase X R) := by
        rw [valid_hull X R hn]
        exact ⟨hx,fun j hj => (hvalid.2 j hj).convexHull⟩
      refine ⟨x,hx,w,?_,rfl⟩
      intro i hi
      have hu := used_in_hull (ValidBase X R) x hv i hi
      rw [show T i = R i from h i hu]
      exact hw i hi
end Active
section Edge
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem extreme_weighted_component {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) {y u v : E} {a b : ℝ}
    (hy : y ∈ extremePoints ℝ Z) (hu : u ∈ Z)
    (hv : b ≠ 0 → v ∈ Z) (ha : 0 < a) (hb : 0 ≤ b)
    (he : a • u + b • v = (a+b) • y) : u = y := by
  by_cases hz : b = 0
  · apply (smul_right_inj ha.ne').mp
    simpa [hz] using he
  · have hs : 0 < a+b := by linarith
    have hseg : y ∈ openSegment ℝ u v := by
      refine ⟨a/(a+b),b/(a+b),div_pos ha hs,
        div_pos (lt_of_le_of_ne hb (Ne.symm hz)) hs,?_,?_⟩
      · rw [← add_div,div_self hs.ne']
      · have h := congrArg (fun w : E => (a+b)⁻¹ • w) he
        simpa [smul_add,smul_smul,inv_mul_cancel₀ hs.ne',div_eq_mul_inv,
          mul_comm (a+b)⁻¹ a,mul_comm (a+b)⁻¹ b] using h
    exact (mem_extremePoints_iff_left.mp hy).2 u hu v (hv hz) hseg

omit [Fintype I] in
theorem left_assembly_fixed_at_extrema (P : Set (Base I)) (Z : ∀ i, Set (V i))
    (x u v : Base I) (y w z : ∀ i, V i) (a b : ℝ)
    (hu : u ∈ P) (hv : v ∈ P)
    (hn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (hyw : ∀ i, y i ∈ extremePoints ℝ (Z i))
    (hww : ∀ i, u i ≠ 0 → w i ∈ Z i) (hzz : ∀ i, v i ≠ 0 → z i ∈ Z i)
    (ha : 0 < a) (hb : 0 ≤ b)
    (he : a • asm u w + b • asm v z = asm x y) :
    asm u w = asm u y := by
  apply Prod.ext
  · rfl
  · ext i
    change u i • w i = u i • y i
    by_cases hi : u i = 0
    · simp [hi]
    · have hsum : a*u i + b*v i = x i :=
        congrFun (congrArg Prod.fst he) i
      have hh : a • (u i • w i) + b • (v i • z i) = x i • y i :=
        congrFun (congrArg Prod.snd he) i
      rw [← mul_smul,← mul_smul,← hsum] at hh
      have hau : 0 < a*u i := mul_pos ha (lt_of_le_of_ne (hn u hu i) (Ne.symm hi))
      have hbv : 0 ≤ b*v i := mul_nonneg hb (hn v hv i)
      have hlocal := extreme_weighted_component (Z i) (hyw i) (hww i hi)
        (fun hn' => hzz i (fun hvz => hn' (by simp [hvz]))) hau hbv hh
      rw [hlocal]

def ChordLine (P : Set (Base I)) (x e : Base I) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, x ∈ openSegment ℝ u v → ∃ t : ℝ, u = x + t • e

omit [Fintype I] in
theorem transverse_slice_extreme (P : Set (Base I)) (Z : ∀ i, Set (V i))
    (x e : Base I) (y : ∀ i, V i) (B : Carrier V →ₗ[ℝ] U)
    (hx : x ∈ P) (hn : ∀ u ∈ P, ∀ i, 0 ≤ u i)
    (hy : ∀ i, y i ∈ extremePoints ℝ (Z i))
    (hline : ChordLine P x e) (htrans : B (atY y e) ≠ 0) :
    asm x y ∈ extremePoints ℝ (Joint P Z ∩ Fiber B (B (asm x y))) := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨⟨⟨x,hx,y,fun i => (mem_extremePoints.mp (hy i)).1,rfl⟩,rfl⟩,?_⟩
  intro p hp q hq hs
  obtain ⟨⟨u,hu,w,hw,rfl⟩,hp⟩ := hp
  obtain ⟨⟨v,hv,z,hz,rfl⟩,hq⟩ := hq
  obtain ⟨a,b,ha,hb,hab,he⟩ := hs
  have hel : asm u w = asm u y :=
    left_assembly_fixed_at_extrema P Z x u v y w z a b hu hv hn hy
      (fun i _ => hw i) (fun i _ => hz i) ha hb.le he
  have hlin := hline u hu v hv ⟨a,b,ha,hb,hab,congrArg Prod.fst he⟩
  obtain ⟨t,ht⟩ := hlin
  change B (asm u w) = B (asm x y) at hp
  rw [hel] at hp
  change B (atY y u) = B (atY y x) at hp
  rw [ht,map_add,map_smul,map_add,map_smul] at hp
  have ht0 : t • B (atY y e) = 0 := by
    exact add_left_cancel (show B (atY y x) + t • B (atY y e) =
      B (atY y x) + 0 by simpa using hp)
  have htz : t = 0 := (smul_eq_zero.mp ht0).resolve_right htrans
  have hu' : u = x := by simpa [htz] using ht
  rw [hel,hu']

theorem transverse_exact_hull_obstruction (X : Set (Base I)) (A : ∀ i, Set (V i))
    (x e : Base I) (y : ∀ i, V i) (B : Carrier V →ₗ[ℝ] U)
    (hx : x ∈ convexHull ℝ X) (hnot : x ∉ X)
    (hn : ∀ u ∈ X, ∀ i, 0 ≤ u i)
    (hy : ∀ i, y i ∈ extremePoints ℝ (convexHull ℝ (A i)))
    (hline : ChordLine (convexHull ℝ X) x e) (htrans : B (atY y e) ≠ 0) :
    convexHull ℝ (Joint X A ∩ Fiber B (B (asm x y))) ≠
      convexHull ℝ (Joint X A) ∩ Fiber B (B (asm x y)) := by
  intro h
  have he := transverse_slice_extreme (convexHull ℝ X)
    (fun i => convexHull ℝ (A i)) x e y B hx (hull_nonneg X hn) hy hline htrans
  rw [← exact_perspective_hull X A hn,← h] at he
  have hh := extremePoints_convexHull_subset he
  obtain ⟨⟨u,hu,w,hw,heq⟩,_⟩ := hh
  have hux : u = x := congrArg Prod.fst heq
  exact hnot (hux ▸ hu)

theorem exact_all_slices_edge_annihilation (X : Set (Base I)) (A : ∀ i, Set (V i))
    (x e : Base I) (y : ∀ i, V i) (B : Carrier V →ₗ[ℝ] U)
    (hx : x ∈ convexHull ℝ X) (hnot : x ∉ X)
    (hn : ∀ u ∈ X, ∀ i, 0 ≤ u i)
    (hy : ∀ i, y i ∈ extremePoints ℝ (convexHull ℝ (A i)))
    (hline : ChordLine (convexHull ℝ X) x e)
    (hexact : ∀ r : U,
      convexHull ℝ (Joint X A ∩ Fiber B r) = convexHull ℝ (Joint X A) ∩ Fiber B r) :
    B (atY y e) = 0 := by
  by_contra htrans
  exact transverse_exact_hull_obstruction X A x e y B hx hnot hn hy hline htrans
    (hexact _)
end Edge
section Uniform
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem linear_const_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (f : E →ₗ[ℝ] U) (r : U)
    (h : ∀ p ∈ S, f p = r) : ∀ p ∈ convexHull ℝ S, f p = r :=
  convexHull_min (show S ⊆ Fiber f r from h) (fiber_convex f r)

theorem uniform_from_actual_fibers (X : Set (Base I)) (A : ∀ i, Set (V i))
    (f : ∀ i, V i →ₗ[ℝ] U) (B : Carrier V →ₗ[ℝ] U)
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (hLE : ∀ i b, convexHull ℝ (A i ∩ Fiber (f i) b) =
      convexHull ℝ (A i) ∩ Fiber (f i) b)
    (hFactor : ∀ x : Base I, ∀ y y' : ∀ i, V i,
      (∀ i, f i (y i) = f i (y' i)) → B (asm x y) = B (asm x y'))
    (hBase : ∀ y : (i : I) → V i, (∀ i, y i ∈ convexHull ℝ (A i)) →
      ∀ x ∈ X, ∀ x' ∈ X, B (asm x y) = B (asm x' y))
    (r : U) :
    convexHull ℝ (Joint X A ∩ Fiber B r) =
      convexHull ℝ (Joint X A) ∩ Fiber B r := by
  apply Subset.antisymm (hull_fiber_subset _ B r)
  rw [exact_perspective_hull X A hn]
  intro p hp
  obtain ⟨⟨x,hx,y,hy,rfl⟩,hr⟩ := hp
  change B (asm x y) = r at hr
  have hxne : X.Nonempty := convexHull_nonempty_iff.mp ⟨x,hx⟩
  obtain ⟨u₀,hu₀⟩ := hxne
  have hconst : ∀ u ∈ X, B (asm u y) = r := by
    have hh : ∀ v ∈ convexHull ℝ X, B (asm v y) = B (asm u₀ y) :=
      linear_const_hull X (B.comp (atY y)) (B (asm u₀ y))
        (fun v hv => hBase y hy v hv u₀ hu₀)
    intro u hu
    rw [hBase y hy u hu u₀ hu₀,← hh x hx,hr]
  have hleft : asm x y ∈ (atY y) '' (convexHull ℝ X) := ⟨x,hx,rfl⟩
  rw [LinearMap.image_convexHull] at hleft
  apply convexHull_min _ (convex_convexHull ℝ _) hleft
  rintro q ⟨u,hu,rfl⟩
  let Af : ∀ i, Set (V i) := fun i => A i ∩ Fiber (f i) (f i (y i))
  have hfy : y ∈ convexHull ℝ ((univ : Set I).pi Af) := by
    rw [convexHull_pi]
    intro i _
    change y i ∈ convexHull ℝ (Af i)
    rw [show convexHull ℝ (Af i) = convexHull ℝ (A i) ∩
      Fiber (f i) (f i (y i)) from hLE i _]
    exact ⟨hy i,rfl⟩
  have hright : atX u y ∈ (atX u) '' (convexHull ℝ ((univ : Set I).pi Af)) :=
    ⟨y,hfy,rfl⟩
  rw [AffineMap.image_convexHull] at hright
  apply convexHull_mono _ hright
  rintro q' ⟨w,hw,rfl⟩
  refine ⟨⟨u,hu,w,fun i => (hw i (mem_univ i)).1,rfl⟩,?_⟩
  change B (asm u w) = r
  rw [hFactor u w y (fun i => (hw i (mem_univ i)).2),hconst u hu]

theorem constant_local_fiber_exact {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (f : E →ₗ[ℝ] U) (r₀ : U) (h : ∀ p ∈ S, f p = r₀) (r : U) :
    convexHull ℝ (S ∩ Fiber f r) = convexHull ℝ S ∩ Fiber f r := by
  by_cases hr : r = r₀
  · subst r
    have hsub : S ⊆ Fiber f r₀ := h
    have hhull : convexHull ℝ S ⊆ Fiber f r₀ :=
      linear_const_hull S f r₀ h
    rw [inter_eq_left.mpr hsub,inter_eq_left.mpr hhull]
  · have hs : S ∩ Fiber f r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hr ((hp.2 : f p = r).symm.trans (h p hp.1))
    have hh : convexHull ℝ S ∩ Fiber f r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hr ((hp.2 : f p = r).symm.trans (linear_const_hull S f r₀ h p hp.1))
    rw [hs,hh,convexHull_empty]

theorem base_invariance_from_slot_constancy (X : Set (Base I))
    (A : ∀ i, Set (V i)) (f : ∀ i, V i →ₗ[ℝ] U)
    (B : Carrier V →ₗ[ℝ] U) (D : Base I →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ i, x i • f i (y i))
    (w : ∀ i, V i) (_hw : ∀ i, w i ∈ A i)
    (hLocal : ∀ i, (∃ u ∈ X, ∃ v ∈ X, u i ≠ v i) →
      ∀ a ∈ A i, f i a = f i (w i))
    (hAgg : ∀ x ∈ X, ∀ u ∈ X, B (asm x w) = B (asm u w)) :
    ∀ y : (i : I) → V i, (∀ i, y i ∈ convexHull ℝ (A i)) →
      ∀ x ∈ X, ∀ u ∈ X, B (asm x y) = B (asm u y) := by
  intro y hy x hx u hu
  have hterm : ∀ i, x i • f i (y i) - u i • f i (y i) =
      x i • f i (w i) - u i • f i (w i) := by
    intro i
    by_cases hi : x i = u i
    · simp [hi]
    · have h := linear_const_hull (A i) (f i) (f i (w i))
          (hLocal i ⟨x,hx,u,hu,hi⟩) (y i) (hy i)
      simp [h]
  have hsum : (∑ i, x i • f i (y i)) - (∑ i, u i • f i (y i)) =
      (∑ i, x i • f i (w i)) - (∑ i, u i • f i (w i)) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have h := hAgg x hx u hu
  rw [hB,hB] at h
  rw [hB,hB]
  apply sub_eq_zero.mp
  calc
    (D x + ∑ i, x i • f i (y i)) - (D u + ∑ i, u i • f i (y i)) =
        (D x - D u) + ((∑ i, x i • f i (y i)) - (∑ i, u i • f i (y i))) := by abel
    _ = (D x - D u) + ((∑ i, x i • f i (w i)) - (∑ i, u i • f i (w i))) := by rw [hsum]
    _ = (D x + ∑ i, x i • f i (w i)) - (D u + ∑ i, u i • f i (w i)) := by abel
    _ = 0 := sub_eq_zero.mpr h
end Uniform
section Anchor
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

omit [Module ℝ U] in
theorem isolate_sum_term {g h : I → U} (i : I)
    (hs : (∑ j, g j) = ∑ j, h j) (he : ∀ j, j ≠ i → g j = h j) :
    g i = h i := by
  classical
  have hdiff : (∑ j, (g j-h j)) = 0 := by rw [Finset.sum_sub_distrib,hs,sub_self]
  rw [Finset.sum_eq_single i (fun j _ hj => sub_eq_zero.mpr (he j hj))
    (fun hi => False.elim (hi (Finset.mem_univ i)))] at hdiff
  exact sub_eq_zero.mp hdiff

omit [Fintype I] in
theorem anchor_other_slots (Z : ∀ i, Set (V i)) (x : Base I)
    (y w z : ∀ i, V i) (i : I) (a b : ℝ)
    (hn : ∀ j, 0 ≤ x j) (ha : 0 < a) (hb : 0 ≤ b)
    (hy : ∀ j, j ≠ i → y j ∈ extremePoints ℝ (Z j))
    (hw : ∀ j, w j ∈ Z j) (hz : ∀ j, z j ∈ Z j)
    (he : a • asm x w + b • asm x z = asm x y) :
    ∀ j, j ≠ i → x j • w j = x j • y j := by
  intro j hj
  by_cases h0 : x j = 0
  · simp [h0]
  · have hs : a*x j+b*x j=x j := congrFun (congrArg Prod.fst he) j
    have hh : a • (x j • w j) + b • (x j • z j) = x j • y j :=
      congrFun (congrArg Prod.snd he) j
    rw [← mul_smul,← mul_smul] at hh
    have hh' : (a*x j) • w j + (b*x j) • z j = (a*x j+b*x j) • y j :=
      hh.trans (congrArg (fun c : ℝ => c • y j) hs.symm)
    have haj : 0<a*x j := mul_pos ha (lt_of_le_of_ne (hn j) (Ne.symm h0))
    have hbj : 0≤b*x j := mul_nonneg hb (hn j)
    rw [extreme_weighted_component (Z j) (hy j hj) (hw j) (fun _ => hz j) haj hbj hh']

theorem pinned_slot_readout (x : Base I) (y w : ∀ i, V i)
    (i : I) (hi : x i ≠ 0) (f : ∀ i, V i →ₗ[ℝ] U)
    (B : Carrier V →ₗ[ℝ] U) (D : Base I →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (he : B (asm x w) = B (asm x y))
    (ha : ∀ j, j ≠ i → x j • w j = x j • y j) :
    f i (w i) = f i (y i) := by
  rw [hB,hB] at he
  have hs := isolate_sum_term i (add_left_cancel he) (fun j hj => by
    simpa only [map_smul] using congrArg (f j) (ha j hj))
  exact (smul_right_inj hi).mp hs

theorem anchored_local_slice_extreme (P : Set (Base I)) (Z : ∀ i, Set (V i))
    (x : Base I) (y : ∀ i, V i) (i : I) (f : ∀ i, V i →ₗ[ℝ] U)
    (D : Base I →ₗ[ℝ] U) (B : Carrier V →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (hx : x ∈ extremePoints ℝ P) (hn : ∀ j, 0 ≤ x j) (hi : x i ≠ 0)
    (hy : ∀ j, j ≠ i → y j ∈ extremePoints ℝ (Z j))
    (hyi : y i ∈ extremePoints ℝ (Z i ∩ Fiber (f i) (f i (y i)))) :
    asm x y ∈ extremePoints ℝ (Joint P Z ∩ Fiber B (B (asm x y))) := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨⟨⟨x,(mem_extremePoints.mp hx).1,y,?_,rfl⟩,rfl⟩,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      exact (mem_extremePoints.mp hyi).1.1
    · exact (mem_extremePoints.mp (hy j hj)).1
  · intro p hp q hq hs
    obtain ⟨⟨u,hu,w,hw,rfl⟩,hp⟩ := hp
    obtain ⟨⟨v,hv,z,hz,rfl⟩,hq⟩ := hq
    obtain ⟨a,b,ha,hb,hab,he⟩ := hs
    obtain ⟨hux,hvx⟩ := (mem_extremePoints.mp hx).2 u hu v hv
      ⟨a,b,ha,hb,hab,congrArg Prod.fst he⟩
    subst u
    subst v
    have hwfix := anchor_other_slots Z x y w z i a b hn ha hb.le hy hw hz he
    have he' : b • asm x z + a • asm x w = asm x y := by rw [add_comm,he]
    have hzfix := anchor_other_slots Z x y z w i b a hn hb ha.le hy hz hw he'
    have hwi := pinned_slot_readout x y w i hi f B D hB hp hwfix
    have hzi := pinned_slot_readout x y z i hi f B D hB hq hzfix
    have hcomb : a • (x i • w i) + b • (x i • z i) = x i • y i :=
      congrFun (congrArg Prod.snd he) i
    rw [smul_comm a (x i),smul_comm b (x i),← smul_add] at hcomb
    have hlocal : a • w i + b • z i = y i := (smul_right_inj hi).mp hcomb
    have hwy := (mem_extremePoints_iff_left.mp hyi).2 (w i) ⟨hw i,hwi⟩
      (z i) ⟨hz i,hzi⟩ ⟨a,b,ha,hb,hab,hlocal⟩
    apply Prod.ext
    · rfl
    · ext j
      change x j • w j = x j • y j
      by_cases hj : j=i
      · subst j
        rw [hwy]
      · exact hwfix j hj

theorem anchored_local_export_obstruction (X : Set (Base I)) (A : ∀ i, Set (V i))
    (x : Base I) (y : ∀ i, V i) (i : I) (f : ∀ i, V i →ₗ[ℝ] U)
    (D : Base I →ₗ[ℝ] U) (B : Carrier V →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (hn : ∀ x ∈ X, ∀ j, 0 ≤ x j)
    (hx : x ∈ extremePoints ℝ (convexHull ℝ X)) (hi : x i ≠ 0)
    (hy : ∀ j, j ≠ i → y j ∈ extremePoints ℝ (convexHull ℝ (A j)))
    (hyi : y i ∈ extremePoints ℝ
      (convexHull ℝ (A i) ∩ Fiber (f i) (f i (y i))))
    (hbad : y i ∉ A i) :
    convexHull ℝ (Joint X A ∩ Fiber B (B (asm x y))) ≠
      convexHull ℝ (Joint X A) ∩ Fiber B (B (asm x y)) := by
  intro h
  have he := anchored_local_slice_extreme (convexHull ℝ X)
    (fun j => convexHull ℝ (A j)) x y i f D B hB hx
    (hull_nonneg X hn x (mem_extremePoints.mp hx).1) hi hy hyi
  rw [← exact_perspective_hull X A hn,← h] at he
  obtain ⟨⟨u,_,w,hw,heq⟩,_⟩ := extremePoints_convexHull_subset he
  have hux : u = x := congrArg Prod.fst heq
  subst u
  have hwi : x i • w i = x i • y i := congrFun (congrArg Prod.snd heq) i
  exact hbad ((smul_right_inj hi).mp hwi ▸ hw i)
end Anchor
section Classification
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable {U : Type*} [AddCommGroup U] [Module ℝ U]

omit [Fintype I] in
theorem binary_vertex_extreme (X : Set (Base I)) (x : Base I) (hx : x ∈ X)
    (hbin : ∀ u ∈ X, ∀ i, u i = 0 ∨ u i = 1) :
    x ∈ extremePoints ℝ (convexHull ℝ X) := by
  have hn : ∀ u ∈ convexHull ℝ X, ∀ i, 0 ≤ u i :=
    hull_nonneg X (fun u hu i => by rcases hbin u hu i with h | h <;> simp [h])
  have hp : ∀ u ∈ convexHull ℝ X, ∀ i, u i ≤ 1 := by
    intro u hu i
    exact hull_linear_bound X (LinearMap.proj i) 1
      (fun v hv => by change v i ≤ 1; rcases hbin v hv i with h | h <;> simp [h]) u hu
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ _ hx,?_⟩
  intro u hu v hv hs
  obtain ⟨a,b,ha,hb,hab,he⟩ := hs
  ext i
  have hh : a*u i+b*v i = x i := congrFun he i
  rcases hbin x hx i with h | h
  · rw [h] at hh ⊢
    have h₁ := mul_nonneg ha.le (hn u hu i)
    have h₂ := mul_nonneg hb.le (hn v hv i)
    have hzero : a*u i = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left ha.ne'
  · rw [h] at hh ⊢
    have h₁ := mul_nonneg ha.le (sub_nonneg.mpr (hp u hu i))
    have h₂ := mul_nonneg hb.le (sub_nonneg.mpr (hp v hv i))
    have hh' : a*(1-u i)+b*(1-v i)=0 := by nlinarith
    have hzero : a*(1-u i)=0 := by linarith
    have hval := (mul_eq_zero.mp hzero).resolve_left ha.ne'
    linarith

def ActualEdge (X : Set (Base I)) (u v : Base I) : Prop :=
  u ∈ X ∧ v ∈ X ∧ ∃ x ∈ convexHull ℝ X, x ∉ X ∧ ChordLine (convexHull ℝ X) x (v-u)

theorem path_value_constant {E T : Type*} (R : E → E → Prop) (f : E → T)
    (h : ∀ u v, R u v → f u = f v) {x y : E} (p : Relation.ReflTransGen R x y) :
    f x = f y := by
  induction p with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (h _ _ hstep)

theorem actual_edge_annihilation (X : Set (Base I)) (A : ∀ i, Set (V i))
    (B : Carrier V →ₗ[ℝ] U) (y : ∀ i, V i)
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (hy : ∀ i, y i ∈ extremePoints ℝ (convexHull ℝ (A i)))
    (hex : ∀ r : U, convexHull ℝ (Joint X A ∩ Fiber B r) =
      convexHull ℝ (Joint X A) ∩ Fiber B r)
    {u v : Base I} (he : ActualEdge X u v) :
    B (asm u y) = B (asm v y) := by
  obtain ⟨_,_,x,hx,hnot,hline⟩ := he
  have h := exact_all_slices_edge_annihilation X A x (v-u) y B hx hnot hn hy hline hex
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact h.symm

omit [Fintype I] in
theorem changed_slot_has_edge (X : Set (Base I)) (i : I)
    (hconn : ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (ActualEdge X) u v)
    (hvar : ∃ u ∈ X, ∃ v ∈ X, u i ≠ v i) :
    ∃ u v, ActualEdge X u v ∧ u i ≠ v i := by
  obtain ⟨u,hu,v,hv,hn⟩ := hvar
  by_contra h
  push_neg at h
  exact hn (path_value_constant (ActualEdge X) (fun x => x i) h (hconn u hu v hv))

theorem changing_slot_extreme_constancy (X : Set (Base I)) (A : ∀ i, Set (V i))
    (B : Carrier V →ₗ[ℝ] U) (D : Base I →ₗ[ℝ] U) (f : ∀ i, V i →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (w : ∀ i, V i) (hw : ∀ i, w i ∈ extremePoints ℝ (convexHull ℝ (A i)))
    (hex : ∀ r : U, convexHull ℝ (Joint X A ∩ Fiber B r) =
      convexHull ℝ (Joint X A) ∩ Fiber B r)
    (u v : Base I) (he : ActualEdge X u v) (i : I) (hi : u i ≠ v i)
    (a : V i) (ha : a ∈ extremePoints ℝ (convexHull ℝ (A i))) :
    f i a = f i (w i) := by
  classical
  let y := Function.update w i a
  have hyi : y i = a := by simp [y]
  have hyj : ∀ j, j ≠ i → y j = w j := by intro j h; simp [y,h]
  have hy : ∀ j, y j ∈ extremePoints ℝ (convexHull ℝ (A j)) := by
    intro j
    by_cases h : j=i
    · subst j; simpa [hyi] using ha
    · rw [hyj j h]; exact hw j
  obtain ⟨_,_,x,hx,hnot,hline⟩ := he
  have h₁ := exact_all_slices_edge_annihilation X A x (v-u) w B hx hnot hn hw hline hex
  have h₂ := exact_all_slices_edge_annihilation X A x (v-u) y B hx hnot hn hy hline hex
  change B (asm (v-u) w) = 0 at h₁
  change B (asm (v-u) y) = 0 at h₂
  rw [hB] at h₁ h₂
  have hsum := add_left_cancel (h₂.trans h₁.symm)
  have hh := isolate_sum_term i hsum (fun j hj => by rw [hyj j hj])
  have hne : (v-u) i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  exact (smul_right_inj hne).mp (by simpa [hyi] using hh)

theorem used_local_slice_exact (X : Set (Base I)) (A : ∀ i, Set (V i))
    (B : Carrier V →ₗ[ℝ] U) (D : Base I →ₗ[ℝ] U) (f : ∀ i, V i →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (hn : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (w : ∀ i, V i) (hw : ∀ i, w i ∈ extremePoints ℝ (convexHull ℝ (A i)))
    (hex : ∀ r : U, convexHull ℝ (Joint X A ∩ Fiber B r) =
      convexHull ℝ (Joint X A) ∩ Fiber B r)
    (i : I) (x : Base I) (hx : x ∈ extremePoints ℝ (convexHull ℝ X)) (hi : x i ≠ 0)
    (r : U)
    (hgen : convexHull ℝ (extremePoints ℝ (convexHull ℝ (A i) ∩ Fiber (f i) r)) =
        convexHull ℝ (A i) ∩ Fiber (f i) r) :
    convexHull ℝ (A i ∩ Fiber (f i) r) = convexHull ℝ (A i) ∩ Fiber (f i) r := by
  classical
  apply Subset.antisymm (hull_fiber_subset _ _ _)
  rw [← hgen]
  apply convexHull_mono
  intro a ha
  have hr := (mem_extremePoints.mp ha).1.2
  change f i a = r at hr
  refine ⟨?_,hr⟩
  by_contra hbad
  let y := Function.update w i a
  have hyi : y i = a := by simp [y]
  have hyj : ∀ j, j ≠ i → y j = w j := by intro j h; simp [y,h]
  have hy : ∀ j, j ≠ i → y j ∈ extremePoints ℝ (convexHull ℝ (A j)) :=
    fun j hj => hyj j hj ▸ hw j
  have hyp : y i ∈ extremePoints ℝ
      (convexHull ℝ (A i) ∩ Fiber (f i) (f i (y i))) := by
    simpa [hyi,hr] using ha
  have hf := anchored_local_export_obstruction X A x y i f D B hB hn hx hi hy hyp
      (by simpa [hyi] using hbad)
  exact hf (hex _)

theorem universal_context_exact_iff (X : Set (Base I)) (A : ∀ i, Set (V i))
    (f : ∀ i, V i →ₗ[ℝ] U) (D : Base I →ₗ[ℝ] U) (B : Carrier V →ₗ[ℝ] U)
    (hB : ∀ x : Base I, ∀ y : ∀ i, V i,
      B (asm x y) = D x + ∑ j, x j • f j (y j))
    (hbin : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1)
    (hused : ∀ i, ∃ x ∈ X, x i ≠ 0)
    (hconn : ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (ActualEdge X) u v)
    (hExt : ∀ i, (extremePoints ℝ (convexHull ℝ (A i))).Nonempty)
    (hGen : ∀ i, convexHull ℝ (extremePoints ℝ (convexHull ℝ (A i))) = convexHull ℝ (A i))
    (hSliceGen : ∀ i r,
      convexHull ℝ (extremePoints ℝ (convexHull ℝ (A i) ∩ Fiber (f i) r)) =
        convexHull ℝ (A i) ∩ Fiber (f i) r) :
    (∀ r : U, convexHull ℝ (Joint X A ∩ Fiber B r) =
        convexHull ℝ (Joint X A) ∩ Fiber B r) ↔
    ∃ w : (i : I) → V i, (∀ i, w i ∈ A i) ∧
      (∀ i, (∃ u ∈ X, ∃ v ∈ X, u i ≠ v i) → ∀ a ∈ A i, f i a = f i (w i)) ∧
      (∀ x ∈ X, ∀ u ∈ X, B (asm x w) = B (asm u w)) ∧
      (∀ i r, convexHull ℝ (A i ∩ Fiber (f i) r) = convexHull ℝ (A i) ∩ Fiber (f i) r) := by
  classical
  have hn : ∀ x ∈ X, ∀ i, 0 ≤ x i := by
    intro x hx i
    rcases hbin x hx i with h | h <;> simp [h]
  constructor
  · intro hex
    choose w hw using hExt
    refine ⟨w,fun i => extremePoints_convexHull_subset (hw i),?_,?_,?_⟩
    · intro i hvar a ha
      obtain ⟨u,v,he,hne⟩ := changed_slot_has_edge X i hconn hvar
      have hconst : ∀ y ∈ extremePoints ℝ (convexHull ℝ (A i)), f i y = f i (w i) :=
        fun y hy => changing_slot_extreme_constancy X A B D f hB hn w hw hex u v he i hne y hy
      exact linear_const_hull _ (f i) (f i (w i)) hconst a
        (by rw [hGen i]; exact subset_convexHull ℝ _ ha)
    · intro x hx u hu
      exact path_value_constant (ActualEdge X) (fun v => B (asm v w))
        (fun _ _ he => actual_edge_annihilation X A B w hn hw hex he) (hconn x hx u hu)
    · intro i r
      obtain ⟨x,hx,hi⟩ := hused i
      exact used_local_slice_exact X A B D f hB hn w hw hex i x
        (binary_vertex_extreme X x hx hbin) hi r (hSliceGen i r)
  · rintro ⟨w,hw,hLocal,hAgg,hLE⟩ r
    apply uniform_from_actual_fibers X A f B hn hLE
    · intro x y z h
      rw [hB,hB]
      simp_rw [h]
    · exact base_invariance_from_slot_constancy X A f B D hB w hw hLocal hAgg
end Classification
section Certificates
variable {I : Type*} [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable {W : I → Type*} {M : Type*}
def Price (c : Base I) (a : ∀ i, V i →ₗ[ℝ] ℝ) (p : Carrier V) : ℝ :=
  ∑ i, (c i * p.1 i + a i (p.2 i))
def MasterPrice (c l : Base I) (x : Base I) : ℝ :=
  ∑ i, x i * (c i+l i)
def ValidRecord (T : Set M) (S : ∀ i, Set (W i))
    (encode : M → Base I) (m : M) (w : ∀ i, W i) : Prop :=
  m ∈ T ∧ ∀ i, encode m i ≠ 0 → w i ∈ S i
def RecordFeature (encode : M → Base I) (phi : ∀ i, W i → V i)
    (m : M) (w : ∀ i, W i) : Carrier V :=
  asm (encode m) (fun i => phi i (w i))

omit [Fintype I] in
theorem exact_record_image (T : Set M) (S : ∀ i, Set (W i))
    (encode : M → Base I) (phi : ∀ i, W i → V i) (hW : ∀ i, Nonempty (W i)) :
    {p | ∃ m w, ValidRecord T S encode m w ∧ RecordFeature encode phi m w = p} =
      ActiveJoint (encode '' T) (fun i => phi i '' S i) := by
  classical
  ext p
  constructor
  · rintro ⟨m,w,hm,rfl⟩
    exact ⟨encode m,⟨m,hm.1,rfl⟩,fun i => phi i (w i),
      fun i hi => ⟨w i,hm.2 i hi,rfl⟩,rfl⟩
  · rintro ⟨x,⟨m,hm,rfl⟩,y,hy,rfl⟩
    have hw : ∀ i, encode m i ≠ 0 → ∃ wi ∈ S i, phi i wi = y i := hy
    let w : (i : I) → W i := fun i =>
      if hi : encode m i ≠ 0 then Classical.choose (hw i hi) else Classical.choice (hW i)
    refine ⟨m,w,⟨hm,?_⟩,?_⟩
    · intro i hi
      simpa [w,hi] using (Classical.choose_spec (hw i hi)).1
    · apply Prod.ext
      · rfl
      · ext i
        change encode m i • phi i (w i) = encode m i • y i
        by_cases hi : encode m i = 0
        · simp [hi]
        · have h := (Classical.choose_spec (hw i hi)).2
          rw [show w i = Classical.choose (hw i hi) by simp [w,hi],h]

theorem price_gap_identity (c l : Base I) (a : ∀ i, V i →ₗ[ℝ] ℝ)
    (x : Base I) (y : ∀ i, V i) :
    Price c a (asm x y) =
      MasterPrice c l x + ∑ i, x i * (a i (y i) - l i) := by
  unfold Price MasterPrice
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change c i * x i + a i (x i • y i) =
    x i * (c i + l i) + x i * (a i (y i) - l i)
  rw [map_smul]
  change c i * x i + x i * a i (y i) = _
  ring

theorem priced_lower_with_original_witnesses (T : Set M) (S : ∀ i, Set (W i))
    (encode : M → Base I) (phi : ∀ i, W i → V i)
    (c l : Base I) (a : ∀ i, V i →ₗ[ℝ] ℝ) (m : M) (w : ∀ i, W i)
    (hv : ValidRecord T S encode m w)
    (hn : ∀ m ∈ T, ∀ i, 0 ≤ encode m i)
    (hl : ∀ i, ∀ wi ∈ S i, l i ≤ a i (phi i wi)) :
    MasterPrice c l (encode m) ≤ Price c a (RecordFeature encode phi m w) := by
  unfold RecordFeature
  rw [price_gap_identity c l]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : encode m i = 0
  · simp [hi]
  · exact mul_nonneg (hn m hv.1 i) (sub_nonneg.mpr (hl i _ (hv.2 i hi)))

theorem priced_zero_gap_iff (T : Set M) (S : ∀ i, Set (W i))
    (encode : M → Base I) (phi : ∀ i, W i → V i)
    (c l : Base I) (a : ∀ i, V i →ₗ[ℝ] ℝ) (m : M) (w : ∀ i, W i)
    (hv : ValidRecord T S encode m w)
    (hn : ∀ m ∈ T, ∀ i, 0 ≤ encode m i)
    (hl : ∀ i, ∀ wi ∈ S i, l i ≤ a i (phi i wi)) :
    Price c a (RecordFeature encode phi m w) = MasterPrice c l (encode m) ↔
      ∀ i, encode m i ≠ 0 → a i (phi i (w i)) = l i := by
  unfold RecordFeature
  rw [price_gap_identity c l]
  have hnn : ∀ i, 0 ≤ encode m i * (a i (phi i (w i)) - l i) := by
    intro i
    by_cases hi : encode m i = 0
    · simp [hi]
    · exact mul_nonneg (hn m hv.1 i) (sub_nonneg.mpr (hl i _ (hv.2 i hi)))
  constructor
  · intro h i hi
    have hs : (∑ j, encode m j * (a j (phi j (w j)) - l j)) = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hs i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hi)
  · intro h
    have hs : (∑ j, encode m j * (a j (phi j (w j)) - l j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : encode m j = 0
      · simp [hj]
      · simp [h j hj]
    rw [hs,add_zero]

theorem exact_heterogeneous_priced_optimum (T : Set M) (S : ∀ i, Set (W i))
    (encode : M → Base I) (phi : ∀ i, W i → V i)
    (c l : Base I) (a : ∀ i, V i →ₗ[ℝ] ℝ) (mstar : M) (wstar : ∀ i, W i)
    (hv : ValidRecord T S encode mstar wstar)
    (hn : ∀ m ∈ T, ∀ i, 0 ≤ encode m i)
    (hl : ∀ i, ∀ wi ∈ S i, l i ≤ a i (phi i wi))
    (ht : ∀ i, encode mstar i ≠ 0 → a i (phi i (wstar i)) = l i)
    (hm : ∀ m ∈ T, MasterPrice c l (encode mstar) ≤ MasterPrice c l (encode m)) :
    Price c a (RecordFeature encode phi mstar wstar) = MasterPrice c l (encode mstar) ∧
    ∀ m w, ValidRecord T S encode m w →
      Price c a (RecordFeature encode phi mstar wstar) ≤ Price c a (RecordFeature encode phi m w) := by
  have he := (priced_zero_gap_iff T S encode phi c l a mstar wstar hv hn hl).mpr ht
  refine ⟨he,?_⟩
  intro m w h
  rw [he]
  exact (hm m h.1).trans (priced_lower_with_original_witnesses T S encode phi c l a m w h hn hl)

end Certificates
section ExposingChains
variable {E U : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup U] [Module ℝ U]
def ExposeChain (B : E →ₗ[ℝ] U) (r : U) :
    List (U →ₗ[ℝ] ℝ) → Set E → Set E
  | [], S => S
  | l :: ls, S => ExposeChain B r ls (S ∩ Fiber (l.comp B) (l r))
def QualChain (B : E →ₗ[ℝ] U) (r : U) :
    List (U →ₗ[ℝ] ℝ) → Set E → Prop
  | [], _ => True
  | l :: ls, S => (∀ p ∈ S, l (B p) ≤ l r) ∧
      QualChain B r ls (S ∩ Fiber (l.comp B) (l r))

theorem exposure_chain_retains_actual_fiber (B : E →ₗ[ℝ] U) (r : U)
    (ls : List (U →ₗ[ℝ] ℝ)) (S : Set E) :
    ExposeChain B r ls S ∩ Fiber B r = S ∩ Fiber B r := by
  induction ls generalizing S with
  | nil => rfl
  | cons l ls ih =>
    change ExposeChain B r ls (S ∩ Fiber (l.comp B) (l r)) ∩ Fiber B r = _
    rw [ih]
    ext p
    constructor
    · intro h
      exact ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,congrArg l h.2⟩,h.2⟩

theorem exposure_chain_hull (B : E →ₗ[ℝ] U) (r : U)
    (ls : List (U →ₗ[ℝ] ℝ)) (S : Set E) (h : QualChain B r ls S) :
    convexHull ℝ (ExposeChain B r ls S) = ExposeChain B r ls (convexHull ℝ S) := by
  induction ls generalizing S with
  | nil => rfl
  | cons l ls ih =>
    change (∀ p ∈ S, l (B p) ≤ l r) ∧
      QualChain B r ls (S ∩ Fiber (l.comp B) (l r)) at h
    exact (ih _ h.2).trans (congrArg (ExposeChain B r ls)
      (exposed_hull S (l.comp B) (l r) h.1))

theorem convex_price_chain_lower_reflects (B : E →ₗ[ℝ] U) (r : U)
    (ls : List (U →ₗ[ℝ] ℝ)) (S : Set E) (h : QualChain B r ls S)
    (price : E →ₗ[ℝ] ℝ) (l : U →ₗ[ℝ] ℝ) (b : ℝ)
    (hb : ∀ p ∈ ExposeChain B r ls S, b ≤ price p - l (B p) + l r) :
    ∀ p ∈ convexHull ℝ S ∩ Fiber B r, b ≤ price p := by
  intro p hp
  have hp' : p ∈ ExposeChain B r ls (convexHull ℝ S) ∩ Fiber B r := by
    rwa [exposure_chain_retains_actual_fiber]
  have hp'' : p ∈ convexHull ℝ (ExposeChain B r ls S) := by
    rw [exposure_chain_hull B r ls S h]
    exact hp'.1
  have hh : ∀ q ∈ ExposeChain B r ls S, (l.comp B - price) q ≤ l r - b := by
    intro q hq
    change l (B q) - price q ≤ l r - b
    linarith [hb q hq]
  have hj := hull_linear_bound _ (l.comp B - price) (l r - b) hh p hp''
  change l (B p) - price p ≤ l r - b at hj
  rw [show B p = r from hp.2] at hj
  linarith
end ExposingChains

end TypedConvexExport
