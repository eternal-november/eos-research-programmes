import Mathlib

open Set Filter Topology BigOperators
namespace ExactOptimizerEvidence

section FiniteEvidence
variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

def Remaining (U : I → Set X) : Set X := (⋃ i, U i)ᶜ

def FiniteExclusion (U : I → Set X) (B : Set X) : Prop :=
  ∃ T : Finset I, B ⊆ ⋃ i ∈ T, U i

theorem finite_exclusion_exact (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (U i))
    (B : Set X) :
    FiniteExclusion U B ↔ Disjoint (closure B) (Remaining U) := by
  classical
  constructor
  · rintro ⟨T,hT⟩
    have hh : closure B ⊆ ⋃ i ∈ T, U i :=
      closure_minimal hT (isClosed_biUnion_finset fun i _ => hc i)
    apply Set.disjoint_left.mpr
    intro x hx hk
    apply hk
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hh hx)
    obtain ⟨_,hx'⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,hx'⟩
  · intro h
    have hsub : closure B ⊆ ⋃ i, U i := by
      intro x hx
      by_contra hn
      exact Set.disjoint_left.mp h hx hn
    obtain ⟨T,hT⟩ := isClosed_closure.isCompact.elim_finite_subcover U ho hsub
    exact ⟨T,subset_closure.trans hT⟩

theorem finite_exclusion_closed (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (U i))
    (B : Set X) (hB : IsClosed B) :
    FiniteExclusion U B ↔ Disjoint B (Remaining U) := by
  rw [finite_exclusion_exact U ho hc,hB.closure_eq]

theorem no_finite_exclusion_of_boundary (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (U i))
    (B : Set X) (x : X) (hx : x ∈ closure B) (hk : x ∈ Remaining U) :
    ¬ FiniteExclusion U B := by
  intro h
  exact Set.disjoint_left.mp ((finite_exclusion_exact U ho hc B).mp h) hx hk

theorem strict_lower_finite_exclusion (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (U i))
    (f : X → ℝ) (hf : Continuous f) (r : ℝ)
    (h : ∀ x ∈ Remaining U, r < f x) :
    FiniteExclusion U {x | f x < r} := by
  apply (finite_exclusion_exact U ho hc _).mpr
  have hle : closure {x : X | f x < r} ⊆ {x | f x ≤ r} :=
    closure_minimal (fun x hx => show f x ≤ r from le_of_lt (show f x < r from hx)) (isClosed_le hf continuous_const)
  exact Set.disjoint_left.mpr fun x hx hk => (not_le_of_gt (h x hk)) (hle hx)

theorem exact_lower_if_no_boundary (U : I → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsClosed (U i))
    (f : X → ℝ) (r : ℝ) :
    FiniteExclusion U {x | f x < r} ↔
      ∀ x ∈ Remaining U, x ∉ closure {x | f x < r} := by
  rw [finite_exclusion_exact U ho hc]
  exact ⟨fun h _ hx hy => Set.disjoint_left.mp h hy hx,
    fun h => Set.disjoint_left.mpr fun x hx hy => h x hy hx⟩

theorem finite_exclusion_implies_lower (U : I → Set X)
    (f : X → ℝ) (r : ℝ) (h : FiniteExclusion U {x | f x < r}) :
    ∀ x ∈ Remaining U, r ≤ f x := by
  rintro x hx
  apply le_of_not_gt
  intro hl
  obtain ⟨T,hT⟩ := h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT hl)
  obtain ⟨_,hxi⟩ := Set.mem_iUnion.mp hi
  exact hx (Set.mem_iUnion.mpr ⟨i,hxi⟩)

theorem finite_clause_consequence (C : I → Set X) (hC : ∀ i, IsClopen (C i))
    (Q : Set X) (hQ : IsClopen Q) (h : (⋂ i, C i) ⊆ Q) :
    ∃ T : Finset I, (⋂ i ∈ T, C i) ⊆ Q := by
  classical
  let U : I → Set X := fun i => (C i)ᶜ
  have hR : Remaining U = ⋂ i, C i := by
    ext x
    simp [Remaining,U]
  have hd : Disjoint Qᶜ (Remaining U) := by
    rw [hR]
    exact Set.disjoint_left.mpr fun x hx hy => hx (h hy)
  have he := (finite_exclusion_closed U (fun i => (hC i).1.isOpen_compl)
     (fun i => (hC i).2.isClosed_compl) Qᶜ hQ.2.isClosed_compl).mpr hd
  obtain ⟨T,hT⟩ := he
  refine ⟨T,?_⟩
  intro x hx
  by_contra hn
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT hn)
  obtain ⟨hiT,hxi⟩ := Set.mem_iUnion.mp hi
  exact hxi (Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hiT)

end FiniteEvidence

section Reflect
variable {X Y : Type*}

def AllTrue (S : Set X) (Q : Set X) : Prop := S ⊆ Q

theorem actual_reduct_sound (A : Set X) (B : Set Y) (r : Y → X)
    (hr : r '' B ⊆ A) (Q : Set X) (hQ : AllTrue A Q) :
    AllTrue B (r ⁻¹' Q) := by
  intro y hy
  exact hQ (hr ⟨y,hy,rfl⟩)

theorem actual_reduct_reflect_surjective (A : Set X) (B : Set Y) (r : Y → X)
    (hr : r '' B = A) (Q : Set X) (hQ : AllTrue B (r ⁻¹' Q)) :
    AllTrue A Q := by
  intro x hx
  rw [← hr] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact hQ hy

theorem finite_grade_reflection_counterexample (A : Set X) (B : Set Y) (r : Y → X)
    (Q : Set X) (x : X) (hx : x ∈ A) (hnot : x ∉ Q)
    (hQ : r '' B ⊆ Q) :
    AllTrue B (r ⁻¹' Q) ∧ ¬ AllTrue A Q := by
  exact ⟨fun y hy => hQ ⟨y,hy,rfl⟩,fun h => hnot (h hx)⟩

theorem compact_open_coverage_iff [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (A : Set X) (B : Set Y) (r : Y → X)
    (hB : IsCompact B) (hr : Continuous r) (hle : r '' B ⊆ A) :
    r '' B = A ↔
      ∀ O : Set X, IsOpen O → (O ∩ A).Nonempty → (O ∩ r '' B).Nonempty := by
  constructor
  · intro h O _ hO
    simpa [h] using hO
  · intro h
    apply Set.Subset.antisymm hle
    intro x hx
    by_contra hn
    let O := (r '' B)ᶜ
    have ho : IsOpen O := (hB.image hr).isClosed.isOpen_compl
    obtain ⟨z,hz⟩ := h O ho ⟨x,hn,hx⟩
    exact hz.1 hz.2

end Reflect

section Minima
variable {X Y : Type*}

def IsOpt (S : Set X) (f : X → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y

def OptSet (S : Set X) (f : X → ℝ) : Set X := {x | IsOpt S f x}

theorem compact_attains [TopologicalSpace X] (S : Set X) (f : X → ℝ)
    (hS : IsCompact S) (hne : S.Nonempty) (hf : Continuous f) :
    (OptSet S f).Nonempty := by
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
  exact ⟨x,hx,hmin⟩

theorem optimizer_same_value (S : Set X) (f : X → ℝ)
    (x y : X) (hx : IsOpt S f x) (hy : IsOpt S f y) :
    f x = f y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

theorem lifted_optimizer (A : Set X) (B : Set Y) (r : Y → X)
    (f : X → ℝ) (g : Y → ℝ) (hr : r '' B ⊆ A)
    (hcost : ∀ y∈B, g y = f (r y)) (y : Y)
    (hy : y∈B) (hopt : IsOpt A f (r y)) :
    IsOpt B g y := by
  refine ⟨hy,?_⟩
  intro z hz
  rw [hcost y hy,hcost z hz]
  exact hopt.2 _ (hr ⟨z,hz,rfl⟩)

theorem optimum_value_mono (A : Set X) (B : Set Y) (r : Y → X)
    (f : X → ℝ) (g : Y → ℝ) (hr : r '' B ⊆ A)
    (hcost : ∀ y∈B, g y = f (r y)) (x : X) (y : Y)
    (hx : IsOpt A f x) (hy : IsOpt B g y) :
    f x ≤ g y := by
  rw [hcost y hy.1]
  exact hx.2 _ (hr ⟨y,hy.1,rfl⟩)

theorem equal_values_opt_coverage (A : Set X) (B : Set Y) (r : Y → X)
    (f : X → ℝ) (g : Y → ℝ) (hr : r '' B ⊆ A)
    (hcost : ∀ y∈B, g y = f (r y)) (x : X) (y : Y)
    (hx : IsOpt A f x) (hy : IsOpt B g y) :
    f x = g y ↔ ∃ z∈B, IsOpt A f (r z) := by
  constructor
  · intro h
    refine ⟨y,hy.1,hr ⟨y,hy.1,rfl⟩,?_⟩
    intro a ha
    rw [← hcost y hy.1,← h]
    exact hx.2 a ha
  · rintro ⟨z,hz,hopt⟩
    have hzopt := lifted_optimizer A B r f g hr hcost z hz hopt
    rw [optimizer_same_value B g y z hy hzopt,hcost z hz]
    exact optimizer_same_value A f x (r z) hx hopt

theorem exact_opt_image_when_value_equal (A : Set X) (B : Set Y) (r : Y → X)
    (f : X → ℝ) (g : Y → ℝ) (hr : r '' B ⊆ A)
    (hcost : ∀ y∈B, g y = f (r y)) (x : X) (y : Y)
    (hx : IsOpt A f x) (hy : IsOpt B g y) (hval : f x = g y) :
    r '' OptSet B g = OptSet A f ∩ r '' B := by
  ext a
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨hr ⟨z,hz.1,rfl⟩,?_⟩,⟨z,hz.1,rfl⟩⟩
    intro t ht
    rw [← hcost z hz.1,optimizer_same_value B g z y hz hy,← hval]
    exact hx.2 t ht
  · rintro ⟨ho,⟨z,hz,rfl⟩⟩
    exact ⟨z,lifted_optimizer A B r f g hr hcost z hz ho,rfl⟩

theorem optset_closed [TopologicalSpace X] (S : Set X) (f : X → ℝ)
    (hS : IsClosed S) (hf : Continuous f) (x : X) (hx : IsOpt S f x) :
    IsClosed (OptSet S f) := by
  have he : OptSet S f = S ∩ {y | f y = f x} := by
    ext y
    constructor
    · intro hy; exact ⟨hy.1,optimizer_same_value S f y x hy hx⟩
    · rintro ⟨hy,he⟩
      exact ⟨hy,fun z hz => he ▸ hx.2 z hz⟩
  rw [he]
  exact hS.inter (isClosed_eq hf continuous_const)

noncomputable def BinaryCost (D : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ D then 0 else 1

theorem binary_prefix_min_zero_iff (S D : Set X) :
    (∃ x, IsOpt S (BinaryCost D) x ∧ BinaryCost D x = 0) ↔ (S∩D).Nonempty := by
  classical
  constructor
  · rintro ⟨x,hx,hz⟩
    refine ⟨x,hx.1,?_⟩
    by_contra hn
    simp [BinaryCost,hn] at hz
  · rintro ⟨x,hx,hd⟩
    have he : BinaryCost D x = 0 := by simp [BinaryCost,hd]
    refine ⟨x,⟨hx,?_⟩,he⟩
    intro y hy
    rw [he]
    unfold BinaryCost
    split <;> norm_num

end Minima

section Slices
variable {A X : Type*} [PartialOrder A]

def SliceDomain (a : A) (R : A → X → Prop) : Set (A×X) :=
  {v | a ≤ v.1 ∧ R v.1 v.2}

theorem minimal_slice_exact (a : A) (R : A → X → Prop) (f : A → ℝ)
    (hf : StrictMono f) (h : ∃ x, R a x) :
    OptSet (SliceDomain a R) (fun v => f v.1) =
      {v | v.1 = a ∧ R a v.2} := by
  obtain ⟨x,hx⟩ := h
  ext v
  constructor
  · intro hv
    have he : v.1 = a := by
      by_contra hn
      have hlt : a < v.1 := lt_of_le_not_ge hv.1.1 (fun hle => hn (le_antisymm hle hv.1.1))
      exact (not_le_of_gt (hf hlt)) (hv.2 (a,x) ⟨le_rfl,hx⟩)
    exact ⟨he,by simpa [he] using hv.1.2⟩
  · rintro ⟨he,hv⟩
    refine ⟨⟨by rw [he],by simpa [he] using hv⟩,?_⟩
    intro w hw
    change f v.1 ≤ f w.1
    rw [he]
    exact hf.monotone hw.1

end Slices

section Residual
variable {A : Type*} {W : Type*}

def ResidualEq (T : Set (List A)) (w : List A → A → W)
    (u v : List A) : Prop :=
  (∀ z, u++z∈T ↔ v++z∈T) ∧
  (∀ z a, (u++z)++[a]∈T → w (u++z) a = w (v++z) a)

theorem residual_refl (T : Set (List A)) (w : List A → A → W) (u : List A) :
    ResidualEq T w u u := ⟨fun _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem residual_symm (T : Set (List A)) (w : List A → A → W) {u v : List A}
    (h : ResidualEq T w u v) : ResidualEq T w v u := by
  refine ⟨fun z => (h.1 z).symm,?_⟩
  intro z a hz
  have hza : u++(z++[a])∈T := (h.1 (z++[a])).mpr (by simpa [List.append_assoc] using hz)
  exact (h.2 z a (by simpa [List.append_assoc] using hza)).symm

theorem residual_trans (T : Set (List A)) (w : List A → A → W) {u v z : List A}
    (h : ResidualEq T w u v) (h' : ResidualEq T w v z) :
    ResidualEq T w u z := by
  refine ⟨fun l => (h.1 l).trans (h'.1 l),?_⟩
  intro l a hl
  have hv : v++(l++[a])∈T := (h.1 (l++[a])).mp (by simpa [List.append_assoc] using hl)
  exact (h.2 l a hl).trans (h'.2 l a (by simpa [List.append_assoc] using hv))

theorem residual_current_membership (T : Set (List A)) (w : List A → A → W)
    {u v : List A} (h : ResidualEq T w u v) : u∈T ↔ v∈T := by
  simpa using h.1 []

theorem residual_next_membership (T : Set (List A)) (w : List A → A → W)
    {u v : List A} (h : ResidualEq T w u v) (a : A) :
    u++[a]∈T ↔ v++[a]∈T := h.1 [a]

theorem residual_weight (T : Set (List A)) (w : List A → A → W)
    {u v : List A} (h : ResidualEq T w u v) (a : A) (ha : u++[a]∈T) :
    w u a = w v a := by simpa using h.2 [] a (by simpa using ha)

theorem residual_right_congruence (T : Set (List A)) (w : List A → A → W)
    {u v : List A} (h : ResidualEq T w u v) (l : List A) :
    ResidualEq T w (u++l) (v++l) := by
  refine ⟨fun z => by simpa [List.append_assoc] using h.1 (l++z),?_⟩
  intro z a hz
  simpa [List.append_assoc] using h.2 (l++z) a (by simpa [List.append_assoc] using hz)

def ResidualSetoid (T : Set (List A)) (w : List A → A → W) : Setoid (List A) where
  r := ResidualEq T w
  iseqv := ⟨residual_refl T w,residual_symm T w,residual_trans T w⟩

def ResidualStep (T : Set (List A)) (w : List A → A → W) (a : A) :
    Quotient (ResidualSetoid T w) → Quotient (ResidualSetoid T w) :=
  Quotient.lift (fun u => Quotient.mk _ (u++[a]))
    (fun u v h => Quotient.sound (residual_right_congruence T w h [a]))

theorem residual_step_exact (T : Set (List A)) (w : List A → A → W)
    (u : List A) (a : A) :
    ResidualStep T w a (Quotient.mk _ u) = Quotient.mk _ (u++[a]) := rfl

end Residual

section Discount

def Discount (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, g i

def Slack (g c v : ℕ → ℝ) (n : ℕ) : ℝ :=
  c n + g n * v (n+1) - v n

theorem discount_zero (g : ℕ → ℝ) : Discount g 0 = 1 := by simp [Discount]

theorem discount_succ (g : ℕ → ℝ) (n : ℕ) :
    Discount g (n+1) = Discount g n * g n := by simp [Discount,Finset.prod_range_succ]

theorem discount_nonnegative (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    0 ≤ Discount g n := by
  induction n with
  | zero => simp [discount_zero]
  | succ n ih => rw [discount_succ]; exact mul_nonneg ih (hg n)

theorem discount_positive (g : ℕ → ℝ) (hg : ∀ i, 0 < g i) (n : ℕ) :
    0 < Discount g n := by
  induction n with
  | zero => simp [discount_zero]
  | succ n ih => rw [discount_succ]; exact mul_pos ih (hg n)

theorem discount_le_pow (g : ℕ → ℝ) (d : ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ d) (n : ℕ) :
    Discount g n ≤ d^n := by
  induction n with
  | zero => simp [discount_zero]
  | succ n ih =>
    rw [discount_succ,pow_succ]
    exact mul_le_mul ih (hg n).2 (hg n).1 (pow_nonneg ((hg 0).1.trans (hg 0).2) _)

theorem bounded_tail_zero (g v : ℕ → ℝ) (d M : ℝ) (hd : d < 1)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ d) (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) :
    Tendsto (fun n => Discount g n * v n) atTop (nhds 0) := by
  have hd0 : 0 ≤ d := (hg 0).1.trans (hg 0).2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd).mul_const M
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using ht)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (discount_nonnegative g (fun i => (hg i).1) n)]
  exact mul_le_mul (discount_le_pow g d hg n) (hv n) (abs_nonneg _) (pow_nonneg hd0 _)

theorem bounded_discount_summable (g c : ℕ → ℝ) (d M : ℝ) (hd : d < 1)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ d) (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) :
    Summable fun n => Discount g n * c n := by
  have hd0 : 0 ≤ d := (hg 0).1.trans (hg 0).2
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hd0 hd).mul_right M)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (discount_nonnegative g (fun i => (hg i).1) n)]
  exact mul_le_mul (discount_le_pow g d hg n) (hc n) (abs_nonneg _) (pow_nonneg hd0 _)

theorem finite_discount_telescoping (g c v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, Discount g i * c i) =
      v 0 - Discount g n * v n +
        ∑ i ∈ Finset.range n, Discount g i * Slack g c v i := by
  induction n with
  | zero => simp [discount_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,discount_succ,ih]
    unfold Slack
    ring

theorem finite_prefix_lower (g c v : ℕ → ℝ) (n : ℕ)
    (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, 0 ≤ Slack g c v i) :
    v 0 - Discount g n * v n ≤ ∑ i ∈ Finset.range n, Discount g i * c i := by
  rw [finite_discount_telescoping]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (discount_nonnegative g hg i) (hs i))

theorem finite_prefix_strict_slack (g c v : ℕ → ℝ) (n j : ℕ) (hj : j<n)
    (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, 0 ≤ Slack g c v i) :
    v 0 - Discount g n * v n + Discount g j * Slack g c v j
      ≤ ∑ i ∈ Finset.range n, Discount g i * c i := by
  rw [finite_discount_telescoping g c v n]
  apply add_le_add_right
  exact Finset.single_le_sum (fun i _ => mul_nonneg (discount_nonnegative g hg i) (hs i))
    (Finset.mem_range.mpr hj)

theorem infinite_discount_identity (g c v : ℕ → ℝ) (C S : ℝ)
    (hc : HasSum (fun i => Discount g i * c i) C)
    (hs : HasSum (fun i => Discount g i * Slack g c v i) S)
    (ht : Tendsto (fun i => Discount g i * v i) atTop (nhds 0)) :
    C = v 0 + S := by
  have hleft := hc.tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ => v 0) atTop (nhds (v 0)) := tendsto_const_nhds
  have hright := (hconst.sub ht).add hs.tendsto_sum_nat
  have hr : Tendsto (fun n => ∑ i ∈ Finset.range n, Discount g i * c i) atTop (nhds (v 0+S)) := by
    convert hright using 1
    · ext n
      exact finite_discount_telescoping g c v n
    · simp
  exact tendsto_nhds_unique hleft hr

theorem slack_summable_of_bound (g c v : ℕ → ℝ) (d M V : ℝ)
    (hd : d<1) (hg : ∀ i, 0≤g i ∧ g i≤d)
    (hM : 0≤M) (hV : 0≤V) (hc : ∀ i, |c i|≤M) (hv : ∀ i, |v i|≤V) :
    Summable fun n => Discount g n * Slack g c v n := by
  have hd0 : 0 ≤ d := (hg 0).1.trans (hg 0).2
  apply bounded_discount_summable g _ d (M+d*V+V) hd hg (by positivity)
  intro i
  unfold Slack
  calc
    |c i + g i * v (i+1) - v i| ≤ |c i + g i * v (i+1)| + |v i| := abs_sub _ _
    _ ≤ |c i| + |g i * v (i+1)| + |v i| := add_le_add_left (abs_add_le _ _) _
    _ ≤ M + d*V + V := by
      rw [abs_mul,abs_of_nonneg (hg i).1]
      exact add_le_add (add_le_add (hc i) (mul_le_mul (hg i).2 (hv (i+1)) (abs_nonneg _) hd0)) (hv i)

theorem infinite_potential_lower (g c v : ℕ → ℝ) (d M V : ℝ)
    (hd : d<1) (hg : ∀ i, 0≤g i ∧ g i≤d)
    (hM : 0≤M) (hV : 0≤V) (hc : ∀ i, |c i|≤M) (hv : ∀ i, |v i|≤V)
    (hs : ∀ i, 0≤Slack g c v i) :
    v 0 ≤ ∑' i, Discount g i * c i := by
  have he := infinite_discount_identity g c v _ _ 
    (bounded_discount_summable g c d M hd hg hM hc).hasSum
    (slack_summable_of_bound g c v d M V hd hg hM hV hc hv).hasSum
    (bounded_tail_zero g v d V hd hg hV hv)
  rw [he]
  exact le_add_of_nonneg_right (tsum_nonneg fun i => mul_nonneg (discount_nonnegative g (fun j => (hg j).1) i) (hs i))

theorem exact_optimum_iff_all_tight (g c v : ℕ → ℝ) (d M V : ℝ)
    (hd : d<1) (hg : ∀ i, 0<g i ∧ g i≤d)
    (hM : 0≤M) (hV : 0≤V) (hc : ∀ i, |c i|≤M) (hv : ∀ i, |v i|≤V)
    (hs : ∀ i, 0≤Slack g c v i) :
    (∑' i, Discount g i * c i) = v 0 ↔ ∀ i, Slack g c v i = 0 := by
  have hg' : ∀ i, 0≤g i ∧ g i≤d := fun i => ⟨(hg i).1.le,(hg i).2⟩
  have hsum := slack_summable_of_bound g c v d M V hd hg' hM hV hc hv
  have he := infinite_discount_identity g c v _ _
    (bounded_discount_summable g c d M hd hg' hM hc).hasSum hsum.hasSum
    (bounded_tail_zero g v d V hd hg' hV hv)
  rw [he]
  constructor
  · intro h i
    have hz : (∑' j, Discount g j * Slack g c v j)=0 := by linarith
    have hle := hsum.le_tsum i (fun j _ => mul_nonneg (discount_nonnegative g (fun k => (hg k).1.le) j) (hs j))
    rw [hz] at hle
    have hn := discount_positive g (fun j => (hg j).1) i
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hn) (hs i)
  · intro h
    simp [h]

theorem tight_cycle_formula (g c v : ℕ → ℝ) (n : ℕ) (hn : 0<n)
    (hloop : v n = v 0) (hs : ∀ j<n, Slack g c v j=0)
    (hd : Discount g n < 1) :
    v 0 = (∑ i ∈ Finset.range n, Discount g i * c i) / (1-Discount g n) := by
  have he := finite_discount_telescoping g c v n
  have hz : (∑ i ∈ Finset.range n, Discount g i * Slack g c v i)=0 := by
    apply Finset.sum_eq_zero; intro i hi; rw [hs i (Finset.mem_range.mp hi),mul_zero]
  rw [hz,hloop,add_zero] at he
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hd))).mpr
  linarith

end Discount


section FiniteWitnessCode
variable {X : Type*}

def SentinelFeasible (R : X → Prop) (x₀ : X) : Set (Bool × X) :=
  {p | (p.1 = true ∧ p.2 = x₀) ∨ (p.1 = false ∧ R p.2)}

def SentinelCost (p : Bool × X) : ℝ := if p.1 then 1 else 0

theorem sentinel_feasible (R : X → Prop) (x₀ : X) :
    (true,x₀) ∈ SentinelFeasible R x₀ := by
  exact Or.inl ⟨rfl,rfl⟩

theorem sentinel_optimal_iff (R : X → Prop) (x₀ : X) :
    (true,x₀) ∈ OptSet (SentinelFeasible R x₀) SentinelCost ↔ ¬ ∃ x,R x := by
  constructor
  · intro h
    rintro ⟨x,hx⟩
    have hh := h.2 (false,x) (Or.inr ⟨rfl,hx⟩)
    norm_num [SentinelCost] at hh
  · intro h
    refine ⟨sentinel_feasible R x₀,?_⟩
    intro p hp
    rcases hp with (⟨hb,_⟩ | ⟨_,hr⟩)
    · simp [SentinelCost,hb]
    · exact False.elim (h ⟨p.2,hr⟩)

theorem sentinel_zero_optimal (R : X → Prop) (x₀ x : X) (hx : R x) :
    (false,x) ∈ OptSet (SentinelFeasible R x₀) SentinelCost := by
  refine ⟨Or.inr ⟨rfl,hx⟩,?_⟩
  intro p _
  cases hp : p.1 <;> simp [SentinelCost,hp]

theorem sentinel_attains (R : X → Prop) (x₀ : X) :
    (OptSet (SentinelFeasible R x₀) SentinelCost).Nonempty := by
  by_cases h : ∃ x,R x
  · obtain ⟨x,hx⟩ := h
    exact ⟨(false,x),sentinel_zero_optimal R x₀ x hx⟩
  · exact ⟨(true,x₀),(sentinel_optimal_iff R x₀).mpr h⟩

end FiniteWitnessCode

section GraphEvidence
variable {S E : Type*}

def Path (src dst : E → S) (s : S) (a : ℕ → E) : Prop :=
  src (a 0) = s ∧ ∀ i, dst (a i) = src (a (i+1))

def Potential (src dst : E → S) (g c : E → ℝ) (v : S → ℝ) : Prop :=
  ∀ e, v (src e) ≤ c e + g e * v (dst e)

def Tight (src dst : E → S) (g c : E → ℝ) (v : S → ℝ) (e : E) : Prop :=
  v (src e) = c e + g e * v (dst e)

noncomputable def PathCost (g c : E → ℝ) (a : ℕ → E) : ℝ :=
  ∑' i, Discount (fun j => g (a j)) i * c (a i)

theorem actual_path_slack_nonnegative (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (s : S) (a : ℕ → E) (ha : Path src dst s a)
    (hp : Potential src dst g c v) (i : ℕ) :
    0 ≤ Slack (fun j => g (a j)) (fun j => c (a j)) (fun j => v (src (a j))) i := by
  unfold Slack
  dsimp
  rw [←ha.2 i]
  exact sub_nonneg.mpr (hp (a i))

theorem actual_path_slack_zero_iff (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (s : S) (a : ℕ → E) (ha : Path src dst s a) (i : ℕ) :
    Slack (fun j => g (a j)) (fun j => c (a j)) (fun j => v (src (a j))) i = 0 ↔
      Tight src dst g c v (a i) := by
  unfold Slack Tight
  dsimp
  rw [←ha.2 i]
  constructor <;> intro h <;> linarith

theorem actual_path_lower (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (s : S) (a : ℕ → E) (ha : Path src dst s a) (hp : Potential src dst g c v)
    (d M V : ℝ) (hd : d<1) (hM : 0≤M) (hV : 0≤V)
    (hg : ∀ e, 0≤g e ∧ g e≤d) (hc : ∀ e, |c e|≤M) (hv : ∀ t, |v t|≤V) :
    v s ≤ PathCost g c a := by
  have h := infinite_potential_lower (fun j => g (a j)) (fun j => c (a j))
    (fun j => v (src (a j))) d M V hd (fun j => hg (a j)) hM hV
    (fun j => hc (a j)) (fun j => hv (src (a j)))
    (actual_path_slack_nonnegative src dst g c v s a ha hp)
  simpa [PathCost,ha.1] using h

theorem graph_exact_path_iff_tight (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (s : S) (a : ℕ → E) (ha : Path src dst s a) (hp : Potential src dst g c v)
    (d M V : ℝ) (hd : d<1) (hM : 0≤M) (hV : 0≤V)
    (hg : ∀ e, 0<g e ∧ g e≤d) (hc : ∀ e, |c e|≤M) (hv : ∀ t, |v t|≤V) :
    PathCost g c a = v s ↔ ∀ i,Tight src dst g c v (a i) := by
  have h := exact_optimum_iff_all_tight (fun j => g (a j)) (fun j => c (a j))
    (fun j => v (src (a j))) d M V hd (fun j => hg (a j)) hM hV
    (fun j => hc (a j)) (fun j => hv (src (a j)))
    (actual_path_slack_nonnegative src dst g c v s a ha hp)
  rw [←ha.1,PathCost]
  refine h.trans ?_
  exact ⟨fun h i => (actual_path_slack_zero_iff src dst g c v s a ha i).mp (h i),
    fun h i => (actual_path_slack_zero_iff src dst g c v s a ha i).mpr (h i)⟩

def SelectorPath (dst : E → S) (chooseEdge : S → E) (s : S) (n : ℕ) : E :=
  chooseEdge ((dst ∘ chooseEdge)^[n] s)

theorem selector_path_actual (src dst : E → S) (chooseEdge : S → E)
    (hc : ∀ s,src (chooseEdge s)=s) (s : S) :
    Path src dst s (SelectorPath dst chooseEdge s) := by
  constructor
  · simp [SelectorPath,hc]
  · intro i
    unfold SelectorPath
    rw [Function.iterate_succ_apply',hc]
    rfl

theorem selector_path_tight (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (chooseEdge : S → E) (ht : ∀ s,Tight src dst g c v (chooseEdge s))
    (s : S) (i : ℕ) : Tight src dst g c v (SelectorPath dst chooseEdge s i) :=
  ht _

theorem finite_orbit_repeats [Fintype S] (f : S → S) (s : S) :
    ∃ i j : ℕ, i<j ∧ j≤Fintype.card S ∧ f^[i] s = f^[j] s := by
  classical
  let F : Fin (Fintype.card S+1) → S := fun i => f^[i.val] s
  have hn : ¬ Function.Injective F := by
    intro hi
    have h := Fintype.card_le_of_injective F hi
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
  have hn' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn' with h | h
  · exact ⟨i.val,j.val,h,by omega,he⟩
  · exact ⟨j.val,i.val,h,by omega,he.symm⟩

theorem orbit_repeat_persists (f : S → S) (s : S) (i j : ℕ)
    (h : f^[i] s = f^[j] s) (k : ℕ) :
    f^[k+i] s = f^[k+j] s := by
  simp only [Function.iterate_add_apply,h]

theorem finite_selector_periodic [Fintype S] (dst : E → S) (chooseEdge : S → E)
    (s : S) : ∃ i j : ℕ, i<j ∧ j≤Fintype.card S ∧
      ∀ k,SelectorPath dst chooseEdge s (k+i)=SelectorPath dst chooseEdge s (k+j) := by
  obtain ⟨i,j,hij,hj,he⟩ := finite_orbit_repeats (dst ∘ chooseEdge) s
  exact ⟨i,j,hij,hj,fun k => congrArg chooseEdge (orbit_repeat_persists _ s i j he k)⟩

theorem graph_certificate_reconstructs (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (hp : Potential src dst g c v) (chooseEdge : S → E)
    (hsrc : ∀ s,src (chooseEdge s)=s)
    (ht : ∀ s,Tight src dst g c v (chooseEdge s))
    (d M V : ℝ) (hd : d<1) (hM : 0≤M) (hV : 0≤V)
    (hg : ∀ e,0<g e ∧ g e≤d) (hc : ∀ e,|c e|≤M) (hv : ∀ s,|v s|≤V)
    (s : S) :
    SelectorPath dst chooseEdge s ∈ OptSet {a | Path src dst s a} (PathCost g c) := by
  have hpath := selector_path_actual src dst chooseEdge hsrc s
  have he := (graph_exact_path_iff_tight src dst g c v s _ hpath hp d M V hd hM hV hg hc hv).mpr
    (selector_path_tight src dst g c v chooseEdge ht s)
  refine ⟨hpath,fun a ha => ?_⟩
  rw [he]
  exact actual_path_lower src dst g c v s a ha hp d M V hd hM hV
    (fun e => ⟨(hg e).1.le,(hg e).2⟩) hc hv

theorem graph_certificate_all_optimizers (src dst : E → S) (g c : E → ℝ) (v : S → ℝ)
    (hp : Potential src dst g c v) (chooseEdge : S → E)
    (hsrc : ∀ s,src (chooseEdge s)=s)
    (ht : ∀ s,Tight src dst g c v (chooseEdge s))
    (d M V : ℝ) (hd : d<1) (hM : 0≤M) (hV : 0≤V)
    (hg : ∀ e,0<g e ∧ g e≤d) (hc : ∀ e,|c e|≤M) (hv : ∀ s,|v s|≤V)
    (s : S) :
    OptSet {a | Path src dst s a} (PathCost g c) =
      {a | Path src dst s a ∧ ∀ i,Tight src dst g c v (a i)} := by
  ext a
  constructor
  · intro h
    have ha : Path src dst s a := h.1
    have hl := actual_path_lower src dst g c v s a ha hp d M V hd hM hV
      (fun e => ⟨(hg e).1.le,(hg e).2⟩) hc hv
    have hpath := selector_path_actual src dst chooseEdge hsrc s
    have hval := (graph_exact_path_iff_tight src dst g c v s _ hpath hp d M V hd hM hV hg hc hv).mpr
      (selector_path_tight src dst g c v chooseEdge ht s)
    have hu := h.2 _ hpath
    rw [hval] at hu
    exact ⟨ha,(graph_exact_path_iff_tight src dst g c v s a ha hp d M V hd hM hV hg hc hv).mp
      (le_antisymm hu hl)⟩
  · rintro ⟨ha,ht'⟩
    have he := (graph_exact_path_iff_tight src dst g c v s a ha hp d M V hd hM hV hg hc hv).mpr ht'
    refine ⟨ha,fun b hb => ?_⟩
    rw [he]
    exact actual_path_lower src dst g c v s b hb hp d M V hd hM hV
      (fun e => ⟨(hg e).1.le,(hg e).2⟩) hc hv

end GraphEvidence

end ExactOptimizerEvidence
