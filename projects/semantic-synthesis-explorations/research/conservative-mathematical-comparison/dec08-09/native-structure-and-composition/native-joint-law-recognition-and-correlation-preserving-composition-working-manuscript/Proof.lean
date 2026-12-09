import Mathlib
open Set
namespace NativeJointLaw

section CompactRecognition
variable {M I : Type*} [TopologicalSpace M]
variable (K : Set M) (f : I → M → ℝ) (b : I → ℝ)
def Fits (x : M) : Prop := x ∈ K ∧ ∀ i, f i x = b i

theorem compact_finite_observation_test (hK : IsCompact K)
    (hf : ∀ i, Continuous (f i))
    (hfin : ∀ F : Finset I, ∃ x ∈ K, ∀ i ∈ F, f i x = b i) :
    ∃ x, Fits K f b x := by
  have hclosed : ∀ i, IsClosed {x | f i x = b i} :=
    fun i => isClosed_eq (hf i) continuous_const
  have hfinite : ∀ F : Finset I, (K ∩ ⋂ i ∈ F, {x | f i x = b i}).Nonempty := by
    intro F
    obtain ⟨x,hx,hfit⟩ := hfin F
    refine ⟨x,hx,?_⟩
    simp only [mem_iInter,mem_setOf_eq]
    exact hfit
  obtain ⟨x,hx,hall⟩ := hK.inter_iInter_nonempty _ hclosed hfinite
  exact ⟨x,hx,by simpa only [mem_iInter,mem_setOf_eq] using hall⟩

theorem compact_finite_obstruction (hK : IsCompact K)
    (hf : ∀ i, Continuous (f i)) (hn : ¬ ∃ x, Fits K f b x) :
    ∃ F : Finset I, ¬ ∃ x ∈ K, ∀ i ∈ F, f i x = b i := by
  classical
  by_contra h
  push_neg at h
  exact hn (compact_finite_observation_test K f b hK hf h)

omit [TopologicalSpace M] in
theorem fits_antitone {J : Type*} (g : J → M → ℝ) (c : J → ℝ)
    (embed : I → J) (heq : ∀ i, g (embed i) = f i)
    (hval : ∀ i, c (embed i) = b i) {x : M} (h : Fits K g c x) :
    Fits K f b x := by
  refine ⟨h.1,fun i => ?_⟩
  simpa [heq i,hval i] using h.2 (embed i)

omit [TopologicalSpace M] in
theorem unique_iff_probe_unique (separates : ∀ x ∈ K, ∀ y ∈ K,
    (∀ i, f i x = f i y) → x = y)
    {x y : M} (hx : Fits K f b x) (hy : Fits K f b y) : x = y := by
  exact separates x hx.1 y hy.1 (fun i => (hx.2 i).trans (hy.2 i).symm)
end CompactRecognition

section AtomicCertificates
variable {W I : Type*}
def atomEval {n : ℕ} (p : Fin n → ℝ) (w : Fin n → W) (f : W → ℝ) : ℝ :=
  ∑ j, p j * f (w j)

theorem atomEval_add {n : ℕ} (p : Fin n → ℝ) (w : Fin n → W) (f g : W → ℝ) :
    atomEval p w (fun x => f x + g x) = atomEval p w f + atomEval p w g := by
  simp [atomEval,mul_add,Finset.sum_add_distrib]

theorem atomEval_smul {n : ℕ} (p : Fin n → ℝ) (w : Fin n → W)
    (f : W → ℝ) (a : ℝ) : atomEval p w (fun x => a * f x) = a * atomEval p w f := by
  simp only [atomEval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem atomEval_bound {n : ℕ} (p : Fin n → ℝ) (w : Fin n → W)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1) (f : W → ℝ)
    (c : ℝ) (hb : ∀ j, f (w j) ≤ c) : atomEval p w f ≤ c := by
  calc
    atomEval p w f ≤ ∑ j, p j * c :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (hp j))
    _ = c := by rw [← Finset.sum_mul,hn,one_mul]

theorem finite_tail_records (F : Finset ℕ) :
    ∃ n : ℕ, ∀ k ∈ F, k ≤ n := by
  exact ⟨F.sup id,fun k hk => Finset.le_sup (f := id) hk⟩

theorem no_infinite_tail_record : ¬ ∃ n : ℕ, ∀ k : ℕ, k ≤ n := by
  rintro ⟨n,h⟩
  exact (Nat.not_succ_le_self n) (h (n+1))
end AtomicCertificates

section LawCharts
variable {W V U : Type*}
variable {LW LV LU LWV LVU LWVU : Type*}
variable (wvW : LWV → LW) (wvV : LWV → LV)
variable (vuV : LVU → LV) (vuU : LVU → LU)
variable (allWV : LWVU → LWV) (allVU : LWVU → LVU)
variable (allW : LWVU → LW) (allV : LWVU → LV) (allU : LWVU → LU)
def chartProduct {A B C : Type*} (p : C → A) (q : C → B)
    (S : Set A) (T : Set B) : Set C := {x | p x ∈ S ∧ q x ∈ T}

theorem chart_associativity (hW : ∀ z, wvW (allWV z) = allW z)
    (hV₁ : ∀ z, wvV (allWV z) = allV z)
    (hV₂ : ∀ z, vuV (allVU z) = allV z)
    (hU : ∀ z, vuU (allVU z) = allU z)
    (A : Set LW) (B : Set LV) (C : Set LU) :
    chartProduct allWV allU (chartProduct wvW wvV A B) C =
      chartProduct allW allVU A (chartProduct vuV vuU B C) := by
  ext z
  simp only [chartProduct,mem_setOf_eq,hW,hV₁,hV₂,hU]
  exact and_assoc

theorem chart_exact_triple (hW : ∀ z, wvW (allWV z) = allW z)
    (hV : ∀ z, wvV (allWV z) = allV z)
    (A : Set LW) (B : Set LV) (C : Set LU) :
    chartProduct allWV allU (chartProduct wvW wvV A B) C =
      {z | allW z ∈ A ∧ allV z ∈ B ∧ allU z ∈ C} := by
  ext z
  simp only [chartProduct,mem_setOf_eq,hW,hV]
  exact and_assoc

theorem chart_map {A B C A' B' C' : Type*}
    (p : C → A) (q : C → B) (p' : C' → A') (q' : C' → B')
    (a : A → A') (b : B → B') (c : C → C')
    (hp : ∀ x, p' (c x) = a (p x)) (hq : ∀ x, q' (c x) = b (q x))
    (S : Set A) (T : Set B) (S' : Set A') (T' : Set B')
    (ha : MapsTo a S S') (hb : MapsTo b T T') :
    MapsTo c (chartProduct p q S T) (chartProduct p' q' S' T') := by
  intro x hx
  exact ⟨by rw [hp]; exact ha hx.1,by rw [hq]; exact hb hx.2⟩
end LawCharts

section HyperComposition
variable {O : Type*} (H : O → O → Type*)
variable (R : ∀ {a b c}, H a b → H b c → H a c → Prop)
def setComp {a b c : O} (A : Set (H a b)) (B : Set (H b c)) : Set (H a c) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, R x y z}

theorem setComp_associative
    (hassoc : ∀ {a b c d} (x : H a b) (y : H b c) (z : H c d) (w : H a d),
      (∃ t, R x y t ∧ R t z w) ↔ ∃ t, R y z t ∧ R x t w)
    {a b c d : O} (A : Set (H a b)) (B : Set (H b c)) (C : Set (H c d)) :
    setComp H R (setComp H R A B) C = setComp H R A (setComp H R B C) := by
  ext w
  constructor
  · rintro ⟨t,⟨x,hx,y,hy,hxy⟩,z,hz,htz⟩
    obtain ⟨u,hyz,hxu⟩ := (hassoc x y z w).1 ⟨t,hxy,htz⟩
    exact ⟨x,hx,u,⟨y,hy,z,hz,hyz⟩,hxu⟩
  · rintro ⟨x,hx,u,⟨y,hy,z,hz,hyz⟩,hxu⟩
    obtain ⟨t,hxy,htz⟩ := (hassoc x y z w).2 ⟨u,hyz,hxu⟩
    exact ⟨t,⟨x,hx,y,hy,hxy⟩,z,hz,htz⟩

theorem setComp_iUnion_left {a b c : O} {J : Type*}
    (A : J → Set (H a b)) (B : Set (H b c)) :
    setComp H R (⋃ i, A i) B = ⋃ i, setComp H R (A i) B := by
  ext z
  simp only [setComp,mem_setOf_eq,mem_iUnion]
  aesop

theorem setComp_iUnion_right {a b c : O} {J : Type*}
    (A : Set (H a b)) (B : J → Set (H b c)) :
    setComp H R A (⋃ i, B i) = ⋃ i, setComp H R A (B i) := by
  ext z
  simp only [setComp,mem_setOf_eq,mem_iUnion]
  aesop

theorem setComp_unit_left (e : ∀ a, H a a)
    (he : ∀ {a b} (x : H a b) (y : H a b), R (e a) x y ↔ x = y)
    {a b : O} (A : Set (H a b)) : setComp H R {e a} A = A := by
  ext z
  simp only [setComp,mem_setOf_eq,mem_singleton_iff]
  constructor
  · rintro ⟨x,rfl,y,hy,h⟩
    exact (he y z).1 h ▸ hy
  · intro hz
    exact ⟨e a,rfl,z,hz,(he z z).2 rfl⟩

theorem setComp_unit_right (e : ∀ a, H a a)
    (he : ∀ {a b} (x : H a b) (y : H a b), R x (e b) y ↔ x = y)
    {a b : O} (A : Set (H a b)) : setComp H R A {e b} = A := by
  ext z
  simp only [setComp,mem_setOf_eq,mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,y,rfl,h⟩
    exact (he x z).1 h ▸ hx
  · intro hz
    exact ⟨z,hz,e b,rfl,(he z z).2 rfl⟩
end HyperComposition
end NativeJointLaw


namespace NativeJointLaw
section ActualProbability
open MeasureTheory
variable {W I : Type*} [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
theorem probability_compact_observation_test (K : Set (ProbabilityMeasure W))
    (hK : IsCompact K) (f : I → BoundedContinuousFunction W ℝ) (b : I → ℝ)
    (hfin : ∀ F : Finset I, ∃ μ ∈ K, ∀ i ∈ F, ∫ w, f i w ∂(μ : Measure W) = b i) :
    ∃ μ ∈ K, ∀ i, ∫ w, f i w ∂(μ : Measure W) = b i := by
  exact compact_finite_observation_test K
    (fun i μ => ∫ w, f i w ∂(μ : Measure W)) b hK
    (fun i => ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f i)) hfin
theorem probability_compact_obstruction (K : Set (ProbabilityMeasure W))
    (hK : IsCompact K) (f : I → BoundedContinuousFunction W ℝ) (b : I → ℝ)
    (hn : ¬ ∃ μ ∈ K, ∀ i, ∫ w, f i w ∂(μ : Measure W) = b i) :
    ∃ F : Finset I, ¬ ∃ μ ∈ K, ∀ i ∈ F, ∫ w, f i w ∂(μ : Measure W) = b i := by
  exact compact_finite_obstruction K
    (fun i μ => ∫ w, f i w ∂(μ : Measure W)) b hK
    (fun i => ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f i)) hn
end ActualProbability

noncomputable section Bits
abbrev BitLaw := Bool → Bool → ℝ
abbrev TripleLaw := Bool → Bool → Bool → ℝ
def diagLaw : BitLaw := fun x y => if x = y then 1/2 else 0
def flipLaw : BitLaw := fun x y => if x ≠ y then 1/2 else 0
def independentLaw : BitLaw := fun _ _ => 1/4
def marginalXY (t : TripleLaw) : BitLaw := fun x y => t x y false + t x y true
def marginalYZ (t : TripleLaw) : BitLaw := fun y z => t false y z + t true y z
def marginalXZ (t : TripleLaw) : BitLaw := fun x z => t x false z + t x true z
def Compatible (a b c : BitLaw) : Prop :=
  ∃ t : TripleLaw, (∀ x y z, 0 ≤ t x y z) ∧
    marginalXY t = a ∧ marginalYZ t = b ∧ marginalXZ t = c
def bitComp (A B : Set BitLaw) : Set BitLaw :=
  {c | ∃ a ∈ A, ∃ b ∈ B, Compatible a b c}
def independentTriple : TripleLaw := fun _ _ _ => 1/8
def diagFirstTriple : TripleLaw := fun x y _ => if x = y then 1/4 else 0
def flipFirstTriple : TripleLaw := fun x y _ => if x ≠ y then 1/4 else 0
def diagOuterTriple : TripleLaw := fun x _ z => if x = z then 1/4 else 0

theorem diag_independent_compatible : Compatible diagLaw independentLaw independentLaw := by
  refine ⟨diagFirstTriple,?_,?_,?_,?_⟩
  · intro x y z; unfold diagFirstTriple; split <;> norm_num
  · funext x y; cases x <;> cases y <;> norm_num [marginalXY,diagFirstTriple,diagLaw]
  · funext y z; cases y <;> cases z <;> norm_num [marginalYZ,diagFirstTriple,independentLaw]
  · funext x z; cases x <;> cases z <;> norm_num [marginalXZ,diagFirstTriple,independentLaw]

theorem flip_independent_compatible : Compatible flipLaw independentLaw independentLaw := by
  refine ⟨flipFirstTriple,?_,?_,?_,?_⟩
  · intro x y z; unfold flipFirstTriple; split <;> norm_num
  · funext x y; cases x <;> cases y <;> norm_num [marginalXY,flipFirstTriple,flipLaw]
  · funext y z; cases y <;> cases z <;> norm_num [marginalYZ,flipFirstTriple,independentLaw]
  · funext x z; cases x <;> cases z <;> norm_num [marginalXZ,flipFirstTriple,independentLaw]

theorem independent_diag_compatible : Compatible independentLaw independentLaw diagLaw := by
  refine ⟨diagOuterTriple,?_,?_,?_,?_⟩
  · intro x y z; unfold diagOuterTriple; split <;> norm_num
  · funext x y; cases x <;> cases y <;> norm_num [marginalXY,diagOuterTriple,independentLaw]
  · funext y z; cases y <;> cases z <;> norm_num [marginalYZ,diagOuterTriple,independentLaw]
  · funext x z; cases x <;> cases z <;> norm_num [marginalXZ,diagOuterTriple,diagLaw]

theorem diag_independent_unique {c : BitLaw} (h : Compatible diagLaw independentLaw c) :
    c = independentLaw := by
  obtain ⟨t,hpos,hxy,hyz,hxz⟩ := h
  have hxy01 := congrFun (congrFun hxy false) true
  have hxy10 := congrFun (congrFun hxy true) false
  have hyz00 := congrFun (congrFun hyz false) false
  have hyz01 := congrFun (congrFun hyz false) true
  have hyz10 := congrFun (congrFun hyz true) false
  have hyz11 := congrFun (congrFun hyz true) true
  simp only [marginalXY,marginalYZ,diagLaw,independentLaw,Bool.false_eq_true,
    Bool.true_eq_false,ite_false] at hxy01 hxy10 hyz00 hyz01 hyz10 hyz11
  have p000 := hpos false false false
  have p001 := hpos false false true
  have p010 := hpos false true false
  have p011 := hpos false true true
  have p100 := hpos true false false
  have p101 := hpos true false true
  have p110 := hpos true true false
  have p111 := hpos true true true
  rw [← hxz]
  funext x z
  cases x <;> cases z <;> simp only [marginalXZ,independentLaw] <;> linarith

theorem flip_independent_unique {c : BitLaw} (h : Compatible flipLaw independentLaw c) :
    c = independentLaw := by
  obtain ⟨t,hpos,hxy,hyz,hxz⟩ := h
  have hxy00 := congrFun (congrFun hxy false) false
  have hxy11 := congrFun (congrFun hxy true) true
  have hyz00 := congrFun (congrFun hyz false) false
  have hyz01 := congrFun (congrFun hyz false) true
  have hyz10 := congrFun (congrFun hyz true) false
  have hyz11 := congrFun (congrFun hyz true) true
  simp only [marginalXY,marginalYZ,flipLaw,independentLaw,ne_eq,not_true_eq_false,
    ite_false] at hxy00 hxy11 hyz00 hyz01 hyz10 hyz11
  have p000 := hpos false false false
  have p001 := hpos false false true
  have p010 := hpos false true false
  have p011 := hpos false true true
  have p100 := hpos true false false
  have p101 := hpos true false true
  have p110 := hpos true true false
  have p111 := hpos true true true
  rw [← hxz]
  funext x z
  cases x <;> cases z <;> simp only [marginalXZ,independentLaw] <;> linarith

theorem two_branch_composite :
    bitComp {diagLaw,flipLaw} {independentLaw} = {independentLaw} := by
  ext c
  constructor
  · rintro ⟨a,ha,b,hb,hc⟩
    have hb' : b = independentLaw := hb
    subst b
    rcases ha with rfl | ha
    · exact diag_independent_unique hc
    · have ha' : a = flipLaw := ha
      subst a
      exact flip_independent_unique hc
  · intro hc
    have hc' : c = independentLaw := hc
    subst c
    exact ⟨diagLaw,by simp,independentLaw,rfl,diag_independent_compatible⟩

theorem independent_is_average :
    independentLaw = (1/2 : ℝ) • diagLaw + (1/2 : ℝ) • flipLaw := by
  funext x y
  cases x <;> cases y <;> norm_num [independentLaw,diagLaw,flipLaw]

theorem independent_mem_convexHull :
    independentLaw ∈ convexHull ℝ ({diagLaw,flipLaw} : Set BitLaw) := by
  rw [independent_is_average]
  exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (by norm_num) (by norm_num) (by norm_num)

theorem diag_ne_independent : diagLaw ≠ independentLaw := by
  intro h
  have hh := congrFun (congrFun h false) false
  norm_num [diagLaw,independentLaw] at hh

theorem convex_closure_not_multiplicative :
    ¬ bitComp (convexHull ℝ ({diagLaw,flipLaw} : Set BitLaw))
        (convexHull ℝ ({independentLaw} : Set BitLaw)) ⊆
      convexHull ℝ (bitComp {diagLaw,flipLaw} {independentLaw}) := by
  intro h
  have hin : diagLaw ∈ bitComp (convexHull ℝ ({diagLaw,flipLaw} : Set BitLaw))
      (convexHull ℝ ({independentLaw} : Set BitLaw)) :=
    ⟨independentLaw,independent_mem_convexHull,independentLaw,
      subset_convexHull ℝ _ rfl,independent_diag_compatible⟩
  have hout := h hin
  rw [two_branch_composite,convexHull_singleton] at hout
  exact diag_ne_independent hout

def equalityScore (p : BitLaw) : ℝ := p false false + p true true
theorem equalityScore_independent : equalityScore independentLaw = 1/2 := by
  norm_num [equalityScore,independentLaw]
theorem equalityScore_diag : equalityScore diagLaw = 1 := by
  norm_num [equalityScore,diagLaw]
theorem score_context_separation :
    (∀ c ∈ bitComp {diagLaw,flipLaw} {independentLaw}, equalityScore c = 1/2) ∧
    ∃ c ∈ bitComp (convexHull ℝ ({diagLaw,flipLaw} : Set BitLaw))
      (convexHull ℝ ({independentLaw} : Set BitLaw)), equalityScore c = 1 := by
  constructor
  · intro c hc
    rw [two_branch_composite] at hc
    have hc' : c = independentLaw := hc
    subst c
    exact equalityScore_independent
  · exact ⟨diagLaw,
      ⟨independentLaw,independent_mem_convexHull,independentLaw,
        subset_convexHull ℝ _ rfl,independent_diag_compatible⟩,equalityScore_diag⟩
end Bits
end NativeJointLaw


namespace NativeJointLaw
section FurtherChecks
def FairBitLaw (p : BitLaw) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧
  (∀ x, p x false + p x true = 1/2) ∧
  (∀ y, p false y + p true y = 1/2)
theorem diag_is_fair_probability : FairBitLaw diagLaw := by
  refine ⟨?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> norm_num [diagLaw]
  · intro x; cases x <;> norm_num [diagLaw]
  · intro y; cases y <;> norm_num [diagLaw]
theorem flip_is_fair_probability : FairBitLaw flipLaw := by
  refine ⟨?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> norm_num [flipLaw]
  · intro x; cases x <;> norm_num [flipLaw]
  · intro y; cases y <;> norm_num [flipLaw]
theorem independent_is_fair_probability : FairBitLaw independentLaw := by
  refine ⟨?_,?_,?_⟩
  · intro x y; norm_num [independentLaw]
  · intro x; norm_num [independentLaw]
  · intro y; norm_num [independentLaw]
theorem diagonal_point_back : (∀ x : Bool, ∃ y : Bool, x = y) ∧
    (∀ y : Bool, ∃ x : Bool, x = y) := by
  exact ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩⟩
theorem diagonal_mass_obstruction :
    ¬ ∃ p : BitLaw, p false true = 0 ∧ p true false = 0 ∧
      p false false + p false true = 9/10 ∧
      p false false + p true false = 1/10 := by
  rintro ⟨p,h01,h10,hrow,hcol⟩
  linarith
open MeasureTheory
theorem no_probability_all_tails (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ¬ ∀ k : ℕ, μ {n | k ≤ n} = 1 := by
  intro h
  have hsingle : ∀ n : ℕ, μ {n} = 0 := by
    intro n
    have ht : μ ({m : ℕ | n+1 ≤ m}ᶜ) = 0 := by
      rw [measure_compl (Set.to_countable _).measurableSet (by rw [h]; exact ENNReal.one_ne_top),
        measure_univ,h,tsub_self]
    apply measure_mono_null (t := {m : ℕ | n+1 ≤ m}ᶜ) _ ht
    intro m hm
    have hm' : m = n := hm
    subst m
    simp
  have ht := measure_iUnion_null hsingle
  have hu : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by
    ext n
    simp
  rw [hu,measure_univ] at ht
  exact one_ne_zero ht
end FurtherChecks
end NativeJointLaw
