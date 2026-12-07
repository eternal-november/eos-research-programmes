import Mathlib
open Set
open scoped BigOperators
noncomputable section
namespace ContinuousNative

def nativeHull {Y : Type*} (D : Set (Set Y)) (S : Set Y) : Set Y :=
  {y | ∀ B ∈ D, S ⊆ B → y ∈ B}

def hardJoin {X I : Type*} {Y : I → Type*} (p : ∀ i, X → Y i)
    (B : ∀ i, Set (Y i)) : Set X := {x | ∀ i, p i x ∈ B i}

def nativeLip {Y : Type*} [PseudoMetricSpace Y] (L : ℝ) (g : Y → ℝ) : Prop :=
  ∀ x y, g x ≤ g y + L * dist x y

def upperCosts {Y : Type*} [PseudoMetricSpace Y] (L : ℝ)
    (U : Set (Y × ℝ)) (y : Y) : Set ℝ :=
  {q | ∃ u ∈ U, q = u.2 + L * dist y u.1}

def upperEnv {Y : Type*} [PseudoMetricSpace Y] (L : ℝ)
    (U : Set (Y × ℝ)) (y : Y) : ℝ := sInf (upperCosts L U y)

def sampleSet {I Z : Type*} (C : I → Set Z) (s : Finset I) : Set Z :=
  {z | ∀ i ∈ s, z ∈ C i}

def gateBand {I J : Type*} (term : J → Set I) (g : I → ℝ)
    (a b : ℝ) : Prop :=
  (∃ j, ∀ i ∈ term j, a ≤ g i) ∧ (∀ j, ∃ i ∈ term j, g i ≤ b)

def chainMarks (a b : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i ≤ n, max (a i) (b i) = 1 ∧ min (a i) (b i) = 0) ∧
  (∀ i < n, min (a i) (b (i+1)) = 0) ∧ a 0 = 1 ∧ a n = 0

def convexEnv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (U : Set (E × ℝ)) : E → ℝ :=
  upperEnv L (convexHull ℝ U)

theorem subset_hull {Y : Type*} (D : Set (Set Y)) (S : Set Y) :
    S ⊆ nativeHull D S := by
  intro y hy B hB hs
  exact hs hy

theorem hull_le {Y : Type*} {D : Set (Set Y)} {S B : Set Y}
    (hB : B ∈ D) (hS : S ⊆ B) : nativeHull D S ⊆ B := by
  intro y hy
  exact hy B hB hS

theorem hull_mono {Y : Type*} (D : Set (Set Y)) {S T : Set Y}
    (h : S ⊆ T) : nativeHull D S ⊆ nativeHull D T := by
  intro y hy B hB hT
  exact hy B hB (h.trans hT)

theorem hull_idem {Y : Type*} (D : Set (Set Y)) (S : Set Y) :
    nativeHull D (nativeHull D S) = nativeHull D S := by
  apply Subset.antisymm
  · intro y hy B hB hs
    exact hy B hB (hull_le hB hs)
  · exact subset_hull D (nativeHull D S)

theorem hull_closed {Y : Type*} [TopologicalSpace Y] (D : Set (Set Y)) (S : Set Y)
    (h : ∀ B ∈ D, IsClosed B) : IsClosed (nativeHull D S) := by
  have he : nativeHull D S = ⋂ B ∈ {T | T ∈ D ∧ S ⊆ T}, B := by
    ext y
    simp [nativeHull, and_imp]
  rw [he]
  exact isClosed_iInter fun B => isClosed_iInter fun hB => h B hB.1

theorem join_hull_contains {X I : Type*} {Y : I → Type*}
    (p : ∀ i, X → Y i) (D : ∀ i, Set (Set (Y i))) (R : Set X) :
    R ⊆ hardJoin p (fun i => nativeHull (D i) (p i '' R)) := by
  intro x hx i
  exact subset_hull (D i) (p i '' R) ⟨x,hx,rfl⟩

theorem join_hull_exact_of_native {X I : Type*} {Y : I → Type*}
    (p : ∀ i, X → Y i) (D : ∀ i, Set (Set (Y i))) (R : Set X)
    (B : ∀ i, Set (Y i)) (hB : ∀ i, B i ∈ D i)
    (h : hardJoin p B = R) :
    hardJoin p (fun i => nativeHull (D i) (p i '' R)) = R := by
  apply Subset.antisymm
  · intro x hx
    rw [← h]
    intro i
    apply hull_le (hB i) _ (hx i)
    rintro y ⟨r,hr,rfl⟩
    rw [← h] at hr
    exact hr i
  · exact join_hull_contains p D R

theorem native_hard_iff {X I : Type*} {Y : I → Type*}
    (p : ∀ i, X → Y i) (D : ∀ i, Set (Set (Y i))) (R : Set X)
    (hh : ∀ i, nativeHull (D i) (p i '' R) ∈ D i) :
    (∃ B : ∀ i, Set (Y i), (∀ i, B i ∈ D i) ∧ hardJoin p B = R) ↔
    hardJoin p (fun i => nativeHull (D i) (p i '' R)) = R := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact join_hull_exact_of_native p D R B hB h
  · intro h
    exact ⟨_,hh,h⟩

theorem hard_exclusion_iff {X I : Type*} {Y : I → Type*}
    (p : ∀ i, X → Y i) (D : ∀ i, Set (Set (Y i))) (R : Set X) :
    hardJoin p (fun i => nativeHull (D i) (p i '' R)) = R ↔
      ∀ x ∉ R, ∃ i, p i x ∉ nativeHull (D i) (p i '' R) := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    push_neg at hn
    exact hx (h ▸ hn)
  · intro h
    apply Subset.antisymm _ (join_hull_contains p D R)
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := h x hn
    exact hi (hx i)

theorem upperCosts_nonempty {Y : Type*} [PseudoMetricSpace Y]
    (L : ℝ) {U : Set (Y × ℝ)} (h : U.Nonempty) (y : Y) :
    (upperCosts L U y).Nonempty := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,u,hu,rfl⟩

theorem upperCosts_bdd {Y : Type*} [PseudoMetricSpace Y]
    {L lo : ℝ} {U : Set (Y × ℝ)} (hL : 0 ≤ L)
    (hlo : ∀ u ∈ U, lo ≤ u.2) (y : Y) :
    BddBelow (upperCosts L U y) := by
  refine ⟨lo,?_⟩
  rintro q ⟨u,hu,rfl⟩
  exact le_trans (hlo u hu) (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))

theorem upperEnv_lo {Y : Type*} [PseudoMetricSpace Y]
    {L lo : ℝ} {U : Set (Y × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) (y : Y) : lo ≤ upperEnv L U y := by
  apply le_csInf (upperCosts_nonempty L hn y)
  rintro q ⟨u,hu,rfl⟩
  exact le_trans (hlo u hu) (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))

theorem upperEnv_term {Y : Type*} [PseudoMetricSpace Y] {L lo : ℝ}
    {U : Set (Y × ℝ)} (hL : 0 ≤ L) (hlo : ∀ u ∈ U, lo ≤ u.2)
    (y : Y) {u : Y × ℝ} (hu : u ∈ U) :
    upperEnv L U y ≤ u.2 + L * dist y u.1 := by
  exact csInf_le (upperCosts_bdd hL hlo y) ⟨u,hu,rfl⟩

theorem upperEnv_upper {Y : Type*} [PseudoMetricSpace Y] {L lo : ℝ}
    {U : Set (Y × ℝ)} (hL : 0 ≤ L) (hlo : ∀ u ∈ U, lo ≤ u.2)
    {u : Y × ℝ} (hu : u ∈ U) :
    upperEnv L U u.1 ≤ u.2 := by
  simpa using upperEnv_term hL hlo u.1 hu

theorem upperEnv_greatest {Y : Type*} [PseudoMetricSpace Y] {L : ℝ}
    {U : Set (Y × ℝ)} (hn : U.Nonempty) {g : Y → ℝ}
    (hg : nativeLip L g) (hu : ∀ u ∈ U, g u.1 ≤ u.2)
    (y : Y) : g y ≤ upperEnv L U y := by
  apply le_csInf (upperCosts_nonempty L hn y)
  rintro q ⟨u,h,rfl⟩
  exact (hg y u.1).trans (add_le_add_left (hu u h) _)

theorem upperEnv_lip {Y : Type*} [PseudoMetricSpace Y] {L lo : ℝ}
    {U : Set (Y × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) :
    nativeLip L (upperEnv L U) := by
  intro x y
  suffices h : upperEnv L U x - L * dist x y ≤ upperEnv L U y by linarith
  apply le_csInf (upperCosts_nonempty L hn y)
  rintro q ⟨u,hu,rfl⟩
  have h₁ := upperEnv_term hL hlo x hu
  have h₂ := mul_le_mul_of_nonneg_left (dist_triangle x y u.1) hL
  nlinarith

theorem lip_band_iff {Y : Type*} [PseudoMetricSpace Y] {L lo hi : ℝ}
    {U V : Set (Y × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) (hcap : ∀ y : Y, (y,hi) ∈ U) :
    (∃ g : Y → ℝ, nativeLip L g ∧ (∀ y, lo ≤ g y ∧ g y ≤ hi) ∧
      (∀ u ∈ U, g u.1 ≤ u.2) ∧ ∀ v ∈ V, v.2 ≤ g v.1) ↔
      ∀ v ∈ V, ∀ u ∈ U, v.2 ≤ u.2 + L * dist v.1 u.1 := by
  constructor
  · rintro ⟨g,hg,_,hu,hv⟩ v hV u hU
    exact (hv v hV).trans ((hg v.1 u.1).trans (add_le_add_left (hu u hU) _))
  · intro H
    refine ⟨upperEnv L U, upperEnv_lip hL hn hlo, ?_, ?_, ?_⟩
    · intro y
      exact ⟨upperEnv_lo hL hn hlo y, upperEnv_upper hL hlo (hcap y)⟩
    · intro u hu
      exact upperEnv_upper hL hlo hu
    · intro v hv
      apply le_csInf (upperCosts_nonempty L hn v.1)
      rintro q ⟨u,hu,rfl⟩
      exact H v hv u hu

theorem convex_mix_upper {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {g : E → ℝ} {L : ℝ} (hC : ConvexOn ℝ Y g)
    (hg : nativeLip L g) (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (b : ι → ℝ) (y : E) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i ∈ Y)
    (hb : ∀ i ∈ s, g (p i) ≤ b i) :
    g y ≤ (∑ i ∈ s, w i * b i) + L * dist y (∑ i ∈ s, w i • p i) := by
  have hJ := hC.map_sum_le hw h1 hp
  simp only [smul_eq_mul] at hJ
  have hS : (∑ i ∈ s, w i * g (p i)) ≤ ∑ i ∈ s, w i * b i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)
  exact (hg y _).trans (add_le_add_left (hJ.trans hS) _)

theorem finite_native_compact {I Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (C : I → Set Z) (hC : ∀ i, IsClosed (C i))
    (hf : ∀ s : Finset I, (sampleSet C s).Nonempty) :
    (⋂ i, C i).Nonempty := by
  classical
  have hclosed : ∀ s : Finset I, IsClosed (sampleSet C s) := by
    intro s
    have he : sampleSet C s = ⋂ i ∈ s, C i := by
      ext z
      simp [sampleSet]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hC i
  have hd : Directed (fun x y : Set Z => x ⊇ y) (sampleSet C) := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro z hz i hi
      exact hz i (Finset.mem_union.mpr (Or.inl hi))
    · intro z hz i hi
      exact hz i (Finset.mem_union.mpr (Or.inr hi))
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (sampleSet C) hd hf (fun s => (hclosed s).isCompact) hclosed
  refine ⟨z, Set.mem_iInter.mpr fun i => ?_⟩
  exact (Set.mem_iInter.mp hz {i}) i (Finset.mem_singleton_self i)

theorem finite_aggregate_exact {X Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (value : X → Z → ℝ) (f : X → ℝ) (hc : ∀ x, Continuous (value x))
    (hf : ∀ s : Finset X, ∃ z, ∀ x ∈ s, value x z = f x) :
    ∃ z, ∀ x, value x z = f x := by
  let C : X → Set Z := fun x => {z | value x z = f x}
  have hC : ∀ x, IsClosed (C x) := fun x => isClosed_eq (hc x) continuous_const
  obtain ⟨z,hz⟩ := finite_native_compact C hC hf
  exact ⟨z,fun x => Set.mem_iInter.mp hz x⟩

theorem max_band (a b x y : ℝ) :
    (a ≤ max x y ∧ max x y ≤ b) ↔ ((a ≤ x ∨ a ≤ y) ∧ x ≤ b ∧ y ≤ b) := by
  simp [le_max_iff, max_le_iff]

theorem min_band (a b x y : ℝ) :
    (a ≤ min x y ∧ min x y ≤ b) ↔ ((a ≤ x ∧ a ≤ y) ∧ (x ≤ b ∨ y ≤ b)) := by
  simp [le_min_iff, min_le_iff]

theorem maxmin_band (a b x y z : ℝ) :
    (a ≤ max (min x y) z ∧ max (min x y) z ≤ b) ↔
    (((a ≤ x ∧ a ≤ y) ∨ a ≤ z) ∧ (x ≤ b ∨ y ≤ b) ∧ z ≤ b) := by
  simp [max_band, le_min_iff, min_le_iff]

theorem finite_DNF_band {I J : Type*} (ts : Finset J) (is : J → Finset I)
    (hn : ts.Nonempty) (hi : ∀ j, (is j).Nonempty) (g : I → ℝ) (a b : ℝ) :
    let m := fun j => ((is j).image g).min' ((hi j).image g)
    let v := (ts.image m).max' (hn.image m)
    (a ≤ v ∧ v ≤ b) ↔
       ((∃ j ∈ ts, ∀ i ∈ is j, a ≤ g i) ∧ ∀ j ∈ ts, ∃ i ∈ is j, g i ≤ b) := by
  classical
  dsimp
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp
        (Finset.max'_mem (ts.image (fun j => ((is j).image g).min' ((hi j).image g))) _)
      refine ⟨j,hj,?_⟩
      intro i hmi
      exact ha.trans (he.symm ▸ Finset.min'_le ((is j).image g) (g i)
        (Finset.mem_image.mpr ⟨i,hmi,rfl⟩))
    · intro j hj
      obtain ⟨i,hm,he⟩ := Finset.mem_image.mp (Finset.min'_mem ((is j).image g) _)
      refine ⟨i,hm,?_⟩
      rw [he]
      exact (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)).trans hb
  · rintro ⟨⟨j,hj,h⟩, hB⟩
    constructor
    · have hmin : a ≤ ((is j).image g).min' ((hi j).image g) := by
        apply Finset.le_min'
        intro y hy
        obtain ⟨i,hm,rfl⟩ := Finset.mem_image.mp hy
        exact h i hm
      exact hmin.trans (Finset.le_max' (ts.image (fun j => ((is j).image g).min' ((hi j).image g))) _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
    · apply Finset.max'_le
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i,hm,hb⟩ := hB j hj
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,hm,rfl⟩)).trans hb

theorem max_nonexpansive (a b c d ε : ℝ) (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b - max c d| ≤ ε := by
  rw [abs_le] at ha hb ⊢
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
    simp only [max_eq_right h, max_eq_left h, max_eq_right h', max_eq_left h'] <;> constructor <;> linarith

theorem min_nonexpansive (a b c d ε : ℝ) (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |min a b - min c d| ≤ ε := by
  rw [abs_le] at ha hb ⊢
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
    simp only [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h'] <;> constructor <;> linarith

theorem one_sided_projection_error (f g H ε : ℝ)
    (hg : g ≤ f) (hH : H ≤ f + ε) (hgreat : g - ε ≤ H) :
    H - f ≤ ε ∧ f - H ≤ (f-g)+ε := by
  constructor <;> linarith

theorem bottleneck_half_defect_lower (f u q ε : ℝ)
    (hu : u ≤ f) (hq : q ≤ u + ε) (herr : f - ε ≤ q) :
    (f-u)/2 ≤ ε := by linarith

theorem bottleneck_half_defect_upper (f u D : ℝ) (h : u ≤ f)
    (hD : f-u ≤ D) :
    |u + D/2 - f| ≤ D/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem sample_error_bound (f g fs gs e Wf Wg : ℝ)
    (hs : |fs-gs| ≤ e) (hf : |f-fs| ≤ Wf) (hg : |g-gs| ≤ Wg) :
    |f-g| ≤ e+Wf+Wg := by
  rw [abs_le] at *
  constructor <;> linarith

theorem outer_optimum_lower (g xmin f rmin eps w : ℝ)
    (h1 : rmin ≤ f) (h2 : f - eps ≤ g) (h3 : g - w ≤ xmin) :
    rmin-eps-w ≤ xmin := by linarith

theorem outer_witness_bound (f g m v eps w t : ℝ)
    (h1 : f-eps ≤ g+w) (h2 : g ≤ m+t) (h3 : m ≤ v) :
    f ≤ v+eps+w+t := by linarith

theorem true_optimum_slack (g m v eps w : ℝ)
    (hg : g ≤ v) (h : v-eps-w ≤ m) :
    g ≤ m+eps+w := by linarith

theorem chain_step (a b c : ℝ) (h : a=1) (hb : min a b=0)
    (hmax : max c b=1) : c=1 := by
  rw [h] at hb
  have hzero : b = 0 := by
    rcases le_total (1:ℝ) b with hle | hle
    · rw [min_eq_left hle] at hb
      linarith
    · rw [min_eq_right hle] at hb
      exact hb
  rw [hzero] at hmax
  rcases le_total c 0 with hle | hle
  · rw [max_eq_right hle] at hmax
    linarith
  · rw [max_eq_left hle] at hmax
    exact hmax

theorem chain_impossible (a b : ℕ → ℝ) (n : ℕ) :
    ¬ chainMarks a b n := by
  rintro ⟨hV,hE,h0,hn⟩
  have H : ∀ i ≤ n, a i = 1 := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      apply chain_step (a i) (b (i+1)) (a (i+1)) (ih (by omega))
        (hE i (by omega)) (hV (i+1) hi).1
  linarith [H n (le_refl n)]

theorem chain_missing_edge (n k : ℕ) (hk : k < n) :
    ∃ a b : ℕ → ℝ,
      (∀ i ≤ n, max (a i) (b i) = 1 ∧ min (a i) (b i) = 0) ∧
      (∀ i < n, i ≠ k → min (a i) (b (i+1)) = 0) ∧ a 0 = 1 ∧ a n = 0 := by
  let a : ℕ → ℝ := fun i => if i ≤ k then 1 else 0
  let b : ℕ → ℝ := fun i => if i ≤ k then 0 else 1
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro i _
    by_cases hi : i ≤ k <;> simp [a,b,hi]
  · intro i _ hne
    by_cases hi : i ≤ k
    · have hs : i+1 ≤ k := by omega
      simp [a,b,hi,hs]
    · have hs : ¬ i+1 ≤ k := by omega
      simp [a,b,hi,hs]
  · simp [a]
  · simp [a,not_le.mpr hk]

theorem mixture_cap_sharp (a b t L δ : ℝ)
    (ha : a ≤ 0) (hb : b ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hδ : δ=0) : t*a+(1-t)*b+L*δ ≤ 0 := by
  rw [hδ,mul_zero,add_zero]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht ha)
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hb)

theorem native_sample_band {X Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (value : X → Z → ℝ) (f : X → ℝ) (ε : ℝ) (hc : ∀ x, Continuous (value x))
    (hf : ∀ s : Finset X, ∃ z, ∀ x ∈ s, |value x z - f x| ≤ ε) :
    ∃ z, ∀ x, |value x z - f x| ≤ ε := by
  let C : X → Set Z := fun x => {z | |value x z - f x| ≤ ε}
  have hC : ∀ x, IsClosed (C x) := by
    intro x
    exact isClosed_Iic.preimage ((hc x).sub continuous_const).abs
  obtain ⟨z,hz⟩ := finite_native_compact C hC hf
  exact ⟨z,fun x => Set.mem_iInter.mp hz x⟩

theorem finite_exclusion_cover {X I : Type*} [TopologicalSpace X]
    (R K : Set X) (B : I → Set X) (hK : IsCompact K)
    (hB : ∀ i, IsClosed (B i)) (hR : K ⊆ Rᶜ)
    (hex : ∀ x ∉ R, ∃ i, x ∉ B i) :
    ∃ s : Finset I, ∀ x ∈ K, ∃ i ∈ s, x ∉ B i := by
  have hs : K ⊆ ⋃ i, (B i)ᶜ := by
    intro x hx
    obtain ⟨i,hi⟩ := hex x (hR hx)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i => (B i)ᶜ)
    (fun i => (hB i).isOpen_compl) hs
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hm,hx⟩ := Set.mem_iUnion.mp hi
  exact ⟨i,hm,hx⟩

theorem max_minorant_exact {X I : Type*} (S : Finset I) (hn : S.Nonempty)
    (g h : I → X → ℝ) (f : X → ℝ) (hminor : ∀ i ∈ S, ∀ x, g i x ≤ f x)
    (hgreat : ∀ i ∈ S, ∀ x, h i x ≤ g i x)
    (hH : ∀ x, (S.image (fun i => h i x)).max' (hn.image _) = f x) :
    ∀ x, (S.image (fun i => g i x)).max' (hn.image _) = f x := by
  classical
  intro x
  apply le_antisymm
  · apply Finset.max'_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hminor i hi x
  · rw [← hH x]
    apply Finset.max'_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (hgreat i hi x).trans (Finset.le_max' (S.image (fun i => g i x)) _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

theorem convexHull_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × ℝ)} {lo : ℝ} (hlo : ∀ u ∈ U, lo ≤ u.2) :
    ∀ u ∈ convexHull ℝ U, lo ≤ u.2 := by
  have hc : Convex ℝ {u : E × ℝ | lo ≤ u.2} := by
    intro u hu v hv a b ha hb hab
    change lo ≤ a*u.2+b*v.2
    change lo ≤ u.2 at hu
    change lo ≤ v.2 at hv
    have hsum : lo = a*lo+b*lo := by rw [← add_mul,hab,one_mul]
    exact hsum.le.trans (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))
  intro u hu
  exact convexHull_min hlo hc hu

theorem convexHull_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × ℝ)} (hn : U.Nonempty) : (convexHull ℝ U).Nonempty := by
  exact hn.mono (subset_convexHull ℝ U)

theorem convexEnv_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L lo : ℝ} {U : Set (E × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) : nativeLip L (convexEnv L U) := by
  exact upperEnv_lip hL (convexHull_ne hn) (convexHull_lower hlo)

theorem convexEnv_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L lo : ℝ} {U : Set (E × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) :
    ConvexOn ℝ Set.univ (convexEnv L U) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change convexEnv L U (a • x + b • y) ≤
    a * convexEnv L U x + b * convexEnv L U y
  apply le_of_forall_pos_le_add
  intro ε hε
  have hx : sInf (upperCosts L (convexHull ℝ U) x) < convexEnv L U x + ε :=
    lt_add_of_pos_right _ hε
  have hy : sInf (upperCosts L (convexHull ℝ U) y) < convexEnv L U y + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨_,⟨u,hu,rfl⟩,huv⟩ := exists_lt_of_csInf_lt
    (upperCosts_nonempty L (convexHull_ne hn) x) hx
  obtain ⟨_,⟨v,hv,rfl⟩,hvv⟩ := exists_lt_of_csInf_lt
    (upperCosts_nonempty L (convexHull_ne hn) y) hy
  have hmix := convex_convexHull ℝ U hu hv ha hb hab
  have he := upperEnv_term hL (convexHull_lower hlo) (a • x + b • y) hmix
  change convexEnv L U (a • x + b • y) ≤
    a*u.2+b*v.2 + L*dist (a • x + b • y) (a • u.1 + b • v.1) at he
  have hdist : dist (a • x + b • y) (a • u.1 + b • v.1) ≤
      a*dist x u.1 + b*dist y v.1 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hvec : a • x + b • y - (a • u.1 + b • v.1) =
        a • (x-u.1) + b • (y-v.1) := by
      rw [smul_sub,smul_sub]
      abel
    rw [hvec]
    calc
      _ ≤ ‖a • (x-u.1)‖ + ‖b • (y-v.1)‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  have h₁ := mul_le_mul_of_nonneg_left hdist hL
  have h₂ := mul_le_mul_of_nonneg_left (le_of_lt huv) ha
  have h₃ := mul_le_mul_of_nonneg_left (le_of_lt hvv) hb
  have h₄ : a*ε+b*ε=ε := by nlinarith
  nlinarith

theorem convexEnv_greatest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {U : Set (E × ℝ)} (hn : U.Nonempty) {g : E → ℝ}
    (hC : ConvexOn ℝ Set.univ g) (hg : nativeLip L g)
    (hu : ∀ u ∈ U, g u.1 ≤ u.2) (y : E) :
    g y ≤ convexEnv L U y := by
  have hepi := hC.convex_epigraph
  have hsub : U ⊆ {p : E × ℝ | p.1 ∈ Set.univ ∧ g p.1 ≤ p.2} :=
    fun u hu' => ⟨Set.mem_univ _, hu u hu'⟩
  exact upperEnv_greatest (convexHull_ne hn) hg (fun u hu' => (convexHull_min hsub hepi hu').2) y

theorem convexEnv_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L lo : ℝ} {U : Set (E × ℝ)} (hL : 0 ≤ L)
    (hlo : ∀ u ∈ U, lo ≤ u.2) {u : E × ℝ} (hu : u ∈ U) :
    convexEnv L U u.1 ≤ u.2 := by
  exact upperEnv_upper hL (convexHull_lower hlo) (subset_convexHull ℝ U hu)

theorem convex_band_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L lo : ℝ} {U V : Set (E × ℝ)} (hL : 0 ≤ L) (hn : U.Nonempty)
    (hlo : ∀ u ∈ U, lo ≤ u.2) :
    (∃ g : E → ℝ, ConvexOn ℝ Set.univ g ∧ nativeLip L g ∧
        (∀ u ∈ U, g u.1 ≤ u.2) ∧ ∀ v ∈ V, v.2 ≤ g v.1) ↔
    ∀ v ∈ V, ∀ u ∈ convexHull ℝ U, v.2 ≤ u.2 + L*dist v.1 u.1 := by
  constructor
  · rintro ⟨g,hC,hg,hu,hv⟩ v hV u hU
    exact (hv v hV).trans ((convexEnv_greatest hn hC hg hu v.1).trans
      (upperEnv_term hL (convexHull_lower hlo) v.1 hU))
  · intro H
    refine ⟨convexEnv L U, convexEnv_convex hL hn hlo, convexEnv_lip hL hn hlo,
      fun u hu => convexEnv_upper hL hlo hu, ?_⟩
    intro v hv
    apply le_csInf (upperCosts_nonempty L (convexHull_ne hn) v.1)
    rintro q ⟨u,hu,rfl⟩
    exact H v hv u hu
end ContinuousNative
