import Mathlib

namespace O6LinearGrade

open Set

variable {X Z G C Y : Type*}

def ExactGrade (L : X → Z) (h : X → G) : Prop :=
  ∀ x x', L x = L x' → h x = h x'

def OneGrade (L : X → Z) (A : X → C → Set Y) : Prop :=
  ∀ x c, ∃ y, ∀ x', L x' = L x → y ∈ A x' c

def FactorOnRange (L : X → Z) (h : X → G) : Prop :=
  ∃ d : Set.range L → G, ∀ x, d ⟨L x, ⟨x, rfl⟩⟩ = h x

def Superline (f : ℝ → ℝ) (t a : ℝ) : Prop :=
  ∀ u, f u ≤ f t + (u - t) * a

def LowerLaw (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ t y, y ∈ S → v t ≤ c y + t * a y

def ActualWinner (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) (t : ℝ) (y : Y) : Prop :=
  y ∈ S ∧ v t = c y + t * a y

def MarkTrace (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) : Set (Y × ℝ) :=
  {z | ∃ t, ActualWinner S a c v t z.1 ∧ z.2 = c z.1 - v 0}

variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

def ExactOn (D : Set V) (L : V →ₗ[ℝ] U) (h : V → G) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, L x = L x' → h x = h x'

def BadDifference (D : Set V) (h : V → G) (u : V) : Prop :=
  ∃ x ∈ D, ∃ x' ∈ D, u = x - x' ∧ h x ≠ h x'

def SpanOfDifferences {I : Type*} (x : I → V) (a : V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i => x i - a)

open scoped RealInnerProductSpace

noncomputable def Refl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : E :=
  x - (2 * ⟪u,x⟫ / ⟪u,u⟫) • u

theorem exact_iff_factor_on_range (L : X → Z) (h : X → G) :
    ExactGrade L h ↔ FactorOnRange L h := by
  constructor
  · intro hex
    classical
    let d : Set.range L → G := fun z => h (Classical.choose z.property)
    refine ⟨d, ?_⟩
    intro x
    exact hex _ _ (Classical.choose_spec (show ∃ a, L a = L x from ⟨x, rfl⟩))
  · rintro ⟨d, hd⟩ x x' hh
    have hs : (⟨L x, ⟨x, rfl⟩⟩ : Set.range L) = ⟨L x', ⟨x', rfl⟩⟩ := Subtype.ext hh
    rw [← hd x, ← hd x', hs]

theorem exact_pair_grades (L : X → Z) (h : X → G) (g : X → C) :
    ExactGrade L (fun x => (h x, g x)) ↔ ExactGrade L h ∧ ExactGrade L g := by
  constructor
  · intro he
    exact ⟨fun x x' e => congrArg Prod.fst (he x x' e),
      fun x x' e => congrArg Prod.snd (he x x' e)⟩
  · rintro ⟨hh,hg⟩ x x' e
    exact Prod.ext (hh x x' e) (hg x x' e)

theorem exact_refinement (L : X → Z) (M : X → C) (h : X → G)
    (hm : ∀ x x', M x = M x' → L x = L x') (he : ExactGrade L h) :
    ExactGrade M h := by
  intro x x' e
  exact he x x' (hm x x' e)

theorem selector_refinement (L : X → Z) (M : X → G) (A : X → C → Set Y)
    (hm : ∀ x x', M x = M x' → L x = L x') (he : OneGrade L A) :
    OneGrade M A := by
  intro x c
  obtain ⟨y, hy⟩ := he x c
  exact ⟨y, fun x' e => hy x' (hm x' x e)⟩

theorem selector_of_exact_all_sets (L : X → Z) (A : X → C → Set Y)
    (he : ExactGrade L A) (hn : ∀ x c, (A x c).Nonempty) :
    OneGrade L A := by
  intro x c
  obtain ⟨y, hy⟩ := hn x c
  refine ⟨y, ?_⟩
  intro x' e
  have hh : A x' c = A x c := congrFun (he x' x e) c
  rwa [hh]

theorem selector_pair_necessary (L : X → Z) (A : X → C → Set Y)
    (he : OneGrade L A) {x x' : X} (e : L x = L x') (c : C) :
    (A x c ∩ A x' c).Nonempty := by
  obtain ⟨y, hy⟩ := he x c
  exact ⟨y, hy x rfl, hy x' e.symm⟩

theorem selector_multi_obstruction (L : X → Z) (A : X → C → Set Y)
    {I : Type*} (xi : I → X) (x : X) (c : C)
    (he : ∀ i, L (xi i) = L x)
    (hbad : ¬ ∃ y, ∀ i, y ∈ A (xi i) c) :
    ¬ OneGrade L A := by
  intro h
  obtain ⟨y, hy⟩ := h x c
  exact hbad ⟨y, fun i => hy (xi i) (he i)⟩

theorem selector_iff_no_bad_family (L : X → Z) (A : X → C → Set Y) :
    OneGrade L A ↔
      ∀ x c (T : Set X), (∀ t ∈ T, L t = L x) → ∃ y, ∀ t ∈ T, y ∈ A t c := by
  constructor
  · intro h x c T hT
    obtain ⟨y,hy⟩ := h x c
    exact ⟨y, fun t ht => hy t (hT t ht)⟩
  · intro h x c
    obtain ⟨y,hy⟩ := h x c {t | L t = L x} (fun _ h => h)
    exact ⟨y, fun t ht => hy t ht⟩

theorem exact_iff_no_bad_difference (D : Set V) (L : V →ₗ[ℝ] U) (h : V → G) :
    ExactOn D L h ↔ ∀ u ∈ L.ker, ¬ BadDifference D h u := by
  constructor
  · intro he u hu hb
    obtain ⟨x,hx,x',hx',rfl,hne⟩ := hb
    have h0 : L x - L x' = 0 := by
      simpa [LinearMap.mem_ker, map_sub] using hu
    exact hne (he x hx x' hx' (sub_eq_zero.mp h0))
  · intro hn x hx x' hx' he
    by_contra hd
    apply hn (x-x') ?_ ⟨x,hx,x',hx',rfl,hd⟩
    simp [LinearMap.mem_ker, map_sub, he]

theorem span_ker_iff_constant {I : Type*} (L : V →ₗ[ℝ] U) (x : I → V) (a : V) :
    SpanOfDifferences x a ≤ L.ker ↔ ∀ i, L (x i) = L a := by
  rw [SpanOfDifferences, Submodule.span_le]
  constructor
  · intro hs i
    have h0 : L (x i - a) = 0 := hs ⟨i, rfl⟩
    exact sub_eq_zero.mp (by simpa [map_sub] using h0)
  · intro h u hu
    obtain ⟨i,rfl⟩ := hu
    simp [LinearMap.mem_ker, map_sub, h i]

theorem span_independent_anchor {I : Type*} (L : V →ₗ[ℝ] U) (x : I → V) (i j : I) :
    SpanOfDifferences x (x i) ≤ L.ker ↔ SpanOfDifferences x (x j) ≤ L.ker := by
  rw [span_ker_iff_constant, span_ker_iff_constant]
  constructor <;> intro h k
  · exact (h k).trans (h j).symm
  · exact (h k).trans (h i).symm

theorem excluded_labels_iff_missing {I : Type*} (T : Set I) :
    (∃ w : I, ∀ i ∈ T, w ≠ i) ↔ T ≠ Set.univ := by
  constructor
  · rintro ⟨w,hw⟩ he
    exact hw w (by rw [he]; trivial) rfl
  · intro h
    by_contra hn
    apply h
    apply Set.eq_univ_of_forall
    intro w
    by_contra hw
    exact hn ⟨w, fun i hi e => hw (e.symm ▸ hi)⟩

theorem excluded_all_empty {I : Type*} : ¬ ∃ w : I, ∀ i : I, w ≠ i := by
  rintro ⟨w, hw⟩
  exact hw w rfl

theorem excluded_proper_family {I : Type*} {T : Set I} {j : I} (hj : j ∉ T) :
    ∃ w : I, ∀ i ∈ T, w ≠ i := by
  exact ⟨j, fun i hi e => hj (e.symm ▸ hi)⟩

theorem support_shift (f : ℝ → ℝ) (t a k : ℝ) (h : Superline f t a) :
    Superline (fun u => f u + k) t a := by
  intro u
  have := h u
  linarith

theorem support_monotone (f : ℝ → ℝ) {s t a b : ℝ} (hst : s < t)
    (ha : Superline f s a) (hb : Superline f t b) :
    b ≤ a := by
  have h1 := ha t
  have h2 := hb s
  have hm : 0 ≤ (t-s)*(a-b) := by nlinarith
  have hp : 0 < t-s := sub_pos.mpr hst
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hp)

theorem common_support_step (f g : ℝ → ℝ) {s t a b : ℝ}
    (hf1 : Superline f s a) (hf2 : Superline f t b)
    (hg1 : Superline g s a) (hg2 : Superline g t b) :
    |(f t - f s) - (g t - g s)| ≤ (t-s)*(a-b) := by
  rw [abs_le]
  have h1 := hf1 t
  have h2 := hf2 s
  have h3 := hg1 t
  have h4 := hg2 s
  constructor <;> nlinarith

theorem telescope_step_bound (f g s : ℕ → ℝ) (δ : ℝ) (N : ℕ)
    (h : ∀ i, i < N → |(f (i+1)-f i) - (g (i+1)-g i)| ≤ δ*(s i - s (i+1))) :
    |(f N-f 0) - (g N-g 0)| ≤ δ*(s 0-s N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hs := h n (Nat.lt_succ_self n)
    rw [abs_le] at hp hs ⊢
    constructor <;> nlinarith [hp.1,hp.2,hs.1,hs.2]

theorem archimedean_zero_bound (x B : ℝ) (h : ∀ n : ℕ, 0 < n → |x| ≤ B / (n : ℝ)) :
    x = 0 := by
  by_contra hx
  have hp : 0 < |x| := abs_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (B / |x|))
  have hnp : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnN : 0 < n := by exact_mod_cast hnp
  have hupper := (le_div_iff₀ hnp).mp (h n hnN)
  have hlow : B < (n : ℝ) * |x| :=
    (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  nlinarith

theorem shared_support_normalized (f g : ℝ → ℝ) (a b : ℝ)
    (h : ∀ t : ℝ, ∃ s : ℝ, Superline f t s ∧ Superline g t s) :
    f b - f a = g b - g a := by
  classical
  let s : ℝ → ℝ := fun t => Classical.choose (h t)
  have hs : ∀ t, Superline f t (s t) ∧ Superline g t (s t) :=
    fun t => Classical.choose_spec (h t)
  have hh : ∀ n : ℕ, 0 < n →
      |(f b-f a)-(g b-g a)| ≤ ((b-a)*(s a-s b))/(n:ℝ) := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    let δ : ℝ := (b-a)/(n:ℝ)
    let p : ℕ → ℝ := fun i => a + (i:ℝ)*δ
    have p0 : p 0 = a := by simp [p]
    have pn : p n = b := by
      dsimp [p,δ]
      field_simp; ring
    have ps : ∀ i : ℕ, p (i+1)-p i = δ := by
      intro i
      simp only [p, Nat.cast_add, Nat.cast_one]
      ring
    have htel := telescope_step_bound (fun i => f (p i)) (fun i => g (p i))
      (fun i => s (p i)) δ n (by
        intro i _
        have ht := common_support_step f g (hs (p i)).1 (hs (p (i+1))).1
          (hs (p i)).2 (hs (p (i+1))).2
        rw [ps i] at ht
        exact ht)
    simp only [p0,pn] at htel
    convert htel using 1
    dsimp [δ]
    ring
  have h0 := archimedean_zero_bound ((f b-f a)-(g b-g a)) ((b-a)*(s a-s b)) hh
  linarith

theorem actual_winner_support (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) {t : ℝ} {y : Y}
    (hl : LowerLaw S a c v) (hy : ActualWinner S a c v t y) :
    Superline v t (a y) := by
  intro u
  have h1 := hl u y hy.1
  have h2 := hy.2
  nlinarith

theorem shared_actual_winners_normalized (S T : Set Y) (a c d : Y → ℝ) (v w : ℝ → ℝ)
    (hv : LowerLaw S a c v) (hw : LowerLaw T a d w)
    (h : ∀ t, ∃ y, ActualWinner S a c v t y ∧ ActualWinner T a d w t y)
    (p q : ℝ) :
    v q-v p = w q-w p := by
  apply shared_support_normalized
  intro t
  obtain ⟨y, hy, hy'⟩ := h t
  exact ⟨a y, actual_winner_support S a c v hv hy, actual_winner_support T a d w hw hy'⟩

theorem actual_winner_shift_iff (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) (t k : ℝ) (y : Y) :
    ActualWinner S a (fun z => c z+k) (fun u => v u+k) t y ↔ ActualWinner S a c v t y := by
  simp only [ActualWinner]
  constructor
  · rintro ⟨hy, he⟩
    exact ⟨hy, by linarith⟩
  · rintro ⟨hy, he⟩
    exact ⟨hy, by linarith⟩

theorem winner_marked_height (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) {t : ℝ} {y : Y}
    (hw : ActualWinner S a c v t y) :
    (y, v t-v 0-t*a y) ∈ MarkTrace S a c v := by
  exact ⟨t, hw, by have := hw.2; linarith⟩

theorem marked_trace_recovers_winner (S : Set Y) (a c : Y → ℝ) (v : ℝ → ℝ) (t : ℝ) (y : Y) :
    ActualWinner S a c v t y ↔ (y, v t-v 0-t*a y) ∈ MarkTrace S a c v := by
  constructor
  · exact winner_marked_height S a c v
  · rintro ⟨u, hw, he⟩
    exact ⟨hw.1, by linarith⟩

theorem same_trace_and_normalized_profile (S T : Set Y) (a c d : Y → ℝ) (v w : ℝ → ℝ)
    (hn : ∀ t, v t-v 0 = w t-w 0)
    (htrace : MarkTrace S a c v = MarkTrace T a d w) :
    ∀ t y, ActualWinner S a c v t y ↔ ActualWinner T a d w t y := by
  intro t y
  rw [marked_trace_recovers_winner, marked_trace_recovers_winner, htrace, hn t]

theorem same_winners_and_normalized_profile_trace (S T : Set Y) (a c d : Y → ℝ) (v w : ℝ → ℝ)
    (hn : ∀ t, v t-v 0 = w t-w 0)
    (ha : ∀ t y, ActualWinner S a c v t y ↔ ActualWinner T a d w t y) :
    MarkTrace S a c v = MarkTrace T a d w := by
  ext z
  constructor
  · rintro ⟨t,h,he⟩
    have h' := (ha t z.1).mp h
    refine ⟨t,h',?_⟩
    have h1 := h.2
    have h2 := h'.2
    have h3 := hn t
    linarith
  · rintro ⟨t,h,he⟩
    have h' := (ha t z.1).mpr h
    refine ⟨t,h',?_⟩
    have h1 := h.2
    have h2 := h'.2
    have h3 := hn t
    linarith

theorem face_two_point_positive {a u v t : ℝ} (hu : a ≤ u) (hv : a ≤ v)
    (ht : 0 < t) (ht' : t < 1) (h : t*u+(1-t)*v = a) : u = a ∧ v = a := by
  constructor
  · by_contra hne
    have hp : 0 < u-a := sub_pos.mpr (lt_of_le_of_ne hu (Ne.symm hne))
    have h1 := mul_pos ht hp
    have h2 := mul_nonneg (sub_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr hv)
    nlinarith
  · by_contra hne
    have hp : 0 < v-a := sub_pos.mpr (lt_of_le_of_ne hv (Ne.symm hne))
    have h1 := mul_pos (sub_pos.mpr ht') hp
    have h2 := mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hu)
    nlinarith

theorem vertical_ray_min_forces_zero {lo a t : ℝ} (ha : lo ≤ a) (ht : 0 ≤ t) (h : a+t = lo) :
    t = 0 ∧ a = lo := by
  constructor <;> linarith

theorem shared_compact_extreme_face {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : I → Set E) (K F : Set E)
    (hK : ∀ i, convexHull ℝ (S i) = K) (hF : IsExtreme ℝ K F)
    (hc : IsCompact F) (hn : F.Nonempty) :
    ∃ z ∈ F, ∀ i, z ∈ S i := by
  obtain ⟨z,hz⟩ := hc.extremePoints_nonempty hn
  rw [hF.extremePoints_eq] at hz
  refine ⟨z,hz.1,?_⟩
  intro i
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  rw [hK i]
  exact hz.2

theorem exposed_face_isExtreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (ell : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hm : ∀ z ∈ K, m ≤ ell z) :
    IsExtreme ℝ K (K ∩ {z | ell z = m}) := by
  rw [isExtreme_iff]
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,hz'⟩ := hseg
  have he : a*ell x+b*ell y = m := by
    have hh := congrArg ell hz'
    have hzm : ell z = m := hz.2
    simpa only [map_add, map_smul, smul_eq_mul, hzm] using hh
  have hh : a*ell x+(1-a)*ell y=m := by
    have hb' : b=1-a := by linarith
    rwa [← hb']
  have hh' := face_two_point_positive (hm x hx) (hm y hy) ha (by linarith) hh
  exact ⟨hx,hh'.1⟩

theorem same_hull_compact_exposed_originals {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : I → Set E) (K : Set E) (ell : E →ₗ[ℝ] ℝ) (m : ℝ)
    (hK : ∀ i, convexHull ℝ (S i) = K)
    (hm : ∀ z ∈ K, m ≤ ell z)
    (hc : IsCompact (K ∩ {z | ell z = m}))
    (hn : (K ∩ {z | ell z = m}).Nonempty) :
    ∃ z ∈ K, ell z = m ∧ ∀ i, z ∈ S i := by
  obtain ⟨z,hz,hall⟩ := shared_compact_extreme_face S K (K ∩ {z | ell z=m}) hK
    (exposed_face_isExtreme K ell m hm) hc hn
  exact ⟨z,hz.1,hz.2,hall⟩

theorem reflection_same_record {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] U) (u x : E) (hu : u ∈ L.ker) :
    L (Refl u x) = L x := by
  have hu' : L u = 0 := hu
  simp [Refl, map_sub, hu']

theorem reflection_swap_equal_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    Refl (x-y) x = y := by
  have hden : ⟪x-y,x-y⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr (sub_ne_zero.mpr hne))
  have hnum : 2*⟪x-y,x⟫ = ⟪x-y,x-y⟫ := by
    simp only [inner_sub_left,inner_sub_right]
    rw [real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
    ring
  rw [Refl,hnum,div_self hden,one_smul]
  abel

theorem reflection_preserves_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) :
    ‖Refl u x‖ = ‖x‖ := by
  by_cases hu : u=0
  · simp [Refl,hu]
  · have hd : ⟪u,u⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hu)
    let a : ℝ := 2*⟪u,x⟫/⟪u,u⟫
    have ha : a*⟪u,u⟫ = 2*⟪u,x⟫ := by
      dsimp [a]
      exact div_mul_cancel₀ _ hd
    have hq : ⟪Refl u x,Refl u x⟫ = ⟪x,x⟫ := by
      change ⟪x-a • u,x-a • u⟫ = ⟪x,x⟫
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
      rw [real_inner_comm u x]
      linear_combination a*ha
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
    nlinarith [norm_nonneg (Refl u x), norm_nonneg x]

theorem sphere_exact_iff_reflections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] U) (r : ℝ) (h : E → G) :
    ExactOn {x | ‖x‖=r} L h ↔
      ∀ u ∈ L.ker, ∀ x : E, ‖x‖=r → h (Refl u x) = h x := by
  constructor
  · intro he u hu x hx
    exact he (Refl u x) ((reflection_preserves_norm u x).trans hx) x hx (reflection_same_record L u x hu)
  · intro he x hx y hy hxy
    by_cases hn : x=y
    · rw [hn]
    · have hk : x-y ∈ L.ker := by simp [LinearMap.mem_ker,map_sub,hxy]
      have hh := he (x-y) hk x hx
      have hr := reflection_swap_equal_norm x y (hx.trans hy.symm) hn
      rw [hr] at hh
      exact hh.symm

theorem quotient_record_rank [FiniteDimensional ℝ V] (K : Submodule ℝ V) :
    Module.finrank ℝ (V ⧸ K) + Module.finrank ℝ K = Module.finrank ℝ V := by
  exact Submodule.finrank_quotient_add_finrank K

theorem linear_record_rank_ker [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] U) :
    Module.finrank ℝ ↥L.range + Module.finrank ℝ ↥L.ker = Module.finrank ℝ V := by
  exact LinearMap.finrank_range_add_finrank_ker L

end O6LinearGrade
