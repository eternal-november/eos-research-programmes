import Mathlib
open scoped BigOperators
noncomputable section
namespace RelativeRepresentation

def dot {B : Type*} [Fintype B] (u v : B → ℝ) : ℝ :=
  ∑ b, u b * v b

theorem dot_nonneg {B : Type*} [Fintype B] (u v : B → ℝ)
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) : 0 ≤ dot u v := by
  unfold dot
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (hu b) (hv b))

theorem dot_zero_iff {B : Type*} [Fintype B] (u v : B → ℝ)
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    dot u v = 0 ↔ ∀ b, u b = 0 ∨ v b = 0 := by
  unfold dot
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hu b) (hv b))]
  simp [mul_eq_zero]

theorem dot_pos_slot {B : Type*} [Fintype B] (u v : B → ℝ)
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b)
    (hp : 0 < dot u v) : ∃ b, 0 < u b ∧ 0 < v b := by
  by_contra h
  have hz : dot u v = 0 := (dot_zero_iff u v hu hv).mpr (by
    intro b
    by_cases hu0 : u b = 0
    · exact Or.inl hu0
    · right
      by_contra hv0
      exact h ⟨b, lt_of_le_of_ne (hu b) (Ne.symm hu0),
        lt_of_le_of_ne (hv b) (Ne.symm hv0)⟩)
  linarith

theorem dot_add_left {B : Type*} [Fintype B] (u v z : B → ℝ) :
    dot (fun b => u b + v b) z = dot u z + dot v z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_weighted_rows {B I : Type*} [Fintype B] [Fintype I]
    (U : I → B → ℝ) (z : B → ℝ) (c : I → ℝ) :
    dot (fun b => ∑ i, c i * U i b) z = ∑ i, c i * dot (U i) z := by
  simp only [dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tight_constant_vanishes {Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (a : B → ℝ) (c : ℝ) (f : Q → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (ha : ∀ b, 0 ≤ a b) (hc : 0 ≤ c)
    (he : ∀ q, f q = c + dot a (slack q))
    (ht : ∃ q, f q = 0) :
    c = 0 ∧ ∀ q, f q = dot a (slack q) := by
  obtain ⟨q, hq⟩ := ht
  have hn := dot_nonneg _ _ ha (hs q)
  have hzero : c = 0 := by linarith [he q]
  refine ⟨hzero, ?_⟩
  intro q'
  simpa [hzero] using he q'

theorem conditional_constant_vanishes {Q B I : Type*} [Fintype B] [Fintype I]
    (slack : Q → B → ℝ) (h : Q → I → ℝ) (a : B → ℝ) (β : I → ℝ)
    (c : ℝ) (g : Q → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (ha : ∀ b, 0 ≤ a b) (hc : 0 ≤ c)
    (he : ∀ q, g q = c + dot a (slack q) + dot β (h q))
    (ht : ∃ q, g q = 0 ∧ (∀ i, β i * h q i = 0)) :
    c = 0 ∧ ∀ q, g q = dot a (slack q) + dot β (h q) := by
  obtain ⟨q, hq, hz⟩ := ht
  have hsum : dot β (h q) = 0 := by
    unfold dot
    exact Finset.sum_eq_zero (fun i _ => hz i)
  have hn := dot_nonneg _ _ ha (hs q)
  have hzero : c = 0 := by linarith [he q]
  refine ⟨hzero, ?_⟩
  intro q'
  simpa [hzero] using he q'

def repairMultiplier {I : Type*} (β : I → ℝ) : I → ℝ :=
  fun i => max 0 (-β i)

theorem repairMultiplier_nonneg {I : Type*} (β : I → ℝ) :
    ∀ i, 0 ≤ repairMultiplier β i := by
  intro i
  exact le_max_left _ _

theorem repairedCoeff_nonneg {I : Type*} (β : I → ℝ) :
    ∀ i, 0 ≤ β i + repairMultiplier β i := by
  intro i
  have hh : -β i ≤ repairMultiplier β i := le_max_right _ _
  linarith

theorem repairMultiplier_scope {I : Type*} (β : I → ℝ) (i : I)
    (hz : β i = 0) : repairMultiplier β i = 0 := by
  simp [repairMultiplier, hz]

def completedRow {B I : Type*} [Fintype I] (a : B → ℝ) (β : I → ℝ)
    (U : I → B → ℝ) : B → ℝ :=
  fun b => a b + ∑ i, (β i + repairMultiplier β i) * U i b

theorem completedRow_nonneg {B I : Type*} [Fintype I] (a : B → ℝ) (β : I → ℝ)
    (U : I → B → ℝ) (ha : ∀ b, 0 ≤ a b) (hU : ∀ i b, 0 ≤ U i b) :
    ∀ b, 0 ≤ completedRow a β U b := by
  intro b
  apply add_nonneg (ha b)
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (repairedCoeff_nonneg β i) (hU i b))

-- Algebraic assembly from independently supplied tight Farkas rows.
theorem completedRow_identity {Q B I : Type*} [Fintype B] [Fintype I]
    (slack : Q → B → ℝ) (h : Q → I → ℝ) (g : Q → ℝ)
    (a : B → ℝ) (β : I → ℝ) (U : I → B → ℝ)
    (hh : ∀ q i, h q i = dot (U i) (slack q))
    (hg : ∀ q, g q = dot a (slack q) + dot β (h q)) :
    ∀ q, g q + dot (repairMultiplier β) (h q) =
      dot (completedRow a β U) (slack q) := by
  intro q
  rw [hg q, add_assoc, ← dot_add_left β (repairMultiplier β) (h q)]
  change dot a (slack q) + dot (fun i => β i + repairMultiplier β i) (h q) =
    dot (fun b => a b + ∑ i, (β i + repairMultiplier β i) * U i b) (slack q)
  rw [dot_add_left a (fun b => ∑ i, (β i + repairMultiplier β i) * U i b),
    dot_weighted_rows U (slack q) (fun i => β i + repairMultiplier β i)]
  congr 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  rw [hh]
  rfl

def factor {D W B : Type*} [Fintype B] (U : D → B → ℝ)
    (V : W → B → ℝ) : D → W → ℝ := fun d w => dot (U d) (V w)

-- A single common right code, with all conditional rows compensated.
theorem common_completed_factorization {Q W B I D : Type*}
    [Fintype B] [Fintype I]
    (slack : Q → B → ℝ) (lift : W → Q) (h : Q → I → ℝ)
    (g : Q → D → ℝ) (U : I → B → ℝ) (a : D → B → ℝ) (β : D → I → ℝ)
    (hn : ∀ q b, 0 ≤ slack q b) (hU : ∀ i b, 0 ≤ U i b)
    (ha : ∀ d b, 0 ≤ a d b)
    (hh : ∀ q i, h q i = dot (U i) (slack q))
    (hg : ∀ q d, g q d = dot (a d) (slack q) + dot (β d) (h q)) :
    ∃ (L : Sum I D → B → ℝ) (R : W → B → ℝ),
      (∀ t b, 0 ≤ L t b) ∧ (∀ w b, 0 ≤ R w b) ∧
      (∀ w i, h (lift w) i = factor L R (.inl i) w) ∧
      (∀ w d, g (lift w) d + dot (repairMultiplier (β d)) (h (lift w)) =
        factor L R (.inr d) w) := by
  refine ⟨Sum.elim U (fun d => completedRow (a d) (β d) U),
    fun w => slack (lift w), ?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | inl i => exact hU i
    | inr d => exact completedRow_nonneg (a d) (β d) U (ha d) hU
  · intro w
    exact hn (lift w)
  · intro w i
    exact hh (lift w) i
  · intro w d
    exact completedRow_identity slack h (fun q => g q d) (a d) (β d) U
      hh (fun q => hg q d) (lift w)

-- Empty-face dual: one strictly positive minimum is a genuine obstruction to all-zero pins.
theorem empty_face_row {I : Type*} [Fintype I] (h : I → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hmin : δ ≤ ∑ i, h i) :
    0 ≤ -1 + dot (fun _ => δ⁻¹) h := by
  unfold dot
  rw [← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hδ.le)
  rw [inv_mul_cancel₀ hδ.ne'] at hh
  linarith

theorem empty_face_tight {I : Type*} [Fintype I] (h : I → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (ht : δ = ∑ i, h i) :
    -1 + dot (fun _ => δ⁻¹) h = 0 := by
  unfold dot
  rw [← Finset.mul_sum, ← ht, inv_mul_cancel₀ hδ.ne']
  norm_num


-- Forward construction: actual finite source profiles and a linear lifted face.
theorem dot_comm {B : Type*} [Fintype B] (u v : B → ℝ) :
    dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro b _
  ring

def average {W : Type*} [Fintype W] (μ : W → ℝ) (f : W → ℝ) : ℝ :=
  dot μ f

theorem dot_average {W B : Type*} [Fintype W] [Fintype B]
    (μ : W → ℝ) (V : W → B → ℝ) (u : B → ℝ) :
    dot u (fun b => average μ (fun w => V w b)) =
      average μ (fun w => dot u (V w)) := by
  rw [dot_comm]
  change dot (fun b => ∑ w, μ w * V w b) u = dot μ (fun w => dot u (V w))
  rw [dot_weighted_rows V u μ]
  unfold dot
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

def Aff {F : Type*} [Fintype F] (a : F → ℝ) (c : ℝ) (x : F → ℝ) : ℝ :=
  c + dot a x

theorem average_aff {W F : Type*} [Fintype W] [Fintype F]
    (μ : W → ℝ) (x : W → F → ℝ) (a : F → ℝ) (c : ℝ)
    (hn : ∑ w, μ w = 1) :
    Aff a c (fun f => average μ (fun w => x w f)) =
      average μ (fun w => Aff a c (x w)) := by
  unfold Aff
  rw [dot_average]
  unfold average dot
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul]

theorem average_add {W : Type*} [Fintype W] (μ f g : W → ℝ) :
    average μ (fun w => f w + g w) = average μ f + average μ g := by
  simp [average, dot, mul_add, Finset.sum_add_distrib]

def Pass {W I J : Type*} (pin : I → W → Prop)
    (active : J → I → Prop) (j : J) (w : W) : Prop :=
  ∀ i, active j i → pin i w

def Profile {W I J F : Type*} [Fintype W] (d : W → F → ℝ)
    (pin : I → W → Prop) (active : J → I → Prop) (j : J) (x : F → ℝ) : Prop :=
  ∃ μ : W → ℝ, (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
    (∀ w, ¬ Pass pin active j w → μ w = 0) ∧
    (∀ f, x f = average μ (fun w => d w f))

def LiftOK {F B I D : Type*} [Fintype F] [Fintype B] [Fintype I]
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (x : F → ℝ) (h : I → ℝ) (z : B → ℝ) : Prop :=
  (∀ b, 0 ≤ z b) ∧
  (∀ i, h i = dot (L (.inl i)) z) ∧
  (∀ r, Aff (a r) (c r) x + dot (mulP r) h = dot (L (.inr r)) z)

def FaceProfile {F B I D J : Type*} [Fintype F] [Fintype B] [Fintype I]
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (active : J → I → Prop)
    (j : J) (x : F → ℝ) : Prop :=
  ∃ (h : I → ℝ) (z : B → ℝ), LiftOK L a c mulP x h z ∧
    ∀ i, active j i → h i = 0

theorem lift_pin_nonneg {F B I D : Type*} [Fintype F] [Fintype B] [Fintype I]
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (x : F → ℝ) (h : I → ℝ) (z : B → ℝ)
    (hL : ∀ t b, 0 ≤ L t b) (hl : LiftOK L a c mulP x h z) :
    ∀ i, 0 ≤ h i := by
  intro i
  rw [hl.2.1 i]
  exact dot_nonneg _ _ (hL (.inl i)) hl.1

theorem lift_face_bounds {F B I D J : Type*}
    [Fintype F] [Fintype B] [Fintype I]
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (active : J → I → Prop)
    (ctx : D → J) (j : J) (x : F → ℝ)
    (hL : ∀ t b, 0 ≤ L t b)
    (hMul : ∀ r i, ¬ active (ctx r) i → mulP r i = 0)
    (hf : FaceProfile L a c mulP active j x) :
    ∀ r, ctx r = j → 0 ≤ Aff (a r) (c r) x := by
  obtain ⟨h,z,hs,hzero⟩ := hf
  intro r hr
  have hsum : dot (mulP r) h = 0 := by
    unfold dot
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : active j i
    · rw [hzero i hi, mul_zero]
    · have hnot : ¬ active (ctx r) i := by simpa [hr] using hi
      rw [hMul r i hnot, zero_mul]
  have hp := hs.2.2 r
  rw [hsum, add_zero] at hp
  rw [hp]
  exact dot_nonneg _ _ (hL (.inr r)) hs.1

theorem lift_exact_column {W F B I D : Type*}
    [Fintype F] [Fintype B] [Fintype I]
    (d : W → F → ℝ) (H : I → W → ℝ) (V : W → B → ℝ)
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ)
    (hV : ∀ w b, 0 ≤ V w b)
    (hH : ∀ i w, H i w = factor L V (.inl i) w)
    (hG : ∀ r w, Aff (a r) (c r) (d w) + dot (mulP r) (fun i => H i w) =
      factor L V (.inr r) w) :
    ∀ w, LiftOK L a c mulP (d w) (fun i => H i w) (V w) := by
  intro w
  exact ⟨hV w, fun i => hH i w, fun r => hG r w⟩

theorem lift_mixture {W F B I D : Type*}
    [Fintype W] [Fintype F] [Fintype B] [Fintype I]
    (d : W → F → ℝ) (H : I → W → ℝ) (V : W → B → ℝ)
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ)
    (μ : W → ℝ) (hm : ∀ w, 0 ≤ μ w) (hn : ∑ w, μ w = 1)
    (hV : ∀ w b, 0 ≤ V w b)
    (hH : ∀ i w, H i w = factor L V (.inl i) w)
    (hG : ∀ r w, Aff (a r) (c r) (d w) + dot (mulP r) (fun i => H i w) =
      factor L V (.inr r) w) :
    LiftOK L a c mulP (fun f => average μ (fun w => d w f))
      (fun i => average μ (H i)) (fun b => average μ (fun w => V w b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact dot_nonneg _ _ hm (fun w => hV w b)
  · intro i
    rw [dot_average]
    change dot μ (H i) = dot μ (fun w => dot (L (.inl i)) (V w))
    apply congrArg (dot μ)
    funext w
    exact hH i w
  · intro r
    rw [average_aff μ d (a r) (c r) hn,
      dot_average μ (fun w i => H i w) (mulP r),
      dot_average μ V (L (.inr r)), ← average_add]
    apply congrArg (average μ)
    funext w
    exact hG r w

theorem lift_all_actual_profiles {W F B I D J : Type*}
    [Fintype W] [Fintype F] [Fintype B] [Fintype I]
    (d : W → F → ℝ) (H : I → W → ℝ) (V : W → B → ℝ)
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (pin : I → W → Prop) (active : J → I → Prop)
    (hV : ∀ w b, 0 ≤ V w b)
    (hH : ∀ i w, H i w = factor L V (.inl i) w)
    (hpin : ∀ i w, H i w = 0 ↔ pin i w)
    (hG : ∀ r w, Aff (a r) (c r) (d w) + dot (mulP r) (fun i => H i w) =
      factor L V (.inr r) w) :
    ∀ j x, Profile d pin active j x → FaceProfile L a c mulP active j x := by
  intro j x hp
  obtain ⟨μ,hm,hn,hs,hx⟩ := hp
  have hxe : x = fun f => average μ (fun w => d w f) := funext hx
  subst x
  refine ⟨fun i => average μ (H i), fun b => average μ (fun w => V w b),
    lift_mixture d H V L a c mulP μ hm hn hV hH hG, ?_⟩
  intro i hi
  unfold average dot
  apply Finset.sum_eq_zero
  intro w _
  by_cases hpw : Pass pin active j w
  · rw [(hpin i w).mpr (hpw i hi), mul_zero]
  · rw [hs w hpw, zero_mul]

-- If the actual local conditional rows are complete at the requested grade, the
-- constructed lift projects exactly, with one original code shared across all faces.
theorem conditional_face_exact {W F B I D J : Type*}
    [Fintype W] [Fintype F] [Fintype B] [Fintype I]
    (d : W → F → ℝ) (H : I → W → ℝ) (V : W → B → ℝ)
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (pin : I → W → Prop) (active : J → I → Prop)
    (ctx : D → J)
    (hL : ∀ t b, 0 ≤ L t b) (hV : ∀ w b, 0 ≤ V w b)
    (hH : ∀ i w, H i w = factor L V (.inl i) w)
    (hpin : ∀ i w, H i w = 0 ↔ pin i w)
    (hMul : ∀ r i, ¬ active (ctx r) i → mulP r i = 0)
    (hG : ∀ r w, Aff (a r) (c r) (d w) + dot (mulP r) (fun i => H i w) =
      factor L V (.inr r) w)
    (hrows : ∀ j x, (∀ r, ctx r = j → 0 ≤ Aff (a r) (c r) x) →
      Profile d pin active j x) :
    ∀ j x, FaceProfile L a c mulP active j x ↔ Profile d pin active j x := by
  intro j x
  constructor
  · intro hf
    exact hrows j x (lift_face_bounds L a c mulP active ctx j x hL hMul hf)
  · exact lift_all_actual_profiles d H V L a c mulP pin active hV hH hpin hG j x

theorem actual_profile_has_witness {W I J F : Type*} [Fintype W]
    (d : W → F → ℝ) (pin : I → W → Prop) (active : J → I → Prop)
    (j : J) (x : F → ℝ) (hp : Profile d pin active j x) :
    ∃ w, Pass pin active j w := by
  obtain ⟨μ,_,hn,hs,_⟩ := hp
  by_contra h
  have hz : ∀ w, μ w = 0 := fun w => hs w (fun hpass => h ⟨w,hpass⟩)
  simp [hz] at hn

-- Infeasible conditional grade is reflected by an explicit constant-negative row.
theorem empty_row_excludes_face {F B I D J : Type*}
    [Fintype F] [Fintype B] [Fintype I]
    (L : Sum I D → B → ℝ) (a : D → F → ℝ) (c : D → ℝ)
    (mulP : D → I → ℝ) (active : J → I → Prop) (ctx : D → J)
    (r : D) (j : J) (x : F → ℝ)
    (hL : ∀ t b, 0 ≤ L t b)
    (hMul : ∀ r i, ¬ active (ctx r) i → mulP r i = 0)
    (hctx : ctx r = j) (ha : ∀ f, a r f = 0) (hc : c r = -1) :
    ¬ FaceProfile L a c mulP active j x := by
  intro hf
  have hb := lift_face_bounds L a c mulP active ctx j x hL hMul hf r hctx
  simp [Aff, dot, ha, hc] at hb
  linarith

-- Canonical repair on one old slack system and fixed original representatives.
def commonZero {W Q B : Type*} (slack : Q → B → ℝ) (lift : W → Q)
    (p : W → Prop) (b : B) : Prop :=
  ∀ w, p w → slack (lift w) b = 0

noncomputable def canonical {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop) (q : Q) : ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (commonZero slack lift p), slack q b

theorem canonical_nonneg {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (hs : ∀ q b, 0 ≤ slack q b) (q : Q) :
    0 ≤ canonical slack lift p q := by
  classical
  exact Finset.sum_nonneg (fun b _ => hs q b)

theorem canonical_zero_iff {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (hs : ∀ q b, 0 ≤ slack q b) (q : Q) :
    canonical slack lift p q = 0 ↔ ∀ b, commonZero slack lift p b → slack q b = 0 := by
  classical
  unfold canonical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hs q b)]
  simp

theorem canonical_pass {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (hs : ∀ q b, 0 ≤ slack q b) (w : W) (hp : p w) :
    canonical slack lift p (lift w) = 0 :=
  (canonical_zero_iff slack lift p hs (lift w)).mpr (fun _ hz => hz w hp)

theorem selector_uses_common_zeros {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (a : B → ℝ) (hs : ∀ q b, 0 ≤ slack q b)
    (ha : ∀ b, 0 ≤ a b)
    (hpass : ∀ w, p w → dot a (slack (lift w)) = 0) :
    ∀ b, a b ≠ 0 → commonZero slack lift p b := by
  intro b hne w hp
  exact ((dot_zero_iff a (slack (lift w)) ha (hs (lift w))).mp
    (hpass w hp) b).resolve_left hne

theorem canonical_strongest_zero_face {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (a : B → ℝ) (hs : ∀ q b, 0 ≤ slack q b)
    (ha : ∀ b, 0 ≤ a b)
    (hpass : ∀ w, p w → dot a (slack (lift w)) = 0)
    (q : Q) (hz : canonical slack lift p q = 0) :
    dot a (slack q) = 0 := by
  apply (dot_zero_iff a (slack q) ha (hs q)).mpr
  intro b
  by_cases h : a b = 0
  · exact Or.inl h
  · right
    exact (canonical_zero_iff slack lift p hs q).mp hz b
      (selector_uses_common_zeros slack lift p a hs ha hpass b h)

noncomputable def canonicalCoeff {W Q B : Type*}
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop) (b : B) : ℝ := by
  classical
  exact if commonZero slack lift p b then 1 else 0

theorem canonicalCoeff_nonneg {W Q B : Type*}
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop) :
    ∀ b, 0 ≤ canonicalCoeff slack lift p b := by
  classical
  intro b
  unfold canonicalCoeff
  split <;> norm_num

theorem canonical_is_slack_sum {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop) (q : Q) :
    canonical slack lift p q = dot (canonicalCoeff slack lift p) (slack q) := by
  classical
  unfold canonical dot canonicalCoeff
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : commonZero slack lift p b <;> simp [h]

theorem canonical_exact_iff {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (hs : ∀ q b, 0 ≤ slack q b) :
    (∀ w, canonical slack lift p (lift w) = 0 ↔ p w) ↔
    ∀ w, ¬ p w → ∃ b, commonZero slack lift p b ∧ 0 < slack (lift w) b := by
  constructor
  · intro he w hn
    by_contra hcontra
    have hz : ∀ b, commonZero slack lift p b → slack (lift w) b = 0 := by
      intro b hb
      by_contra hne
      exact hcontra ⟨b,hb, lt_of_le_of_ne (hs _ _) (Ne.symm hne)⟩
    exact hn ((he w).mp ((canonical_zero_iff slack lift p hs _).mpr hz))
  · intro hd w
    constructor
    · intro hz
      by_contra hn
      obtain ⟨b,hb,hpos⟩ := hd w hn
      have hh := (canonical_zero_iff slack lift p hs _).mp hz b hb
      linarith
    · exact canonical_pass slack lift p hs w

theorem immutable_repair_iff {W Q B : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (p : W → Prop)
    (hs : ∀ q b, 0 ≤ slack q b) :
    (∃ a : B → ℝ, (∀ b, 0 ≤ a b) ∧
      (∀ w, dot a (slack (lift w)) = 0 ↔ p w)) ↔
    ∀ w, ¬ p w → ∃ b, commonZero slack lift p b ∧ 0 < slack (lift w) b := by
  constructor
  · rintro ⟨a,ha,he⟩
    apply (canonical_exact_iff slack lift p hs).mp
    intro w
    constructor
    · intro hh
      apply (he w).mp
      exact canonical_strongest_zero_face slack lift p a hs ha
        (fun w h => (he w).mpr h) _ hh
    · exact canonical_pass slack lift p hs w
  · intro hd
    refine ⟨canonicalCoeff slack lift p,canonicalCoeff_nonneg slack lift p, ?_⟩
    intro w
    rw [← canonical_is_slack_sum]
    exact ((canonical_exact_iff slack lift p hs).mpr hd) w

-- All new pins retain the same source representatives, and all unchanged old
-- conditions can be carried by the arbitrary base predicate on Q.
theorem joint_canonical_face_le {W Q B I : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (pin : I → W → Prop)
    (active : I → Prop) (base : Q → Prop) (A : I → B → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (hA : ∀ i b, 0 ≤ A i b)
    (hp : ∀ i w, pin i w → dot (A i) (slack (lift w)) = 0) :
    ∀ q, (base q ∧ ∀ i, active i → canonical slack lift (pin i) q = 0) →
      base q ∧ ∀ i, active i → dot (A i) (slack q) = 0 := by
  intro q hq
  refine ⟨hq.1, ?_⟩
  intro i hi
  exact canonical_strongest_zero_face slack lift (pin i) (A i) hs (hA i)
    (hp i) q (hq.2 i hi)

theorem canonical_keeps_joint_pass {W Q B I : Type*} [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (pin : I → W → Prop)
    (active : I → Prop) (base : Q → Prop)
    (hs : ∀ q b, 0 ≤ slack q b)
    (w : W) (hb : base (lift w)) (hp : ∀ i, active i → pin i w) :
    base (lift w) ∧ ∀ i, active i → canonical slack lift (pin i) (lift w) = 0 :=
  ⟨hb, fun i hi => canonical_pass slack lift (pin i) hs w (hp i hi)⟩

-- For convex data, the canonical face includes actual simultaneous mixtures,
-- not just each chosen representative separately.
theorem canonical_keeps_actual_mixtures {W Q B I J F : Type*}
    [Fintype W] [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (pin : I → W → Prop)
    (active : J → I → Prop) (base : J → Q → Prop) (read : Q → F → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b)
    (hMix : ∀ j (μ : W → ℝ), (∀ w, 0 ≤ μ w) → (∑ w, μ w = 1) →
      (∀ w, ¬ Pass pin active j w → μ w = 0) →
      ∃ q, base j q ∧
        (∀ b, slack q b = average μ (fun w => slack (lift w) b)) ∧
        (∀ f, read q f = average μ (fun w => read (lift w) f))) :
    ∀ j x, Profile (fun w => read (lift w)) pin active j x →
      ∃ q, base j q ∧ (∀ i, active j i → canonical slack lift (pin i) q = 0) ∧
        read q = x := by
  intro j x hp
  obtain ⟨μ,hm,hn,hp,hx⟩ := hp
  obtain ⟨q,hbase,hsl,hread⟩ := hMix j μ hm hn hp
  refine ⟨q,hbase,?_,?_⟩
  · intro i hi
    apply (canonical_zero_iff slack lift (pin i) hs q).mpr
    intro b hb
    rw [hsl b]
    unfold average dot
    apply Finset.sum_eq_zero
    intro w _
    change μ w * slack (lift w) b = 0
    by_cases h : Pass pin active j w
    · rw [hb w (h i hi), mul_zero]
    · rw [hp w h, zero_mul]
  · funext f
    rw [hread f,hx f]

theorem canonical_joint_projection_exact_if {W Q B I J F : Type*}
    [Fintype W] [Fintype B]
    (slack : Q → B → ℝ) (lift : W → Q) (pin : I → W → Prop)
    (active : J → I → Prop) (base : J → Q → Prop) (read : Q → F → ℝ)
    (A : I → B → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (hA : ∀ i b, 0 ≤ A i b)
    (hp : ∀ i w, pin i w → dot (A i) (slack (lift w)) = 0)
    (hMix : ∀ j (μ : W → ℝ), (∀ w, 0 ≤ μ w) → (∑ w, μ w = 1) →
      (∀ w, ¬ Pass pin active j w → μ w = 0) →
      ∃ q, base j q ∧
        (∀ b, slack q b = average μ (fun w => slack (lift w) b)) ∧
        (∀ f, read q f = average μ (fun w => read (lift w) f)))
    (hExact : ∀ j q, base j q → (∀ i, active j i → dot (A i) (slack q) = 0) →
      Profile (fun w => read (lift w)) pin active j (read q)) :
    ∀ j x, (∃ q, base j q ∧ (∀ i, active j i →
      canonical slack lift (pin i) q = 0) ∧ read q = x) ↔
      Profile (fun w => read (lift w)) pin active j x := by
  intro j x
  constructor
  · rintro ⟨q,hbase,hzero,hread⟩
    have h := joint_canonical_face_le slack lift pin (active j) (base j) A
      hs hA hp q ⟨hbase,hzero⟩
    rw [← hread]
    exact hExact j q h.1 h.2
  · exact canonical_keeps_actual_mixtures slack lift pin active base read hs hMix j x

-- Sharp rank obstruction on authentic distinguishing witness/pin diagonals.
theorem positive_diagonal_factor_width {N B : Type*} [Fintype N] [Fintype B]
    (U V : N → B → ℝ) (hU : ∀ i b, 0 ≤ U i b) (hV : ∀ i b, 0 ≤ V i b)
    (hdiag : ∀ i, 0 < dot (U i) (V i))
    (hoff : ∀ i j, i ≠ j → dot (U i) (V j) = 0) :
    Fintype.card N ≤ Fintype.card B := by
  classical
  have hslot : ∀ i, ∃ b, 0 < U i b ∧ 0 < V i b :=
    fun i => dot_pos_slot (U i) (V i) (hU i) (hV i) (hdiag i)
  choose k hk using hslot
  apply Fintype.card_le_of_injective k
  intro i j hij
  by_contra hne
  have h := (dot_zero_iff (U i) (V j) (hU i) (hV j)).mp (hoff i j hne) (k i)
  have hv := (hk j).2
  rw [← hij] at hv
  exact h.elim (fun hz => (hk i).1.ne' hz) (fun hz => hv.ne' hz)

theorem proof_exclusion_width {N Q B : Type*} [Fintype N] [Fintype B]
    (slack : Q → B → ℝ) (lift : N → Q)
    (A : N → B → ℝ) (h : Q → N → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (hA : ∀ i b, 0 ≤ A i b)
    (he : ∀ q i, h q i = dot (A i) (slack q))
    (hdiag : ∀ i, 0 < h (lift i) i)
    (hoff : ∀ i j, i ≠ j → h (lift j) i = 0) :
    Fintype.card N ≤ Fintype.card B := by
  apply positive_diagonal_factor_width A (fun w => slack (lift w)) hA
    (fun w => hs (lift w))
  · intro i
    rw [← he]
    exact hdiag i
  · intro i j hij
    rw [← he]
    exact hoff i j hij

-- Actual simplex upper bound: arbitrary finite, jointly tested original records.
noncomputable def badIndicator {W : Type*} (p : W → Prop) (w : W) : ℝ := by
  classical
  exact if p w then 0 else 1

theorem badIndicator_nonneg {W : Type*} (p : W → Prop) (w : W) :
    0 ≤ badIndicator p w := by
  classical
  unfold badIndicator
  split <;> norm_num

theorem badIndicator_zero_iff {W : Type*} (p : W → Prop) (w : W) :
    badIndicator p w = 0 ↔ p w := by
  classical
  by_cases h : p w <;> simp [badIndicator,h]

theorem bad_mass_zero_iff {W : Type*} [Fintype W]
    (p : W → Prop) (μ : W → ℝ) (hm : ∀ w, 0 ≤ μ w) :
    dot (badIndicator p) μ = 0 ↔ ∀ w, ¬ p w → μ w = 0 := by
  rw [dot_zero_iff _ _ (badIndicator_nonneg p) hm]
  constructor
  · intro h w hn
    exact (h w).resolve_left (fun he => hn ((badIndicator_zero_iff p w).mp he))
  · intro h w
    by_cases hp : p w
    · exact Or.inl ((badIndicator_zero_iff p w).mpr hp)
    · exact Or.inr (h w hp)

theorem simplex_joint_zero_iff {W I J : Type*} [Fintype W]
    (pin : I → W → Prop) (active : J → I → Prop)
    (j : J) (μ : W → ℝ) (hm : ∀ w, 0 ≤ μ w) :
    (∀ i, active j i → dot (badIndicator (pin i)) μ = 0) ↔
    ∀ w, ¬ Pass pin active j w → μ w = 0 := by
  classical
  constructor
  · intro hh w hn
    by_contra hne
    apply hn
    intro i hi
    by_contra hnot
    exact hne ((bad_mass_zero_iff (pin i) μ hm).mp (hh i hi) w hnot)
  · intro hh i hi
    apply (bad_mass_zero_iff (pin i) μ hm).mpr
    intro w hp
    exact hh w (fun h => hp (h i hi))

theorem simplex_all_conditional_profiles {W I J F : Type*} [Fintype W]
    (d : W → F → ℝ) (pin : I → W → Prop)
    (active : J → I → Prop) (j : J) (x : F → ℝ) :
    (∃ μ : W → ℝ, (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w = 1) ∧
      (∀ i, active j i → dot (badIndicator (pin i)) μ = 0) ∧
      (∀ f, x f = average μ (fun w => d w f))) ↔
      Profile d pin active j x := by
  constructor
  · rintro ⟨μ,hm,hn,hh,hx⟩
    exact ⟨μ,hm,hn,(simplex_joint_zero_iff pin active j μ hm).mp hh,hx⟩
  · rintro ⟨μ,hm,hn,hh,hx⟩
    exact ⟨μ,hm,hn,(simplex_joint_zero_iff pin active j μ hm).mpr hh,hx⟩

noncomputable def atomMass {W : Type*} (w : W) (v : W) : ℝ := by
  classical
  exact if v = w then 1 else 0

theorem atomMass_nonneg {W : Type*} (w : W) :
    ∀ v, 0 ≤ atomMass w v := by
  classical
  intro v
  unfold atomMass
  split <;> norm_num

theorem atomMass_sum {W : Type*} [Fintype W] (w : W) :
    ∑ v, atomMass w v = 1 := by
  classical
  simp [atomMass]

theorem atomMass_readout {W : Type*} [Fintype W] (w : W) (f : W → ℝ) :
    dot (atomMass w) f = f w := by
  classical
  simp [dot,atomMass,ite_mul]

theorem atom_precise_pin {W : Type*} [Fintype W] (p : W → Prop) (w : W) :
    dot (badIndicator p) (atomMass w) = 0 ↔ p w := by
  rw [dot_comm,atomMass_readout,badIndicator_zero_iff]

theorem simplex_actual_witness {W I J F : Type*} [Fintype W]
    (d : W → F → ℝ) (pin : I → W → Prop) (active : J → I → Prop)
    (j : J) (w : W) (hw : Pass pin active j w) :
    Profile d pin active j (d w) := by
  classical
  refine ⟨atomMass w,atomMass_nonneg w,atomMass_sum w,?_,?_⟩
  · intro v h
    have hne : v ≠ w := by
      intro hEq
      subst v
      exact h hw
    simp [atomMass,hne]
  · intro f
    exact (atomMass_readout w (fun v => d v f)).symm

-- Sharp upper factor width for record-exclusion pin family.
theorem simplex_exclusion_diagonal {W : Type*} [Fintype W] :
    ∃ U V : W → W → ℝ, (∀ i b, 0 ≤ U i b) ∧ (∀ w b, 0 ≤ V w b) ∧
      (∀ i, 0 < dot (U i) (V i)) ∧
      (∀ i j, i ≠ j → dot (U i) (V j) = 0) := by
  classical
  refine ⟨atomMass,atomMass,atomMass_nonneg,atomMass_nonneg,?_,?_⟩
  · intro i
    rw [atomMass_readout]
    simp [atomMass]
  · intro i j hne
    rw [dot_comm,atomMass_readout]
    simp [atomMass,hne.symm]

theorem exclusion_width_exact {N B : Type*} [Fintype N] [Fintype B] :
    (∃ U V : N → B → ℝ, (∀ i b, 0 ≤ U i b) ∧ (∀ w b, 0 ≤ V w b) ∧
      (∀ i, 0 < dot (U i) (V i)) ∧
      (∀ i j, i ≠ j → dot (U i) (V j) = 0)) →
    Fintype.card N ≤ Fintype.card B := by
  rintro ⟨U,V,hU,hV,hdiag,hoff⟩
  exact positive_diagonal_factor_width U V hU hV hdiag hoff

-- Original optimum recovery: all positive records of an optimum proof
-- mixture must be actual minimizing records at the common pin scope.
theorem min_mixture_support {W : Type*} [Fintype W]
    (μ score : W → ℝ) (v : ℝ)
    (hn : ∑ w, μ w = 1) (hm : ∀ w, 0 ≤ μ w)
    (hl : ∀ w, 0 < μ w → v ≤ score w)
    (he : average μ score = v) :
    (∀ w, 0 < μ w → score w = v) ∧ ∃ w, 0 < μ w := by
  have hs : ∀ w, 0 ≤ μ w * (score w - v) := by
    intro w
    by_cases hz : μ w = 0
    · simp [hz]
    · exact mul_nonneg (hm w) (sub_nonneg.mpr (hl w (lt_of_le_of_ne (hm w) (Ne.symm hz))))
  have hsum : ∑ w, μ w * (score w - v) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hn,one_mul]
    change average μ score - v = 0
    rw [he,sub_self]
  refine ⟨?_,?_⟩
  · intro w hp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hs w)).mp hsum w
      (Finset.mem_univ w)
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (hp.ne' h)
    · linarith
  · by_contra hh
    have hz : ∀ w, μ w = 0 := fun w => le_antisymm (le_of_not_gt (fun hp => hh ⟨w,hp⟩)) (hm w)
    simp [hz] at hn

theorem actual_optimum_profile {W I J F : Type*} [Fintype W] [Fintype F]
    (d : W → F → ℝ) (pin : I → W → Prop) (active : J → I → Prop)
    (j : J) (x : F → ℝ) (a : F → ℝ) (c v : ℝ)
    (hp : Profile d pin active j x)
    (hl : ∀ w, Pass pin active j w → v ≤ Aff a c (d w))
    (he : Aff a c x = v) :
    ∃ w, Pass pin active j w ∧ Aff a c (d w) = v := by
  obtain ⟨μ,hm,hn,hp,hx⟩ := hp
  have hxe : x = fun f => average μ (fun w => d w f) := funext hx
  rw [hxe,average_aff μ d a c hn] at he
  have hh : ∀ w, 0 < μ w → Pass pin active j w := by
    intro w h
    by_contra hnot
    exact h.ne' (hp w hnot)
  have h := min_mixture_support μ (fun w => Aff a c (d w)) v hn hm
    (fun w hw => hl w (hh w hw)) he
  obtain ⟨w,hw⟩ := h.2
  exact ⟨w,hh w hw,h.1 w hw⟩


-- Independently checked affine Farkas certificates have constants and signed
-- conditional equations. Assemble both genuine nonempty tight demands and empty
-- demands into one single-slot factorization, eliminating all constants.
theorem all_tight_rows_common_factor {Q W B I D E : Type*}
    [Fintype B] [Fintype I]
    (slack : Q → B → ℝ) (lift : W → Q) (h : Q → I → ℝ) (g : Q → D → ℝ)
    (U : I → B → ℝ) (a : D → B → ℝ) (β : D → I → ℝ)
    (Aempty : E → B → ℝ) (Mempty : E → I → ℝ)
    (cI : I → ℝ) (cD : D → ℝ) (cE : E → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b)
    (hU : ∀ i b, 0 ≤ U i b) (ha : ∀ d b, 0 ≤ a d b)
    (hAE : ∀ e b, 0 ≤ Aempty e b) (hME : ∀ e i, 0 ≤ Mempty e i)
    (hiC : ∀ i, 0 ≤ cI i) (hdC : ∀ d, 0 ≤ cD d) (heC : ∀ e, 0 ≤ cE e)
    (hi : ∀ q i, h q i = cI i + dot (U i) (slack q))
    (htI : ∀ i, ∃ w, h (lift w) i = 0)
    (hd : ∀ q d, g q d = cD d + dot (a d) (slack q) + dot (β d) (h q))
    (htD : ∀ d, ∃ w, g (lift w) d = 0 ∧ ∀ i, β d i * h (lift w) i = 0)
    (he : ∀ q e, -1 + dot (Mempty e) (h q) = cE e + dot (Aempty e) (slack q))
    (htE : ∀ e, ∃ q, -1 + dot (Mempty e) (h q) = 0) :
    ∃ (L : Sum I (Sum D E) → B → ℝ) (R : W → B → ℝ)
      (M : Sum D E → I → ℝ),
      (∀ t b, 0 ≤ L t b) ∧ (∀ w b, 0 ≤ R w b) ∧
      R = (fun w => slack (lift w)) ∧
      (∀ t i, 0 ≤ M t i) ∧
      (∀ i w, h (lift w) i = factor L R (.inl i) w) ∧
      (∀ d w, g (lift w) d + dot (M (.inl d)) (h (lift w)) =
        factor L R (.inr (.inl d)) w) ∧
      (∀ e w, -1 + dot (M (.inr e)) (h (lift w)) =
        factor L R (.inr (.inr e)) w) ∧
      (∀ d i, β d i = 0 → M (.inl d) i = 0) ∧
      (∀ e, M (.inr e) = Mempty e) := by
  have hh : ∀ q i, h q i = dot (U i) (slack q) := by
    intro q i
    exact (tight_constant_vanishes slack (U i) (cI i) (fun q => h q i)
      hs (hU i) (hiC i) (fun q => hi q i)
      (by obtain ⟨w,hw⟩ := htI i; exact ⟨lift w,hw⟩)).2 q
  have hg : ∀ q d, g q d = dot (a d) (slack q) + dot (β d) (h q) := by
    intro q d
    exact (conditional_constant_vanishes slack h (a d) (β d) (cD d) (fun q => g q d)
      hs (ha d) (hdC d) (fun q => hd q d)
      (by obtain ⟨w,hw⟩ := htD d; exact ⟨lift w,hw⟩)).2 q
  have heZero : ∀ q e, -1 + dot (Mempty e) (h q) = dot (Aempty e) (slack q) := by
    intro q e
    exact (tight_constant_vanishes slack (Aempty e) (cE e)
      (fun q => -1 + dot (Mempty e) (h q)) hs (hAE e) (heC e)
      (fun q => he q e) (htE e)).2 q
  refine ⟨Sum.elim U (Sum.elim (fun d => completedRow (a d) (β d) U) Aempty),
    fun w => slack (lift w), Sum.elim (fun d => repairMultiplier (β d)) Mempty,
    ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t b
    cases t with
    | inl i => exact hU i b
    | inr v =>
      cases v with
      | inl d => exact completedRow_nonneg (a d) (β d) U (ha d) hU b
      | inr e => exact hAE e b
  · intro w b
    exact hs (lift w) b
  · intro t i
    cases t with
    | inl d => exact repairMultiplier_nonneg (β d) i
    | inr e => exact hME e i
  · intro i w
    exact hh (lift w) i
  · intro d w
    exact completedRow_identity slack h (fun q => g q d) (a d) (β d) U
      hh (fun q => hg q d) (lift w)
  · intro e w
    exact heZero (lift w) e
  · intro d i h0
    exact repairMultiplier_scope (β d) i h0
  · intro e
    rfl

theorem proof_exclusion_width_from_tight_cert {N Q B : Type*}
    [Fintype N] [Nontrivial N] [Fintype B]
    (slack : Q → B → ℝ) (lift : N → Q)
    (A : N → B → ℝ) (h : Q → N → ℝ) (c : N → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b) (hA : ∀ i b, 0 ≤ A i b)
    (hc : ∀ i, 0 ≤ c i) (he : ∀ q i, h q i = c i + dot (A i) (slack q))
    (hdiag : ∀ i, 0 < h (lift i) i)
    (hoff : ∀ i j, i ≠ j → h (lift j) i = 0) :
    Fintype.card N ≤ Fintype.card B := by
  apply proof_exclusion_width slack lift A h hs hA _ hdiag hoff
  intro q i
  obtain ⟨j,hne⟩ := exists_ne i
  exact (tight_constant_vanishes slack (A i) (c i) (fun q => h q i)
    hs (hA i) (hc i) (fun q => he q i) ⟨lift j,hoff i j hne.symm⟩).2 q

-- The rank lower bound and simplex representation are genuinely sharp across
-- any number of original typed records; this includes dependent finite record
-- labels without presupposing that every tag is a legitimate test.
theorem exclusion_factor_sharp {N : Type*} [Fintype N] :
    (∃ U V : N → N → ℝ, (∀ i b, 0 ≤ U i b) ∧ (∀ i b, 0 ≤ V i b) ∧
      (∀ i, 0 < dot (U i) (V i)) ∧ (∀ i j, i ≠ j → dot (U i) (V j) = 0)) ∧
    ∀ (r : ℕ), (∃ U V : N → Fin r → ℝ,
      (∀ i b, 0 ≤ U i b) ∧ (∀ i b, 0 ≤ V i b) ∧
      (∀ i, 0 < dot (U i) (V i)) ∧ (∀ i j, i ≠ j → dot (U i) (V j) = 0)) →
      Fintype.card N ≤ r := by
  refine ⟨simplex_exclusion_diagonal,?_⟩
  intro r hr
  simpa using (exclusion_width_exact (N := N) (B := Fin r)) hr

-- Combined theorem for the central relative slack conversion. Source-row
-- completeness and affine Farkas certificates are explicit independent
-- premises. Under them, one B-indexed nonnegative factor produces exact
-- simultaneous projections for all genuine conditional contexts, even empty.
theorem certified_common_lift_reconstruction
    {Q W B I D E J F : Type*}
    [Fintype W] [Fintype B] [Fintype I] [Fintype F]
    (slack : Q → B → ℝ) (lift : W → Q) (h : Q → I → ℝ)
    (read : Q → F → ℝ)
    (features : D → F → ℝ) (offset : D → ℝ)
    (pin : I → W → Prop) (active : J → I → Prop)
    (ctx : Sum D E → J)
    (U : I → B → ℝ) (a : D → B → ℝ) (β : D → I → ℝ)
    (Aempty : E → B → ℝ) (Mempty : E → I → ℝ)
    (cI : I → ℝ) (cD : D → ℝ) (cE : E → ℝ)
    (hs : ∀ q b, 0 ≤ slack q b)
    (hU : ∀ i b, 0 ≤ U i b) (ha : ∀ d b, 0 ≤ a d b)
    (hAE : ∀ e b, 0 ≤ Aempty e b) (hME : ∀ e i, 0 ≤ Mempty e i)
    (hiC : ∀ i, 0 ≤ cI i) (hdC : ∀ d, 0 ≤ cD d) (heC : ∀ e, 0 ≤ cE e)
    (hi : ∀ q i, h q i = cI i + dot (U i) (slack q))
    (htI : ∀ i, ∃ w, h (lift w) i = 0)
    (hpin : ∀ i w, h (lift w) i = 0 ↔ pin i w)
    (hd : ∀ q d, Aff (features d) (offset d) (read q) =
      cD d + dot (a d) (slack q) + dot (β d) (h q))
    (htD : ∀ d, ∃ w, Aff (features d) (offset d) (read (lift w)) = 0 ∧
      ∀ i, β d i * h (lift w) i = 0)
    (hβscope : ∀ d i, ¬ active (ctx (.inl d)) i → β d i = 0)
    (he : ∀ q e, -1 + dot (Mempty e) (h q) = cE e + dot (Aempty e) (slack q))
    (htE : ∀ e, ∃ q, -1 + dot (Mempty e) (h q) = 0)
    (hEs : ∀ e i, ¬ active (ctx (.inr e)) i → Mempty e i = 0)
    (hrows : ∀ j x, (∀ r : Sum D E, ctx r = j →
      0 ≤ Aff ((Sum.elim features (fun _ _ => 0)) r)
        ((Sum.elim offset (fun _ => -1)) r) x) →
      Profile (fun w => read (lift w)) pin active j x) :
    ∃ (L : Sum I (Sum D E) → B → ℝ) (M : Sum D E → I → ℝ),
      (∀ t b, 0 ≤ L t b) ∧ (∀ r i, 0 ≤ M r i) ∧
      (∀ r i, ¬ active (ctx r) i → M r i = 0) ∧
      (∀ w, LiftOK L (Sum.elim features (fun _ _ => 0))
        (Sum.elim offset (fun _ => -1)) M (read (lift w))
        (h (lift w)) (slack (lift w))) ∧
      (∀ j x, FaceProfile L (Sum.elim features (fun _ _ => 0))
        (Sum.elim offset (fun _ => -1)) M active j x ↔
        Profile (fun w => read (lift w)) pin active j x) := by
  obtain ⟨L,R,M,hL,hR,hRE,hM,hH,hG,hE,hsD,hsE⟩ :=
    all_tight_rows_common_factor slack lift h
      (fun q d => Aff (features d) (offset d) (read q))
      U a β Aempty Mempty cI cD cE hs hU ha hAE hME hiC hdC heC
      hi htI hd htD he htE
  -- The common factorization is built with exactly the existing slack column
  -- type and values. Need only the stated factorizations for the forward lift.
  have hscope : ∀ r i, ¬ active (ctx r) i → M r i = 0 := by
    intro r i hn
    cases r with
    | inl d => exact hsD d i (hβscope d i hn)
    | inr e =>
      rw [hsE e]
      exact hEs e i hn
  have hrow : ∀ r : Sum D E, ∀ w,
      Aff ((Sum.elim features (fun _ _ => 0)) r)
        ((Sum.elim offset (fun _ => -1)) r) (read (lift w)) +
        dot (M r) (h (lift w)) = factor L R (.inr r) w := by
    intro r w
    cases r with
    | inl d => exact hG d w
    | inr e =>
      change Aff (fun _ => 0) (-1) (read (lift w)) + dot (M (.inr e)) (h (lift w)) =
        factor L R (.inr (.inr e)) w
      simpa [Aff,dot] using hE e w
  refine ⟨L,M,hL,hM,hscope,?_,?_⟩
  · intro w
    have hc := lift_exact_column (fun w => read (lift w))
      (fun i w => h (lift w) i) R L (Sum.elim features (fun _ _ => 0))
      (Sum.elim offset (fun _ => -1)) M hR hH hrow w
    rw [hRE] at hc
    exact hc
  · exact conditional_face_exact (fun w => read (lift w)) (fun i w => h (lift w) i)
      R L _ _ M pin active ctx hL hR hH hpin hscope hrow hrows

end RelativeRepresentation
