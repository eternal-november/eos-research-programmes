import Mathlib

namespace NativeAdditive
open scoped BigOperators
universe u v w z

section Pair
variable {X : Type u} {Y : Type v} {Z : Type w} (p : X → Z) (q : Y → Z)

abbrev Cost := (x : X) → (y : Y) → p x = q y → ℝ

def Rectangular (c : Cost p q) : Prop :=
  ∀ x x' y y' (h : p x = q y) (h' : p x = q y')
    (k : p x' = q y) (k' : p x' = q y'),
    c x y h + c x' y' k' = c x y' h' + c x' y k

def Separable (c : Cost p q) : Prop :=
  ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y h, c x y h = a x + b y

theorem additive_rectangle {c : Cost p q} (H : Separable p q c) :
    Rectangular p q c := by
  obtain ⟨a,b,h⟩ := H
  intro x x' y y' h0 h1 h2 h3
  rw [h, h, h, h]
  ring

theorem rectangle_additive {c : Cost p q}
    (l : Z → X) (r : Z → Y)
    (hl : ∀ z, p (l z) = z) (hr : ∀ z, q (r z) = z)
    (H : Rectangular p q c) : Separable p q c := by
  let a : X → ℝ := fun x =>
    c x (r (p x)) (hr (p x)).symm -
      c (l (p x)) (r (p x)) ((hl (p x)).trans (hr (p x)).symm)
  let b : Y → ℝ := fun y => c (l (q y)) y (hl (q y))
  refine ⟨a,b,?_⟩
  intro x y h
  have h0 : p x = q (r (p x)) := (hr (p x)).symm
  have h1 : p (l (p x)) = q y := (hl (p x)).trans h
  have h2 : p (l (p x)) = q (r (p x)) :=
    (hl (p x)).trans (hr (p x)).symm
  have he := H x (l (p x)) y (r (p x)) h h0 h1 h2
  have hb : b y = c (l (p x)) y h1 := by
    simp only [b]
    congr 1
    rw [h]
  dsimp only [a]
  rw [hb]
  linarith

theorem rectangle_iff_additive {c : Cost p q}
    (l : Z → X) (r : Z → Y)
    (hl : ∀ z, p (l z) = z) (hr : ∀ z, q (r z) = z) :
    Rectangular p q c ↔ Separable p q c :=
  ⟨rectangle_additive p q l r hl hr, additive_rectangle p q⟩

def SameSum (a a' : X → ℝ) (b b' : Y → ℝ) : Prop :=
  ∀ x y, p x = q y → a x + b y = a' x + b' y

theorem separator_gauge_sound (a a' : X → ℝ) (b b' : Y → ℝ)
    (g : Z → ℝ)
    (ha : ∀ x, a' x = a x + g (p x))
    (hb : ∀ y, b' y = b y - g (q y)) :
    SameSum p q a a' b b' := by
  intro x y h
  rw [ha,hb,h]
  ring

theorem separator_gauge_exists (l : Z → X) (r : Z → Y)
    (hl : ∀ z, p (l z) = z) (hr : ∀ z, q (r z) = z)
    (a a' : X → ℝ) (b b' : Y → ℝ)
    (H : SameSum p q a a' b b') :
    ∃ g : Z → ℝ, (∀ x, a' x = a x + g (p x)) ∧
      (∀ y, b' y = b y - g (q y)) := by
  let g : Z → ℝ := fun z => a' (l z) - a (l z)
  refine ⟨g, ?_, ?_⟩
  · intro x
    have h1 := H x (r (p x)) (hr (p x)).symm
    have h2 := H (l (p x)) (r (p x)) ((hl (p x)).trans (hr (p x)).symm)
    dsimp only [g]
    linarith
  · intro y
    have h1 := H (l (q y)) y (hl (q y))
    dsimp only [g]
    linarith

theorem separator_gauge_unique (l : Z → X) (hl : ∀ z, p (l z) = z)
    (a a' : X → ℝ) (g g' : Z → ℝ)
    (ha : ∀ x, a' x = a x + g (p x))
    (ha' : ∀ x, a' x = a x + g' (p x)) :
    g = g' := by
  funext z
  have h1 := ha (l z)
  have h2 := ha' (l z)
  rw [hl] at h1 h2
  linarith

theorem leaf_norm_identity (a : X → ℝ) (b : Y → ℝ) (m : Z → ℝ)
    (x : X) (y : Y) (h : p x = q y) :
    a x + b y = (a x - m (p x)) + (b y + m (q y)) := by
  rw [h]
  ring

theorem leaf_norm_nonneg (a : X → ℝ) (m : Z → ℝ)
    (hm : ∀ x, m (p x) ≤ a x) (x : X) :
    0 ≤ a x - m (p x) := sub_nonneg.mpr (hm x)

theorem rest_norm_nonneg (l : Z → X) (hl : ∀ z, p (l z) = z)
    (a : X → ℝ) (b : Y → ℝ) (m : Z → ℝ)
    (hm : ∀ z, a (l z) = m z)
    (hc : ∀ x y, p x = q y → 0 ≤ a x + b y) (y : Y) :
    0 ≤ b y + m (q y) := by
  have h := hc (l (q y)) y (hl (q y))
  rw [hm] at h
  linarith

theorem normalized_leaf_min (l : Z → X) (hl : ∀ z, p (l z) = z)
    (a : X → ℝ) (m : Z → ℝ) (hm : ∀ z, a (l z) = m z) (z : Z) :
    a (l z) - m (p (l z)) = 0 := by
  rw [hl,hm,sub_self]

theorem normalized_gauge_zero (g : Z → ℝ)
    (a a' : X → ℝ) (ha : ∀ x, a' x = a x + g (p x))
    (hn : ∀ x, 0 ≤ a x) (hn' : ∀ x, 0 ≤ a' x)
    (h0 : ∀ z, ∃ x, p x = z ∧ a x = 0)
    (h0' : ∀ z, ∃ x, p x = z ∧ a' x = 0) :
    ∀ z, g z = 0 := by
  intro z
  obtain ⟨x,hx,hax⟩ := h0 z
  obtain ⟨y,hy,hay⟩ := h0' z
  have h1 := ha x
  have h2 := ha y
  rw [hx,hax] at h1
  rw [hy,hay] at h2
  have hp := hn' x
  have hq := hn y
  linarith

theorem node_marginal_law (a : X → ℝ) (b : Y → ℝ)
    (mL mR : Z → ℝ) (x : X) (y : Y) (h : p x = q y) :
    a x + b y =
      (a x + mR (p x)) + (b y + mL (q y)) -
        (mL (p x) + mR (p x)) := by
  rw [h]
  ring

theorem leaf_marginal_diff (a : X → ℝ) (mL mR : Z → ℝ) (x : X) :
    (a x + mR (p x)) - (mL (p x) + mR (p x)) =
       a x - mL (p x) := by ring

theorem marginal_attained_left (r : Z → Y) (hr : ∀ z, q (r z) = z)
    (a : X → ℝ) (b : Y → ℝ) (mR : Z → ℝ)
    (hb : ∀ y, mR (q y) ≤ b y)
    (hm : ∀ z, b (r z) = mR z) (x : X) :
    (∀ y, p x = q y → a x + mR (p x) ≤ a x + b y) ∧
      ∃ y, p x = q y ∧ a x + mR (p x) = a x + b y := by
  refine ⟨?_,⟨r (p x), (hr (p x)).symm, by rw [hm]⟩⟩
  intro y hy
  rw [hy]
  linarith [hb y]

theorem separator_min_attained (l : Z → X) (r : Z → Y)
    (hl : ∀ z, p (l z) = z) (hr : ∀ z, q (r z) = z)
    (a : X → ℝ) (b : Y → ℝ) (mL mR : Z → ℝ)
    (ha : ∀ x, mL (p x) ≤ a x) (hb : ∀ y, mR (q y) ≤ b y)
    (hma : ∀ z, a (l z) = mL z) (hmb : ∀ z, b (r z) = mR z) (z : Z) :
    (∀ x y, p x = z → q y = z → mL z + mR z ≤ a x + b y) ∧
    ∃ x y, p x = z ∧ q y = z ∧ a x + b y = mL z + mR z := by
  refine ⟨?_, ⟨l z,r z,hl z,hr z,by rw [hma,hmb]⟩⟩
  intro x y hx hy
  have h1 := ha x
  have h2 := hb y
  rw [hx] at h1
  rw [hy] at h2
  linarith

end Pair

section FiniteTrade
variable {S : Type u} {I : Type v} {Q : I → Type w}
variable [Fintype S] [Fintype I] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

def Marginal (q : (i : I) → S → Q i) (z : S → ℝ) (i : I) (a : Q i) : ℝ :=
  ∑ s, if q i s = a then z s else 0

omit [Fintype I] in
theorem marginal_pairing (q : (i : I) → S → Q i) (z : S → ℝ)
    (i : I) (f : Q i → ℝ) :
    ∑ a, Marginal q z i a * f a = ∑ s, z s * f (q i s) := by
  simp only [Marginal,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (q i s)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def Balanced (q : (i : I) → S → Q i) (z : S → ℝ) : Prop :=
  ∀ i a, Marginal q z i a = 0

def ScopeSum (q : (i : I) → S → Q i) (f : (i : I) → Q i → ℝ) (s : S) :=
  ∑ i, f i (q i s)

theorem balanced_kills_scope_sum (q : (i : I) → S → Q i)
    (z : S → ℝ) (H : Balanced q z) (f : (i : I) → Q i → ℝ) :
    ∑ s, z s * ScopeSum q f s = 0 := by
  simp only [ScopeSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← marginal_pairing q z i (f i)]
  simp [Balanced] at H
  simp [H]

theorem nonnegative_marginals_positive_sum (q : (i : I) → S → Q i) (z : S → ℝ)
    (H : ∀ i a, 0 ≤ Marginal q z i a)
    (f : (i : I) → Q i → ℝ) (hf : ∀ i a, 0 ≤ f i a) :
    0 ≤ ∑ s, z s * ScopeSum q f s := by
  simp only [ScopeSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  rw [← marginal_pairing q z i (f i)]
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (H i a) (hf i a))

theorem additive_trade_obstruction (q : (i : I) → S → Q i)
    (z : S → ℝ) (H : Balanced q z) (c : S → ℝ)
    (hc : (∑ s, z s * c s) ≠ 0) :
    ¬ ∃ f : (i : I) → Q i → ℝ, ∀ s, c s = ScopeSum q f s := by
  rintro ⟨f,hf⟩
  apply hc
  simp only [hf]
  exact balanced_kills_scope_sum q z H f

theorem positive_trade_obstruction (q : (i : I) → S → Q i)
    (z : S → ℝ) (H : ∀ i a, 0 ≤ Marginal q z i a)
    (c : S → ℝ) (hc : (∑ s, z s * c s) < 0) :
    ¬ ∃ f : (i : I) → Q i → ℝ, (∀ i a, 0 ≤ f i a) ∧
      (∀ s, c s = ScopeSum q f s) := by
  rintro ⟨f,hf,he⟩
  have h := nonnegative_marginals_positive_sum q z H f hf
  simp only [he] at hc
  linarith

theorem approximate_trade_bound (q : (i : I) → S → Q i)
    (z : S → ℝ) (H : Balanced q z) (c : S → ℝ)
    (f : (i : I) → Q i → ℝ) (eps : ℝ)
    (he : ∀ s, |c s - ScopeSum q f s| ≤ eps) :
    |∑ s, z s * c s| ≤ (∑ s, |z s|) * eps := by
  have h0 := balanced_kills_scope_sum q z H f
  have hh : ∑ s, z s * c s = ∑ s, z s * (c s - ScopeSum q f s) := by
    simp only [mul_sub,Finset.sum_sub_distrib,h0,sub_zero]
  rw [hh, Finset.sum_mul]
  calc
    |∑ s, z s * (c s - ScopeSum q f s)| ≤ ∑ s, |z s * (c s - ScopeSum q f s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |z s| * eps := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he s) (abs_nonneg _)

end FiniteTrade

section Concrete
def bit (b : Bool) : ℝ := if b then 1 else 0

def eqPenalty (x y : Bool) : ℝ := if x = y then 1 else 0

def triangleCost (x y z : Bool) : ℝ :=
  eqPenalty x y + eqPenalty y z + eqPenalty z x - 1

theorem triangle_nonnegative (x y z : Bool) : 0 ≤ triangleCost x y z := by
  cases x <;> cases y <;> cases z <;> norm_num [triangleCost,eqPenalty]

theorem triangle_zero_completions (x y : Bool) :
    ∃ z : Bool, triangleCost x y z = 0 := by
  cases x <;> cases y
  · exact ⟨true, by norm_num [triangleCost,eqPenalty]⟩
  · exact ⟨false, by norm_num [triangleCost,eqPenalty]⟩
  · exact ⟨false, by norm_num [triangleCost,eqPenalty]⟩
  · exact ⟨false, by norm_num [triangleCost,eqPenalty]⟩

theorem triangle_rotate (x y z : Bool) :
    triangleCost x y z = triangleCost y z x := by
  unfold triangleCost
  ring

theorem triangle_no_positive_factors (a b c : Bool → Bool → ℝ)
    (ha : ∀ x y, 0 ≤ a x y) (hb : ∀ y z, 0 ≤ b y z) (hc : ∀ z x, 0 ≤ c z x)
    (H : ∀ x y z, triangleCost x y z = a x y + b y z + c z x) : False := by
  have A : ∀ x y, a x y = 0 := by
    intro x y
    obtain ⟨z,hz⟩ := triangle_zero_completions x y
    have h := H x y z
    rw [hz] at h
    linarith [ha x y, hb y z, hc z x]
  have B : ∀ y z, b y z = 0 := by
    intro y z
    obtain ⟨x,hx⟩ := triangle_zero_completions y z
    have h := H x y z
    rw [triangle_rotate, hx] at h
    linarith [ha x y, hb y z, hc z x]
  have C : ∀ z x, c z x = 0 := by
    intro z x
    obtain ⟨y,hy⟩ := triangle_zero_completions z x
    have h := H x y z
    have hh : triangleCost x y z = triangleCost z x y :=
      (triangle_rotate x y z).trans (triangle_rotate y z x)
    rw [hh,hy] at h
    linarith [ha x y, hb y z, hc z x]
  have h := H false false false
  rw [A,B,C] at h
  norm_num [triangleCost,eqPenalty] at h

theorem path_has_signed_factors :
    ∃ a b : Bool → ℝ, a false + b false = 0 ∧
      a true + b false = 1 ∧ a true + b true = 0 := by
  exact ⟨fun x => bit x, fun y => -bit y, by norm_num [bit]⟩

theorem path_no_positive_factors (a b : Bool → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (h0 : a false + b false = 0) (h1 : a true + b false = 1)
    (h2 : a true + b true = 0) : False := by
  linarith [ha false,ha true,hb false,hb true]

theorem max_cost_not_unary_sum (a b : Bool → ℝ)
    (H : ∀ x y, max (bit x) (bit y) = a x + b y) : False := by
  have h0 := H false false
  have h1 := H false true
  have h2 := H true false
  have h3 := H true true
  norm_num [bit] at h0 h1 h2 h3
  linarith

theorem sum_cost_not_unary_max (a b : Bool → ℝ)
    (H : ∀ x y, bit x + bit y = max (a x) (b y)) : False := by
  have h1 := H true false
  have h2 := H false true
  have h3 := H true true
  norm_num [bit] at h1 h2 h3
  have ha : a true ≤ 1 := by rw [h1]; exact le_max_left _ _
  have hb : b true ≤ 1 := by rw [h2]; exact le_max_right _ _
  have hc : max (a true) (b true) ≤ 1 := max_le ha hb
  linarith

end Concrete
end NativeAdditive
