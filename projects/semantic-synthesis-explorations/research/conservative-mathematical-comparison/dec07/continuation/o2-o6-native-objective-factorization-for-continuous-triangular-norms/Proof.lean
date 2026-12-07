import Mathlib

namespace OrdinalObjective

open scoped BigOperators

section Clip
variable {M I : Type*} [CommMonoid M] [LinearOrder M] [DecidableEq I]

def Cut (c : M) : Prop := ∀ x, c * x = min c x

theorem cut_fix {c x : M} (h : Cut c) (hx : x ≤ c) : c * x = x := by
  rw [h, min_eq_right hx]

theorem cut_self {c : M} (h : Cut c) : c * c = c := by rw [h, min_self]

theorem cut_clip {c x : M} (h : Cut c) : min c x = c * x := (h x).symm

theorem prod_cuts_fix (H : Finset I) (c : I → M) (f : M)
    (hc : ∀ i ∈ H, Cut (c i)) (hf : ∀ i ∈ H, f ≤ c i) :
    (∏ i ∈ H, c i) * f = f := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert i H hi ih =>
    rw [Finset.prod_insert hi, mul_assoc,
      ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    exact cut_fix (hc _ (Finset.mem_insert_self _ _)) (hf _ (Finset.mem_insert_self _ _))

omit [DecidableEq I] in
theorem prod_clipped (H : Finset I) (u c : I → M) (hc : ∀ i ∈ H, Cut (c i)) :
    (∏ i ∈ H, min (c i) (u i)) = (∏ i ∈ H, c i) * (∏ i ∈ H, u i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i hi => (hc i hi (u i)).symm)

theorem normalize_row (H : Finset I) (u c : I → M) (f : M)
    (hu : (∏ i ∈ H, u i) = f) (hc : ∀ i ∈ H, Cut (c i)) (hf : ∀ i ∈ H, f ≤ c i) :
    (∏ i ∈ H, min (c i) (u i)) = f := by
  rw [prod_clipped H u c hc, hu, prod_cuts_fix H c f hc hf]

omit [CommMonoid M] in
theorem retract_value (c x : M) : min c (min c x) = min c x := by simp

omit [CommMonoid M] in
theorem retain_lower {l c x : M} (hc : l ≤ c) (hu : l ≤ x) : l ≤ min c x := le_min hc hu

theorem monotone_sandwich {P V : Type*} [Preorder P] [PartialOrder V]
    {F : P → V} (hF : Monotone F) {a b x : P} (ha : a ≤ x) (hb : x ≤ b)
    (h : F a = F b) : F x = F a := le_antisymm ((hF hb).trans_eq h.symm) (hF ha)
end Clip

section Dual
variable {I J : Type*} [Fintype I] [Fintype J]

def Box (c z : J → ℝ) : Prop := ∀ j, 0 ≤ z j ∧ z j ≤ c j

def suppVal (b c : J → ℝ) : ℝ := ∑ j, max 0 (b j) * c j

theorem scalar_support {b c v : ℝ} (h0 : 0 ≤ v) (hc : v ≤ c) :
    b * v ≤ max 0 b * c := by
  by_cases h : 0 ≤ b
  · rw [max_eq_right h]; exact mul_le_mul_of_nonneg_left hc h
  · rw [max_eq_left (le_of_not_ge h), zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) h0

theorem support_necessary (b c z : J → ℝ) (hz : Box c z) :
    (∑ j, b j * z j) ≤ suppVal b c :=
  Finset.sum_le_sum (fun j _ => scalar_support (hz j).1 (hz j).2)

theorem support_attained (b c : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ∃ z, Box c z ∧ (∑ j, b j * z j) = suppVal b c := by
  refine ⟨fun j => if 0 ≤ b j then c j else 0, ?_, ?_⟩
  · intro j; by_cases h : 0 ≤ b j <;> simp [h, hc]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ b j
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]

theorem box_all_iff (b c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (t : ℝ) :
    (∀ z, Box c z → (∑ j, b j * z j) ≤ t) ↔ suppVal b c ≤ t := by
  constructor
  · intro h; obtain ⟨z,hz,he⟩ := support_attained b c hc
    exact he ▸ h z hz
  · intro h z hz; exact (support_necessary b c z hz).trans h

def rowSum (A : I → J → ℝ) (v : J → ℝ) (i : I) : ℝ := ∑ j, A i j * v j

def colSum (A : I → J → ℝ) (μ : I → ℝ) (j : J) : ℝ := ∑ i, μ i * A i j

theorem pairing (A : I → J → ℝ) (v : J → ℝ) (μ : I → ℝ) :
    (∑ i, μ i * rowSum A v i) = ∑ j, colSum A μ j * v j := by
  simp only [rowSum, colSum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem mixed_row_support (B : Set I) (d k μ : I → ℝ) (c z : J → ℝ) (A : I → J → ℝ)
    (hz : Box c z) (hb : ∀ i ∈ B, 0 ≤ μ i)
    (he : ∀ i ∉ B, d i = rowSum A z i + k i)
    (hl : ∀ i ∈ B, d i ≤ rowSum A z i + k i) :
    (∑ i, μ i * d i) ≤ suppVal (colSum A μ) c + ∑ i, μ i * k i := by
  calc
    _ ≤ ∑ i, μ i * (rowSum A z i + k i) := by
      apply Finset.sum_le_sum; intro i _
      by_cases hi : i ∈ B
      · exact mul_le_mul_of_nonneg_left (hl i hi) (hb i hi)
      · rw [he i hi]
    _ = (∑ i, μ i * rowSum A z i) + ∑ i, μ i * k i := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by rw [pairing]; exact add_le_add (support_necessary _ _ _ hz) le_rfl

theorem cap_row_eq {u d L : ℝ} (h : d < L) : min L u = d ↔ u = d := by
  constructor
  · intro he; by_cases hu : L ≤ u
    · rw [min_eq_left hu] at he; linarith
    · simpa [min_eq_right (le_of_not_ge hu)] using he
  · rintro rfl; exact min_eq_right h.le

theorem cap_row_boundary {u L : ℝ} : min L u = L ↔ L ≤ u := min_eq_left_iff

theorem nil_not_cell : min (1:ℝ) ((3/5:ℝ)+(3/5:ℝ)) = 1 ∧ (3/5:ℝ) < 1 := by norm_num

theorem trade_closure {r s c d : ℝ} :
    (r+c)+(s+d)=(r+d)+(s+c) := by ring

theorem local_capacity_not_joint :
    ¬ ∃ r s c d : ℝ, r+c=1 ∧ r+d=2 ∧ s+c=2 ∧ s+d=1 := by
  rintro ⟨r,s,c,d,h₁,h₂,h₃,h₄⟩; linarith

theorem budget_alloc (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) {d : ℝ} (h0 : 0 ≤ d) :
    (∃ z, Box c z ∧ (∑ j, z j) = d) ↔ d ≤ ∑ j, c j := by
  constructor
  · rintro ⟨z,hz,rfl⟩; exact Finset.sum_le_sum (fun j _ => (hz j).2)
  · intro hd
    by_cases h : (∑ j, c j) = 0
    · have he : d = 0 := by linarith
      exact ⟨fun _ => 0, fun j => ⟨le_rfl,hc j⟩, by simp [he]⟩
    · have hp : 0 < ∑ j, c j := lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hc j)) (Ne.symm h)
      refine ⟨fun j => (d / (∑ k, c k)) * c j, ?_, ?_⟩
      · intro j; constructor
        · exact mul_nonneg (div_nonneg h0 hp.le) (hc j)
        · simpa using mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hd) (hc j)
      · rw [← Finset.mul_sum, div_mul_cancel₀ d h]
end Dual

section Native
variable {X I Q : Type*}

def Accepts (R : Set X) (H : Set I) (q : I → X → Q) (x : X) : Prop :=
  ∀ i ∈ H, ∃ y ∈ R, q i y = q i x

theorem actual_accept (R : Set X) (H : Set I) (q : I → X → Q) {x : X}
    (h : x ∈ R) : Accepts R H q x := fun _ _ => ⟨x,h,rfl⟩

theorem hard_exact (R : Set X) (H : Set I) (q : I → X → Q) :
    (∀ x, Accepts R H q x ↔ x ∈ R) ↔
      ∀ x ∉ R, ∃ i ∈ H, ∀ y ∈ R, q i y ≠ q i x := by
  classical
  simp only [Accepts]
  constructor
  · intro h x hx; by_contra! hn
    exact hx ((h x).mp hn)
  · intro h x; constructor
    · intro hx; by_contra hn; obtain ⟨i,hi,he⟩ := h x hn
      obtain ⟨y,hy,hq⟩ := hx i hi; exact he y hy hq
    · exact actual_accept R H q

theorem forced_factor {K : X → X → Prop} {q : X → Q} {x y : X}
    (h : ∀ a b, K a b → q a=q b) (hk : Relation.EqvGen K x y) : q x=q y := by
  induction hk with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
end Native

section Geometry

theorem interpolate_le {a b t : ℝ} (h : a ≤ b) (ht : 0 ≤ t) (hs : t ≤ 1) :
    a ≤ (1-t)*a + t*b ∧ (1-t)*a+t*b ≤ b := by
  constructor
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]

theorem fibre_interpolate {I : Type*} {V : Type*} [PartialOrder V]
    {a b : I → ℝ} {F : (I → ℝ) → V} (hF : Monotone F) (hab : a ≤ b)
    (he : F a = F b) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1) :
    F (fun i => (1-t)*a i+t*b i) = F a :=
  monotone_sandwich hF (fun i => (interpolate_le (hab i) ht hs).1)
    (fun i => (interpolate_le (hab i) ht hs).2) he

def TwoRep {G : Type*} (T : G → G → G) (f : Bool → Bool → G) : Prop :=
  ∃ u v : Bool → G, ∀ i j, T (u i) (v j) = f i j

theorem calibration_forces_law {G : Type*} [PartialOrder G] [OrderTop G]
    (T U : G → G → G) (ht₁ : ∀ x, T ⊤ x=x) (ht₂ : ∀ x, T x ⊤=x)
    (hu₁ : ∀ x, U ⊤ x=x) (hu₂ : ∀ x, U x ⊤=x)
    (hle₁ : ∀ x y, U x y ≤ x) (hle₂ : ∀ x y, U x y ≤ y)
    (h : ∀ f, TwoRep T f → TwoRep U f) (x y : G) : T x y = U x y := by
  let a : Bool → G := fun i => if i then x else ⊤
  let b : Bool → G := fun j => if j then y else ⊤
  let f : Bool → Bool → G := fun i j => T (a i) (b j)
  obtain ⟨u,v,hv⟩ := h f ⟨a,b,fun _ _ => rfl⟩
  have h₀ : U (u false) (v false) = ⊤ := by simpa [f,a,b,ht₁] using hv false false
  have hu : u false=⊤ := top_unique (h₀ ▸ hle₁ (u false) (v false))
  have hw : v false=⊤ := top_unique (h₀ ▸ hle₂ (u false) (v false))
  have hx : u true=x := by simpa [f,a,b,hw,hu₂,ht₂] using hv true false
  have hy : v true=y := by simpa [f,a,b,hu,hu₁,ht₁] using hv false true
  simpa [f,a,b,hx,hy] using (hv true true).symm

theorem anchor_product_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (h : a*b=1) : a=1 ∧ b=1 := by
  constructor <;> apply le_antisymm <;> try assumption
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hb')]
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr ha')]

theorem copy_and_double {a b a' c d q : ℝ} (hq : q ≠ 0)
    (h₁ : a*c=q) (h₂ : b*c=q) (h₃ : a*b*d=q) (h₄ : a'*d=q) :
    a=b ∧ a'=a^2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h₁; exact hq h₁.symm
  have hd : d ≠ 0 := by rintro rfl; simp at h₄; exact hq h₄.symm
  have hab : a=b := mul_right_cancel₀ hc (h₁.trans h₂.symm)
  refine ⟨hab, ?_⟩
  calc a' = a*b := mul_right_cancel₀ hd (h₄.trans h₃.symm)
       _ = a^2 := by rw [←hab]; ring

theorem chain_power (a : ℕ → ℝ) (h : ∀ k, a (k+1) = a k ^ 2) :
    ∀ k, a k = a 0 ^ (2^k) := by
  intro k; induction k with
  | zero => simp
  | succ k ih => rw [h, ih, ←pow_mul, pow_succ (2:ℕ) k]

theorem chain_integral_obstruction {k : ℕ} (h : 0 < k) (m : ℤ) :
    (2:ℤ)^k * m ≠ 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  intro he
  rw [pow_succ] at he
  have h' : 2 * ((2:ℤ)^j * m) = 1 := by linarith [show (2:ℤ)^j*2*m=2*((2:ℤ)^j*m) by ring]
  omega

end Geometry
end OrdinalObjective
