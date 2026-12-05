import Mathlib

namespace Confluence

noncomputable section
open scoped BigOperators

abbrev Vec (n : Nat) := Fin n → ℝ

def pairing {n : Nat} (u v : Vec n) : ℝ := ∑ i, u i * v i

def sqDist {n : Nat} (u v : Vec n) : ℝ := ∑ i, (u i - v i)^2

def centre {n : Nat} (u v : Vec n) : Vec n := fun i => (u i - v i) / 2

def leftToll {n : Nat} (z u : Vec n) : ℝ :=
  ∑ i, (u i ^ 2 / 2 - 2 * z i * u i + z i ^ 2)

def rightToll {n : Nat} (z v : Vec n) : ℝ :=
  ∑ i, (v i ^ 2 / 2 + 2 * z i * v i + z i ^ 2)

theorem sqDist_nonneg {n : Nat} (u v : Vec n) : 0 ≤ sqDist u v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqDist_self {n : Nat} (u : Vec n) : sqDist u u = 0 := by
  simp [sqDist]

theorem sqDist_eq_zero_iff {n : Nat} (u v : Vec n) :
    sqDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi : (u i - v i)^2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rw [← h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (u j-v j)) (Finset.mem_univ i)
    nlinarith
  · rintro rfl
    exact sqDist_self u

/-- The exact separable upper surrogate, with attained centre for every
genuine pair of features. -/
theorem toll_identity {n : Nat} (z u v : Vec n) :
    leftToll z u + rightToll z v =
      pairing u v + 2 * sqDist z (centre u v) := by
  unfold leftToll rightToll pairing sqDist centre
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem toll_upper {n : Nat} (z u v : Vec n) :
    pairing u v ≤ leftToll z u + rightToll z v := by
  rw [toll_identity]
  linarith [sqDist_nonneg z (centre u v)]

theorem toll_tight_iff {n : Nat} (z u v : Vec n) :
    leftToll z u + rightToll z v = pairing u v ↔ z = centre u v := by
  rw [toll_identity]
  constructor
  · intro h
    apply (sqDist_eq_zero_iff _ _).mp
    linarith
  · rintro rfl
    rw [sqDist_self]
    ring

theorem toll_at_centre {n : Nat} (u v : Vec n) :
    leftToll (centre u v) u + rightToll (centre u v) v = pairing u v :=
  (toll_tight_iff _ _ _).mpr rfl

/-- Actual crossed pairs of opposite features create a positive cross gap. -/
theorem opposite_cross_gap {n : Nat} (c t s : Vec n) :
    pairing t (fun i => c i - s i) + pairing s (fun i => c i - t i) =
      pairing t (fun i => c i - t i) +
      pairing s (fun i => c i - s i) + sqDist t s := by
  unfold pairing sqDist
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

section Bank
variable {X Y J Z : Type*} {n : Nat}

/-- Arbitrary local partial rectangles; finite diagonal coverage uses
one actual label for that pair. No continuity or given quadratic dictionary. -/
structure UpperBank (U : X → Vec n) (V : Y → Vec n) (J : Type*) where
  availL : J → X → Prop
  availR : J → Y → Prop
  a : J → X → ℝ
  b : J → Y → ℝ
  upper : ∀ j x y, availL j x → availR j y → pairing (U x) (V y) ≤ a j x + b j y

theorem same_label_close {U : X → Vec n} {V : Y → Vec n}
    (K : UpperBank U V J)
    (c t s : Vec n) (x x' : X) (y y' : Y) (j : J) (ε : ℝ)
    (hx : U x = t) (hx' : U x' = s)
    (hy : V y = fun i => c i - t i) (hy' : V y' = fun i => c i - s i)
    (hl : K.availL j x) (hl' : K.availL j x')
    (hr : K.availR j y) (hr' : K.availR j y')
    (ht : K.a j x + K.b j y ≤ pairing (U x) (V y) + ε)
    (hs : K.a j x' + K.b j y' ≤ pairing (U x') (V y') + ε) :
    sqDist t s ≤ 2 * ε := by
  have hc := K.upper j x y' hl hr'
  have hc' := K.upper j x' y hl' hr
  rw [hx,hy'] at hc
  rw [hx',hy] at hc'
  rw [hx,hy] at ht
  rw [hx',hy'] at hs
  linarith [opposite_cross_gap c t s]

/-- Sharp finite-bank lower mechanism: every separated attained opposite
pair needs a different genuine label. -/
theorem packing_injects_into_bank {U : X → Vec n} {V : Y → Vec n}
    (K : UpperBank U V J) (c : Vec n) (t : Z → Vec n)
    (x : Z → X) (y : Z → Y) (ε : ℝ)
    (hx : ∀ k, U (x k) = t k)
    (hy : ∀ k, V (y k) = fun i => c i - t k i)
    (hsep : ∀ k l, k ≠ l → 2 * ε < sqDist (t k) (t l))
    (hcover : ∀ k, ∃ j, K.availL j (x k) ∧ K.availR j (y k) ∧
      K.a j (x k) + K.b j (y k) ≤ pairing (U (x k)) (V (y k)) + ε) :
    ∃ select : Z → J, Function.Injective select ∧
      ∀ k, K.availL (select k) (x k) ∧ K.availR (select k) (y k) ∧
      K.a (select k) (x k) + K.b (select k) (y k) ≤
        pairing (U (x k)) (V (y k)) + ε := by
  classical
  choose select hsel using hcover
  refine ⟨select, ?_, hsel⟩
  intro k l hkl
  by_contra hn
  have h1 := hsel k
  have h2 := hsel l
  rw [← hkl] at h2
  have hclose := same_label_close K c (t k) (t l) (x k) (x l)
    (y k) (y l) (select k) ε (hx k) (hx l) (hy k) (hy l) h1.1 h2.1
    h1.2.1 h2.2.1 h1.2.2 h2.2.2
  exact (not_lt_of_ge hclose) (hsep k l hn)

theorem packing_card_le_bank [Fintype Z] [Fintype J]
    {U : X → Vec n} {V : Y → Vec n}
    (K : UpperBank U V J) (c : Vec n) (t : Z → Vec n)
    (x : Z → X) (y : Z → Y) (ε : ℝ)
    (hx : ∀ k, U (x k) = t k)
    (hy : ∀ k, V (y k) = fun i => c i - t k i)
    (hsep : ∀ k l, k ≠ l → 2 * ε < sqDist (t k) (t l))
    (hcover : ∀ k, ∃ j, K.availL j (x k) ∧ K.availR j (y k) ∧
      K.a j (x k) + K.b j (y k) ≤ pairing (U (x k)) (V (y k)) + ε) :
    Fintype.card Z ≤ Fintype.card J := by
  obtain ⟨select, hinj, _⟩ := packing_injects_into_bank K c t x y ε hx hy hsep hcover
  exact Fintype.card_le_of_injective select hinj

end Bank
end
end Confluence
namespace Confluence
noncomputable section
open scoped BigOperators

universe u v w x

/-- Genuine local witness fibres at one common shared binding. This
mathematical data does not assert that an external source has these
fibres; that is the independent compatibility qualification. -/
structure Network (B : Type u) (I : Type v) (E : Type w) where
  W : B → I → Type x
  src : E → I
  dst : E → I
  dim : E → Nat
  shared : B → ℝ
  localCharge : (b : B) → (i : I) → W b i → ℝ
  U : (b : B) → (e : E) → W b (src e) → Vec (dim e)
  V : (b : B) → (e : E) → W b (dst e) → Vec (dim e)

namespace Network

variable {B : Type u} {I : Type v} {E : Type w}
variable (D : Network.{u,v,w,x} B I E) [Fintype I] [Fintype E] [DecidableEq I]

abbrev BindingWitness (b : B) := (i : I) → D.W b i
abbrev Separator := (e : E) → Vec (D.dim e)

def trueCost (b : B) (x : D.BindingWitness b) : ℝ :=
  D.shared b + (∑ i, D.localCharge b i (x i)) +
    ∑ e, pairing (D.U b e (x (D.src e))) (D.V b e (x (D.dst e)))

def centres (b : B) (x : D.BindingWitness b) : D.Separator :=
  fun e => centre (D.U b e (x (D.src e))) (D.V b e (x (D.dst e)))

/-- Within each genuine b, distinct component witnesses appear in one
product; the same witness is used on every incident edge. -/
def localCost (b : B) (z : D.Separator) (i : I) (x : D.W b i) : ℝ :=
  D.localCharge b i x +
    (∑ e, if h : i = D.src e then leftToll (z e) (D.U b e (h ▸ x)) else 0) +
    (∑ e, if h : i = D.dst e then rightToll (z e) (D.V b e (h ▸ x)) else 0)

def surrogate (b : B) (z : D.Separator) (x : D.BindingWitness b) : ℝ :=
  D.shared b + ∑ i, D.localCost b z i (x i)

def excess (b : B) (z : D.Separator) (x : D.BindingWitness b) : ℝ :=
  2 * ∑ e, sqDist (z e) (D.centres b x e)

theorem localCost_sum (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    (∑ i, D.localCost b z i (x i)) =
      (∑ i, D.localCharge b i (x i)) +
      (∑ e, leftToll (z e) (D.U b e (x (D.src e)))) +
      (∑ e, rightToll (z e) (D.V b e (x (D.dst e)))) := by
  unfold localCost
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (D.src e)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (D.dst e)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem surrogate_identity (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    D.surrogate b z x = D.trueCost b x + D.excess b z x := by
  unfold surrogate trueCost excess
  rw [localCost_sum]
  have h : (∑ e, (leftToll (z e) (D.U b e (x (D.src e))) +
          rightToll (z e) (D.V b e (x (D.dst e))))) =
      (∑ e, (pairing (D.U b e (x (D.src e))) (D.V b e (x (D.dst e))) +
          2 * sqDist (z e) (D.centres b x e))) := by
    apply Finset.sum_congr rfl
    intro e _
    exact toll_identity _ _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

omit [Fintype I] [DecidableEq I] in
theorem excess_nonneg (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    0 ≤ D.excess b z x := by
  unfold excess
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => sqDist_nonneg _ _)

omit [Fintype I] [DecidableEq I] in
theorem excess_eq_zero_iff (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    D.excess b z x = 0 ↔ z = D.centres b x := by
  constructor
  · intro h
    have hsum : (∑ e, sqDist (z e) (D.centres b x e)) = 0 := by
      unfold excess at h
      linarith
    funext e
    have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun e (_ : e ∈ Finset.univ) => sqDist_nonneg (z e) (D.centres b x e))).mp
        hsum e (Finset.mem_univ e)
    exact (sqDist_eq_zero_iff _ _).mp he
  · rintro rfl
    simp [excess, sqDist_self]

theorem surrogate_at_centres (b : B) (x : D.BindingWitness b) :
    D.surrogate b (D.centres b x) x = D.trueCost b x := by
  rw [surrogate_identity, (excess_eq_zero_iff D b _ x).mpr rfl, add_zero]

theorem surrogate_upper (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    D.trueCost b x ≤ D.surrogate b z x := by
  rw [surrogate_identity]
  linarith [D.excess_nonneg b z x]

/-- Equality of every global lower-bound query, without assuming
existence of an optimum or choosing independently incompatible b's. -/
theorem lower_bound_iff (q : ℝ) :
    (∀ b x, q ≤ D.trueCost b x) ↔
      ∀ b z x, q ≤ D.surrogate b z x := by
  constructor
  · intro h b z x
    exact (h b x).trans (D.surrogate_upper b z x)
  · intro h b x
    have hh := h b (D.centres b x) x
    rwa [surrogate_at_centres] at hh

def IsGlobalMinimum (b : B) (x : D.BindingWitness b) : Prop :=
  ∀ b' y, D.trueCost b x ≤ D.trueCost b' y

def IsSurrogateMinimum (b : B) (z : D.Separator) (x : D.BindingWitness b) : Prop :=
  ∀ b' z' y, D.surrogate b z x ≤ D.surrogate b' z' y

/-- Exact attainment and witness recovery in both directions. -/
theorem surrogate_minimum_iff (b : B) (z : D.Separator) (x : D.BindingWitness b) :
    D.IsSurrogateMinimum b z x ↔
      D.IsGlobalMinimum b x ∧ z = D.centres b x := by
  constructor
  · intro h
    have ha := h b (D.centres b x) x
    rw [surrogate_at_centres] at ha
    have he : D.excess b z x = 0 := by
      rw [surrogate_identity] at ha
      linarith [D.excess_nonneg b z x]
    refine ⟨?_, (D.excess_eq_zero_iff b z x).mp he⟩
    intro b' y
    exact (D.surrogate_upper b z x).trans (by
      simpa only [surrogate_at_centres] using h b' (D.centres b' y) y)
  · rintro ⟨h,rfl⟩ b' z' y
    rw [surrogate_at_centres]
    exact (h b' y).trans (D.surrogate_upper b' z' y)

theorem global_component_minimum (b : B) (x : D.BindingWitness b)
    (h : D.IsGlobalMinimum b x) (i : I) (y : D.W b i) :
    D.localCost b (D.centres b x) i (x i) ≤
      D.localCost b (D.centres b x) i y := by
  let z := D.centres b x
  let x' : D.BindingWitness b := Function.update x i y
  have hs := (D.surrogate_minimum_iff b z x).mpr ⟨h,rfl⟩ b z x'
  unfold surrogate at hs
  let f := fun j => D.localCost b z j (x j)
  let g := fun j => D.localCost b z j (x' j)
  have hg : ∀ j ∈ Finset.univ.erase i, f j = g j := by
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [f,g,x',Function.update,hji]
  have he : (∑ j ∈ Finset.univ.erase i, f j) =
      (∑ j ∈ Finset.univ.erase i, g j) := Finset.sum_congr rfl hg
  have hf1 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hg1 := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
  change D.shared b + ∑ j, f j ≤ D.shared b + ∑ j, g j at hs
  have hh : f i ≤ g i := by linarith
  simpa [f,g,x',Function.update,z] using hh

/-- A certified master lower bound and attaining local witnesses at the
same actual binding and separator give an original global optimum. -/
theorem local_master_certificate (b : B) (z : D.Separator) (x : D.BindingWitness b)
    (L : B → D.Separator → I → ℝ)
    (hloc : ∀ b' z' i (y : D.W b' i), L b' z' i ≤ D.localCost b' z' i y)
    (hatt : ∀ i, L b z i = D.localCost b z i (x i))
    (hmaster : ∀ b' z' (_ : D.BindingWitness b'),
      D.shared b + ∑ i, L b z i ≤ D.shared b' + ∑ i, L b' z' i) :
    D.IsGlobalMinimum b x ∧ z = D.centres b x := by
  apply (D.surrogate_minimum_iff b z x).mp
  intro b' z' y
  unfold surrogate
  have hs : (∑ i, L b' z' i) ≤ ∑ i, D.localCost b' z' i (y i) :=
    Finset.sum_le_sum (fun i _ => hloc b' z' i (y i))
  have hm := hmaster b' z' y
  simp only [hatt] at hm
  linarith

/-- Finite-menu lower/upper certificate: only the true centre-cover
error is relaxed; witnesses remain in exactly the same original fibre. -/
theorem approximate_certificate
    (Z : B → Set D.Separator) (ε L U : ℝ)
    (b0 : B) (z0 : D.Separator) (x0 : D.BindingWitness b0)
    (hcover : ∀ b x, ∃ z ∈ Z b, D.excess b z x ≤ ε)
    (hlower : ∀ b z x, z ∈ Z b → L ≤ D.surrogate b z x)
    (hupper : D.surrogate b0 z0 x0 ≤ U) :
    (∀ b x, L - ε ≤ D.trueCost b x) ∧ D.trueCost b0 x0 ≤ U := by
  refine ⟨?_, (D.surrogate_upper b0 z0 x0).trans hupper⟩
  intro b x
  obtain ⟨z,hz,he⟩ := hcover b x
  have hl := hlower b z x hz
  rw [surrogate_identity] at hl
  linarith

theorem approximate_witness_gap
    (Z : B → Set D.Separator) (ε L U δ : ℝ)
    (b0 : B) (z0 : D.Separator) (x0 : D.BindingWitness b0)
    (hcover : ∀ b x, ∃ z ∈ Z b, D.excess b z x ≤ ε)
    (hlower : ∀ b z x, z ∈ Z b → L ≤ D.surrogate b z x)
    (hupper : D.surrogate b0 z0 x0 ≤ U)
    (herror : U - L ≤ δ) :
    ∀ b x, D.trueCost b0 x0 ≤ D.trueCost b x + ε + δ := by
  obtain ⟨hl,hu⟩ := D.approximate_certificate Z ε L U b0 z0 x0 hcover hlower hupper
  intro b x
  linarith [hl b x]

end Network
end
end Confluence
namespace Confluence
noncomputable section

section Balance

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {A B : Type*}

/-- Actual bilinear mismatch of two independently given pairing transports. -/
def balanceDiff (D : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (ρ : ℝ) (L : A → ℝ) (R : B → ℝ) (x : A → X) (y : B → Y)
    (a : A) (b : B) : ℝ := ρ + L a - R b + D (x a) (y b)

theorem bilinear_zero_on_spans
    (D : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (S : Set X) (T : Set Y)
    (h : ∀ x ∈ S, ∀ y ∈ T, D x y = 0) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ T, D x y = 0 := by
  intro x hx y hy
  have hleft (a : X) (ha : a ∈ S) : D a y = 0 := by
    have hsub : Submodule.span ℝ T ≤ (D a).ker := by
      apply Submodule.span_le.mpr
      intro b hb
      exact LinearMap.mem_ker.mpr (h a ha b hb)
    exact LinearMap.mem_ker.mp (hsub hy)
  induction hx using Submodule.span_induction with
  | mem a ha => exact hleft a ha
  | zero => simp
  | add a b ha hb ia ib => simp [map_add, LinearMap.add_apply, ia, ib]
  | smul r a ha ia => simp [map_smul, LinearMap.smul_apply, ia]

/-- Independently given charges and pairing satisfy middle balance on the
whole actual product iff base, row, column and actual mixed-span tests hold. -/
theorem balance_iff_four_checks
    (D : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (ρ : ℝ) (L : A → ℝ) (R : B → ℝ) (x : A → X) (y : B → Y)
    (a₀ : A) (b₀ : B) :
    (∀ a b, balanceDiff D ρ L R x y a b = 0) ↔
      balanceDiff D ρ L R x y a₀ b₀ = 0 ∧
      (∀ a, L a - L a₀ + D (x a - x a₀) (y b₀) = 0) ∧
      (∀ b, -R b + R b₀ + D (x a₀) (y b - y b₀) = 0) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range (fun a => x a - x a₀)),
        ∀ v ∈ Submodule.span ℝ (Set.range (fun b => y b - y b₀)),
          D u v = 0) := by
  constructor
  · intro h
    refine ⟨h a₀ b₀, ?_, ?_, ?_⟩
    · intro a
      have h1 := h a b₀
      have h0 := h a₀ b₀
      simp only [balanceDiff] at h1 h0
      simp only [map_sub, LinearMap.sub_apply]
      linarith
    · intro b
      have h1 := h a₀ b
      have h0 := h a₀ b₀
      simp only [balanceDiff] at h1 h0
      simp only [map_sub]
      linarith
    · apply bilinear_zero_on_spans
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      have h11 := h a b
      have h10 := h a b₀
      have h01 := h a₀ b
      have h00 := h a₀ b₀
      simp only [balanceDiff] at h11 h10 h01 h00
      simp only [map_sub, LinearMap.sub_apply]
      linarith
  · rintro ⟨h0,hL,hR,hD⟩ a b
    have h1 := hL a
    have h2 := hR b
    have h3 := hD (x a - x a₀) (Submodule.subset_span ⟨a,rfl⟩)
      (y b - y b₀) (Submodule.subset_span ⟨b,rfl⟩)
    simp only [balanceDiff] at h0 ⊢
    simp only [map_sub, LinearMap.sub_apply] at h1 h2 h3
    linarith

/-- Existence of independent scalar charge correction is exactly the
annihilation of the actual mixed variation. This is algebraic, not
authorization to change an original objective. -/
theorem independent_charges_exist_iff
    (D : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (ρ : ℝ) (x : A → X) (y : B → Y) (a₀ : A) (b₀ : B) :
    (∃ (L : A → ℝ) (R : B → ℝ), ∀ a b, balanceDiff D ρ L R x y a b = 0) ↔
      (∀ u ∈ Submodule.span ℝ (Set.range (fun a => x a - x a₀)),
        ∀ v ∈ Submodule.span ℝ (Set.range (fun b => y b - y b₀)), D u v = 0) := by
  constructor
  · rintro ⟨L,R,h⟩
    exact ((balance_iff_four_checks D ρ L R x y a₀ b₀).mp h).2.2.2
  · intro h
    let L : A → ℝ := fun a => -D (x a - x a₀) (y b₀)
    let R : B → ℝ := fun b => ρ + D (x a₀) (y b)
    refine ⟨L,R,(balance_iff_four_checks D ρ L R x y a₀ b₀).mpr
      ⟨?_,?_,?_,h⟩⟩
    · simp [balanceDiff,L,R]
    · intro a
      simp [L]
    · intro b
      simp [R,map_sub]
      ring

end Balance

section CentreTransport
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def oldCentre (S : Y →ₗ[ℝ] X) (x : X) (y : Y) : X :=
  (1/2 : ℝ) • (x - S y)

def newCentre (T : X →ₗ[ℝ] Y) (x : X) (y : Y) : Y :=
  (1/2 : ℝ) • (T x - y)

/-- Full product version of the separator-only basis transport criterion.
On restricted domains the written theorem uses their actual fibres. -/
theorem forward_centre_decoder_iff (T : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] X) :
    (∃ d : X → Y, ∀ x y, d (oldCentre S x y) = newCentre T x y) ↔
      (∀ y, T (S y) = y) := by
  constructor
  · rintro ⟨d,h⟩ y
    have hz : d 0 = 0 := by simpa [oldCentre,newCentre] using h 0 0
    have hh : (1/2 : ℝ) • (T (S y) - y) = 0 := by
      simpa [oldCentre,newCentre,hz] using (h (S y) y).symm
    have hs : (1/2 : ℝ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hs)
  · intro h
    refine ⟨T, ?_⟩
    intro x y
    simp [oldCentre, newCentre, map_smul, map_sub,h]

theorem reverse_centre_decoder_iff (T : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] X) :
    (∃ d : Y → X, ∀ x y, d (newCentre T x y) = oldCentre S x y) ↔
      (∀ x, S (T x) = x) := by
  constructor
  · rintro ⟨d,h⟩ x
    have hz : d 0 = 0 := by simpa [oldCentre,newCentre] using h 0 0
    have hh : (1/2 : ℝ) • (x - S (T x)) = 0 := by
      simpa [oldCentre,newCentre,hz] using (h x (T x)).symm
    have hs : (1/2 : ℝ) ≠ 0 := by norm_num
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hs)).symm
  · intro h
    refine ⟨S, ?_⟩
    intro x y
    simp [newCentre, oldCentre, map_smul, map_sub,h]

end CentreTransport

end
end Confluence
namespace Confluence
noncomputable section
open scoped BigOperators

section FiniteGrid
variable {n : Nat}

theorem finite_coordinate_upper (u v : Vec n) (grid : Fin n → Finset ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hcover : ∀ i, ∃ t ∈ grid i, |t - centre u v i| ≤ δ) :
    ∃ z : Vec n, (∀ i, z i ∈ grid i) ∧
      leftToll z u + rightToll z v ≤ pairing u v + 2 * n * δ^2 := by
  classical
  choose z hz hd using hcover
  refine ⟨z,hz,?_⟩
  have hs : sqDist z (centre u v) ≤ n * δ^2 := by
    unfold sqDist
    calc
      _ ≤ ∑ _ : Fin n, δ^2 := Finset.sum_le_sum (fun i _ =>
        sq_le_sq.mpr (by simpa [abs_of_nonneg hδ] using hd i))
      _ = _ := by simp
  rw [toll_identity]
  linarith

def gridPoint (base : Vec n) (step : ℝ) {m : Nat} (k : Fin n → Fin m) : Vec n :=
  fun i => base i + step * ((k i).val : ℝ)

theorem lattice_packing {m : Nat} (base : Vec n) (step : ℝ) (hstep : 0 ≤ step)
    (k l : Fin n → Fin m) (hne : k ≠ l) :
    step^2 ≤ sqDist (gridPoint base step k) (gridPoint base step l) := by
  classical
  have hex : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := hex
  have hval : (k i).val ≠ (l i).val := fun h => hi (Fin.ext h)
  have hdiff : (1 : ℝ) ≤ |((k i).val : ℝ) - ((l i).val : ℝ)| := by
    rcases lt_or_gt_of_ne hval with hh | hh
    · have hnat : (k i).val + 1 ≤ (l i).val := by omega
      have hc : ((k i).val : ℝ) + 1 ≤ ((l i).val : ℝ) := by exact_mod_cast hnat
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hnat : (l i).val + 1 ≤ (k i).val := by omega
      have hc : ((l i).val : ℝ) + 1 ≤ ((k i).val : ℝ) := by exact_mod_cast hnat
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hcoord : step^2 ≤
      (gridPoint base step k i - gridPoint base step l i)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hstep]
    have he : gridPoint base step k i - gridPoint base step l i =
        step * (((k i).val : ℝ) - ((l i).val : ℝ)) := by
      simp [gridPoint]
      ring
    rw [he, abs_mul, abs_of_nonneg hstep]
    nlinarith [mul_nonneg hstep (sub_nonneg.mpr hdiff)]
  exact hcoord.trans (Finset.single_le_sum (fun j _ => sq_nonneg
    (gridPoint base step k j - gridPoint base step l j)) (Finset.mem_univ i))

/-- Finite opposite grid realized by actual feature representatives:
the arbitrary separable bank has at least m^n labels. -/
theorem grid_cardinal_lower {X Y J : Type*} [Fintype J] {m : Nat}
    {U : X → Vec n} {V : Y → Vec n} (K : UpperBank U V J)
    (base c : Vec n) (step ε : ℝ) (hstep : 0 ≤ step)
    (hgap : 2 * ε < step^2)
    (hactual : ∀ k : Fin n → Fin m, ∃ x y,
      U x = gridPoint base step k ∧
      V y = (fun i => c i - gridPoint base step k i) ∧
      ∃ j, K.availL j x ∧ K.availR j y ∧
        K.a j x + K.b j y ≤ pairing (U x) (V y) + ε) :
    m^n ≤ Fintype.card J := by
  classical
  choose x y hU hV hcov using hactual
  have h := packing_card_le_bank K c (gridPoint base step) x y ε hU hV
    (fun k l hne => hgap.trans_le (lattice_packing base step hstep k l hne))
    hcov
  simpa using h

end FiniteGrid
end
end Confluence
