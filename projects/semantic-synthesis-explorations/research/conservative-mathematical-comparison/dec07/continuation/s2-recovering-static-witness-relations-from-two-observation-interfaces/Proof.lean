import Mathlib

namespace WitnessInterfaces

universe u v w z
variable {X : Type u} {Y : Type v} {I : Type w} {J : Type z}

def Hit (R : X → Y → Prop) (q : Y → J) (x : X) (j : J) : Prop :=
  ∃ y, R x y ∧ q y = j

def May (R : X → Y → Prop) (q : Y → J) (U : J → Prop) (x : X) : Prop :=
  ∃ y, R x y ∧ U (q y)

def Must (R : X → Y → Prop) (q : Y → J) (U : J → Prop) (x : X) : Prop :=
  ∀ y, R x y → U (q y)

theorem may_hit (R : X → Y → Prop) (q : Y → J) (U : J → Prop) (x : X) :
    May R q U x ↔ ∃ j, Hit R q x j ∧ U j := by
  constructor
  · rintro ⟨y,hy,hu⟩
    exact ⟨q y,⟨y,hy,rfl⟩,hu⟩
  · rintro ⟨j,⟨y,hy,rfl⟩,hu⟩
    exact ⟨y,hy,hu⟩

theorem must_not_may (R : X → Y → Prop) (q : Y → J) (U : J → Prop) (x : X) :
    Must R q U x ↔ ¬ May R q (fun j => ¬ U j) x := by
  classical
  simp [Must, May]

theorem hit_classifies (R S : X → Y → Prop) (q : Y → J) :
    (∀ U x, May R q U x ↔ May S q U x) ↔
      (∀ x j, Hit R q x j ↔ Hit S q x j) := by
  constructor
  · intro h x j
    exact h (fun k => k = j) x
  · intro h U x
    simp only [may_hit, h]

theorem singleton_readback (R : X → Y → Prop) (x : X) (y : Y) :
    Hit R id x y ↔ R x y := by simp [Hit]

theorem full_interface_faithful (R S : X → Y → Prop)
    (h : ∀ U x, May R id U x ↔ May S id U x) : R = S := by
  funext x y
  exact propext ((singleton_readback R x y).symm.trans
    (((hit_classifies R S id).mp h x y).trans (singleton_readback S x y)))

def Guard (H : X → Y → Prop) (p : X → I) (q : Y → J)
    (A : X → J → Prop) (B : Y → I → Prop) (x : X) (y : Y) : Prop :=
  H x y ∧ A x (q y) ∧ B y (p x)

theorem guard_upper (R H : X → Y → Prop) (p : X → I) (q : Y → J)
    (h : ∀ x y, R x y → H x y) (x : X) (y : Y) (hr : R x y) :
    Guard H p q (Hit R q) (Hit (fun y x => R x y) p) x y := by
  exact ⟨h x y hr,⟨y,hr,rfl⟩,⟨x,hr,rfl⟩⟩

theorem guard_left (H : X → Y → Prop) (p : X → I) (q : Y → J)
    (A : X → J → Prop) (B : Y → I → Prop) (x : X) (j : J) :
    Hit (Guard H p q A B) q x j → A x j := by
  rintro ⟨y,hy,rfl⟩
  exact hy.2.1

theorem guard_right (H : X → Y → Prop) (p : X → I) (q : Y → J)
    (A : X → J → Prop) (B : Y → I → Prop) (y : Y) (i : I) :
    Hit (fun y x => Guard H p q A B x y) p y i → B y i := by
  rintro ⟨x,hy,rfl⟩
  exact hy.2.2

theorem guard_exact_left (R H : X → Y → Prop) (p : X → I) (q : Y → J)
    (h : ∀ x y, R x y → H x y) (x : X) (j : J) :
    Hit (Guard H p q (Hit R q) (Hit (fun y x => R x y) p)) q x j ↔ Hit R q x j := by
  constructor
  · exact guard_left _ _ _ _ _ _ _
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,guard_upper _ _ _ _ h x y hy,rfl⟩

theorem guard_exact_right (R H : X → Y → Prop) (p : X → I) (q : Y → J)
    (h : ∀ x y, R x y → H x y) (y : Y) (i : I) :
    Hit (fun y x => Guard H p q (Hit R q) (Hit (fun y x => R x y) p) x y) p y i ↔
       Hit (fun y x => R x y) p y i := by
  constructor
  · exact guard_right _ _ _ _ _ _ _
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,guard_upper _ _ _ _ h x y hx,rfl⟩

theorem quotient_may (R : X → Y → Prop) (p : X → I) (q : Y → J)
    (S : I → J → Prop) :
    (∀ x U, May R q U x ↔ May S id U (p x)) ↔
     (∀ x j, Hit R q x j ↔ S (p x) j) := by
  constructor
  · intro h x j
    exact (h x (fun k => k = j)).trans (singleton_readback S (p x) j)
  · intro h x U
    simp only [may_hit, h, singleton_readback]

section Algebra
variable {A : Type*} [AddCommGroup A]
def Col (T : A →+ A) (base a : A) := base + T a - a

theorem col_same_iff (T : A →+ A) (base a b : A) :
    Col T base a = Col T base b ↔ T (a-b) = a-b := by
  simp only [Col, map_sub]
  constructor <;> intro h <;> abel_nf at * <;> linear_combination (norm := abel) h

theorem col_invisible (T : A →+ A) (base a d : A) :
    Col T base (a+d) = Col T base a ↔ T d = d := by
  rw [col_same_iff]
  simp

theorem col_unique_no_fixed (T : A →+ A) (base : A)
    (hh : ∀ z : A, T z = z → z = 0) : Function.Injective (Col T base) := by
  intro a b h
  exact sub_eq_zero.mp (hh _ ((col_same_iff _ _ _ _).mp h))

end Algebra

section Orbit
variable {L : Type*} [CompleteLattice L]
def OrbitCore (o : ℤ → L) : L := ⨅ n, o n

theorem core_bound (o : ℤ → L) (n : ℤ) : OrbitCore o ≤ o n := iInf_le _ _

theorem core_greatest (o : ℤ → L) (d : L) : d ≤ OrbitCore o ↔ ∀ n, d ≤ o n := by
  exact le_iInf_iff

theorem core_fixed (T : L ≃o L) (o : ℤ → L) (h : ∀ n, T (o n) = o (n+1)) :
    T (OrbitCore o) = OrbitCore o := by
  apply le_antisymm
  · apply le_iInf
    intro n
    have h1 := T.monotone (core_bound o (n-1))
    simpa [h] using h1
  · apply (T.symm.le_iff_le).mp
    simp only [OrderIso.symm_apply_apply]
    apply le_iInf
    intro n
    apply (T.le_iff_le).mp
    simpa only [OrderIso.apply_symm_apply, h] using core_bound o (n+1)

theorem core_at_zero (o : ℤ → L) : OrbitCore o ≤ o 0 := core_bound o 0

end Orbit

section Sharp
variable {K : Type*}
theorem simple_dependence (w : Option K → ℝ)
    (h : ∀ k, w (some k) - w none = 0) :
    ∀ i, w i = w none := by
  intro i
  cases i with
  | none => rfl
  | some k => exact sub_eq_zero.mp (h k)

theorem sharp_full_support (w : Option K → ℝ)
    (h : ∀ k, w (some k) - w none = 0) (vis : w none ≠ 0) :
    ∀ i, w i ≠ 0 := by
  intro i
  rwa [simple_dependence w h i]

theorem midpoint_bound (a b x : ℝ) (hx : a ≤ x) (hy : x ≤ b) :
    |x - (a+b)/2| ≤ (b-a)/2 := by
  rw [abs_le]; constructor <;> linarith

theorem endpoints_force_radius (a b z r : ℝ) (h₁ : |a-z| ≤ r) (h₂ : |b-z| ≤ r) :
    b-a ≤ 2*r := by
  rw [abs_le] at h₁ h₂
  linarith [h₁.1,h₂.2]

end Sharp
section Delete
def Without (R : X → Y → Prop) (a : X) (b : Y) (x : X) (y : Y) : Prop :=
  R x y ∧ ¬ (x = a ∧ y = b)

theorem delete_left_iff (R : X → Y → Prop) (q : Y → J) (a : X) (b : Y)
    (hab : R a b) :
    (∀ x j, Hit (Without R a b) q x j ↔ Hit R q x j) ↔
    ∃ y, R a y ∧ q y = q b ∧ y ≠ b := by
  constructor
  · intro h
    obtain ⟨y,⟨hy,hd⟩,hq⟩ := (h a (q b)).mpr ⟨b,hab,rfl⟩
    exact ⟨y,hy,hq,fun he => hd ⟨rfl,he⟩⟩
  · rintro ⟨y0,h0,hq,hn⟩ x j
    constructor
    · rintro ⟨y,hy,hj⟩
      exact ⟨y,hy.1,hj⟩
    · rintro ⟨y,hy,rfl⟩
      by_cases hxy : x = a ∧ y = b
      · rcases hxy with ⟨rfl,rfl⟩
        exact ⟨y0,⟨h0,fun h => hn h.2⟩,hq⟩
      · exact ⟨y,⟨hy,hxy⟩,rfl⟩

theorem inclusion_with_missing (R S : X → Y → Prop)
    (hs : ∀ x y, S x y → R x y) {a : X} {b : Y} (hn : ¬ S a b) :
    ∀ x y, S x y → Without R a b x y := by
  intro x y h
  refine ⟨hs _ _ h, ?_⟩
  rintro ⟨rfl,rfl⟩
  exact hn h

theorem hit_mono (R S : X → Y → Prop) (q : Y → J)
    (h : ∀ x y, R x y → S x y) {x : X} {j : J} :
    Hit R q x j → Hit S q x j := by
  rintro ⟨y,hy,he⟩
  exact ⟨y,h _ _ hy,he⟩

end Delete

section BlockSwitch
variable {K : Type*}
def SwitchCol (T : K ≃ K) (mu a : K → ℝ) (y : K) : ℝ :=
  mu y - a y + a (T.symm y)

theorem switchcol_iff (T : K ≃ K) (mu a b : K → ℝ) :
    SwitchCol T mu a = SwitchCol T mu b ↔
    ∀ x, a (T x) - b (T x) = a x - b x := by
  constructor
  · intro h x
    have H := congrFun h (T x)
    simp only [SwitchCol, Equiv.symm_apply_apply] at H
    linarith
  · intro h
    funext y
    have H := h (T.symm y)
    simp only [Equiv.apply_symm_apply] at H
    dsimp [SwitchCol]
    linarith

theorem switch_bounds (mu a d : K → ℝ) :
    (∀ x, 0 ≤ a x + d x ∧ a x + d x ≤ mu x) ↔
    (∀ x, -a x ≤ d x ∧ d x ≤ mu x - a x) := by
  constructor <;> intro h x <;> specialize h x <;> constructor <;> linarith [h.1,h.2]

theorem switch_orbit_window (mu a d : K → ℝ) (T : K ≃ K)
    (h : ∀ x, d (T x) = d x) (w : ∀ x, -a x ≤ d x ∧ d x ≤ mu x - a x)
    (n : ℕ) (x : K) :
    -a (T^[n] x) ≤ d x ∧ d x ≤ mu (T^[n] x) - a (T^[n] x) := by
  have hh : ∀ k : ℕ, d (T^[k] x) = d x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', h, ih]
  simpa only [hh n] using w (T^[n] x)

theorem block_centre_indistinguishable {m : Type*}
    (L : m → (K → ℝ) →ₗ[ℝ] ℝ) (f v : K → ℝ) (hv : ∀ k, L k v = 0) :
    ∀ k, L k (f+v) = L k (f-v) := by
  intro k
  simp [hv]

end BlockSwitch

end WitnessInterfaces
