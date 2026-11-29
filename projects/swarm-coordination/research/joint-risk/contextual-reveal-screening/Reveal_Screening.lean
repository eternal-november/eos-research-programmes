import Mathlib

namespace RevealScreen
variable {T F Y : Type*}
abbrev Law (T F : Type*) := T → F → ℚ

def Commutes (q : Law T F) (kernel : T → F → Y → ℚ) (clean : T → Y → ℚ) : Prop :=
  ∀ t f y, q t f * kernel t f y = q t f * clean t y

theorem commutes_iff {q : Law T F} {kernel : T → F → Y → ℚ} {clean : T → Y → ℚ} :
    Commutes q kernel clean ↔ ∀ t f y, q t f ≠ 0 → kernel t f y = clean t y := by
  constructor
  · intro h t f y pos
    exact mul_left_cancel₀ pos (h t f y)
  · intro h t f y
    by_cases z : q t f = 0
    · simp [z]
    · rw [h t f y z]

def possible (U : Set (Law T F)) (t : T) (f : F) : Prop :=
  ∃ q ∈ U, 0 < q t f

def HalfClosed (U : Set (Law T F)) : Prop :=
  ∀ q r, q ∈ U → r ∈ U → (fun t f => (q t f + r t f) / 2) ∈ U

/-- On a convex family of old laws, every possible pair with the same
retained prefix co-occurs positively in some single lawful old law.
A common early-emission row, chosen without the old sealed value, can
reproduce the whole joint law iff the source kernel agrees there. -/
theorem robust_screen (U : Set (Law T F)) (kernel : T → F → Y → ℚ)
    (nonneg : ∀ q ∈ U, ∀ t f, 0 ≤ q t f)
    (mid : HalfClosed U) (fallback : T → Y → ℚ) :
    (∀ q ∈ U, ∃ clean, Commutes q kernel clean) ↔
    (∀ t f g, possible U t f → possible U t g → kernel t f = kernel t g) := by
  constructor
  · intro each t f g hf hg
    obtain ⟨q,hq,hqf⟩ := hf
    obtain ⟨r,hr,hrg⟩ := hg
    let m : Law T F := fun t f => (q t f + r t f)/2
    have hm : m ∈ U := mid q r hq hr
    have hmf : 0 < m t f := by
      dsimp [m]
      linarith [nonneg r hr t f]
    have hmg : 0 < m t g := by
      dsimp [m]
      linarith [nonneg q hq t g]
    obtain ⟨c,hc⟩ := each m hm
    funext y
    exact ((commutes_iff.mp hc) t f y hmf.ne').trans ((commutes_iff.mp hc) t g y hmg.ne').symm
  · intro same q hq
    classical
    let c : T → Y → ℚ := fun t =>
      if h : ∃ f, possible U t f then kernel t h.choose else fallback t
    refine ⟨c,commutes_iff.mpr ?_⟩
    intro t f y qf
    have pf : possible U t f := ⟨q,hq,lt_of_le_of_ne (nonneg q hq t f) (Ne.symm qf)⟩
    have h : ∃ g, possible U t g := ⟨f,pf⟩
    have e := congrFun (same t f h.choose pf h.choose_spec) y
    simpa only [c,dite_eq_left h] using e

end RevealScreen

namespace RevealQuotient

/-- The mixed block agrees with the product of its mixed marginal rows
exactly when its rectangular cross defect vanishes (for interior weight). -/
theorem two_product_defect (p p' s s' a : ℚ) :
    a*(p*s)+(1-a)*(p'*s') - (a*p+(1-a)*p')*(a*s+(1-a)*s') =
        a*(1-a)*(p-p')*(s-s') := by ring

theorem midpoint_no_cross {p p' s s' : ℚ}
    (h : (p*s+p'*s')/2 = ((p+p')/2)*((s+s')/2)) :
    p=p' ∨ s=s' := by
  have defect : (p-p')*(s-s')=0 := by
    calc
      (p-p')*(s-s') = 4*((p*s+p'*s')/2 - ((p+p')/2)*((s+s')/2)) := by ring
      _ = 0 := by rw [h,sub_self,mul_zero]
  rcases mul_eq_zero.mp defect with hp | hs
  · exact Or.inl (sub_eq_zero.mp hp)
  · exact Or.inr (sub_eq_zero.mp hs)

theorem same_axis {I A B : Type*} (a : I → A) (b : I → B)
    (pair : ∀ i j, a i=a j ∨ b i=b j) :
    (∀ i j, a i=a j) ∨ (∀ i j, b i=b j) := by
  classical
  by_cases h : ∀ i j, a i=a j
  · exact Or.inl h
  · push Not at h
    obtain ⟨i,j,diff⟩ := h
    have base : b i=b j := (pair i j).resolve_left diff
    have anchor (k : I) : b i=b k := by
      rcases pair i k with hik | hib
      · have hjk : a j ≠ a k := fun e => diff (hik.trans e.symm)
        exact base.trans ((pair j k).resolve_left hjk)
      · exact hib
    exact Or.inr (fun k l => (anchor k).symm.trans (anchor l))

end RevealQuotient
