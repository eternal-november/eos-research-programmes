import Mathlib
open Set Polynomial
namespace TypedArithmeticTower
section Order
structure Branch where
  f : ℝ → ℝ
  inc : Bool
def Good (D : Set ℝ) (b : Branch) : Prop :=
  MapsTo b.f D D ∧ (b.inc = true → StrictMonoOn b.f D) ∧
    (b.inc = false → StrictAntiOn b.f D)
def evalChain : List Branch → ℝ → ℝ
  | [], x => x
  | b :: bs, x => b.f (evalChain bs x)
def orient : List Branch → Bool
  | [] => true
  | b :: bs => if b.inc then orient bs else !orient bs

theorem chain_append (p q : List Branch) (x : ℝ) :
    evalChain (p ++ q) x = evalChain p (evalChain q x) := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [evalChain,ih]

theorem chain_maps (D : Set ℝ) (p : List Branch)
    (hg : ∀ b ∈ p, Good D b) : MapsTo (evalChain p) D D := by
  intro x hx
  induction p with
  | nil => exact hx
  | cons b bs ih =>
    exact (hg b (List.mem_cons_self ..)).1
      (ih (fun c hc => hg c (List.mem_cons_of_mem _ hc)))

theorem chain_oriented_order (D : Set ℝ) (p : List Branch)
    (hg : ∀ b ∈ p, Good D b) (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) (hlt : x < y) :
    if orient p then evalChain p x < evalChain p y
    else evalChain p y < evalChain p x := by
  induction p with
  | nil => exact hlt
  | cons b bs ih =>
    have hg' : ∀ c ∈ bs, Good D c := fun c hc => hg c (List.mem_cons_of_mem _ hc)
    have hbg := hg b (List.mem_cons_self ..)
    have hbs := ih hg'
    have hdx := chain_maps D bs hg' hx
    have hdy := chain_maps D bs hg' hy
    cases ho : orient bs <;> cases hb : b.inc
    · simp [orient,hb,ho,evalChain]
      simp [ho] at hbs
      exact hbg.2.2 hb hdy hdx hbs
    · simp [orient,hb,ho,evalChain]
      simp [ho] at hbs
      exact hbg.2.1 hb hdy hdx hbs
    · simp [orient,hb,ho,evalChain]
      simp [ho] at hbs
      exact hbg.2.2 hb hdx hdy hbs
    · simp [orient,hb,ho,evalChain]
      simp [ho] at hbs
      exact hbg.2.1 hb hdx hdy hbs

theorem first_different_order (D : Set ℝ) (p l r : List Branch) (a b : Branch) (t : ℝ)
    (ht : t ∈ D) (hp : ∀ c ∈ p, Good D c)
    (hl : ∀ c ∈ l, Good D c) (hr : ∀ c ∈ r, Good D c)
    (ha : Good D a) (hb : Good D b)
    (hsep : ∀ u ∈ D, ∀ v ∈ D, a.f u < b.f v) :
    if orient p then evalChain (p ++ a::l) t < evalChain (p ++ b::r) t
    else evalChain (p ++ b::r) t < evalChain (p ++ a::l) t := by
  simp only [chain_append,evalChain]
  exact chain_oriented_order D p hp _ _
    (ha.1 (chain_maps D l hl ht))
    (hb.1 (chain_maps D r hr ht))
    (hsep _ (chain_maps D l hl ht) _ (chain_maps D r hr ht))

theorem first_split {A : Type*} (u v : List A)
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ p a b l r, a ≠ b ∧ u = p ++ a::l ∧ v = p ++ b::r := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a l ih =>
    cases v with
    | nil => simp at hlen
    | cons b r =>
      by_cases hab : a=b
      · subst b
        have hh : l.length = r.length := by simpa using hlen
        have hnr : l ≠ r := by intro h; exact hne (by rw [h])
        obtain ⟨p,a',b',l',r',he,hl,hr⟩ := ih r hh hnr
        exact ⟨a::p,a',b',l',r',he,by simp [hl],by simp [hr]⟩
      · exact ⟨[],a,b,l,r,hab,rfl,rfl⟩

variable {A M : Type*}
def PrefixCertificate (T : Set M) (word : M → List A)
    (before : List A → A → A → Prop) (m : M) : Prop :=
  ∀ p a l, word m = p ++ a::l → ∀ b, before p b a →
    ∀ q ∈ T, ∀ r, word q ≠ p ++ b::r

theorem lower_prefix_certificate_iff (T : Set M) (word : M → List A)
    (before : List A → A → A → Prop) (value : List A → ℝ)
    (m : M) (hm : m ∈ T)
    (hlen : ∀ q ∈ T, (word q).length = (word m).length)
    (horder : ∀ p a b, a ≠ b → before p a b ∨ before p b a)
    (hval : ∀ m₁ ∈ T, ∀ m₂ ∈ T, ∀ p a b l r,
      word m₁ = p++a::l → word m₂ = p++b::r → before p a b →
      value (word m₁) < value (word m₂)) :
    PrefixCertificate T word before m ↔ ∀ q ∈ T, value (word m) ≤ value (word q) := by
  constructor
  · intro h q hq
    by_cases he : word m = word q
    · rw [he]
    · obtain ⟨p,a,b,l,r,hab,hl,hr⟩ :=
        first_split (word m) (word q) (hlen q hq).symm he
      rcases horder p a b hab with hbefore | hbefore
      · exact (hval m hm q hq p a b l r hl hr hbefore).le
      · exact False.elim (h p a l hl b hbefore q hq r hr)
  · intro h p a l hl b hb q hq r hr
    exact (not_lt_of_ge (h q hq)) (hval q hq m hm p b a r l hr hl hb)

end Order
section Forward
variable {A : Type*}
def forwardChain (f : ℕ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => f j (forwardChain f x j)
def InvTuple (n : ℕ) (D : ℕ → Set ℝ) (g : ℕ → A → ℝ → ℝ)
    (label : ℕ → A) (τ : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ j ≤ n, u j ∈ D j) ∧ u n = τ ∧
    ∀ j < n, u j = g j (label j) (u (j+1))
def ScalarTuple (n : ℕ) (D : ℕ → Set ℝ) (B : ℕ → A → Set ℝ)
    (f : ℕ → ℝ → ℝ) (label : ℕ → A) (τ x : ℝ) : Prop :=
  (∀ j ≤ n, forwardChain f x j ∈ D j) ∧ forwardChain f x n = τ ∧
    ∀ j < n, forwardChain f x j ∈ B j (label j)

theorem forward_coordinates_unique (f : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, u (j+1) = f j (u j)) :
    ∀ j ≤ n, u j = forwardChain f (u 0) j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [h j (by omega),forwardChain,ih (by omega)]

theorem inverse_tuple_to_scalar (n : ℕ) (D : ℕ → Set ℝ) (B : ℕ → A → Set ℝ)
    (f : ℕ → ℝ → ℝ) (g : ℕ → A → ℝ → ℝ)
    (label : ℕ → A) (τ : ℝ) (u : ℕ → ℝ)
    (hg : ∀ j a v, v ∈ D (j+1) → g j a v ∈ B j a)
    (hinv : ∀ j a v, v ∈ D (j+1) → f j (g j a v) = v)
    (hu : InvTuple n D g label τ u) :
    ScalarTuple n D B f label τ (u 0) ∧
      ∀ j ≤ n, u j = forwardChain f (u 0) j := by
  have hf : ∀ j < n, u (j+1) = f j (u j) := by
    intro j hj
    rw [hu.2.2 j hj]
    exact (hinv j (label j) _ (hu.1 _ (by omega))).symm
  have hh := forward_coordinates_unique f u n hf
  refine ⟨⟨?_,?_,?_⟩,hh⟩
  · intro j hj
    rw [← hh j hj]
    exact hu.1 j hj
  · rw [← hh n le_rfl]
    exact hu.2.1
  · intro j hj
    rw [← hh j hj.le,hu.2.2 j hj]
    exact hg j _ _ (hu.1 _ (by omega))

theorem scalar_to_inverse_tuple (n : ℕ) (D : ℕ → Set ℝ) (B : ℕ → A → Set ℝ)
    (f : ℕ → ℝ → ℝ) (g : ℕ → A → ℝ → ℝ)
    (label : ℕ → A) (τ x : ℝ)
    (hinv : ∀ j a v, v ∈ B j a → g j a (f j v) = v)
    (hs : ScalarTuple n D B f label τ x) :
    InvTuple n D g label τ (forwardChain f x) := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro j hj
  change forwardChain f x j = g j (label j) (f j (forwardChain f x j))
  exact (hinv j _ _ (hs.2.2 j hj)).symm

theorem exact_scalar_original_witness (n : ℕ) (D : ℕ → Set ℝ) (B : ℕ → A → Set ℝ)
    (f : ℕ → ℝ → ℝ) (g : ℕ → A → ℝ → ℝ)
    (label : ℕ → A) (τ x : ℝ)
    (hg : ∀ j a v, v ∈ D (j+1) → g j a v ∈ B j a)
    (hleft : ∀ j a v, v ∈ D (j+1) → f j (g j a v) = v)
    (hright : ∀ j a v, v ∈ B j a → g j a (f j v) = v) :
    ScalarTuple n D B f label τ x ↔
      ∃ u, InvTuple n D g label τ u ∧ u 0 = x := by
  constructor
  · intro hs
    exact ⟨forwardChain f x,scalar_to_inverse_tuple n D B f g label τ x hright hs,rfl⟩
  · rintro ⟨u,hu,h0⟩
    rw [← h0]
    exact (inverse_tuple_to_scalar n D B f g label τ u hg hleft hu).1

theorem inverse_tuple_unique_on_formed_coordinates (n : ℕ) (D : ℕ → Set ℝ)
    (B : ℕ → A → Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℕ → A → ℝ → ℝ)
    (label : ℕ → A) (τ : ℝ) (u v : ℕ → ℝ)
    (hg : ∀ j a q, q ∈ D (j+1) → g j a q ∈ B j a)
    (hleft : ∀ j a q, q ∈ D (j+1) → f j (g j a q) = q)
    (hu : InvTuple n D g label τ u) (hv : InvTuple n D g label τ v)
    (h0 : u 0 = v 0) : ∀ j ≤ n, u j = v j := by
  intro j hj
  rw [(inverse_tuple_to_scalar n D B f g label τ u hg hleft hu).2 j hj,
    (inverse_tuple_to_scalar n D B f g label τ v hg hleft hv).2 j hj,h0]
end Forward
section Quadratic
def dom : Set ℝ := Ioo (-2) 2
def quad (x : ℝ) := x^2-2
noncomputable def rootBranch (b : Bool) (x : ℝ) :=
  if b then Real.sqrt (x+2) else -Real.sqrt (x+2)
noncomputable def signedBranch (b : Bool) : Branch := ⟨rootBranch b,b⟩

theorem sqrt_domain (x : ℝ) (hx : x ∈ dom) :
    0 < Real.sqrt (x+2) ∧ Real.sqrt (x+2) < 2 := by
  change -2 < x ∧ x < 2 at hx
  have hx0 : 0 < x+2 := by linarith [hx.1]
  refine ⟨Real.sqrt_pos.mpr hx0,?_⟩
  have h := Real.sq_sqrt hx0.le
  by_contra hn
  push_neg at hn
  nlinarith [hx.2,Real.sqrt_nonneg (x+2)]

theorem root_branch_maps (b : Bool) : MapsTo (rootBranch b) dom dom := by
  intro x hx
  obtain ⟨h1,h2⟩ := sqrt_domain x hx
  change -2 < rootBranch b x ∧ rootBranch b x < 2
  cases b <;> simp [rootBranch] <;> constructor <;> linarith

theorem root_branch_good (b : Bool) : Good dom (signedBranch b) := by
  refine ⟨root_branch_maps b,?_,?_⟩
  · intro h
    change b = true at h
    subst b
    intro x hx y hy hxy
    change Real.sqrt (x+2) < Real.sqrt (y+2)
    exact Real.sqrt_lt_sqrt (by change -2 < x ∧ x < 2 at hx; linarith [hx.1]) (by linarith)
  · intro h
    change b = false at h
    subst b
    intro x hx y hy hxy
    change -Real.sqrt (y+2) < -Real.sqrt (x+2)
    exact neg_lt_neg (Real.sqrt_lt_sqrt
      (by change -2 < x ∧ x < 2 at hx; linarith [hx.1]) (by linarith))

theorem two_branch_separation (x y : ℝ) (hx : x ∈ dom) (hy : y ∈ dom) :
    rootBranch false x < rootBranch true y := by
  simp only [rootBranch,Bool.false_eq_true,if_false,if_true]
  linarith [(sqrt_domain x hx).1,(sqrt_domain y hy).1]

theorem quad_root_left (b : Bool) (x : ℝ) (hx : x ∈ dom) :
    quad (rootBranch b x) = x := by
  change -2 < x ∧ x < 2 at hx
  have h := Real.sq_sqrt (show 0 ≤ x+2 by linarith [hx.1])
  cases b <;> simp [quad,rootBranch,h]

theorem quad_root_right (b : Bool) (x : ℝ)
    (hx : if b then 0 < x else x < 0) :
    rootBranch b (quad x) = x := by
  have he : quad x + 2 = x^2 := by unfold quad; ring
  unfold rootBranch
  rw [he,Real.sqrt_sq_eq_abs]
  cases b
  · simp at hx
    simp [abs_of_neg hx]
  · simp at hx
    simp [abs_of_pos hx]
end Quadratic
section IntegerPolynomials
noncomputable def towerPoly : ℕ → ℤ[X]
  | 0 => X
  | n+1 => (towerPoly n)^2 - C 2

theorem tower_degree (n : ℕ) : (towerPoly n).natDegree = 2^n := by
  induction n with
  | zero => simp [towerPoly]
  | succ n ih =>
    rw [towerPoly,natDegree_sub_C,natDegree_pow,ih,pow_succ,mul_comm]

theorem tower_monic (n : ℕ) : (towerPoly n).Monic := by
  induction n with
  | zero => exact monic_X
  | succ n ih =>
    rw [towerPoly]
    apply (ih.pow 2).sub_of_left
    rw [degree_C (by norm_num),degree_eq_natDegree (pow_ne_zero 2 ih.ne_zero)]
    rw [natDegree_pow,tower_degree]
    exact WithBot.coe_lt_coe.mpr (by positivity)

theorem tower_reduce_mod_two (n : ℕ) :
    map (Int.castRingHom (ZMod 2)) (towerPoly n) = X^(2^n) := by
  induction n with
  | zero => simp [towerPoly]
  | succ n ih =>
    rw [towerPoly,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,ih]
    have h : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
    rw [h,C_0,sub_zero,← pow_mul,pow_succ]

theorem tower_nonlead_even (n k : ℕ) (hk : k < (towerPoly n).natDegree) :
    (2 : ℤ) ∣ (towerPoly n).coeff k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((towerPoly n).coeff k) 2).mp
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff k) (tower_reduce_mod_two n)
  change (map (Int.castRingHom (ZMod 2)) (towerPoly n)).coeff k =
    (X^(2^n) : (ZMod 2)[X]).coeff k at h
  rw [coeff_map,coeff_X_pow] at h
  rw [tower_degree] at hk
  simpa [Nat.ne_of_lt hk] using h

theorem tower_constant_one : (towerPoly 1).coeff 0 = -2 := by
  rw [coeff_zero_eq_eval_zero]
  norm_num [towerPoly]

theorem tower_eval_zero_after_two (n : ℕ) : (towerPoly (n+2)).eval 0 = 2 := by
  induction n with
  | zero => norm_num [towerPoly]
  | succ n ih =>
    have hn : n+1+2 = (n+2)+1 := by omega
    rw [hn,towerPoly,eval_sub,eval_pow,eval_C,ih]
    norm_num

theorem tower_constant_not_four (n : ℕ) (hn : 0<n) :
    ¬ (4 : ℤ) ∣ (towerPoly n).coeff 0 := by
  by_cases h : n=1
  · subst n
    rw [tower_constant_one]
    norm_num
  · have hh : n = (n-2)+2 := by omega
    have hc : (towerPoly n).coeff 0 = 2 := by
      conv_lhs => rw [hh,coeff_zero_eq_eval_zero,tower_eval_zero_after_two]
    rw [hc]
    norm_num

theorem tower_eisenstein (n : ℕ) (hn : 0<n) :
    (towerPoly n).IsEisensteinAt (Ideal.span ({2} : Set ℤ)) := by
  constructor
  · rw [(tower_monic n).leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro k hk
    rw [Ideal.mem_span_singleton]
    exact tower_nonlead_even n k hk
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num
    exact tower_constant_not_four n hn

theorem tower_irreducible_int (n : ℕ) (hn : 0<n) : Irreducible (towerPoly n) := by
  apply (tower_eisenstein n hn).irreducible
  · exact (Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr Int.prime_two
  · exact (tower_monic n).isPrimitive
  · rw [tower_degree]
    positivity

noncomputable def towerQ (n : ℕ) : ℚ[X] := map (algebraMap ℤ ℚ) (towerPoly n)

theorem tower_irreducible_rat (n : ℕ) (hn : 0<n) : Irreducible (towerQ n) :=
  ((tower_monic n).irreducible_iff_irreducible_map_fraction_map).mp
    (tower_irreducible_int n hn)

theorem towerQ_monic (n : ℕ) : (towerQ n).Monic := (tower_monic n).map _

theorem towerQ_degree (n : ℕ) : (towerQ n).natDegree = 2^n := by
  unfold towerQ
  rw [natDegree_map_eq_of_injective (by exact_mod_cast (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℚ)))),tower_degree]

end IntegerPolynomials
section RealRoots
noncomputable def towerR (n : ℕ) : ℝ[X] := map (algebraMap ℚ ℝ) (towerQ n)

theorem towerQ_step (n : ℕ) : towerQ (n+1)= (towerQ n)^2 - C 2 := by
  unfold towerQ
  rw [towerPoly,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C]
  norm_num

theorem towerR_step (n : ℕ) : towerR (n+1)= (towerR n)^2 - C 2 := by
  unfold towerR
  rw [towerQ_step,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C]
  norm_num

theorem towerR_zero : towerR 0 = X := by simp [towerR,towerQ,towerPoly]

theorem towerR_eval_step (n : ℕ) (x : ℝ) :
    (towerR (n+1)).eval x = quad ((towerR n).eval x) := by
  rw [towerR_step,eval_sub,eval_pow,eval_C]
  rfl

theorem towerR_eval_precomp (n : ℕ) (x : ℝ) :
    (towerR (n+1)).eval x = (towerR n).eval (quad x) := by
  induction n with
  | zero =>
    rw [towerR_eval_step,towerR_zero,eval_X,eval_X]
  | succ n ih =>
    rw [towerR_eval_step,ih,towerR_eval_step]

theorem towerQ_aeval_real (n : ℕ) (x : ℝ) :
    aeval x (towerQ n) = (towerR n).eval x := by
  rw [towerR,eval_map,aeval_def]

noncomputable def rootSet : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => (rootSet n).image (rootBranch false) ∪
           (rootSet n).image (rootBranch true)

theorem roots_in_dom (n : ℕ) : ∀ x ∈ rootSet n, x ∈ dom := by
  intro x
  induction n generalizing x with
  | zero =>
    intro hx
    have h : x=0 := by simpa [rootSet] using hx
    rw [h]
    norm_num [dom]
  | succ n ih =>
    intro hx
    rw [rootSet,Finset.mem_union] at hx
    rcases hx with h | h
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact root_branch_maps false (ih y hy)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact root_branch_maps true (ih y hy)

theorem roots_disjoint (n : ℕ) :
    Disjoint ((rootSet n).image (rootBranch false))
             ((rootSet n).image (rootBranch true)) := by
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp h₁
  obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp h₂
  exact (ne_of_lt (two_branch_separation x y (roots_in_dom n x hx) (roots_in_dom n y hy)))
    (hx'.trans hy'.symm)

theorem root_image_card (n : ℕ) (b : Bool) :
    ((rootSet n).image (rootBranch b)).card = (rootSet n).card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  change x ∈ rootSet n at hx
  change y ∈ rootSet n at hy
  have h := congrArg quad he
  rw [quad_root_left b x (roots_in_dom n x hx),
      quad_root_left b y (roots_in_dom n y hy)] at h
  exact h

theorem root_set_card (n : ℕ) : (rootSet n).card = 2^n := by
  induction n with
  | zero => simp [rootSet]
  | succ n ih =>
    rw [rootSet,Finset.card_union_of_disjoint (roots_disjoint n),root_image_card,root_image_card,ih,pow_succ]
    ring

theorem root_set_eval_zero (n : ℕ) : ∀ x ∈ rootSet n, (towerR n).eval x = 0 := by
  intro x
  induction n generalizing x with
  | zero =>
    intro hx
    have he : x=0 := by simpa [rootSet] using hx
    simp [towerR_zero,he]
  | succ n ih =>
    intro hx
    rw [rootSet,Finset.mem_union] at hx
    rcases hx with h | h
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      rw [towerR_eval_precomp,quad_root_left false y (roots_in_dom n y hy)]
      exact ih y hy
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      rw [towerR_eval_precomp,quad_root_left true y (roots_in_dom n y hy)]
      exact ih y hy

theorem selected_tower_minpoly (n : ℕ) (hn : 0<n) (x : ℝ)
    (hx : aeval x (towerQ n) = 0) :
    minpoly ℚ x = towerQ n := by
  have h := minpoly.eq_of_irreducible (tower_irreducible_rat n hn) hx
  simpa [(towerQ_monic n).leadingCoeff] using h.symm

end RealRoots
section Sparse
theorem sign_variations_lt_terms (p : ℝ[X]) (hp : p ≠ 0) :
    p.signVariations < p.support.card := by
  have hn : 0 < p.support.card := Finset.card_pos.mpr (support_nonempty.mpr hp)
  generalize hcard : p.support.card = n at *
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p.eraseLead=0
    · have hm : p = monomial p.natDegree p.leadingCoeff := by
        symm
        simpa [hz] using p.eraseLead_add_monomial_natDegree_leadingCoeff
      have hv : p.signVariations = 0 := by rw [hm,signVariations_monomial]
      rw [hv]
      exact hn
    · have hc := (card_support_eraseLead (f := p))
      rw [hcard] at hc
      have hlt : p.eraseLead.support.card < n := by omega
      have hpos : 0 < p.eraseLead.support.card :=
        Finset.card_pos.mpr (support_nonempty.mpr hz)
      have hh := ih _ hlt p.eraseLead hz rfl hpos
      have hv := signVariations_le_eraseLead_succ p
      omega

theorem positive_distinct_roots_terms (p : ℝ[X]) (hp : p ≠ 0) (s : Finset ℝ)
    (h : ∀ x ∈ s, 0 < x ∧ p.IsRoot x) :
    s.card+1 ≤ p.support.card := by
  have hs : s ⊆ (p.roots.filter (fun x => 0<x)).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Multiset.mem_filter,mem_roots hp]
    exact ⟨(h x hx).2,(h x hx).1⟩
  have h₁ := (Finset.card_le_card hs).trans (Multiset.toFinset_card_le _)
  rw [← Multiset.countP_eq_card_filter] at h₁
  have h₂ := roots_countP_pos_le_signVariations p
  have h₃ := sign_variations_lt_terms p hp
  omega

theorem rational_root_conjugate_propagation (n : ℕ) (hn : 0<n)
    (x : ℝ) (hx : aeval x (towerQ n) = 0)
    (p : ℚ[X]) (hp : aeval (x+3) p=0) :
    ∀ y ∈ rootSet n, aeval (y+3) p = 0 := by
  let q : ℚ[X] := p.comp (X+C 3)
  have hq : aeval x q=0 := by
    simp [q,aeval_comp,hp]
  have hd := minpoly.dvd ℚ x hq
  rw [selected_tower_minpoly n hn x hx] at hd
  obtain ⟨r,hr⟩ := hd
  intro y hy
  have he : aeval y (towerQ n)=0 := by
    rw [towerQ_aeval_real]
    exact root_set_eval_zero n y hy
  have hh : aeval y q=0 := by rw [hr,map_mul,he,zero_mul]
  simpa [q,aeval_comp] using hh

theorem exact_shifted_tower_sparse_bound (n : ℕ) (hn : 0<n)
    (x : ℝ) (hx : aeval x (towerQ n)=0)
    (p : ℚ[X]) (hp : p ≠ 0) (hr : aeval (x+3) p=0) :
    2^n+1 ≤ p.support.card := by
  let q := map (algebraMap ℚ ℝ) p
  have hq : q ≠ 0 := by
    unfold q
    exact Polynomial.map_ne_zero hp
  let Y := (rootSet n).image (fun y => y+3)
  have hcard : Y.card=2^n := by
    unfold Y
    rw [Finset.card_image_of_injective _ (fun a b hab => by linarith),root_set_card]
  have hroots : ∀ z ∈ Y, 0<z ∧ q.IsRoot z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have hh := roots_in_dom n y hy
    change -2 < y ∧ y < 2 at hh
    refine ⟨by linarith [hh.1],?_⟩
    change q.eval (y+3)=0
    unfold q
    rw [eval_map,← aeval_def]
    exact rational_root_conjugate_propagation n hn x hx p hr y hy
  have hh := positive_distinct_roots_terms q hq Y hroots
  rw [hcard] at hh
  change 2^n+1 ≤ (map (algebraMap ℚ ℝ) p).support.card at hh
  rw [support_map_of_injective p (RingHom.injective _)] at hh
  exact hh
end Sparse
section FormulaBoundary
open Filter
open scoped Topology

theorem local_polynomial_sign (p : ℚ[X]) (x : ℝ) (h : aeval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (aeval y p) = SignType.sign (aeval x p) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · have ho : IsOpen {y : ℝ | aeval y p < (0:ℝ)} :=
      isOpen_lt p.continuous_aeval continuous_const
    have he : ∀ᶠ y in 𝓝 x, aeval y p < (0:ℝ) := ho.mem_nhds hn
    exact he.mono (fun y hy => by rw [sign_neg hy,sign_neg hn])
  · have ho : IsOpen {y : ℝ | (0:ℝ) < aeval y p} :=
      isOpen_lt continuous_const p.continuous_aeval
    have he : ∀ᶠ y in 𝓝 x, (0:ℝ) < aeval y p := ho.mem_nhds hp
    exact he.mono (fun y hy => by rw [sign_pos hy,sign_pos hp])

variable {I : Type*} [Finite I]
noncomputable def signProfile (p : I → ℚ[X]) (x : ℝ) : I → SignType :=
  fun i => SignType.sign (aeval x (p i))
def SignDefinable (p : I → ℚ[X]) (Q : (I → SignType) → Prop) : Set ℝ :=
  {x | Q (signProfile p x)}

theorem finite_sign_profile_locally_constant (p : I → ℚ[X]) (x : ℝ)
    (h : ∀ i, p i ≠ 0 → aeval x (p i) ≠ 0) :
    ∀ᶠ y in 𝓝 x, signProfile p y = signProfile p x := by
  classical
  have he : ∀ i, ∀ᶠ y in 𝓝 x,
      SignType.sign (aeval y (p i)) = SignType.sign (aeval x (p i)) := by
    intro i
    by_cases hi : p i = 0
    · simp [hi]
    · exact local_polynomial_sign (p i) x (h i hi)
  have h' := Filter.eventually_all.mpr he
  exact h'.mono (fun y hy => funext hy)

theorem finite_sign_infimum_atom (p : I → ℚ[X]) (Q : (I → SignType) → Prop)
    (α : ℝ) (hclosure : α ∈ closure (SignDefinable p Q))
    (hlower : ∀ x ∈ SignDefinable p Q, α ≤ x) :
    ∃ i, p i ≠ 0 ∧ aeval α (p i) = 0 := by
  classical
  by_contra hn
  push_neg at hn
  have he := finite_sign_profile_locally_constant p α hn
  obtain ⟨δ,hδ,hsub⟩ :=
    Metric.mem_nhds_iff.mp (show {x | signProfile p x = signProfile p α} ∈ 𝓝 α from he)
  obtain ⟨y,hy,hyd⟩ := Metric.mem_closure_iff.mp hclosure δ hδ
  have hyball : y ∈ Metric.ball α δ := by simpa [Metric.mem_ball,dist_comm] using hyd
  have hProf := hsub hyball
  change signProfile p y = signProfile p α at hProf
  have hQ : Q (signProfile p α) := by
    change Q (signProfile p y) at hy
    rwa [hProf] at hy
  let z := α - δ/2
  have hz : z ∈ Metric.ball α δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |α - δ / 2 - α| < δ
    rw [show α - δ/2 - α = -(δ/2) by ring,abs_neg,abs_of_pos (by positivity : 0<δ/2)]
    linarith
  have hzp := hsub hz
  have hzS : z ∈ SignDefinable p Q := by
    change Q (signProfile p z)
    rw [show signProfile p z = signProfile p α from hzp]
    exact hQ
  have h := hlower z hzS
  change α ≤ α - δ/2 at h
  linarith

theorem exact_tower_infimum_formula_sparse_obstruction
    (n : ℕ) (hn : 0<n) (x : ℝ) (hx : aeval x (towerQ n)=0)
    (p : I → ℚ[X]) (Q : (I → SignType) → Prop)
    (hclosure : x+3 ∈ closure (SignDefinable p Q))
    (hlower : ∀ u ∈ SignDefinable p Q, x+3 ≤ u) :
    ∃ i, p i ≠ 0 ∧ 2^n+1 ≤ (p i).support.card := by
  obtain ⟨i,hi,hr⟩ := finite_sign_infimum_atom p Q (x+3) hclosure hlower
  exact ⟨i,hi,exact_shifted_tower_sparse_bound n hn x hx (p i) hi hr⟩
end FormulaBoundary
section OriginalWord
noncomputable def wordValue (w : List Bool) : ℝ :=
  evalChain (w.map signedBranch) 0
def WordEarlier (p : List Bool) (a b : Bool) : Prop :=
  if orient (p.map signedBranch) then a=false ∧ b=true
  else a=true ∧ b=false

theorem signed_chain_good (w : List Bool) : ∀ b ∈ w.map signedBranch, Good dom b := by
  intro b hb
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  exact root_branch_good c

theorem word_earlier_total (p : List Bool) (a b : Bool) (hne : a ≠ b) :
    WordEarlier p a b ∨ WordEarlier p b a := by
  cases a <;> cases b <;> cases h : orient (p.map signedBranch) <;>
    simp_all [WordEarlier]

theorem word_earlier_value (p : List Bool) (a b : Bool) (l r : List Bool)
    (h : WordEarlier p a b) :
    wordValue (p++a::l) < wordValue (p++b::r) := by
  have hzero : (0:ℝ) ∈ dom := by norm_num [dom]
  have hsep : ∀ u ∈ dom, ∀ v ∈ dom, (signedBranch false).f u < (signedBranch true).f v :=
    fun u hu v hv => two_branch_separation u v hu hv
  cases hor : orient (p.map signedBranch)
  · simp [WordEarlier,hor] at h
    obtain ⟨ha,hb⟩ := h
    subst a
    subst b
    have h' := first_different_order dom (p.map signedBranch) (r.map signedBranch)
      (l.map signedBranch) (signedBranch false) (signedBranch true) 0 hzero
      (signed_chain_good p) (signed_chain_good r) (signed_chain_good l)
      (root_branch_good false) (root_branch_good true) hsep
    simpa [wordValue,List.map_append,hor] using h'
  · simp [WordEarlier,hor] at h
    obtain ⟨ha,hb⟩ := h
    subst a
    subst b
    have h' := first_different_order dom (p.map signedBranch) (l.map signedBranch)
      (r.map signedBranch) (signedBranch false) (signedBranch true) 0 hzero
      (signed_chain_good p) (signed_chain_good l) (signed_chain_good r)
      (root_branch_good false) (root_branch_good true) hsep
    simpa [wordValue,List.map_append,hor] using h'

theorem word_value_is_actual_root (w : List Bool) : wordValue w ∈ rootSet w.length := by
  induction w with
  | nil => simp [wordValue,evalChain,rootSet]
  | cons b w ih =>
    change rootBranch b (wordValue w) ∈ rootSet (w.length+1)
    rw [rootSet,Finset.mem_union]
    cases b
    · exact Or.inl (Finset.mem_image.mpr ⟨wordValue w,ih,rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨wordValue w,ih,rfl⟩)

theorem word_value_polynomial_root (w : List Bool) :
    aeval (wordValue w) (towerQ w.length)=0 := by
  rw [towerQ_aeval_real]
  exact root_set_eval_zero w.length _ (word_value_is_actual_root w)

variable {M : Type*}
theorem exact_word_optimality_proof (T : Set M) (word : M → List Bool) (m : M)
    (hm : m∈T)
    (hlen : ∀ q∈T, (word q).length=(word m).length) :
    PrefixCertificate T word WordEarlier m ↔
      ∀ q∈T, wordValue (word m) ≤ wordValue (word q) := by
  apply lower_prefix_certificate_iff T word WordEarlier wordValue m hm hlen
  · exact word_earlier_total
  · intro m₁ _ m₂ _ p a b l r h₁ h₂ h
    rw [h₁,h₂]
    exact word_earlier_value p a b l r h

variable {I : Type*} [Finite I]
theorem same_original_optimum_arithmetic_interface_bound
    (T : Set M) (word : M → List Bool) (m : M) (hm : m∈T)
    (n : ℕ) (hn : 0<n) (hnm : (word m).length=n)
    (hlen : ∀ q∈T, (word q).length=n)
    (hproof : PrefixCertificate T word WordEarlier m)
    (p : I → ℚ[X]) (Q : (I → SignType) → Prop)
    (hclosure : wordValue (word m)+3 ∈ closure (SignDefinable p Q))
    (hlower : ∀ u∈SignDefinable p Q, wordValue (word m)+3 ≤ u) :
    (∀ q∈T, wordValue (word m)+3 ≤ wordValue (word q)+3) ∧
      ∃ i, p i ≠ 0 ∧ 2^n+1 ≤ (p i).support.card := by
  constructor
  · intro q hq
    have hh := (exact_word_optimality_proof T word m hm
      (fun q hq => (hlen q hq).trans hnm.symm)).mp hproof q hq
    linarith
  · apply exact_tower_infimum_formula_sparse_obstruction n hn
      (wordValue (word m)) _ p Q hclosure hlower
    rw [← hnm]
    exact word_value_polynomial_root (word m)
end OriginalWord
section CompatibleSyndromes
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
def LiveSyndrome (P S : Submodule K V) (b : V) : Set V :=
  {h | h ∈ P ∧ b-h ∈ S}

def syndromeTranslation (P S : Submodule K V) (b h₀ : V)
    (h₀live : h₀ ∈ LiveSyndrome P S b) :
    ↥(LiveSyndrome P S b) ≃ ↥(P⊓S) where
  toFun z := ⟨(z:V)-h₀,by
    apply Submodule.mem_inf.mpr
    refine ⟨P.sub_mem z.2.1 h₀live.1,?_⟩
    have h := S.sub_mem h₀live.2 z.2.2
    convert h using 1; abel⟩
  invFun z := ⟨h₀+(z:V),by
    change h₀+(z:V) ∈ P ∧ b-(h₀+(z:V)) ∈ S
    obtain ⟨hp,hs⟩ := Submodule.mem_inf.mp z.2
    refine ⟨P.add_mem h₀live.1 hp,?_⟩
    have h := S.sub_mem h₀live.2 hs
    convert h using 1; abel⟩
  left_inv z := by
    apply Subtype.ext
    change h₀+((z:V)-h₀)=z
    abel
  right_inv z := by
    apply Subtype.ext
    change h₀+(z:V)-h₀=z
    abel

theorem live_syndrome_card [Fintype K] [Fintype V]
    (P S : Submodule K V) (b h₀ : V) (h : h₀ ∈ LiveSyndrome P S b) :
    Nat.card ↥(LiveSyndrome P S b) =
      Fintype.card K ^ Module.finrank K ↥(P⊓S) := by
  classical
  letI : Fintype ↥(P⊓S) := Fintype.ofFinite _
  rw [Nat.card_congr (syndromeTranslation P S b h₀ h),Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

variable {L R C : Type*}
def SuffixFiber (pre : L → V) (suf : R → V) (b : V) (u : L) : Set R :=
  {v | pre u+suf v=b}

theorem live_suffix_fibre_iff (pre : L → V) (suf : R → V) (b : V) (u v : L)
    (h : (SuffixFiber pre suf b u).Nonempty) :
    SuffixFiber pre suf b u = SuffixFiber pre suf b v ↔ pre u=pre v := by
  constructor
  · intro hEq
    obtain ⟨w,hw⟩ := h
    have hw' : w∈SuffixFiber pre suf b v := by rwa [← hEq]
    exact add_right_cancel (hw.trans hw'.symm)
  · intro he
    ext w
    change pre u+suf w=b ↔ pre v+suf w=b
    rw [he]

theorem genuine_live_prefix_image (P S : Submodule K V) (b : V)
    (pre : L → V) (suf : R → V) (hp : Set.range pre = (P:Set V))
    (hs : Set.range suf = (S:Set V)) (h : V) :
    h ∈ LiveSyndrome P S b ↔ ∃ u : L, pre u=h ∧ (SuffixFiber pre suf b u).Nonempty := by
  constructor
  · intro hh
    have hh₁ : h∈Set.range pre := by rw [hp]; exact hh.1
    have hh₂ : b-h∈Set.range suf := by rw [hs]; exact hh.2
    obtain ⟨u,hu⟩ := hh₁
    obtain ⟨v,hv⟩ := hh₂
    refine ⟨u,hu,⟨v,?_⟩⟩
    change pre u+suf v=b
    rw [hu,hv]
    abel
  · rintro ⟨u,hu,⟨v,hv⟩⟩
    refine ⟨?_,?_⟩
    · change h ∈ (P:Set V)
      rw [← hp,← hu]; exact Set.mem_range_self u
    · change b-h ∈ (S:Set V)
      rw [← hs]
      refine ⟨v,?_⟩
      change pre u+suf v=b at hv
      rw [← hu,← hv]
      abel

theorem exact_live_syndrome_label_lower [Fintype C] [Fintype K] [Fintype V]
    (P S : Submodule K V) (b h₀ : V) (h₀live : h₀ ∈ LiveSyndrome P S b)
    (pre : L → V) (suf : R → V)
    (hp : Set.range pre = (P:Set V)) (hs : Set.range suf = (S:Set V))
    (code : L → C)
    (hcode : ∀ u v, code u=code v →
      SuffixFiber pre suf b u = SuffixFiber pre suf b v) :
    Fintype.card K ^ Module.finrank K ↥(P⊓S) ≤ Fintype.card C := by
  classical
  have hchoose : ∀ h : ↥(LiveSyndrome P S b), ∃ u : L,
      pre u=h.val ∧ (SuffixFiber pre suf b u).Nonempty :=
    fun h => (genuine_live_prefix_image P S b pre suf hp hs h).mp h.2
  choose rep hrep using hchoose
  have hinj : Function.Injective (fun h : ↥(LiveSyndrome P S b) => code (rep h)) := by
    intro h t heq
    apply Subtype.ext
    have hsame := (live_suffix_fibre_iff pre suf b (rep h) (rep t) (hrep h).2).mp
      (hcode _ _ heq)
    exact (hrep h).1.symm.trans (hsame.trans (hrep t).1)
  letI : Fintype ↥(LiveSyndrome P S b) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [← Nat.card_eq_fintype_card,live_syndrome_card P S b h₀ h₀live] at hcard
  exact hcard
end CompatibleSyndromes
section ActualGraph
open scoped BigOperators
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
def prefixSpan (h : ℕ → V) (j : ℕ) : Submodule K V :=
  Submodule.span K (h '' {k | k<j})
def suffixSpan (h : ℕ → V) (j n : ℕ) : Submodule K V :=
  Submodule.span K (h '' {k | j≤k ∧ k<n})
def partialSum (h : ℕ → V) (a : ℕ → K) (j : ℕ) : V :=
  ∑ k ∈ Finset.range j, a k • h k

theorem actual_prefix_sum_in_span (h : ℕ → V) (a : ℕ → K) (j : ℕ) :
    partialSum h a j ∈ prefixSpan (K:=K) h j := by
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨k,Finset.mem_range.mp hk,rfl⟩

theorem actual_word_cut_syndrome (h : ℕ → V) (a : ℕ → K) (n j : ℕ) (b : V)
    (hj : j≤n) (hb : partialSum h a n=b) :
    partialSum h a j ∈ LiveSyndrome (prefixSpan (K:=K) h j) (suffixSpan h j n) b := by
  refine ⟨actual_prefix_sum_in_span h a j,?_⟩
  have he := Finset.sum_Ico_eq_sub (fun k => a k • h k) hj
  change (∑ k ∈ Finset.Ico j n, a k • h k) = partialSum h a n - partialSum h a j at he
  rw [hb] at he
  rw [← he]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨k,Finset.mem_Ico.mp hk,rfl⟩

variable {G E : Type*}
def GraphRecord (start : Set G) (arc : ℕ → E → G → K → G → Prop)
    (pin : ℕ → K → Prop) (n : ℕ) (v : ℕ → G) (a : ℕ → K) (e : ℕ → E) : Prop :=
  v 0 ∈ start ∧ ∀ j<n, arc j (e j) (v j) (a j) (v (j+1)) ∧ pin j (a j)
def CutReach (start : Set G) (arc : ℕ → E → G → K → G → Prop)
    (pin : ℕ → K → Prop) (h : ℕ → V) (allowed : ℕ → Set V) :
    ℕ → G → V → Prop
  | 0, v, s => v ∈ start ∧ s=0 ∧ s ∈ allowed 0
  | j+1, v, s => s∈allowed (j+1) ∧
      ∃ u t a e, CutReach start arc pin h allowed j u t ∧
        arc j e u a v ∧ pin j a ∧ s=t+a•h j

theorem genuine_word_reaches_every_actual_cut
    (start : Set G) (arc : ℕ → E → G → K → G → Prop)
    (pin : ℕ → K → Prop) (h : ℕ → V) (n : ℕ) (b : V)
    (v : ℕ → G) (a : ℕ → K) (e : ℕ → E)
    (hw : GraphRecord start arc pin n v a e) (hb : partialSum h a n=b) :
    ∀ j≤n, CutReach start arc pin h
      (fun j => LiveSyndrome (prefixSpan (K:=K) h j) (suffixSpan h j n) b)
      j (v j) (partialSum h a j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hw.1,by simp [partialSum],?_⟩
    exact actual_word_cut_syndrome h a n 0 b (Nat.zero_le _) hb
  | succ j ih =>
    intro hj
    refine ⟨actual_word_cut_syndrome h a n (j+1) b hj hb,
      v j,partialSum h a j,a j,e j,ih (by omega),?_,?_,?_⟩
    · exact (hw.2 j (by omega)).1
    · exact (hw.2 j (by omega)).2
    · exact Finset.sum_range_succ (fun k => a k • h k) j

theorem cut_reach_reconstructs_actual_graph_record [Nonempty E]
    (start : Set G) (arc : ℕ → E → G → K → G → Prop)
    (pin : ℕ → K → Prop) (h : ℕ → V) (allowed : ℕ → Set V)
    (j : ℕ) (v : G) (s : V) (hr : CutReach start arc pin h allowed j v s) :
    ∃ vs : ℕ → G, ∃ as : ℕ → K, ∃ es : ℕ → E,
      GraphRecord start arc pin j vs as es ∧ vs j=v ∧ partialSum h as j=s := by
  classical
  induction j generalizing v s with
  | zero =>
    refine ⟨fun _ => v,fun _ => 0,fun _ => Classical.choice inferInstance,?_,rfl,?_⟩
    · exact ⟨hr.1,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    · simpa [partialSum] using hr.2.1.symm
  | succ j ih =>
    obtain ⟨_,u,t,a,e,hu,harc,hpin,hs⟩ := hr
    obtain ⟨vs,as,es,hg,hv,ht⟩ := ih u t hu
    let vs' := Function.update vs (j+1) v
    let as' := Function.update as j a
    let es' := Function.update es j e
    refine ⟨vs',as',es',?_,by simp [vs'],?_⟩
    · constructor
      · simpa [vs',show (0:ℕ) ≠ j+1 by omega] using hg.1
      · intro i hi
        by_cases heq : i=j
        · subst i
          simpa [vs',as',es',show j≠j+1 by omega,hv] using And.intro harc hpin
        · have hil : i<j := by omega
          simpa [vs',as',es',heq,show i≠j+1 by omega,
            show i+1≠j+1 by omega] using hg.2 i hil
    · have hh : partialSum h as' j=partialSum h as j := by
        unfold partialSum
        apply Finset.sum_congr rfl
        intro k hk
        simp [as',show k≠j by have := Finset.mem_range.mp hk; omega]
      unfold partialSum
      rw [Finset.sum_range_succ]
      change partialSum h as' j + as' j • h j = s
      rw [hh,ht,show as' j=a by simp [as'],hs]

theorem exact_graph_arithmetic_cut_proof [Nonempty E]
    (start final : Set G) (arc : ℕ → E → G → K → G → Prop)
    (pin : ℕ → K → Prop) (h : ℕ → V) (n : ℕ) (b : V) :
    (∃ v∈final, CutReach start arc pin h
        (fun j => LiveSyndrome (prefixSpan (K:=K) h j) (suffixSpan h j n) b) n v b)
    ↔ (∃ vs : ℕ → G, ∃ as : ℕ → K, ∃ es : ℕ → E,
         GraphRecord start arc pin n vs as es ∧ vs n∈final ∧ partialSum h as n=b) := by
  constructor
  · rintro ⟨v,hv,hr⟩
    obtain ⟨vs,as,es,hg,he,hb⟩ :=
      cut_reach_reconstructs_actual_graph_record start arc pin h _ n v b hr
    exact ⟨vs,as,es,hg,he.symm ▸ hv,hb⟩
  · rintro ⟨vs,as,es,hg,hv,hb⟩
    refine ⟨vs n,hv,?_⟩
    have hh := genuine_word_reaches_every_actual_cut start arc pin h n b vs as es hg hb n le_rfl
    rwa [hb] at hh
end ActualGraph

end TypedArithmeticTower
