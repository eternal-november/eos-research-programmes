import Mathlib
namespace NativeArithmeticJoin

section Equations
variable {P H E : Type*} [Group P] [Group H]
variable (u v : E → P →* H)

def Exact (g : P) : Prop := ∀ e, u e g = v e g
def Shifted (b : E → H) (p : P) : Prop := ∀ e, b e * u e p = v e p

theorem exact_one : Exact u v (1 : P) := by intro e; simp

theorem exact_mul {g h : P} (a : Exact u v g) (b : Exact u v h) :
    Exact u v (g * h) := by
  intro e
  simp only [map_mul, a e, b e]

theorem exact_inv {g : P} (a : Exact u v g) : Exact u v g⁻¹ := by
  intro e
  simp only [map_inv, a e]

def exactSubgroup : Subgroup P where
  carrier := {g | Exact u v g}
  one_mem' := exact_one u v
  mul_mem' := exact_mul u v
  inv_mem' := exact_inv u v

theorem offset_of_point (p : P) :
    Shifted u v (fun e => v e p * (u e p)⁻¹) p := by
  intro e
  group

theorem offset_unique {b : E → H} {p : P} (h : Shifted u v b p) (e : E) :
    b e = v e p * (u e p)⁻¹ := by
  rw [← h e]
  group

theorem shift_by_exact {b : E → H} {p g : P}
    (a : Shifted u v b p) (c : Exact u v g) : Shifted u v b (p * g) := by
  intro e
  simp only [map_mul]
  rw [← mul_assoc, a e, c e]

theorem quotient_exact {b : E → H} {p q : P}
    (a : Shifted u v b p) (c : Shifted u v b q) : Exact u v (p⁻¹ * q) := by
  intro e
  simp only [map_mul, map_inv]
  rw [← a e, ← c e]
  group

theorem shifted_translate_iff {b : E → H} {p g : P} (a : Shifted u v b p) :
    Shifted u v b (p * g) ↔ Exact u v g := by
  constructor
  · intro h
    have k := quotient_exact u v a h
    simpa using k
  · exact shift_by_exact u v a

theorem shifted_ratio_iff {b : E → H} {p q : P} (a : Shifted u v b p) :
    Shifted u v b q ↔ Exact u v (p⁻¹ * q) := by
  constructor
  · exact quotient_exact u v a
  · intro h
    have k := shift_by_exact u v a h
    simpa using k

theorem unique_native_division {p q : P} :
    ∃! g : P, p * g = q := by
  refine ⟨p⁻¹ * q, by group, ?_⟩
  intro g h
  rw [← h]
  group

noncomputable def fibreEquiv {b : E → H} {p : P} (a : Shifted u v b p) :
    {g : P // Exact u v g} ≃ {q : P // Shifted u v b q} where
  toFun g := ⟨p * g.1, shift_by_exact u v a g.2⟩
  invFun q := ⟨p⁻¹ * q.1, quotient_exact u v a q.2⟩
  left_inv g := Subtype.ext (by simp)
  right_inv q := Subtype.ext (by simp)

theorem fibreEquiv_actual {b : E → H} {p : P} (a : Shifted u v b p)
    (g : {g : P // Exact u v g}) :
    (fibreEquiv u v a g).1 = p * g.1 := rfl

theorem differently_pinned_fibres_disjoint {b c : E → H} {p : P}
    (hp : Shifted u v b p) (hq : Shifted u v c p) : b = c := by
  funext e
  rw [offset_unique u v hp e, offset_unique u v hq e]

theorem rational_fixed_offset (σ : P ≃* P) (τ : H ≃* H)
    (commU : ∀ e p, τ (u e p) = u e (σ p))
    (commV : ∀ e p, τ (v e p) = v e (σ p))
    (p : P) (h : Exact u v (p⁻¹ * σ p)) (e : E) :
    τ (v e p * (u e p)⁻¹) = v e p * (u e p)⁻¹ := by
  have he := h e
  simp only [map_mul, map_inv] at he
  simp only [map_mul, map_inv, commV, commU]
  have he' : v e (σ p) = v e p * (u e p)⁻¹ * u e (σ p) := by
    rw [mul_assoc, he]
    group
  rw [he']
  group

theorem rational_change_from_equal_coboundaries (σ : P ≃* P) {p q : P}
    (h : p⁻¹ * σ p = q⁻¹ * σ q) : σ (q * p⁻¹) = q * p⁻¹ := by
  have h' : σ q = q * p⁻¹ * σ p := by
    rw [mul_assoc, h]
    group
  rw [map_mul, map_inv, h']
  group

theorem cocycle_identity (σ τ : P ≃* P) (p : P) :
    (p⁻¹ * σ p) * σ (p⁻¹ * τ p) = p⁻¹ * σ (τ p) := by
  simp only [map_mul, map_inv]
  group

theorem cocycle_base_change (σ : P ≃* P) (p g : P) :
    (p * g)⁻¹ * σ (p * g) = g⁻¹ * (p⁻¹ * σ p) * σ g := by
  simp only [mul_inv_rev, map_mul]
  group

theorem marked_ratio {L : Type*} [Group L] (ρ : P →* L) {p q : P}
    (h : ρ p = ρ q) : ρ (p⁻¹ * q) = 1 := by
  simp [h]

theorem marked_translate_iff {L : Type*} [Group L] (ρ : P →* L) {p g : P} :
    ρ (p * g) = ρ p ↔ ρ g = 1 := by
  rw [map_mul]
  constructor
  · intro h
    apply mul_left_cancel (a := ρ p)
    simpa using h
  · intro h
    simp [h]

theorem pinned_translate_iff {L : Type*} [Group L] (ρ : P →* L)
    {b : E → H} {p g : P} (a : Shifted u v b p) :
    (Shifted u v b (p * g) ∧ ρ (p * g) = ρ p) ↔
      (Exact u v g ∧ ρ g = 1) := by
  rw [shifted_translate_iff u v a, marked_translate_iff]

theorem pinned_ratio_iff {L : Type*} [Group L] (ρ : P →* L)
    {b : E → H} {p q : P} (a : Shifted u v b p) :
    (Shifted u v b q ∧ ρ q = ρ p) ↔
      (Exact u v (p⁻¹ * q) ∧ ρ (p⁻¹ * q) = 1) := by
  have t := pinned_translate_iff u v ρ (g := p⁻¹ * q) a
  simpa using t

theorem many_marks_kernel {J : Type*} {L : J → Type*} [∀ j, Group (L j)]
    (ρ : ∀ j, P →* L j) (p g : P) :
    (∀ j, ρ j (p * g) = ρ j p) ↔ ∀ j, ρ j g = 1 := by
  simp only [marked_translate_iff]

end Equations

section LocalLifts
variable {P H J : Type*} [AddCommGroup P] [AddCommGroup H]
variable (A : P →+ H) (sat : AddSubgroup H)
variable {M : J → Type*} [∀ j, AddCommGroup (M j)]
variable (π : ∀ j, H →+ M j)

def Local (b : H) : Prop := ∀ j, π j b ∈ ((π j).comp A).range
def DefectFree : Prop := ∀ b ∈ sat, Local A π b → b ∈ A.range

theorem global_local {b : H} (h : b ∈ A.range) : Local A π b := by
  intro j
  rcases h with ⟨p,rfl⟩
  exact ⟨p,rfl⟩

theorem global_saturated {b : H} (hs : A.range ≤ sat) (h : b ∈ A.range) :
    b ∈ sat := hs h

theorem local_translation {b a : H} (g : a ∈ A.range) :
    Local A π (b + a) ↔ Local A π b := by
  constructor
  · intro h j
    have t := sub_mem (h j) (global_local A π g j)
    simpa only [map_add, add_sub_cancel_right] using t
  · intro h j
    simpa only [map_add] using add_mem (h j) (global_local A π g j)

theorem local_menu_common_kernel_iff :
    DefectFree A sat π ↔ ¬ ∃ b ∈ sat, Local A π b ∧ b ∉ A.range := by
  classical
  unfold DefectFree
  push_neg
  tauto

theorem local_menu_one_class_obstruction {b : H} (hs : b ∈ sat)
    (hl : Local A π b) (hn : b ∉ A.range) : ¬ DefectFree A sat π := by
  intro h
  exact hn (h b hs hl)

theorem saturation_alone_suffices (h : sat ≤ A.range) : DefectFree A sat π := by
  intro b hb _
  exact h hb

theorem adding_tests_preserves_detection {K : Type*} {N : K → Type*}
    [∀ k, AddCommGroup (N k)] (q : ∀ k, H →+ N k)
    (h : DefectFree A sat π) (recover : ∀ b, Local A q b → Local A π b) :
    DefectFree A sat q := by
  intro b hb hq
  exact h b hb (recover b hq)

theorem local_pairwise_add {b c : H} (hb : Local A π b) (hc : Local A π c) :
    Local A π (b + c) := by
  intro j
  simpa only [map_add] using add_mem (hb j) (hc j)

theorem local_sub {b c : H} (hb : Local A π b) (hc : Local A π c) :
    Local A π (b - c) := by
  intro j
  simpa only [map_sub] using sub_mem (hb j) (hc j)

theorem prime_family_iff {I : Type*} (b : I → H) :
    (∃ a : I → P, ∀ i, A (a i) = b i) ↔ ∀ i, b i ∈ A.range := by
  constructor
  · rintro ⟨a,h⟩ i
    exact ⟨a i,h i⟩
  · intro h
    choose a ha using h
    exact ⟨a,ha⟩

theorem prime_family_finite_support {I : Type*} (b : I → H)
    (h : ∀ i, b i ∈ A.range) (hf : (Function.support b).Finite) :
    ∃ a : I → P, (Function.support a).Finite ∧ ∀ i, A (a i) = b i := by
  classical
  choose a ha using h
  refine ⟨fun i => if b i = 0 then 0 else a i, hf.subset ?_, ?_⟩
  · intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hb
    simp [hb] at hi
  · intro i
    by_cases hb : b i = 0 <;> simp [hb, ha i]

theorem primewise_detection {I : Type*} (b : I → H)
    (hs : ∀ i, b i ∈ sat) (hl : ∀ i, Local A π (b i)) (h : DefectFree A sat π) :
    ∃ a : I → P, ∀ i, A (a i) = b i := by
  rw [prime_family_iff]
  exact fun i => h _ (hs i) (hl i)

theorem family_one_missing_prime {I : Type*} (b : I → H) (i : I)
    (h : b i ∉ A.range) : ¬ ∃ a : I → P, ∀ j, A (a j) = b j := by
  rw [prime_family_iff]
  intro h'
  exact h (h' i)


def restrictedLattice : AddSubgroup sat := A.range.comap sat.subtype

def projectedDefect (j : J) :
    sat ⧸ restrictedLattice A sat →+ M j ⧸ ((π j).comp A).range :=
  QuotientAddGroup.map (restrictedLattice A sat) (((π j).comp A).range)
    ((π j).comp sat.subtype) (by
      intro b hb
      change (b : H) ∈ A.range at hb
      exact global_local A π hb j)

theorem quotient_zero_iff (b : sat) :
    (↑b : sat ⧸ restrictedLattice A sat) = 0 ↔ (b : H) ∈ A.range := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

theorem projection_class_zero_iff (b : sat) (j : J) :
    projectedDefect A sat π j (↑b) = 0 ↔ π j b.1 ∈ ((π j).comp A).range := by
  unfold projectedDefect
  rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff]
  rfl

def menuDefect : AddSubgroup (sat ⧸ restrictedLattice A sat) :=
  ⨅ j, (projectedDefect A sat π j).ker

theorem menu_defect_membership (b : sat) :
    (↑b : sat ⧸ restrictedLattice A sat) ∈ menuDefect A sat π ↔ Local A π b.1 := by
  rw [menuDefect,AddSubgroup.mem_iInf]
  simp only [AddMonoidHom.mem_ker,projection_class_zero_iff,Local]

theorem actual_common_kernel_iff :
    menuDefect A sat π = ⊥ ↔ DefectFree A sat π := by
  constructor
  · intro h b hb hl
    let c : sat := ⟨b,hb⟩
    have hm : (↑c : sat ⧸ restrictedLattice A sat) ∈ menuDefect A sat π :=
      (menu_defect_membership A sat π c).mpr hl
    rw [h,AddSubgroup.mem_bot] at hm
    exact (quotient_zero_iff A sat c).mp hm
  · intro h
    ext x
    refine QuotientAddGroup.induction_on x ?_
    intro c
    rw [menu_defect_membership,AddSubgroup.mem_bot,quotient_zero_iff]
    exact ⟨h c.1 c.2, global_local A π⟩

theorem every_nonzero_class_is_a_local_obstruction
    (c : sat ⧸ restrictedLattice A sat)
    (hc : c ∈ menuDefect A sat π) (hn : c ≠ 0) :
    ∃ b : sat, (↑b : sat ⧸ restrictedLattice A sat) = c ∧
      Local A π b.1 ∧ b.1 ∉ A.range := by
  rcases QuotientAddGroup.mk_surjective c with ⟨b,rfl⟩
  refine ⟨b,rfl,(menu_defect_membership A sat π b).mp hc,?_⟩
  intro h
  exact hn ((quotient_zero_iff A sat b).mpr h)

end LocalLifts

section Arithmetic

theorem no_rational_square_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have hreal : (q : ℝ) ^ 2 = 2 := by exact_mod_cast h
  by_cases hp : 0 ≤ q
  · have hr : 0 ≤ (q : ℝ) := by exact_mod_cast hp
    have he := Real.sqrt_sq hr
    rw [hreal] at he
    exact irrational_sqrt_two.ne_rat q he
  · have hr : 0 ≤ ((-q : ℚ) : ℝ) := by exact_mod_cast (by linarith : 0 ≤ -q)
    have he := Real.sqrt_sq hr
    have hsq : ((-q : ℚ) : ℝ) ^ 2 = 2 := by push_cast; nlinarith
    rw [hsq] at he
    exact irrational_sqrt_two.ne_rat (-q) he

theorem irrational_mark_join : ¬ ∃ x y : ℚ, x * y = 2 ∧ x = y := by
  rintro ⟨x,y,h,rfl⟩
  exact no_rational_square_two x (by simpa [pow_two] using h)

theorem real_mark_join : ∃ x y : ℝ, x * y = 2 ∧ x = y := by
  refine ⟨Real.sqrt 2,Real.sqrt 2,?_ ,rfl⟩
  simpa only [pow_two] using Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))

theorem local_mark_first : ∃ x y : ℚ, x * y = 2 := ⟨2,1,by norm_num⟩
theorem local_mark_second : ∃ x y : ℚ, x = y ∧ x ≠ 0 := ⟨1,1,rfl,by norm_num⟩

theorem cycle_edge_involution (x : ℚ) (h : x ≠ 0) : 2 / (2 / x) = x := by
  field_simp

theorem cycle_edge_no_fixed_rational (x : ℚ) (h : x ≠ 0) : 2 / x ≠ x := by
  intro he
  have hmul := (div_eq_iff h).mp he
  exact no_rational_square_two x (by nlinarith)

theorem cycle_edge_real_fixed : ∃ x : ℝ, x ≠ 0 ∧ 2 / x = x := by
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  refine ⟨s,hne,(div_eq_iff hne).mpr ?_⟩
  nlinarith

theorem tree_geom_surj_not_rational : ¬ ∃ x y : ℚ,
    x ≠ 0 ∧ y ≠ 0 ∧ x ^ 2 = 2 * y ^ 2 := by
  rintro ⟨x,y,_,hy,h⟩
  apply no_rational_square_two (x / y)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
  exact h

theorem tree_geom_compatible : ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x ^ 2 = 2 * y ^ 2 := by
  have hr := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  refine ⟨Real.sqrt 2,1, ?_, by norm_num,by simpa using hr⟩
  intro hz
  rw [hz] at hr
  norm_num at hr

theorem prime_cycle_telescoping (z u : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, z i - z (i+1) = u i) :
    z 0 - z n = ∑ i ∈ Finset.range n, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    linarith

theorem prime_cycle_necessary (z u : ℕ → ℤ) (n : ℕ) (d : ℤ)
    (h : ∀ i < n, z i - z (i+1) = u i)
    (hLast : z n + (d-1)*z 0 = u n) :
    d ∣ ∑ i ∈ Finset.range (n+1), u i := by
  refine ⟨z 0,?_⟩
  rw [Finset.sum_range_succ,← prime_cycle_telescoping z u n h]
  nlinarith

theorem prime_cycle_sufficient (u : ℕ → ℤ) (n : ℕ) (d : ℤ)
    (h : d ∣ ∑ i ∈ Finset.range (n+1), u i) :
    ∃ z : ℕ → ℤ, (∀ i < n, z i - z (i+1) = u i) ∧
      z n + (d-1)*z 0 = u n := by
  rcases h with ⟨x,hx⟩
  refine ⟨fun i => x - ∑ j ∈ Finset.range i, u j,?_,?_⟩
  · intro i _
    dsimp only
    rw [Finset.sum_range_succ]
    ring
  · simp
    rw [Finset.sum_range_succ] at hx
    nlinarith

theorem prime_cycle_exact (u : ℕ → ℤ) (n : ℕ) (d : ℤ) :
    (∃ z : ℕ → ℤ, (∀ i < n, z i - z (i+1) = u i) ∧
      z n + (d-1)*z 0 = u n) ↔ d ∣ ∑ i ∈ Finset.range (n+1), u i :=
  ⟨fun ⟨z,h,hLast⟩ => prime_cycle_necessary z u n d h hLast,
   prime_cycle_sufficient u n d⟩

theorem prime_cycle_omit_last (u : ℕ → ℤ) (n : ℕ) :
    ∃ z : ℕ → ℤ, ∀ i < n, z i - z (i+1) = u i := by
  refine ⟨fun i => - ∑ j ∈ Finset.range i,u j,?_⟩
  intro i _
  dsimp only
  rw [Finset.sum_range_succ]
  ring

theorem prime_cycle_omit_other (u : ℕ → ℤ) (n r : ℕ) (hr : r < n) (d : ℤ) :
    ∃ z : ℕ → ℤ, (∀ i < n, i ≠ r → z i - z (i+1) = u i) ∧
      z n + (d-1)*z 0 = u n := by
  let S : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i,u j
  let z : ℕ → ℤ := fun i =>
    if i ≤ r then -(S i) else u n + S n - S i
  refine ⟨z,?_,?_⟩
  · intro i hi hne
    have hsum : S (i+1) = S i + u i := by unfold S; exact Finset.sum_range_succ _ _
    by_cases hle : i < r
    · have h1 : i ≤ r := by omega
      have h2 : i+1 ≤ r := by omega
      simp only [z, if_pos h1, if_pos h2]
      rw [hsum]
      ring
    · have h1 : ¬ i ≤ r := by omega
      have h2 : ¬ i+1 ≤ r := by omega
      simp only [z, if_neg h1, if_neg h2]
      rw [hsum]
      ring
  · have h1 : ¬ n ≤ r := by omega
    have h2 : 0 ≤ r := Nat.zero_le _
    simp [z, h1, h2, S]

theorem continuous_objective_no_exact_rational (x : ℚ) : 0 < (x ^ 2 - 2) ^ 2 := by
  apply sq_pos_of_ne_zero
  intro h
  exact no_rational_square_two x (by linarith)

theorem continuous_objective_real_zero : ∃ x : ℝ, (x ^ 2 - 2)^2 = 0 := by
  refine ⟨Real.sqrt 2,?_⟩
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  norm_num

end Arithmetic
end NativeArithmeticJoin
