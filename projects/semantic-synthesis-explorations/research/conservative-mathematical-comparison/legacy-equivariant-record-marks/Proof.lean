import Mathlib
set_option linter.unusedSectionVars false
namespace RelativeRecordMarks
open Equiv

section FixedRecords
variable {G : Type*} [Group G]
variable {B P E F : Type*}
variable [MulAction G B] [MulAction G P] [MulAction G E] [MulAction G F]

def equivariant (d : E → B) : Prop := ∀ (g : G) (e : E), d (g • e) = g • d e

abbrev FixedFibre (K : Subgroup G) (d : E → B) (b : B) :=
  {e : E // d e = b ∧ ∀ g : K, (g : G) • e = e}

noncomputable def mark (K : Subgroup G) (d : E → B) (b : B) : ℕ :=
  Nat.card (FixedFibre K d b)

theorem fixed_fibre_scope (K : Subgroup G) (d : E → B) (hd : equivariant (G := G) d)
    (b : B) (e : FixedFibre K d b) (g : K) : (g : G) • b = b := by
  have a := hd (g : G) e.1
  rw [e.2.2 g, e.2.1] at a
  exact a.symm

noncomputable def fixedExportEquiv (K : Subgroup G) (d : E → B) (p : B → P) (a : P) :
    FixedFibre K (p ∘ d) a ≃ (Σ b : {b : B // p b = a}, FixedFibre K d b.1) where
  toFun e := ⟨⟨d e.1, e.2.1⟩, ⟨e.1, rfl, e.2.2⟩⟩
  invFun x := ⟨x.2.1, by
    change p (d x.2.1) = a ∧ _
    exact ⟨by rw [x.2.2.1]; exact x.1.2, x.2.2.2⟩⟩
  left_inv e := by rfl
  right_inv x := by
    rcases x with ⟨⟨b, hb⟩, ⟨e, he, hf⟩⟩
    change d e = b at he
    subst b
    rfl

theorem exact_mark_export [Fintype B] [Finite E] [DecidableEq P] (K : Subgroup G)
    (d : E → B) (p : B → P) (a : P) :
    mark K (p ∘ d) a = ∑ b : {b : B // p b = a}, mark K d b.1 := by
  unfold mark
  rw [Nat.card_congr (fixedExportEquiv K d p a), Nat.card_sigma]

noncomputable def fixedPullbackEquiv (K : Subgroup G) (d : E → B) (h : F → B) (b : B) :
    {x : E × F // d x.1 = b ∧ h x.2 = b ∧
      ∀ g : K, (g : G) • x.1 = x.1 ∧ (g : G) • x.2 = x.2}
    ≃ FixedFibre K d b × FixedFibre K h b where
  toFun x := (⟨x.1.1,x.2.1,fun g => (x.2.2.2 g).1⟩,
              ⟨x.1.2,x.2.2.1,fun g => (x.2.2.2 g).2⟩)
  invFun x := ⟨(x.1.1,x.2.1), x.1.2.1,x.2.2.1,fun g => ⟨x.1.2.2 g,x.2.2.2 g⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨⟨e,he⟩,⟨f,hf⟩⟩; rfl

theorem exact_mark_pullback (K : Subgroup G)
    (d : E → B) (h : F → B) (b : B) :
    Nat.card {x : E × F // d x.1 = b ∧ h x.2 = b ∧
       ∀ g : K, (g : G) • x.1 = x.1 ∧ (g : G) • x.2 = x.2} =
      mark K d b * mark K h b := by
  rw [Nat.card_congr (fixedPullbackEquiv K d h b),Nat.card_prod]
  rfl

theorem mark_section_necessity [Fintype E] (d : E → B)
    (s : B → E) (hs : ∀ g : G, ∀ b, s (g • b) = g • s b)
    (ret : ∀ b, d (s b) = b) (b : B)
    (K : Subgroup G) (fix : ∀ g : K, (g : G) • b = b) :
    0 < mark K d b := by
  classical
  unfold mark
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨s b,ret b,fun g => by rw [← hs (g : G) b,fix g]⟩⟩,inferInstance⟩

/-- The representatives are actual supplied representatives of the original action,
rather than a selection from a finer hidden structure. -/
theorem equivariant_section_of_representatives (d : E → B)
    (hd : equivariant (G := G) d) (r : B → B)
    (hr : ∀ g : G, ∀ b, r (g • b) = r b)
    (access : ∀ b, ∃ g : G, g • r b = b)
    (localProof : ∀ b, ∃ e : E, d e = r b ∧
      ∀ g : G, g • r b = r b → g • e = e) :
    ∃ s : B → E, (∀ b, d (s b) = b) ∧ (∀ g : G, ∀ b, s (g • b) = g • s b) := by
  classical
  let t : B → G := fun b => Classical.choose (access b)
  have ht (b : B) : t b • r b = b := Classical.choose_spec (access b)
  -- Choose a record at each actual representative, rather than separately for each b.
  have loc (a : B) (ha : ∃ b, r b = a) :
      ∃ e : E, d e = a ∧ ∀ g : G, g • a = a → g • e = e := by
    rcases ha with ⟨b,hb⟩
    simpa [← hb] using localProof b
  let R := {a : B // ∃ b, r b = a}
  let f : R → E := fun a => Classical.choose (loc a.1 a.2)
  have hf (a : R) : d (f a) = a.1 ∧ ∀ g : G, g • a.1 = a.1 → g • f a = f a := Classical.choose_spec (loc a.1 a.2)
  let rb (b : B) : R := ⟨r b, b,rfl⟩
  let s (b : B) := t b • f (rb b)
  refine ⟨s, ?_,?_⟩
  · intro b
    unfold s
    rw [hd,(hf (rb b)).1]
    exact ht b
  · intro g b
    have hh : rb (g • b) = rb b := Subtype.ext (hr g b)
    have stab : ((t (g • b))⁻¹ * (g * t b)) • r b = r b := by
      rw [mul_smul, mul_smul, ht b]
      have ee := ht (g • b)
      rw [hr g b] at ee
      calc
        (t (g • b))⁻¹ • (g • b) = (t (g • b))⁻¹ • (t (g • b) • r b) :=
          congrArg (fun a : B => (t (g • b))⁻¹ • a) ee.symm
        _ = r b := inv_smul_smul _ _
    have fix := (hf (rb b)).2 _ stab
    have fix' := congrArg (fun e : E => t (g • b) • e) fix
    change t (g • b) • (((t (g • b))⁻¹ * (g * t b)) • f (rb b)) =
      t (g • b) • f (rb b) at fix'
    rw [mul_smul, smul_inv_smul, mul_smul] at fix'
    simpa only [s,hh] using fix'.symm


theorem equivariant_section_iff [Finite E] (d : E → B)
    (hd : equivariant (G := G) d) :
    (∃ s : B → E, (∀ b, d (s b) = b) ∧ (∀ g : G, ∀ b, s (g • b) = g • s b)) ↔
      ∀ b, 0 < mark (MulAction.stabilizer G b) d b := by
  classical
  constructor
  · rintro ⟨s,hs,he⟩ b
    letI : Fintype E := Fintype.ofFinite E
    exact mark_section_necessity d s he hs b _ (fun g =>
      MulAction.mem_stabilizer_iff.mp g.2)
  · intro hp
    let q (b : B) : Quotient (MulAction.orbitRel G B) := Quotient.mk _ b
    let r (b : B) : B := (q b).out
    apply equivariant_section_of_representatives d hd r
    · intro g b
      have hq : q (g • b) = q b := Quotient.sound
        (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit b g))
      exact congrArg Quotient.out hq
    · intro b
      have eq : q (r b) = q b := Quotient.out_eq (q b)
      exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
        (Quotient.exact eq.symm))
    · intro b
      have he := (Nat.card_pos_iff.mp (hp (r b))).1
      rcases he with ⟨e⟩
      exact ⟨e.1,e.2.1,fun g hg => e.2.2
        ⟨g,MulAction.mem_stabilizer_iff.mpr hg⟩⟩


/-- Actual normalized group transport, with membership under both conjugations
made explicit. -/
noncomputable def fixedFibreNormalEquiv (K : Subgroup G) (d : E → B)
    (hd : equivariant (G := G) d) (b : B) (g : G)
    (forward : ∀ k : K, g⁻¹ * (k : G) * g ∈ K)
    (backward : ∀ k : K, g * (k : G) * g⁻¹ ∈ K) :
    FixedFibre K d b ≃ FixedFibre K d (g • b) where
  toFun e := ⟨g • e.1, by rw [hd,e.2.1], fun k => by
    let k' : K := ⟨g⁻¹ * (k : G) * g, forward k⟩
    calc
      (k : G) • g • e.1 = ((k : G) * g) • e.1 := smul_smul _ _ _
      _ = (g * (k' : G)) • e.1 := by
        congr 1
        change (k : G) * g = g * (g⁻¹ * (k : G) * g)
        group
      _ = g • e.1 := by rw [mul_smul,e.2.2 k']⟩
  invFun e := ⟨g⁻¹ • e.1, by rw [hd,e.2.1,inv_smul_smul], fun k => by
    let k' : K := ⟨g * (k : G) * g⁻¹, backward k⟩
    calc
      (k : G) • g⁻¹ • e.1 = ((k : G) * g⁻¹) • e.1 := smul_smul _ _ _
      _ = (g⁻¹ * (k' : G)) • e.1 := by
        congr 1
        change (k : G) * g⁻¹ = g⁻¹ * (g * (k : G) * g⁻¹)
        group
      _ = g⁻¹ • e.1 := by rw [mul_smul,e.2.2 k']⟩
  left_inv e := Subtype.ext (inv_smul_smul _ _)
  right_inv e := Subtype.ext (smul_inv_smul _ _)

theorem mark_normalizer_invariance (K : Subgroup G) (d : E → B)
    (hd : equivariant (G := G) d) (b : B) (g : G)
    (forward : ∀ k : K, g⁻¹ * (k : G) * g ∈ K)
    (backward : ∀ k : K, g * (k : G) * g⁻¹ ∈ K) :
    mark K d b = mark K d (g • b) :=
  Nat.card_congr (fixedFibreNormalEquiv K d hd b g forward backward)

theorem mark_zero_off_fixed_scope [Finite E] (K : Subgroup G) (d : E → B)
    (hd : equivariant (G := G) d) (b : B)
    (h : ∃ k : K, (k : G) • b ≠ b) : mark K d b = 0 := by
  rcases h with ⟨k,hk⟩
  unfold mark
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun e => hk
    (fixed_fibre_scope K d hd b e k)⟩)

theorem weighted_label_export {O V : Type*} [MulAction G O] [MulAction G V] [Fintype B] [Fintype O] [Finite E]
    [DecidableEq O] [DecidableEq V]
    (K : Subgroup G) (d : E → B) (r : B → O) (q : O → V)
    (m : O → ℕ) (hconst : ∀ b, mark K d b = m (r b)) (v : V) :
    mark K (q ∘ r ∘ d) v =
      ∑ o : {o : O // q o = v}, Nat.card {b : B // r b = o.1} * m o.1 := by
  have total := exact_mark_export K (r ∘ d) q v
  change mark K (q ∘ r ∘ d) v = _ at total
  rw [total]
  apply Finset.sum_congr rfl
  intro o ho
  rw [exact_mark_export K d r o.1]
  calc
    (∑ x : {b : B // r b = o.1}, mark K d x.1) =
        ∑ _ : {b : B // r b = o.1}, m o.1 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hconst,x.2]
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- Actual jointly qualified scope square. Retagging along either path gives
the same actual mark, with input multiplicities as in the weighted incidence. -/
theorem weighted_scope_square {O V : Type*} [MulAction G O] [MulAction G V] [Fintype B] [Fintype O] [Finite E]
    [DecidableEq O] [DecidableEq V] (K : Subgroup G) (d : E → B)
    (p : B → P) (s : P → V) (r : B → O) (q : O → V)
    (sq : ∀ b, s (p b) = q (r b))
    (m : O → ℕ) (hconst : ∀ b, mark K d b = m (r b)) (v : V) :
    mark K (s ∘ p ∘ d) v =
       ∑ o : {o : O // q o = v}, Nat.card {b : B // r b = o.1} * m o.1 := by
  have eq : (s ∘ p ∘ d) = q ∘ r ∘ d := by
    funext e
    exact sq (d e)
  rw [eq, weighted_label_export K d r q m hconst]



noncomputable def fixedFibreIso (K : Subgroup G) (d : E → B) (h : F → B)
    (f : E ≃ F) (overEq : ∀ e, h (f e) = d e)
    (act : ∀ (g : G) e, f (g • e) = g • f e) (b : B) :
    FixedFibre K d b ≃ FixedFibre K h b where
  toFun e := ⟨f e.1, (overEq e.1).trans e.2.1, fun g => by rw [← act,e.2.2 g]⟩
  invFun e := ⟨f.symm e.1, by rw [← overEq,Equiv.apply_symm_apply,e.2.1], fun g => by
    apply f.injective
    rw [act,Equiv.apply_symm_apply,e.2.2 g]⟩
  left_inv e := Subtype.ext (f.symm_apply_apply e.1)
  right_inv e := Subtype.ext (f.apply_symm_apply e.1)

theorem mark_preserved_by_actual_iso (K : Subgroup G) (d : E → B) (h : F → B)
    (f : E ≃ F) (overEq : ∀ e, h (f e) = d e)
    (act : ∀ (g : G) e, f (g • e) = g • f e) (b : B) :
    mark K d b = mark K h b :=
  Nat.card_congr (fixedFibreIso K d h f overEq act b)


end FixedRecords

section OrbitRealization
variable {G : Type*} [Group G]
variable {B : Type*} [MulAction G B]
variable {I : Type*} (O : I → Type*) [∀ i, MulAction G (O i)]
variable (d : ∀ i, O i → B)
variable (n : I → ℕ)

abbrev CountBundle := Σ i : I, Fin (n i) × O i

instance countBundleAction : MulAction G (CountBundle O n) where
  smul g x := ⟨x.1,x.2.1,g • x.2.2⟩
  one_smul x := by
    rcases x with ⟨i,j,e⟩
    change (⟨i,j,(1 : G) • e⟩ : CountBundle O n) = ⟨i,j,e⟩
    rw [one_smul]
  mul_smul g h x := by
    rcases x with ⟨i,j,e⟩
    change (⟨i,j,(g*h) • e⟩ : CountBundle O n) = ⟨i,j,g • h • e⟩
    rw [mul_smul]

def countScope (x : CountBundle O n) : B := d x.1 x.2.2

theorem count_scope_equivariant (hd : ∀ i, equivariant (G := G) (d i)) :
    equivariant (G := G) (countScope O d n) := by
  intro g x
  exact hd x.1 g x.2.2

def countFixedEquiv (K : Subgroup G) (b : B) :
    FixedFibre K (countScope O d n) b ≃ (Σ i : I, Fin (n i) × FixedFibre K (d i) b) where
  toFun x := ⟨x.1.1,x.1.2.1, ⟨x.1.2.2,x.2.1,fun g => by
    have h := x.2.2 g
    rcases x with ⟨⟨i,j,e⟩,hs,hf⟩
    change (⟨i,j,(g : G) • e⟩ : CountBundle O n) = ⟨i,j,e⟩ at h
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2⟩⟩
  invFun x := ⟨⟨x.1,x.2.1,x.2.2.1⟩,x.2.2.2.1,fun g => by
    rcases x with ⟨i,j,⟨e,he,hf⟩⟩
    change (⟨i,j,(g : G) • e⟩ : CountBundle O n) = ⟨i,j,e⟩
    rw [hf g]⟩
  left_inv x := by rcases x with ⟨⟨i,j,e⟩,hs,hf⟩; rfl
  right_inv x := by rcases x with ⟨i,j,⟨e,hs,hf⟩⟩; rfl

theorem count_bundle_mark [Fintype I] [∀ i, Finite (O i)]
    (K : Subgroup G) (b : B) :
    mark K (countScope O d n) b = ∑ i, n i * mark K (d i) b := by
  unfold mark
  rw [Nat.card_congr (countFixedEquiv O d n K b),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin (n i)),Fintype.card_fin]

/-- At every actual subject covered by a base array, enlarging that same
named count array preserves the original subject support. -/
theorem retained_count_coverage {m : I → ℕ}
    (h : ∀ i, m i ≤ n i) (b : B)
    (covers : ∃ x : CountBundle O m, countScope O d m x = b) :
    ∃ y : CountBundle O n, countScope O d n y = b := by
  rcases covers with ⟨⟨i,j,e⟩,he⟩
  exact ⟨⟨i,⟨j.1,lt_of_lt_of_le j.2 (h i)⟩,e⟩,he⟩

end OrbitRealization

section CountKernel
variable {I J L : Type*} [Fintype I]

def castCounts (n : I → ℕ) : I → ℚ := fun i => n i

theorem cast_counts_injective : Function.Injective (castCounts : (I → ℕ) → (I → ℚ)) := by
  intro x y h
  funext i
  have q := congrFun h i
  change (x i : ℚ) = (y i : ℚ) at q
  exact_mod_cast q

theorem clear_finite_rational_vector (x : I → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = (d : ℚ) * x i := by
  classical
  let d : ℕ := ∏ i : I, (x i).den
  have dp : 0 < d := Finset.prod_pos (fun i hi => Rat.den_pos _)
  have dv (i : I) : (x i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (x j).den)
    (Finset.mem_univ i)
  choose c hc using dv
  refine ⟨d,dp,fun i => (c i : ℤ) * (x i).num,?_⟩
  intro i
  have nz : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero (x i)
  have hdq : (d : ℚ) = ((x i).den : ℚ) * (c i : ℚ) := by exact_mod_cast hc i
  push_cast
  rw [hdq]
  calc
    (c i : ℚ) * ↑(x i).num =
      (c i : ℚ) * ((x i).den : ℚ) * ((x i).num / ((x i).den : ℚ)) := by
        field_simp
    _ = ((x i).den : ℚ) * (c i : ℚ) * x i := by
        rw [Rat.num_div_den]; ring

/-- A genuine signed rational null vector is converted to two realizable
nonnegative integral orbit-count arrays. The arbitrary common lower array can
be the actual identity bundle over the full original subject. -/
theorem positive_integral_kernel_pair
    (A : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (D : (J → ℚ) →ₗ[ℚ] (L → ℚ))
    (y : J → ℚ) (hy : y ≠ 0) (hk : D y = 0) (base : I → ℕ) :
    ∃ n m : I → ℕ, n ≠ m ∧ (∀ i, base i ≤ n i ∧ base i ≤ m i) ∧
      D (A (castCounts n)) = D (A (castCounts m)) ∧
      A (castCounts n) ≠ A (castCounts m) := by
  rcases clear_finite_rational_vector (A.symm y) with ⟨d,dp,z,hz⟩
  let n : I → ℕ := fun i => base i + (z i).toNat
  let m : I → ℕ := fun i => base i + (-z i).toNat
  have dif : castCounts n - castCounts m = (d : ℚ) • A.symm y := by
    funext i
    change ((n i : ℕ) : ℚ) - ((m i : ℕ) : ℚ) = (d : ℚ) * (A.symm y) i
    have a : ((z i).toNat : ℚ) - ((-z i).toNat : ℚ) = (z i : ℚ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (z i)
    simp only [n,m,Nat.cast_add]
    linarith [hz i]
  have out : A (castCounts n) - A (castCounts m) = (d : ℚ) • y := by
    rw [← map_sub,dif,map_smul,A.apply_symm_apply]
  have dnz : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt dp)
  have neq : A (castCounts n) ≠ A (castCounts m) := by
    intro heq
    rw [heq, sub_self] at out
    exact hy ((smul_eq_zero.mp out.symm).resolve_left dnz)
  have deq : D (A (castCounts n)) = D (A (castCounts m)) := by
    apply sub_eq_zero.mp
    rw [← map_sub,out,map_smul,hk,smul_zero]
  exact ⟨n,m,fun h => neq (congrArg (fun c => A (castCounts c)) h),
    fun i => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,deq,neq⟩

theorem exact_integral_comparison_iff_rational_injectivity
    (A : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (D : (J → ℚ) →ₗ[ℚ] (L → ℚ))
    (base : I → ℕ) :
    (∀ n m : I → ℕ, (∀ i, base i ≤ n i ∧ base i ≤ m i) →
      D (A (castCounts n)) = D (A (castCounts m)) → n = m) ↔
    Function.Injective D := by
  constructor
  · intro h x y heq
    by_contra hn
    have hne : x-y ≠ 0 := sub_ne_zero.mpr hn
    have hz : D (x-y) = 0 := by rw [map_sub,heq,sub_self]
    obtain ⟨n,m,nm,lb,eq,_⟩ := positive_integral_kernel_pair A D (x-y) hne hz base
    exact nm (h n m lb eq)
  · intro h n m lb eq
    exact cast_counts_injective (A.injective (h eq))


/-- Exact comparison of two competing linear exports on the same positive
integral orbit-count class; no rational virtual witness is sufficient alone. -/
theorem integral_export_determination_iff
    {V : Type*} (D : (I → ℚ) →ₗ[ℚ] (L → ℚ))
    (Q : (I → ℚ) →ₗ[ℚ] (V → ℚ)) (base : I → ℕ) :
    (∀ n m : I → ℕ, (∀ i, base i ≤ n i ∧ base i ≤ m i) →
       D (castCounts n) = D (castCounts m) → Q (castCounts n) = Q (castCounts m)) ↔
    ∀ z : I → ℚ, D z = 0 → Q z = 0 := by
  constructor
  · intro H z hz
    obtain ⟨d,dp,u,hu⟩ := clear_finite_rational_vector z
    let n : I → ℕ := fun i => base i + (u i).toNat
    let m : I → ℕ := fun i => base i + (-u i).toNat
    have lin : castCounts n - castCounts m = (d : ℚ) • z := by
      funext i
      change ((n i : ℕ) : ℚ) - ((m i : ℕ) : ℚ) = (d : ℚ) * z i
      have a : ((u i).toNat : ℚ) - ((-u i).toNat : ℚ) = (u i : ℚ) := by
        exact_mod_cast Int.toNat_sub_toNat_neg (u i)
      simp only [n,m,Nat.cast_add]
      linarith [hu i]
    have outD : D (castCounts n) = D (castCounts m) := by
      apply sub_eq_zero.mp
      rw [← map_sub,lin,map_smul,hz,smul_zero]
    have outQ := H n m (fun i => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩) outD
    have zero : (d : ℚ) • Q z = 0 := by
      rw [← map_smul,← lin,map_sub,outQ,sub_self]
    exact (smul_eq_zero.mp zero).resolve_left (by exact_mod_cast Nat.ne_of_gt dp)
  · intro H n m _ he
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply H
    rw [map_sub,he,sub_self]

end CountKernel


section ActualLinearMarks
variable {G : Type*} [Group G]
variable {B : Type*} [MulAction G B]
variable {I J L : Type*} [Fintype I]
variable (O : I → Type*) [∀ i, MulAction G (O i)] [∀ i, Finite (O i)]
variable (d : ∀ i, O i → B)

noncomputable def markLinear (K : J → Subgroup G) (b : J → B) :
    (I → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun x j := ∑ i, x i * (mark (K j) (d i) (b j) : ℚ)
  map_add' x y := by
    funext j
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp [mul_assoc,Finset.mul_sum]

theorem actual_joint_marks_linear (n : I → ℕ) (K : J → Subgroup G) (b : J → B) :
    (fun j => (mark (K j) (countScope O d n) (b j) : ℚ)) =
      markLinear O d K b (castCounts n) := by
  funext j
  rw [count_bundle_mark O d n]
  push_cast
  rfl

variable {P : L → Type*} [∀ l, MulAction G (P l)]
variable (p : ∀ l, B → P l) (a : ∀ l, P l) (K' : L → Subgroup G)

noncomputable def marginalLinear : (I → ℚ) →ₗ[ℚ] (L → ℚ) where
  toFun x l := ∑ i, x i * (mark (K' l) (p l ∘ d i) (a l) : ℚ)
  map_add' x y := by
    funext l
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext l
    simp [mul_assoc,Finset.mul_sum]

theorem actual_marginal_marks_linear (n : I → ℕ) :
    (fun l => (mark (K' l) (p l ∘ countScope O d n) (a l) : ℚ)) =
      marginalLinear O d p a K' (castCounts n) := by
  funext l
  have eq : p l ∘ countScope O d n = countScope O (fun i => p l ∘ d i) n := rfl
  rw [eq, count_bundle_mark O (fun i => p l ∘ d i) n]
  push_cast
  rfl

/-- Exact erasure obstruction at the grade of admitted finite orbit types:
the record bundles are actual sums of induced types, not virtual multiplicities.
The independently proved joint mark-table injectivity is a supplier. -/
theorem actual_marginal_counterbundles
    (K : J → Subgroup G) (b : J → B)
    (jointInjective : Function.Injective (markLinear O d K b))
    (loss : ¬ Function.Injective (marginalLinear O d p a K'))
    (base : I → ℕ) (baseCoverage : ∀ b : B, ∃ z : CountBundle O base,
      countScope O d base z = b) :
    ∃ n m : I → ℕ,
      (∀ b : B, (∃ x : CountBundle O n, countScope O d n x = b) ∧
                 (∃ y : CountBundle O m, countScope O d m y = b)) ∧
      (∀ l, mark (K' l) (p l ∘ countScope O d n) (a l) =
            mark (K' l) (p l ∘ countScope O d m) (a l)) ∧
      ¬ ∃ f : CountBundle O n ≃ CountBundle O m,
        (∀ x, countScope O d m (f x) = countScope O d n x) ∧
        (∀ (g : G) x, f (g • x) = g • f x) := by
  classical
  have bad : ¬ (∀ n m : I → ℕ, (∀ i, base i ≤ n i ∧ base i ≤ m i) →
      (marginalLinear O d p a K') (castCounts n) =
       (marginalLinear O d p a K') (castCounts m) → n = m) := by
    intro h
    exact loss ((exact_integral_comparison_iff_rational_injectivity
      (LinearEquiv.refl ℚ (I → ℚ)) (marginalLinear O d p a K') base).mp h)
  push_neg at bad
  rcases bad with ⟨n,m,lb,margEq,neq⟩
  refine ⟨n,m,fun b => ⟨retained_count_coverage O d n (fun i => (lb i).1) b (baseCoverage b),
    retained_count_coverage O d m (fun i => (lb i).2) b (baseCoverage b)⟩, ?_,?_⟩
  · intro l
    rw [← actual_marginal_marks_linear O d p a K' n, ← actual_marginal_marks_linear O d p a K' m] at margEq
    have e := congrFun margEq l
    exact_mod_cast e
  · rintro ⟨f,overEq,act⟩
    have jEq : markLinear O d K b (castCounts n) =
        markLinear O d K b (castCounts m) := by
      rw [← actual_joint_marks_linear O d n K b, ← actual_joint_marks_linear O d m K b]
      funext j
      exact_mod_cast mark_preserved_by_actual_iso (K j) (countScope O d n)
        (countScope O d m) f overEq act (b j)
    exact neq (cast_counts_injective (jointInjective jEq))

theorem actual_marginal_injective_gives_equivalent_counts
    (inj : Function.Injective (marginalLinear O d p a K'))
    (n m : I → ℕ)
    (he : ∀ l, mark (K' l) (p l ∘ countScope O d n) (a l) =
            mark (K' l) (p l ∘ countScope O d m) (a l)) : n = m := by
  apply cast_counts_injective
  apply inj
  rw [← actual_marginal_marks_linear O d p a K' n,← actual_marginal_marks_linear O d p a K' m]
  funext l
  exact_mod_cast he l

end ActualLinearMarks


section Incidence
variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq D]
variable (inc : V → D → Prop) [∀ v e, Decidable (inc v e)]

noncomputable def incidenceMap : (D → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ e ∈ (Finset.univ.filter (inc v)), x e
  map_add' x y := by
    funext v
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext v
    simp [Finset.mul_sum]

/-- At any actual remaining edge set, a leaf incidence proves one
coefficient is uniquely exposed. This is the finite forest certificate on
the actual edge labels, including distinct parallel labels. -/
def LeafElimination (keep : Finset D) : Prop :=
  ∀ S : Finset D, S.Nonempty → Disjoint S keep →
    ∃ v : V, ∃ e ∈ S, inc v e ∧ ∀ f ∈ S, inc v f → f = e

theorem leaf_residual_kernel_zero (keep : Finset D) (h : LeafElimination inc keep)
    (x : D → ℚ) (hx : incidenceMap inc x = 0)
    (hk : ∀ e ∈ keep, x e = 0) : x = 0 := by
  classical
  by_contra hn
  let S : Finset D := Finset.univ.filter (fun e => x e ≠ 0)
  have hs : S.Nonempty := by
    by_contra he
    apply hn
    funext e
    change x e = 0
    by_contra hne
    exact he ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
  have hd : Disjoint S keep := by
    apply Finset.disjoint_left.mpr
    intro e he hke
    exact (Finset.mem_filter.mp he).2 (hk e hke)
  obtain ⟨v,e,he,hinc,hunique⟩ := h S hs hd
  have sum : ∑ f ∈ Finset.univ.filter (inc v), x f = x e := by
    apply Finset.sum_eq_single e
    · intro f hf hfe
      by_contra hfne
      exact hfe (hunique f (Finset.mem_filter.mpr ⟨Finset.mem_univ f,hfne⟩)
        (Finset.mem_filter.mp hf).2)
    · intro hne
      exact False.elim (hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinc⟩))
  have hv := congrFun hx v
  change (∑ f ∈ Finset.univ.filter (inc v),x f) = 0 at hv
  exact (Finset.mem_filter.mp he).2 (sum ▸ hv)

/-- A forest-type leaf certificate on the remaining edges proves faithful
marginal comparison with the precise retained nonforest edge coordinates. -/
theorem supplement_faithful_of_leaf_elimination (keep : Finset D)
    (h : LeafElimination inc keep) (x y : D → ℚ)
    (hs : incidenceMap inc x = incidenceMap inc y)
    (hk : ∀ e ∈ keep, x e = y e) : x=y := by
  apply sub_eq_zero.mp
  apply leaf_residual_kernel_zero inc keep h (x-y)
  · rw [map_sub,hs,sub_self]
  · intro e he
    change x e-y e=0
    rw [hk e he,sub_self]

theorem incidence_injective_of_leaf_elimination (h : LeafElimination inc ∅) :
    Function.Injective (incidenceMap inc) := by
  intro x y eq
  exact supplement_faithful_of_leaf_elimination inc ∅ h x y eq (by simp)

/-- Signed cycle/alternating collection: this is on actual original edge
labels, not on projected endpoint pairs that might not have actual records. -/
theorem actual_balanced_edges_give_kernel
    (pos neg : Finset D) (disj : Disjoint pos neg) (hne : pos.Nonempty)
    (bal : ∀ v : V, (pos.filter (inc v)).card = (neg.filter (inc v)).card) :
    ∃ x : D → ℚ, x ≠ 0 ∧ incidenceMap inc x = 0 := by
  classical
  let x : D → ℚ := fun e => (if e ∈ pos then 1 else 0) - (if e ∈ neg then 1 else 0)
  refine ⟨x,?_,?_⟩
  · intro eq
    obtain ⟨e,he⟩ := hne
    have hn : e ∉ neg := fun h => Finset.disjoint_left.mp disj he h
    have hzero := congrFun eq e
    simp [x,he,hn] at hzero
  · funext v
    change (∑ e ∈ Finset.univ.filter (inc v), x e) = 0
    have cnt (T : Finset D) :
        (∑ e ∈ Finset.univ.filter (inc v), (if e ∈ T then (1 : ℚ) else 0))
          = ((T.filter (inc v)).card : ℚ) := by
      rw [← Finset.sum_filter]
      simp
      apply congrArg
      ext e
      simp [and_comm]
    simp only [x,Finset.sum_sub_distrib]
    rw [cnt pos,cnt neg,bal v,sub_self]

end Incidence


section CosetMarkTable
variable {G : Type*} [Group G] [Finite G]

/-- Actual coset fixed-point marks: the points are ordinary left cosets
with Mathlib's left multiplication action, not supplied numerical entries. -/
noncomputable def cosetMark (K L : Subgroup G) : ℕ :=
  Nat.card {x : G ⧸ L // ∀ k : K, (k : G) • x = x}

def conjugated (g : G) (K : Subgroup G) : Subgroup G :=
  K.map ((MulAut.conj g⁻¹).toMonoidHom)

theorem coset_mark_positive_iff (K L : Subgroup G) :
    0 < cosetMark K L ↔ ∃ g : G, conjugated g K ≤ L := by
  classical
  unfold cosetMark
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨x⟩,_⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective x.1
    refine ⟨g,?_⟩
    intro y hy
    rcases Subgroup.mem_map.mp hy with ⟨k,hk,he⟩
    have fix := x.2 ⟨k,hk⟩
    rw [← hg] at fix
    change (QuotientGroup.mk (k*g) : G ⧸ L)= QuotientGroup.mk g at fix
    have mem := QuotientGroup.eq.mp fix.symm
    rw [← he]
    change g⁻¹ * k * (g⁻¹)⁻¹ ∈ L
    simpa only [inv_inv,mul_assoc] using mem
  · rintro ⟨g,h⟩
    refine ⟨⟨⟨QuotientGroup.mk g,?_⟩⟩,inferInstance⟩
    intro k
    change (QuotientGroup.mk ((k : G)*g) : G ⧸ L)= QuotientGroup.mk g
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    have member : ((MulAut.conj g⁻¹).toMonoidHom (k : G)) ∈ conjugated g K :=
      Subgroup.mem_map.mpr ⟨k,k.2,rfl⟩
    have mem := h member
    change g⁻¹ * (k : G) * (g⁻¹)⁻¹ ∈ L at mem
    simpa only [inv_inv,mul_assoc] using mem

theorem coset_mark_diag_positive (K : Subgroup G) : 0 < cosetMark K K := by
  apply (coset_mark_positive_iff K K).mpr
  refine ⟨1,?_⟩
  intro y hy
  rcases Subgroup.mem_map.mp hy with ⟨k,hk,he⟩
  rw [← he]
  change (1 : G)⁻¹ * k * ((1 : G)⁻¹)⁻¹ ∈ K
  simpa using hk

theorem conjugated_card (g : G) (K : Subgroup G) :
    Nat.card (conjugated g K) = Nat.card K :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

theorem coset_mark_positive_card (K L : Subgroup G)
    (h : 0 < cosetMark K L) : Nat.card K ≤ Nat.card L := by
  obtain ⟨g,hg⟩ := (coset_mark_positive_iff K L).mp h
  simpa only [conjugated_card] using Subgroup.card_le_of_le hg

variable {I : Type*} [Fintype I]
variable (S : I → Subgroup G)

noncomputable def cosetMarkLinear : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := ∑ j, x j * (cosetMark (S i) (S j) : ℚ)
  map_add' x y := by funext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [mul_assoc,Finset.mul_sum]

/-- No two supplied distinct indices represent conjugate subgroups.
This proves the actual rational table has no kernel, without assuming
a numerical invertibility hypothesis. -/
theorem actual_coset_mark_table_injective
    (distinct : ∀ i j (g : G), conjugated g (S i) = S j → i = j) :
    Function.Injective (cosetMarkLinear S) := by
  classical
  intro x y eq
  apply sub_eq_zero.mp
  let z := x-y
  change z=0
  have hz : cosetMarkLinear S z = 0 := by rw [show z = x-y by rfl,map_sub,eq,sub_self]
  by_contra hn
  let supp : Finset I := Finset.univ.filter (fun i => z i ≠ 0)
  have non : supp.Nonempty := by
    by_contra no
    apply hn
    funext i
    change z i=0
    by_contra nz
    exact no ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  obtain ⟨i,hi,max⟩ := Finset.exists_max_image supp (fun j => Nat.card (S j)) non
  have term : ∑ j, z j * (cosetMark (S i) (S j) : ℚ) =
      z i * (cosetMark (S i) (S i) : ℚ) := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      by_cases nz : z j=0
      · simp [nz]
      · have js : j∈supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩
        have zero : cosetMark (S i) (S j)=0 := by
          by_contra ne
          have hp : 0<cosetMark (S i) (S j) := Nat.pos_of_ne_zero ne
          obtain ⟨g,hg⟩ := (coset_mark_positive_iff _ _).mp hp
          have he : conjugated g (S i)= S j := Subgroup.eq_of_le_of_card_ge hg
            (by rw [conjugated_card];exact max j js)
          exact hji (distinct i j g he).symm
        simp [zero]
    · simp
  have hz_i := congrFun hz i
  change (∑ j, z j * (cosetMark (S i) (S j) : ℚ)) = 0 at hz_i
  rw [term] at hz_i
  have di : (cosetMark (S i) (S i) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (coset_mark_diag_positive (S i)))
  exact (Finset.mem_filter.mp hi).2 ((mul_eq_zero.mp hz_i).resolve_right di)

end CosetMarkTable

end RelativeRecordMarks
