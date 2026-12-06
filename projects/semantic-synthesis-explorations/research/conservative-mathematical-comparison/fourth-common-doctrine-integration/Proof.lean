import Mathlib
open Set BigOperators
namespace GradedCoherentIntegration
noncomputable section

section Compact
universe u
variable {W : Type u} [TopologicalSpace W]

def AllClosedFIP (E : Set W) : Prop :=
  ∀ (I : Type u) (C : I → Set W), (∀ i, IsClosed (C i)) →
    (∀ T : Finset I, (E ∩ ⋂ i ∈ T, C i).Nonempty) → (E ∩ ⋂ i, C i).Nonempty

theorem compact_iff_eligible_fip (E : Set W) :
    IsCompact E ↔ AllClosedFIP E := by
  constructor
  · intro h I C hc hf
    exact h.inter_iInter_nonempty C hc hf
  · intro h
    apply isCompact_iff_finite_subfamily_closed.mpr
    intro I C hc he
    by_contra hn
    have hf : ∀ T : Finset I, (E ∩ ⋂ i ∈ T,C i).Nonempty := by
      intro T
      apply Set.nonempty_iff_ne_empty.mpr
      exact fun hh => hn ⟨T,hh⟩
    exact (Set.nonempty_iff_ne_empty.mp (h I C hc hf)) he

theorem compact_hausdorff_eligibility_closed [CompactSpace W] [T2Space W] (E : Set W) :
    IsClosed E ↔ AllClosedFIP E := by
  rw [←compact_iff_eligible_fip]
  exact ⟨IsClosed.isCompact,IsCompact.isClosed⟩

theorem nonclosed_eligibility_obstruction [CompactSpace W] [T2Space W] (E : Set W)
    (h : ¬ IsClosed E) : ¬ AllClosedFIP E := by
  exact fun he => h ((compact_hausdorff_eligibility_closed E).mpr he)

theorem eligible_compact_sublevel (E : Set W) (hE : IsCompact E)
    (f : W → ℝ) (hf : Continuous f) (r : ℝ) :
    IsCompact (E ∩ {w | f w ≤ r}) := by
  exact hE.inter_right (isClosed_le hf continuous_const)

theorem compact_eligible_finite_threshold {I : Type u} (E : Set W)
    (hE : IsCompact E) (C : I → Set W) (hc : ∀ i, IsClosed (C i))
    (f : W → ℝ) (hf : Continuous f) (r : ℝ) :
    (E ∩ {w | f w ≤ r} ∩ ⋂ i, C i).Nonempty ↔
      ∀ T : Finset I, (E ∩ {w | f w ≤ r} ∩ ⋂ i ∈ T,C i).Nonempty := by
  constructor
  · intro h T
    obtain ⟨w,hw,hc'⟩ := h
    refine ⟨w,hw,?_⟩
    simp only [Set.mem_iInter] at hc' ⊢
    exact fun i _ => hc' i
  · exact (eligible_compact_sublevel E hE f hf r).inter_iInter_nonempty C hc

section Projection
variable {M : Type*} [TopologicalSpace M] [T2Space W]

def CoarseImage (R : Set (W × M)) : Set W := Prod.fst '' R

theorem compact_coarse_projection_closed (R : Set (W × M)) (hR : IsCompact R) :
    IsClosed (CoarseImage R) := by
  exact (hR.image continuous_fst).isClosed

theorem compact_record_constraint_projection_closed (R C : Set (W × M))
    (hR : IsCompact R) (hC : IsClosed C) : IsClosed (CoarseImage (R∩C)) := by
  exact compact_coarse_projection_closed (R∩C) (hR.inter_right hC)

end Projection
end Compact

section Gauge
variable {G X : Type*} [Group G] [MulAction G X]

def FreeAt (x : X) : Prop := ∀ g : G, g • x = x → g=1

def OrbitExact (R : Set X) : Prop := ∃ x∈R, ∀ y∈R, ∃! g : G, g • x=y

def TransitiveAt (R : Set X) (x : X) : Prop := ∀ y∈R, ∃ g : G, g • x=y

theorem free_at_injective (x : X) (h : FreeAt (G:=G) x) :
    Function.Injective (fun g : G => g • x) := by
  intro g k he
  change g • x = k • x at he
  have hh : (k⁻¹*g) • x=x := by
    rw [mul_smul,he,inv_smul_smul]
  have hk := h _ hh
  exact inv_mul_eq_one.mp hk |>.symm

theorem orbit_exact_iff_free_transitive (R : Set X) :
    OrbitExact (G:=G) R ↔ ∃ x∈R, TransitiveAt (G:=G) R x ∧ FreeAt (G:=G) x := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_ ,?_⟩
    · intro y hy
      exact (h y hy).exists
    · intro g hg
      obtain ⟨k,hk,hu⟩ := h x hx
      exact (hu g hg).trans (hu (1:G) (one_smul G x)).symm
  · rintro ⟨x,hx,ht,hf⟩
    refine ⟨x,hx,?_⟩
    intro y hy
    obtain ⟨g,hg⟩ := ht y hy
    exact ⟨g,hg,fun k hk=>free_at_injective x hf (hk.trans hg.symm)⟩

theorem orbit_exact_nonempty (R : Set X) (h : OrbitExact (G:=G) R) : R.Nonempty := by
  obtain ⟨x,hx,_⟩ := h
  exact ⟨x,hx⟩

theorem exact_invariant_observable_constant {Y : Type*} (R : Set X)
    (h : OrbitExact (G:=G) R) (f : X → Y)
    (hf : ∀ g : G,∀ x, f (g • x)=f x) :
    ∃ y : Y, ∀ x∈R,f x=y := by
  obtain ⟨x,hx,hh⟩ := h
  refine ⟨f x,?_⟩
  intro z hz
  obtain ⟨g,hg,_⟩ := hh z hz
  rw [←hg,hf]

theorem exact_invariant_constraint_uniform (R C : Set X)
    (h : OrbitExact (G:=G) R) (hc : ∀ g : G,∀ x∈C,g • x∈C) :
    (R∩C).Nonempty ↔ R⊆C := by
  constructor
  · rintro ⟨z,hz,hzc⟩ y hy
    obtain ⟨x,hx,hh⟩ := h
    obtain ⟨g,hg,_⟩ := hh z hz
    obtain ⟨k,hk,_⟩ := hh y hy
    have he : (k*g⁻¹) • z=y := by rw [mul_smul,←hg,inv_smul_smul,hk]
    rw [←he]
    exact hc _ z hzc
  · intro he
    obtain ⟨x,hx⟩ := orbit_exact_nonempty R h
    exact ⟨x,hx,he hx⟩

theorem exact_no_nontrivial_stabilizer (R : Set X) (h : OrbitExact (G:=G) R)
    (y : X) (hy : y∈R) (g : G) (hg : g • y=y) : g=1 := by
  obtain ⟨x,_,ht,hf⟩ := (orbit_exact_iff_free_transitive R).mp h
  obtain ⟨k,hk⟩ := ht y hy
  have hh : (k⁻¹*g*k) • x=x := by
    rw [mul_smul,mul_smul,hk,hg,←hk,inv_smul_smul]
  have hk' := hf _ hh
  have he := congrArg (fun a : G => k*a*k⁻¹) hk'
  simpa [mul_assoc] using he

theorem orbit_stabilizer_obstruction (R : Set X) (y : X) (hy : y∈R)
    (g : G) (hg : g ≠ 1) (hfix : g • y=y) : ¬ OrbitExact (G:=G) R := by
  exact fun he => hg (exact_no_nontrivial_stabilizer R he y hy g hfix)

theorem orbit_two_unrelated_obstruction (R : Set X) (x y : X) (hx : x∈R) (hy : y∈R)
    (h : ¬∃ g : G,g • x=y) : ¬ OrbitExact (G:=G) R := by
  intro he
  obtain ⟨z,_,ht,_⟩ := (orbit_exact_iff_free_transitive R).mp he
  obtain ⟨g,hg⟩ := ht x hx
  obtain ⟨k,hk⟩ := ht y hy
  exact h ⟨k*g⁻¹,by rw [mul_smul,←hg,inv_smul_smul,hk]⟩

end Gauge

section Matrices
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem nonnegative_product_zero_entry (P Q : I→I→ℝ)
    (hp : ∀ i j,0≤P i j) (hq : ∀ i j,0≤Q i j)
    (i k j : I) (h : (∑ l,P i l*Q l j)=0) (hpos : 0<P i k) : Q k j=0 := by
  have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun l => P i l*Q l j)
    (fun l _ => mul_nonneg (hp i l) (hq l j)) (Finset.mem_univ k)
  rw [h] at hh
  by_contra hn
  have hqpos : 0<Q k j := lt_of_le_of_ne (hq k j) (Ne.symm hn)
  exact (not_lt_of_ge hh) (mul_pos hpos hqpos)

theorem prob_row_has_positive (p : I→ℝ) (hn : ∀ i,0≤p i)
    (hs : ∑ i,p i=1) : ∃ i,0<p i := by
  classical
  by_contra hh
  push_neg at hh
  have hz : ∀ i,p i=0 := fun i => le_antisymm (hh i) (hn i)
  simp [hz] at hs

theorem inverse_stochastic_forces_row (P Q : I→I→ℝ)
    (hp : ∀ i j,0≤P i j) (hq : ∀ i j,0≤Q i j)
    (hs : ∀ k,∑ j,Q k j=1)
    (hinv : ∀ i j,(∑ l,P i l*Q l j)=if i=j then 1 else 0)
    (i k : I) (hpos : 0<P i k) : ∀ j,Q k j=if j=i then 1 else 0 := by
  have hz : ∀ j,j≠i → Q k j=0 := by
    intro j hj
    apply nonnegative_product_zero_entry P Q hp hq i k j _ hpos
    simpa [Ne.symm hj] using hinv i j
  have hi : Q k i=1 := by
    have hsum := hs k
    have he : ∀ j,Q k j=(if j=i then Q k i else 0) := by
      intro j
      by_cases h : j=i
      · subst j; simp
      · simp [h,hz j h]
    calc
      Q k i = ∑ j, (if j=i then Q k i else 0) := by simp
      _ = ∑ j,Q k j := Finset.sum_congr rfl (fun j _ => (he j).symm)
      _ = 1 := hsum
  intro j
  by_cases h : j=i
  · subst j; simp [hi]
  · simp [h,hz j h]

theorem inverse_stochastic_disjoint_positive_rows (P Q : I→I→ℝ)
    (hp : ∀ i j,0≤P i j) (hq : ∀ i j,0≤Q i j)
    (hs : ∀ k,∑ j,Q k j=1)
    (hinv : ∀ i j,(∑ l,P i l*Q l j)=if i=j then 1 else 0)
    (i j k : I) (hi : 0<P i k) (hj : 0<P j k) : i=j := by
  have h1 := inverse_stochastic_forces_row P Q hp hq hs hinv i k hi i
  have h2 := inverse_stochastic_forces_row P Q hp hq hs hinv j k hj i
  by_contra hn
  simp [hn] at h1 h2
  linarith

theorem inverse_stochastic_is_permutation (P Q : I→I→ℝ)
    (hp : ∀ i j,0≤P i j) (hq : ∀ i j,0≤Q i j)
    (hsP : ∀ i,∑ j,P i j=1) (hsQ : ∀ k,∑ j,Q k j=1)
    (hinv : ∀ i j,(∑ l,P i l*Q l j)=if i=j then 1 else 0) :
    ∃ e : I ≃ I, ∀ i k,P i k=if k=e i then 1 else 0 := by
  classical
  have hpos : ∀ i,∃ k,0<P i k := fun i => prob_row_has_positive (P i) (hp i) (hsP i)
  choose f hf using hpos
  have hinj : Function.Injective f := by
    intro i j h
    exact inverse_stochastic_disjoint_positive_rows P Q hp hq hsQ hinv i j (f i)
      (hf i) (by simpa [h] using hf j)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  let e : I ≃ I := Equiv.ofBijective f ⟨hinj,hsurj⟩
  refine ⟨e,?_⟩
  intro i k
  have hzero : ∀ k,k≠f i → P i k=0 := by
    intro k hk
    obtain ⟨j,rfl⟩ := hsurj k
    by_contra hn
    have hji := inverse_stochastic_disjoint_positive_rows P Q hp hq hsQ hinv i j (f j)
      (lt_of_le_of_ne (hp i (f j)) (Ne.symm hn)) (hf j)
    exact hk (congrArg f hji.symm)
  have hone : P i (f i)=1 := by
    have he : ∀ j,P i j=if j=f i then P i (f i) else 0 := by
      intro j
      by_cases h : j=f i
      · rw [h]; simp
      · simp [h,hzero j h]
    calc
      P i (f i) = ∑ j, (if j=f i then P i (f i) else 0) := by simp
      _ = ∑ j,P i j := Finset.sum_congr rfl (fun j _ => (he j).symm)
      _ = 1 := hsP i
  change P i k=if k=f i then 1 else 0
  by_cases hk : k=f i
  · rw [hk]; simp [hone]
  · simp [hk,hzero k hk]

end Matrices

section Split
variable {X Z Y : Type*} [Fintype Z] [DecidableEq Z]

def splitA (A : X→Z→ℝ) (z : Z) (lam : ℝ) (x : X) (s : Z ⊕ Unit) : ℝ :=
  match s with
  | Sum.inl j => A x j - (if j=z then (1-lam)*A x z else 0)
  | Sum.inr _ => (1-lam)*A x z

def splitB (B : Z→Y→ℝ) (z : Z) (s : Z ⊕ Unit) (y : Y) : ℝ :=
  match s with
  | Sum.inl j => B j y
  | Sum.inr _ => B z y

theorem splitA_nonnegative (A : X→Z→ℝ) (z : Z) (lam : ℝ)
    (hA : ∀ x j,0≤A x j) (h0 : 0≤lam) (h1 : lam≤1) :
    ∀ x s,0≤splitA A z lam x s := by
  intro x s
  cases s with
  | inl j =>
    by_cases h : j=z
    · subst j
      simp [splitA]
      nlinarith [mul_nonneg h0 (hA x z)]
    · simpa [splitA,h] using hA x j
  | inr i =>
    exact mul_nonneg (sub_nonneg.mpr h1) (hA x z)

theorem splitA_row_sum (A : X→Z→ℝ) (z : Z) (lam : ℝ) (x : X) :
    ∑ s : Z⊕Unit,splitA A z lam x s = ∑ j,A x j := by
  rw [Fintype.sum_sum_type]
  simp only [splitA,Finset.sum_sub_distrib,Fintype.sum_unique]
  simp

theorem split_product_unchanged (A : X→Z→ℝ) (B : Z→Y→ℝ)
    (z : Z) (lam : ℝ) (x : X) (y : Y) :
    ∑ s : Z⊕Unit,splitA A z lam x s*splitB B z s y = ∑ j,A x j*B j y := by
  rw [Fintype.sum_sum_type]
  simp only [splitA,splitB,sub_mul,Finset.sum_sub_distrib,Fintype.sum_unique]
  simp
  ring

theorem split_used_parameter_injective (A : X→Z→ℝ) (z : Z) (x : X)
    (h : A x z≠0) :
    Function.Injective (fun lam : ℝ => splitA A z lam) := by
  intro l r he
  have hh := congrFun (congrFun he x) (Sum.inr ())
  simp only [splitA] at hh
  exact sub_right_inj.mp (mul_right_cancel₀ h hh)

theorem half_split_duplicate (A : X→Z→ℝ) (B : Z→Y→ℝ) (z : Z) :
    (∀ x,splitA A z (1/2) x (Sum.inl z)=splitA A z (1/2) x (Sum.inr ())) ∧
    (∀ y,splitB B z (Sum.inl z) y=splitB B z (Sum.inr ()) y) := by
  constructor
  · intro x
    simp [splitA]
    ring
  · intro y
    rfl

end Split

def candidateInterval (a b c d : ℝ) : Set (ℝ×ℝ) :=
  {p | a≤p.1 ∧ p.1≤c ∧ d≤p.2 ∧ p.2≤b}

theorem interval_unique_iff_pinned (a b c d : ℝ)
    (ha : a≤c) (hb : d≤b) :
    candidateInterval a b c d = {(c,d)} ↔ a=c ∧ d=b := by
  constructor
  · intro h
    have h1 : (a,d) ∈ candidateInterval a b c d := ⟨le_rfl,ha,le_rfl,hb⟩
    have h2 : (c,b) ∈ candidateInterval a b c d := ⟨ha,le_rfl,hb,le_rfl⟩
    rw [h] at h1 h2
    have he1 : (a,d)=(c,d) := h1
    have he2 : (c,b)=(c,d) := h2
    exact ⟨congrArg Prod.fst he1,(congrArg Prod.snd he2).symm⟩
  · rintro ⟨haeq,hbeq⟩
    subst a
    subst b
    ext p
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3)
    · intro h
      have h' : p=(c,d) := h
      subst p
      exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

def beta (t : ℝ) : ℝ := (1+t/2)/(1+t)
def sectionSlice (t : ℝ) : Set ℝ :=
  {x | 0≤x ∧ 0≤t*(x-1/2) ∧ 0≤1-x-t*(x-1/2)}

theorem beta_above_half (t : ℝ) (ht : 0≤t) : 1/2<beta t := by
  unfold beta
  apply (lt_div_iff₀ (by linarith : 0<1+t)).mpr
  ring_nf
  norm_num

theorem beta_limit_zero : beta 0=1 := by norm_num [beta]

theorem section_slice_positive (t : ℝ) (ht : 0<t) :
    sectionSlice t = Set.Icc (1/2) (beta t) := by
  ext x
  constructor
  · rintro ⟨hx,h1,h2⟩
    refine ⟨?_,?_⟩
    · have h := nonneg_of_mul_nonneg_right h1 ht
      linarith
    · unfold beta
      apply (le_div_iff₀ (by linarith : 0<1+t)).mpr
      nlinarith
  · rintro ⟨hx,hb⟩
    refine ⟨by linarith,mul_nonneg ht.le (sub_nonneg.mpr hx),?_⟩
    unfold beta at hb
    have h := (le_div_iff₀ (by linarith : 0<1+t)).mp hb
    nlinarith

theorem section_slice_zero : sectionSlice 0 = Set.Icc 0 1 := by
  ext x
  simp [sectionSlice,sub_nonneg]

theorem tangency_new_interval_witness :
    (0,1) ∈ candidateInterval 0 1 (1/2) 1 ∧
       (0,1) ∉ ({((1/2:ℝ),1)} : Set (ℝ×ℝ)) := by
  norm_num [candidateInterval]

inductive EqWords {G : Type*} [Group G] (S : Set (G×G)) : G→G→Prop where
  | refl (g) : EqWords S g g
  | seed {g h} : (g,h)∈S → EqWords S g h
  | symm {g h} : EqWords S g h → EqWords S h g
  | trans {g h k} : EqWords S g h → EqWords S h k → EqWords S g k
  | mul {a b c d} : EqWords S a b → EqWords S c d → EqWords S (a*c) (b*d)
  | inv {a b} : EqWords S a b → EqWords S a⁻¹ b⁻¹

theorem eqwords_mono {G : Type*} [Group G] {S T : Set (G×G)}
    (h : S⊆T) {a b : G} (he : EqWords S a b) : EqWords T a b := by
  induction he with
  | refl g => exact .refl g
  | seed hh => exact .seed (h hh)
  | symm _ ih => exact .symm ih
  | trans _ _ h1 h2 => exact .trans h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | inv _ ih => exact .inv ih

theorem eqwords_finite_support {G : Type*} [Group G] {S : Set (G×G)}
    {a b : G} (he : EqWords S a b) :
    ∃ F : Finset (G×G),(F : Set (G×G))⊆S ∧ EqWords (F : Set (G×G)) a b := by
  classical
  induction he with
  | refl g => exact ⟨∅,by simp,.refl g⟩
  | seed hh =>
    exact ⟨{(_,_)},by simpa using hh,.seed (by simp)⟩
  | symm _ ih =>
    obtain ⟨F,hF,he⟩ := ih
    exact ⟨F,hF,.symm he⟩
  | inv _ ih =>
    obtain ⟨F,hF,he⟩ := ih
    exact ⟨F,hF,.inv he⟩
  | trans _ _ h1 h2 =>
    obtain ⟨F,hF,eF⟩ := h1
    obtain ⟨H,hH,eH⟩ := h2
    refine ⟨F∪H,?_,.trans (eqwords_mono ?_ eF) (eqwords_mono ?_ eH)⟩
    · simpa only [Finset.coe_union] using Set.union_subset hF hH
    · exact fun x hx => Finset.mem_union_left H hx
    · exact fun x hx => Finset.mem_union_right F hx
  | mul _ _ h1 h2 =>
    obtain ⟨F,hF,eF⟩ := h1
    obtain ⟨H,hH,eH⟩ := h2
    refine ⟨F∪H,?_,.mul (eqwords_mono ?_ eF) (eqwords_mono ?_ eH)⟩
    · simpa only [Finset.coe_union] using Set.union_subset hF hH
    · exact fun x hx => Finset.mem_union_left H hx
    · exact fun x hx => Finset.mem_union_right F hx

theorem eqwords_global_killed_iff_finite_repair {G : Type*} [Group G]
    (S : Set (G×G)) :
    (∀ g : G,EqWords S g 1) ↔
      ∀ g : G,∀ F : Finset (G×G),(F : Set (G×G))⊆S →
        ∃ H : Finset (G×G),F⊆H ∧ (H : Set (G×G))⊆S ∧ EqWords (H : Set (G×G)) g 1 := by
  classical
  constructor
  · intro h g F hF
    obtain ⟨H,hH,he⟩ := eqwords_finite_support (h g)
    refine ⟨F∪H,Finset.subset_union_left,?_,eqwords_mono ?_ he⟩
    · simpa only [Finset.coe_union] using Set.union_subset hF hH
    · exact fun x hx => Finset.mem_union_right F hx
  · intro h g
    obtain ⟨H,_,hH,he⟩ := h g ∅ (by simp)
    exact eqwords_mono hH he

section CompactGauge
variable {W M G : Type*} [TopologicalSpace W] [T2Space W]
  [MetricSpace M] [Group G] [Finite G] [MulAction G M]

def FibreAt (R : Set (W×M)) (w : W) : Set M := {x | (w,x)∈R}

def LowerFibres (R : Set (W×M)) : Prop :=
  ∀ w (V : Set M), IsOpen V → (FibreAt R w ∩ V).Nonempty →
    ∃ U : Set W, IsOpen U ∧ w∈U ∧ ∀ w'∈U,(FibreAt R w'∩V).Nonempty

def CoverOrbit (R : Set (W×M)) : Set (W×M) :=
  {p | ∀ y∈FibreAt R p.1, ∃ g : G,g • p.2=y}

def SeparatedGauge (δ : ℝ) : Set M :=
  {x | ∀ g : G,g≠1 → δ≤dist (g • x) x}

theorem separated_gauge_free (δ : ℝ) (hδ : 0<δ) (x : M)
    (h : x ∈ SeparatedGauge (G:=G) δ) : FreeAt (G:=G) x := by
  intro g hg
  by_contra hn
  have hh := h g hn
  rw [hg,dist_self] at hh
  linarith

theorem separated_gauge_closed (δ : ℝ) (hc : ∀ g : G,Continuous (fun x : M => g • x)) :
    IsClosed (SeparatedGauge (M:=M) (G:=G) δ) := by
  have he : SeparatedGauge (G:=G) δ = ⋂ (g : G), ⋂ (_ : g≠1), {x : M | δ≤dist (g • x) x} := by
    ext x
    simp [SeparatedGauge]
  rw [he]
  exact isClosed_iInter (fun g => isClosed_iInter (fun _ =>
    isClosed_le continuous_const (continuous_dist.comp ((hc g).prodMk continuous_id))))

theorem orbit_cover_closed_of_lower (R : Set (W×M))
    (hl : LowerFibres R) (hc : ∀ g : G,Continuous (fun x : M => g • x)) :
    IsClosed (CoverOrbit (G:=G) R) := by
  classical
  rw [←isOpen_compl_iff,isOpen_iff_forall_mem_open]
  rintro ⟨w,x⟩ hp
  change ¬ ∀ y∈FibreAt R w,∃ g : G,g • x=y at hp
  push_neg at hp
  obtain ⟨y,hy,hn⟩ := hp
  have hsep : ∀ g : G, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ g • x∈U ∧ y∈V ∧ Disjoint U V :=
    fun g => t2_separation (hn g)
  choose U V hu hv hux hvy hd using hsep
  let XN := ⋂ g : G, (fun z : M => g • z) ⁻¹' U g
  let YN := ⋂ g : G, V g
  have hX : IsOpen XN := isOpen_iInter_of_finite (fun g => (hu g).preimage (hc g))
  have hY : IsOpen YN := isOpen_iInter_of_finite hv
  have hxX : x∈XN := Set.mem_iInter.mpr hux
  have hyY : y∈YN := Set.mem_iInter.mpr hvy
  obtain ⟨N,hNo,hwN,hN⟩ := hl w YN hY ⟨y,hy,hyY⟩
  refine ⟨N×ˢXN,?_,hNo.prod hX,⟨hwN,hxX⟩⟩
  rintro ⟨w',x'⟩ h'
  change ¬ ∀ y∈FibreAt R w',∃ g : G,g • x'=y
  intro hcover
  obtain ⟨z,hz,hzY⟩ := hN w' h'.1
  obtain ⟨g,hg⟩ := hcover z hz
  have hU : g • x' ∈ U g := Set.mem_iInter.mp h'.2 g
  have hV : z ∈ V g := Set.mem_iInter.mp hzY g
  rw [hg] at hU
  exact (Set.disjoint_left.mp (hd g) hU) hV

theorem eligibility_closed_of_lower_separated (R : Set (W×M)) (hR : IsCompact R)
    (hl : LowerFibres R) (hc : ∀ g : G,Continuous (fun x : M => g • x))
    (δ : ℝ) (hδ : 0<δ)
    (hsep : ∀ w, OrbitExact (G:=G) (FibreAt R w) → ∀ x∈FibreAt R w,
      x∈SeparatedGauge (G:=G) δ) :
    IsClosed {w | OrbitExact (G:=G) (FibreAt R w)} := by
  let C := CoverOrbit (G:=G) R ∩ Prod.snd ⁻¹' SeparatedGauge (G:=G) δ
  have hC : IsClosed C := (orbit_cover_closed_of_lower R hl hc).inter
      ((separated_gauge_closed δ hc).preimage continuous_snd)
  have he : {w | OrbitExact (G:=G) (FibreAt R w)} = CoarseImage (R∩C) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,ht,hf⟩ := (orbit_exact_iff_free_transitive _).mp hw
      exact ⟨(w,x),⟨hx,ht,hsep w hw x hx⟩,rfl⟩
    · rintro ⟨⟨w',x⟩,⟨hr,ht,hs⟩,hw⟩
      change w'=w at hw
      subst w'
      exact (orbit_exact_iff_free_transitive _).mpr ⟨x,hr,ht,separated_gauge_free δ hδ x hs⟩
  rw [he]
  exact compact_record_constraint_projection_closed R C hR hC

end CompactGauge

theorem compact_fibrewise_descent {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    (q : X→Y) (f : X→Z) (hq : Continuous q) (hs : Function.Surjective q)
    (hf : Continuous f) (hconst : ∀ x x',q x=q x' → f x=f x') :
    ∃! g : Y→Z, Continuous g ∧ ∀ x,g (q x)=f x := by
  classical
  let g : Y→Z := fun y => f (Classical.choose (hs y))
  have hg : ∀ x,g (q x)=f x := by
    intro x
    exact hconst _ x (Classical.choose_spec (hs (q x)))
  refine ⟨g,⟨?_,hg⟩,?_⟩
  · apply continuous_iff_isClosed.mpr
    intro S hS
    have he : g ⁻¹' S = q '' (f ⁻¹' S) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,rfl⟩ := hs y
        exact ⟨x,by simpa only [Set.mem_preimage,hg] using hy,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        simpa only [Set.mem_preimage,hg] using hx
    rw [he]
    exact hq.isClosedMap _ (hS.preimage hf)
  · intro g' hg'
    funext y
    obtain ⟨x,rfl⟩ := hs y
    exact (hg'.2 x).trans (hg x).symm

section Permutation
variable {Z : Type*} [DecidableEq Z] {A B : Type*}

def PairPreserving (p : Z→A×B) (s : Equiv.Perm Z) : Prop := ∀ z,p (s z)=p z

theorem duplicate_pair_swap_preserves (p : Z→A×B) (i j : Z) (h : p i=p j) :
    PairPreserving p (Equiv.swap i j) := by
  intro z
  by_cases hi : z=i
  · subst z; simpa using h.symm
  · by_cases hj : z=j
    · subst z; simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem distinct_pair_swap_nontrivial (p : Z→A×B) (i j : Z) (hne : i≠j)
    (h : p i=p j) : ∃ s : Equiv.Perm Z,s≠1 ∧ PairPreserving p s := by
  refine ⟨Equiv.swap i j,?_,duplicate_pair_swap_preserves p i j h⟩
  intro he
  have hh := congrArg (fun s : Equiv.Perm Z => s i) he
  exact hne (by simpa using hh.symm)

theorem injective_pair_forces_permutation_identity (p : Z→A×B) (h : Function.Injective p)
    (s : Equiv.Perm Z) (hs : PairPreserving p s) : s=1 := by
  ext z
  exact h (hs z)
end Permutation

theorem compact_finite_strict_positive_uniform {X I : Type*} [TopologicalSpace X] [Finite I]
    (S : Set X) (hS : IsCompact S) (f : I→X→ℝ)
    (hc : ∀ i,Continuous (f i)) (hpos : ∀ i x, x ∈ S → 0<f i x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i x, x ∈ S → δ≤f i x := by
  let T : Set ℝ := ⋃ i : I, f i '' S
  have hT : IsCompact T := isCompact_iUnion (fun i => hS.image (hc i))
  by_cases he : T.Nonempty
  · obtain ⟨δ,hδ,hmin⟩ := hT.exists_isMinOn he continuous_id.continuousOn
    have hδpos : 0<δ := by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hδ
      obtain ⟨x,hx,rfl⟩ := hi
      exact hpos i x hx
    exact ⟨δ,hδpos,fun i x hx => hmin (Set.mem_iUnion.mpr ⟨i,⟨x,hx,rfl⟩⟩)⟩
  · refine ⟨1,by norm_num,?_⟩
    intro i x hx
    exact (he ⟨f i x,Set.mem_iUnion.mpr ⟨i,⟨x,hx,rfl⟩⟩⟩).elim

theorem compact_free_gauge_uniform {M G : Type*} [MetricSpace M] [Group G] [Finite G] [MulAction G M]
    (S : Set M) (hS : IsCompact S) (hc : ∀ g : G,Continuous (fun x : M => g • x))
    (hf : ∀ x∈S,FreeAt (G:=G) x) :
    ∃ δ : ℝ,0<δ ∧ S⊆SeparatedGauge (G:=G) δ := by
  let f : {g : G // g≠1}→M→ℝ := fun g x => dist (g.val • x) x
  have hc' : ∀ i,Continuous (f i) := fun i =>
    continuous_dist.comp ((hc i.val).prodMk continuous_id)
  have hpos : ∀ i x, x ∈ S → 0<f i x := by
    intro i x hx
    change 0<dist (i.val • x) x
    exact dist_pos.mpr (fun he => i.property (hf x hx i.val he))
  obtain ⟨δ,hd,hu⟩ := compact_finite_strict_positive_uniform S hS f hc' hpos
  exact ⟨δ,hd,fun x hx g hg=>hu ⟨g,hg⟩ x hx⟩

end
end GradedCoherentIntegration
