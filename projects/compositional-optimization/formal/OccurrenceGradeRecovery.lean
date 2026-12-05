import Mathlib

/- Exact finite occurrence-count core of the crossing-qualified evaluation
   theorem. Only scalar rational charges on actual dependent products.
   No assertion about the original categorical chart/evidence qualification. -/

namespace Confluence.Crossing
noncomputable section
open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

variable {B Y : Type*} [Fintype B] [Fintype Y] [DecidableEq B]
variable {I : Y → Type*} [∀ y, Fintype (I y)]
variable {X : B → Type*}

abbrev Charge (X : B → Type*) := (b : B) → X b → ℚ
abbrev Tuple (lab : (y : Y) → I y → B) (X : B → Type*) (y : Y) :=
  (i : I y) → X (lab y i)

def count (lab : (y : Y) → I y → B) : Matrix Y B ℚ :=
  fun y b => ((univ.filter (fun i : I y => lab y i = b)).card : ℚ)

def dot (a v : B → ℚ) : ℚ := ∑ b, a b * v b

def mul (N : Matrix Y B ℚ) (v : B → ℚ) : Y → ℚ :=
  fun y => dot (N y) v

def raw (lab : (y : Y) → I y → B) (d : Charge X) (y : Y) (w : Tuple lab X y) : ℚ :=
  ∑ i, d (lab y i) (w i)

def Covered (lab : (y : Y) → I y → B) : Prop :=
  ∀ b, ∃ y i, lab y i = b

def PureLabel (lab : (y : Y) → I y → B) (b : B) : Prop :=
  ∃ y, Nonempty (I y) ∧ ∀ i, lab y i = b

def ZeroRaw (lab : (y : Y) → I y → B) (d : Charge X) : Prop :=
  ∀ y w, raw lab d y w = 0

def NonposRaw (lab : (y : Y) → I y → B) (d : Charge X) : Prop :=
  ∀ y w, raw lab d y w ≤ 0

def Nonneg (c : Charge X) : Prop := ∀ b x, 0 ≤ c b x

def diff (c c' : Charge X) : Charge X := fun b x => c' b x - c b x

def Fit (lab : (y : Y) → I y → B) (c c' : Charge X) : Prop :=
  ∀ y w, raw lab c y w = raw lab c' y w

def Improves (lab : (y : Y) → I y → B) (c c' : Charge X) : Prop :=
  ∀ y w, raw lab c' y w ≤ raw lab c y w

def LocalImproves (c c' : Charge X) : Prop :=
  ∀ b x, c' b x ≤ c b x

theorem count_eq_sum (lab : (y : Y) → I y → B) (y : Y) (b : B) :
    count lab y b = ∑ i : I y, if lab y i = b then (1 : ℚ) else 0 := by
  simp [count, Finset.sum_filter]

theorem count_nonneg (lab : (y : Y) → I y → B) (y : Y) (b : B) :
    0 ≤ count lab y b := by
  simp [count]

theorem count_pos_of_occurrence (lab : (y : Y) → I y → B) (y : Y) (i : I y) :
    0 < count lab y (lab y i) := by
  unfold count
  have h : 0 < (univ.filter (fun j : I y => lab y j = lab y i)).card :=
    Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact_mod_cast h

theorem mul_count (lab : (y : Y) → I y → B) (v : B → ℚ) (y : Y) :
    mul (count lab) v y = ∑ i : I y, v (lab y i) := by
  classical
  unfold mul dot
  simp_rw [count_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem raw_const (lab : (y : Y) → I y → B) (v : B → ℚ) (y : Y)
    (w : Tuple lab X y) :
    raw lab (fun b (_ : X b) => v b) y w = mul (count lab) v y := by
  rw [mul_count]
  rfl

theorem raw_diff (lab : (y : Y) → I y → B) (c c' : Charge X)
    (y : Y) (w : Tuple lab X y) :
    raw lab (diff c c') y w = raw lab c' y w - raw lab c y w := by
  simp [raw, diff, Finset.sum_sub_distrib]

theorem fit_iff_zero (lab : (y : Y) → I y → B) (c c' : Charge X) :
    Fit lab c c' ↔ ZeroRaw lab (diff c c') := by
  constructor
  · intro h y w
    rw [raw_diff, h y w, sub_self]
  · intro h y w
    have hh := h y w
    rw [raw_diff] at hh
    linarith

theorem improves_iff_nonpos (lab : (y : Y) → I y → B) (c c' : Charge X) :
    Improves lab c c' ↔ NonposRaw lab (diff c c') := by
  constructor
  · intro h y w
    rw [raw_diff]
    linarith [h y w]
  · intro h y w
    have hh := h y w
    rw [raw_diff] at hh
    linarith

/-- Actual full dependent product: subtracting two rows that differ only
at a genuine occurrence isolates the local charge variation. -/
theorem constant_at_covered (lab : (y : Y) → I y → B) (base : (b : B) → X b)
    (d : Charge X) (cover : Covered lab) (h : ZeroRaw lab d) :
    ∀ b x, d b x = d b (base b) := by
  classical
  intro b x
  obtain ⟨y,i,hi⟩ := cover b
  subst b
  let w : Tuple lab X y := fun j => base (lab y j)
  let w' : Tuple lab X y := Function.update w i x
  have h0 := h y w
  have h1 := h y w'
  unfold raw at h0 h1
  rw [← Finset.sum_erase_add univ (fun j => d (lab y j) (w j)) (mem_univ i)] at h0
  rw [← Finset.sum_erase_add univ (fun j => d (lab y j) (w' j)) (mem_univ i)] at h1
  have he : (∑ j ∈ univ.erase i, d (lab y j) (w' j)) =
      ∑ j ∈ univ.erase i, d (lab y j) (w j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [w', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he] at h1
  have hh : w' i = x := Function.update_self i x w
  rw [hh] at h1
  change (∑ j ∈ univ.erase i, d (lab y j) (w j)) + d (lab y i) (base (lab y i)) = 0 at h0
  linarith

/-- Exact occurrence-derived kernel, not a postulated vector kernel. -/
theorem zeroRaw_iff_kernel (lab : (y : Y) → I y → B) (base : (b : B) → X b)
    (d : Charge X) (cover : Covered lab) :
    ZeroRaw lab d ↔ ∃ v : B → ℚ, (∀ b x, d b x = v b) ∧ ∀ y, mul (count lab) v y = 0 := by
  constructor
  · intro h
    let v : B → ℚ := fun b => d b (base b)
    have hc : ∀ b x, d b x = v b := constant_at_covered lab base d cover h
    refine ⟨v,hc,?_⟩
    intro y
    have hh := h y (fun i => base (lab y i))
    change (∑ i : I y, v (lab y i)) = 0 at hh
    rwa [mul_count]
  · rintro ⟨v,hv,hN⟩ y w
    rw [← hN y]
    unfold raw
    simp only [hv]
    exact (mul_count lab v y).symm

theorem fit_iff_kernel (lab : (y : Y) → I y → B) (base : (b : B) → X b)
    (c c' : Charge X) (cover : Covered lab) :
    Fit lab c c' ↔ ∃ v : B → ℚ, (∀ b x, c' b x - c b x = v b) ∧
        ∀ y, mul (count lab) v y = 0 := by
  rw [fit_iff_zero, zeroRaw_iff_kernel lab base (diff c c') cover]
  rfl

/-- Every rational perturbation is an attained difference of two strictly
positive original charge families, with the same dependent carrier. -/
theorem realize_difference (d : Charge X) :
    ∃ c c' : Charge X, (∀ b x, 0 < c b x) ∧ (∀ b x, 0 < c' b x) ∧ diff c c' = d := by
  refine ⟨fun b x => 1 + max 0 (-d b x), fun b x => 1 + max 0 (-d b x) + d b x, ?_,?_,?_⟩
  · intro b x
    have h := le_max_left 0 (-d b x)
    linarith
  · intro b x
    have h := le_max_right 0 (-d b x)
    linarith
  · funext b x
    simp [diff]

theorem nonposRaw_iff_attained_max (lab : (y : Y) → I y → B) (d : Charge X)
    (m : (b : B) → X b) (hm : ∀ b x, d b x ≤ d b (m b)) :
    NonposRaw lab d ↔ ∀ y, mul (count lab) (fun b => d b (m b)) y ≤ 0 := by
  constructor
  · intro h y
    rw [mul_count]
    exact h y (fun i => m (lab y i))
  · intro h y w
    unfold raw
    have hh := h y
    rw [mul_count] at hh
    exact (Finset.sum_le_sum (fun i _ => hm (lab y i) (w i))).trans hh

theorem exists_attained_max [∀ b, Fintype (X b)] (base : (b : B) → X b)
    (d : Charge X) : ∃ m : (b : B) → X b, ∀ b x, d b x ≤ d b (m b) := by
  classical
  have h : ∀ b, ∃ z : X b, ∀ x, d b x ≤ d b z := by
    intro b
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image univ (d b) ⟨base b,mem_univ _⟩
    exact ⟨z,fun x => hz x (mem_univ _)⟩
  choose m hm using h
  exact ⟨m,hm⟩

theorem improves_iff_attained_max (lab : (y : Y) → I y → B) (c c' : Charge X)
    (m : (b : B) → X b) (hm : ∀ b x, diff c c' b x ≤ diff c c' b (m b)) :
    Improves lab c c' ↔ ∀ y, mul (count lab) (fun b => diff c c' b (m b)) y ≤ 0 := by
  rw [improves_iff_nonpos, nonposRaw_iff_attained_max lab (diff c c') m hm]


section RowSpace
variable {Z : Type*} [Fintype Z]

def dotLin (v : B → ℚ) : (B → ℚ) →ₗ[ℚ] ℚ where
  toFun a := dot a v
  map_add' a b := by simp [dot,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by simp [dot,smul_eq_mul,mul_assoc,Finset.mul_sum]

def rowSpan (N : Matrix Y B ℚ) : Submodule ℚ (B → ℚ) :=
  Submodule.span ℚ (Set.range (fun y => N y))

theorem row_mem_span (N : Matrix Y B ℚ) (y : Y) : N y ∈ rowSpan N :=
  Submodule.subset_span ⟨y,rfl⟩

theorem dot_of_linear_form (f : (B → ℚ) →ₗ[ℚ] ℚ) (a : B → ℚ) :
    f a = dot a (fun b => f (Pi.single b 1)) := by
  classical
  have ha : a = ∑ b : B, a b • Pi.single (M := fun _ : B => ℚ) b 1 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite,Finset.sum_ite_eq']
  calc
    f a = f (∑ b : B, a b • Pi.single (M := fun _ : B => ℚ) b 1) := congrArg f ha
    _ = dot a (fun b => f (Pi.single b 1)) := by
      simp [dot,map_sum,smul_eq_mul]

theorem span_le_ker_dot (N : Matrix Y B ℚ) (v : B → ℚ)
    (h : ∀ y, mul N v y = 0) : rowSpan N ≤ (dotLin v).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact LinearMap.mem_ker.mpr (h y)

/-- Exact rational row-span criterion, with actual separating rational vector
obtained from a linear form outside the old span. -/
theorem rowSpan_le_iff_kernel (N : Matrix Y B ℚ) (N' : Matrix Z B ℚ) :
    rowSpan N' ≤ rowSpan N ↔
        ∀ v : B → ℚ, (∀ y, mul N v y = 0) → ∀ z, mul N' v z = 0 := by
  constructor
  · intro hs v h z
    exact LinearMap.mem_ker.mp (span_le_ker_dot N v h (hs (row_mem_span N' z)))
  · intro hk
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    by_contra hz
    obtain ⟨f,hf,hsub⟩ := Submodule.exists_le_ker_of_notMem hz
    let v : B → ℚ := fun b => f (Pi.single b 1)
    have hold : ∀ y, mul N v y = 0 := by
      intro y
      change dot (N y) v = 0
      rw [← dot_of_linear_form f (N y)]
      exact LinearMap.mem_ker.mp (hsub (row_mem_span N y))
    have hn := hk v hold z
    change dot (N' z) v = 0 at hn
    rw [← dot_of_linear_form f (N' z)] at hn
    exact hf hn

theorem rowSpan_top_iff_trivial_kernel (N : Matrix Y B ℚ) :
    rowSpan N = ⊤ ↔ ∀ v : B → ℚ, (∀ y, mul N v y = 0) → v = 0 := by
  constructor
  · intro hs v hv
    funext b
    have h : Pi.single (M := fun _ : B => ℚ) b 1 ∈ rowSpan N := by simp [hs]
    have hz : dot (Pi.single (M := fun _ : B => ℚ) b 1) v = 0 :=
      LinearMap.mem_ker.mp (span_le_ker_dot N v hv h)
    simpa [dot,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using hz
  · intro h
    apply top_unique
    intro a ha
    by_contra hn
    obtain ⟨f,hf,hsub⟩ := Submodule.exists_le_ker_of_notMem hn
    let v : B → ℚ := fun b => f (Pi.single b 1)
    have hv : ∀ y, mul N v y = 0 := by
      intro y
      change dot (N y) v = 0
      rw [← dot_of_linear_form f (N y)]
      exact LinearMap.mem_ker.mp (hsub (row_mem_span N y))
    have hz := h v hv
    apply hf
    rw [dot_of_linear_form f a]
    change dot a v = 0
    simp [hz,dot]

variable {J : Z → Type*} [∀ z, Fintype (J z)]

/-- Exact equality-reuse theorem for two genuine sets of addressed products.
Necessity ranges over actual nonnegative original charge families, not
unattained abstract coefficient vectors. -/
theorem fit_reuse_iff_rowSpan
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B)
    (base : (b : B) → X b) (cover : Covered lab) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Fit lab c c' → Fit lab' c c') ↔
      rowSpan (count lab') ≤ rowSpan (count lab) := by
  constructor
  · intro h
    apply (rowSpan_le_iff_kernel (count lab) (count lab')).mpr
    intro v hv z
    obtain ⟨c,c',hc,hc',hd⟩ := realize_difference (fun b (_ : X b) => v b)
    have ho : Fit lab c c' := by
      rw [fit_iff_zero,hd]
      intro y w
      rw [raw_const]
      exact hv y
    have hn := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    rw [fit_iff_zero,hd] at hn
    have hh := hn z (fun i => base (lab' z i))
    rwa [raw_const] at hh
  · intro hs c c' hc hc' ho
    obtain ⟨v,hv,hN⟩ := (fit_iff_kernel lab base c c' cover).mp ho
    have hNew := (rowSpan_le_iff_kernel (count lab) (count lab')).mp hs v hN
    rw [fit_iff_zero]
    intro z w
    unfold raw diff
    simp only [hv]
    rw [← mul_count]
    exact hNew z

theorem fit_reflects_local_iff_top_span (lab : (y : Y) → I y → B)
    (base : (b : B) → X b) (cover : Covered lab) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Fit lab c c' → c = c') ↔
      rowSpan (count lab) = ⊤ := by
  rw [rowSpan_top_iff_trivial_kernel]
  constructor
  · intro h v hv
    obtain ⟨c,c',hc,hc',hd⟩ := realize_difference (fun b (_ : X b) => v b)
    have ho : Fit lab c c' := by
      rw [fit_iff_zero,hd]
      intro y w
      rw [raw_const]
      exact hv y
    have he := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    funext b
    have hh := congrFun (congrFun hd b) (base b)
    simp [diff,he] at hh
    exact hh.symm
  · intro h c c' hc hc' ho
    obtain ⟨v,hv,hN⟩ := (fit_iff_kernel lab base c c' cover).mp ho
    have hz := h v hN
    funext b x
    have hd := hv b x
    simp [hz] at hd
    linarith

/-- For a genuinely restricted old charge fibre, the exact demand is
annihilation of the span of attainable pair differences. -/
theorem restricted_fibre_reuse (F : Set (B → ℚ)) (N' : Matrix Z B ℚ) :
    (∀ a ∈ F, ∀ a' ∈ F, ∀ z, mul N' a z = mul N' a' z) ↔
      ∀ z, Submodule.span ℚ {v : B → ℚ | ∃ a ∈ F, ∃ a' ∈ F, v = a - a'} ≤
        (dotLin (N' z)).ker := by
  have comm (a v : B → ℚ) : dot a v = dot v a := by
    simp only [dot,mul_comm]
  constructor
  · intro h z
    apply Submodule.span_le.mpr
    rintro v ⟨a,ha,a',ha',rfl⟩
    apply LinearMap.mem_ker.mpr
    change dot (a - a') (N' z) = 0
    change dotLin (N' z) (a - a') = 0
    rw [map_sub]
    change dot a (N' z) - dot a' (N' z) = 0
    rw [comm a,comm a']
    exact sub_eq_zero.mpr (h a ha a' ha' z)
  · intro h a ha a' ha' z
    have hm : a - a' ∈ Submodule.span ℚ {v : B → ℚ | ∃ a ∈ F, ∃ a' ∈ F, v = a - a'} :=
      Submodule.subset_span ⟨a,ha,a',ha',rfl⟩
    have hk := LinearMap.mem_ker.mp (h z hm)
    rw [map_sub] at hk
    change dot a (N' z) - dot a' (N' z) = 0 at hk
    rw [comm a,comm a'] at hk
    exact sub_eq_zero.mp hk

end RowSpace


section Directed
variable {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]

/-- Nonnegative row combinations, including the zero combination. -/
def ConicRow (N : Matrix Y B ℚ) (u : B → ℚ) : Prop :=
  ∃ a : Y → ℚ, (∀ y, 0 ≤ a y) ∧ (∀ b, u b = ∑ y, a y * N y b)

theorem dot_conicRow (N : Matrix Y B ℚ) (u D : B → ℚ)
    (h : ConicRow N u) (hN : ∀ y, mul N D y ≤ 0) : dot u D ≤ 0 := by
  obtain ⟨a,ha,hu⟩ := h
  unfold dot
  simp_rw [hu,Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum : (∑ y : Y, ∑ b : B, a y * N y b * D b) =
      ∑ y : Y, a y * mul N D y := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [mul,dot,Finset.mul_sum,mul_assoc]
  rw [hsum]
  exact Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (ha y) (hN y))

/-- A separating vector is constructed from actual missing pure-label
content points, not from an assumed counterexample to reflection. -/
theorem missing_pure_separator (lab : (y : Y) → I y → B) (b : B)
    (h : ¬ PureLabel lab b) :
    ∃ D : B → ℚ, D b = 1 ∧ (∀ z, mul (count lab) D z ≤ 0) := by
  classical
  let K : ℚ := 1 + ∑ y : Y, (Fintype.card (I y) : ℚ)
  have hK : 0 ≤ K := by
    unfold K
    have hz : 0 ≤ ∑ y : Y, (Fintype.card (I y) : ℚ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  let D : B → ℚ := fun c => if c = b then 1 else -K
  refine ⟨D,by simp [D],?_⟩
  intro y
  rw [mul_count]
  by_cases hn : (univ : Finset (I y)).Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hex : ∃ j : I y, lab y j ≠ b := by
      by_contra! hall
      exact h ⟨y,⟨i⟩,hall⟩
    obtain ⟨j,hj⟩ := hex
    have hd : ∀ c, D c ≤ 1 := by
      intro c
      by_cases hc : c = b <;> simp [D,hc] <;> linarith
    have hcard : ((univ.erase j).card : ℚ) ≤ K := by
      have hnat := Finset.card_le_card (Finset.erase_subset j (univ : Finset (I y)))
      have hc : ((univ.erase j).card : ℚ) ≤ Fintype.card (I y) := by
        exact_mod_cast (by simpa using hnat : (univ.erase j).card ≤ Fintype.card (I y))
      have htotal : (Fintype.card (I y) : ℚ) ≤ ∑ a : Y, (Fintype.card (I a) : ℚ) :=
        Finset.single_le_sum (f := fun a : Y => (Fintype.card (I a) : ℚ)) (fun a _ => by positivity) (mem_univ y)
      unfold K
      linarith
    calc
      ∑ i : I y, D (lab y i) =
          (∑ i ∈ univ.erase j, D (lab y i)) + D (lab y j) :=
        (Finset.sum_erase_add univ (fun i => D (lab y i)) (mem_univ j)).symm
      _ ≤ (∑ _i ∈ univ.erase j, (1 : ℚ)) + -K := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun i _ => hd (lab y i))
        · simp [D,hj]
      _ ≤ 0 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; linarith
  · have he : (univ : Finset (I y)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    simp

theorem pureLabel_forces_nonpos (lab : (y : Y) → I y → B) (b : B)
    (h : PureLabel lab b) (D : B → ℚ) (hN : ∀ y, mul (count lab) D y ≤ 0) :
    D b ≤ 0 := by
  obtain ⟨y,⟨i⟩,hy⟩ := h
  have hh := hN y
  rw [mul_count] at hh
  simp only [hy,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hh
  have hpos : (0 : ℚ) < Fintype.card (I y) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
  exact nonpos_of_mul_nonpos_right hh hpos

theorem pureLabel_iff_coordinate_cone (lab : (y : Y) → I y → B) (b : B) :
    PureLabel lab b ↔
      ConicRow (count lab) (Pi.single (M := fun _ : B => ℚ) b 1) := by
  classical
  constructor
  · rintro ⟨y,⟨i⟩,hy⟩
    have hp : 0 < count lab y b := by
      simpa [hy] using count_pos_of_occurrence lab y i
    let a : Y → ℚ := fun t => if t = y then (count lab y b)⁻¹ else 0
    refine ⟨a,?_,?_⟩
    · intro t
      by_cases ht : t = y <;> simp [a,ht,inv_nonneg.mpr hp.le]
    · intro c
      simp only [a,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
      by_cases hc : c = b
      · subst c
        simp [Pi.single_apply,inv_mul_cancel₀ hp.ne']
      · have hz : count lab y c = 0 := by
          rw [count_eq_sum]
          simp [hy,Ne.symm hc]
        simp [Pi.single_apply,hc,hz]
  · intro hc
    by_contra hp
    obtain ⟨D,hD,hN⟩ := missing_pure_separator lab b hp
    have hn := dot_conicRow (count lab) (Pi.single (M := fun _ : B => ℚ) b 1) D hc hN
    simp [dot,Pi.single_apply,ite_mul,Finset.sum_ite_eq',hD] at hn
    linarith

/-- Exact directed local reflection on full original nonnegative cost
families. Both failure witnesses have strictly positive local costs. -/
theorem improves_reflects_local_iff_pure
    [∀ b, Fintype (X b)] (lab : (y : Y) → I y → B) (base : (b : B) → X b) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Improves lab c c' → LocalImproves c c') ↔
      ∀ b, PureLabel lab b := by
  constructor
  · intro h b
    by_contra hb
    obtain ⟨D,hD,hN⟩ := missing_pure_separator lab b hb
    obtain ⟨c,c',hc,hc',hd⟩ := realize_difference (fun a (_ : X a) => D a)
    have ho : Improves lab c c' := by
      rw [improves_iff_nonpos,hd]
      intro y w
      rw [raw_const]
      exact hN y
    have hl := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho b (base b)
    have he := congrFun (congrFun hd b) (base b)
    change c' b (base b) - c b (base b) = D b at he
    rw [hD] at he
    linarith
  · intro hp c c' hc hc' ho b x
    obtain ⟨m,hm⟩ := exists_attained_max base (diff c c')
    have hN := (improves_iff_attained_max lab c c' m hm).mp ho
    have hb := pureLabel_forces_nonpos lab b (hp b) (fun b => diff c c' b (m b)) hN
    exact sub_nonpos.mp ((hm b x).trans hb)

theorem improves_reflects_local_iff_coordinate_cone
    [∀ b, Fintype (X b)] (lab : (y : Y) → I y → B) (base : (b : B) → X b) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Improves lab c c' → LocalImproves c c') ↔
      ∀ b, ConicRow (count lab) (Pi.single (M := fun _ : B => ℚ) b 1) := by
  rw [improves_reflects_local_iff_pure lab base]
  exact forall_congr' (pureLabel_iff_coordinate_cone lab)

/-- Uniform comparison reuse between two actual occurrence presentations is
exactly inclusion of their polar halfspaces on rational difference vectors. -/
theorem improves_reuse_iff_polar
    [∀ b, Fintype (X b)]
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B) (base : (b : B) → X b) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Improves lab c c' → Improves lab' c c') ↔
      ∀ D : B → ℚ, (∀ y, mul (count lab) D y ≤ 0) → ∀ z, mul (count lab') D z ≤ 0 := by
  constructor
  · intro h D hN z
    obtain ⟨c,c',hc,hc',hd⟩ := realize_difference (fun b (_ : X b) => D b)
    have ho : Improves lab c c' := by
      rw [improves_iff_nonpos,hd]
      intro y w
      rw [raw_const]
      exact hN y
    have hn := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    rw [improves_iff_nonpos,hd] at hn
    have hh := hn z (fun i => base (lab' z i))
    rwa [raw_const] at hh
  · intro h c c' hc hc' ho
    obtain ⟨m,hm⟩ := exists_attained_max base (diff c c')
    have hN := (improves_iff_attained_max lab c c' m hm).mp ho
    apply (improves_iff_attained_max lab' c c' m hm).mpr
    exact h _ hN

theorem improves_reuse_of_conic_rows
    [∀ b, Fintype (X b)]
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B) (base : (b : B) → X b)
    (h : ∀ z, ConicRow (count lab) (count lab' z)) :
    ∀ c c' : Charge X, Nonneg c → Nonneg c' → Improves lab c c' → Improves lab' c c' := by
  apply (improves_reuse_iff_polar lab lab' base).mpr
  intro D hN z
  exact dot_conicRow (count lab) (count lab' z) D (h z) hN

/-- Covered count fibres are antichains for the genuine original
coordinatewise charge order. -/
theorem count_fibre_antichain (lab : (y : Y) → I y → B)
    (cover : Covered lab) (a a' : B → ℚ) (hle : ∀ b, a b ≤ a' b)
    (h : ∀ y, mul (count lab) a y = mul (count lab) a' y) : a = a' := by
  funext b
  apply le_antisymm (hle b)
  by_contra! hlt
  obtain ⟨y,i,hi⟩ := cover b
  have hp : 0 < count lab y b := by simpa [hi] using count_pos_of_occurrence lab y i
  have hn : ∀ c, 0 ≤ count lab y c * (a' c - a c) := fun c =>
    mul_nonneg (count_nonneg lab y c) (sub_nonneg.mpr (hle c))
  have hsum : ∑ c, count lab y c * (a' c - a c) = 0 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h y).symm
  have hh := Finset.single_le_sum (f := fun c => count lab y c * (a' c - a c))
    (fun c _ => hn c) (mem_univ b)
  rw [hsum] at hh
  exact (not_lt_of_ge hh) (mul_pos hp (sub_pos.mpr hlt))

end Directed


section GeneralCone

def realDot (a v : B → ℝ) : ℝ := ∑ b, a b * v b

def realRowMap (lab : (y : Y) → I y → B) (a : Y → ℝ) : B → ℝ :=
  fun b => ∑ y, a y * (count lab y b : ℝ)

def realCone (lab : (y : Y) → I y → B) : ConvexCone ℝ (B → ℝ) where
  carrier := { u | ∃ a : Y → ℝ, (∀ y, 0 ≤ a y) ∧ realRowMap lab a = u }
  smul_mem' := by
    rintro r hr u ⟨a,ha,hau⟩
    refine ⟨fun y => r * a y, fun y => mul_nonneg hr.le (ha y), ?_⟩
    rw [← hau]
    funext b
    simp [realRowMap,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  add_mem' := by
    rintro u ⟨a,ha,hau⟩ v ⟨c,hc,hcv⟩
    refine ⟨fun y => a y + c y, fun y => add_nonneg (ha y) (hc y), ?_⟩
    rw [← hau,← hcv]
    funext b
    simp [realRowMap,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem rowMap_continuous (lab : (y : Y) → I y → B) :
    Continuous (realRowMap lab) := by
  apply continuous_pi
  intro b
  unfold realRowMap
  exact continuous_finset_sum _ (fun y _ => (continuous_apply y).mul continuous_const)

theorem realCone_zero (lab : (y : Y) → I y → B) : 0 ∈ realCone lab := by
  change ∃ a : Y → ℝ, (∀ y, 0 ≤ a y) ∧ realRowMap lab a = 0
  exact ⟨0,fun y => le_rfl,by funext b; simp [realRowMap]⟩

theorem realCone_row (lab : (y : Y) → I y → B) (y : Y) :
    (fun b => (count lab y b : ℝ)) ∈ realCone lab := by
  classical
  change ∃ a : Y → ℝ, (∀ y, 0 ≤ a y) ∧ realRowMap lab a = _
  refine ⟨Pi.single y 1, ?_,?_⟩
  · intro z
    by_cases hz : z = y <;> simp [Pi.single_apply,hz]
  · funext b
    simp [realRowMap,Pi.single_apply,ite_mul,Finset.sum_ite_eq']

theorem real_count_nonneg (lab : (y : Y) → I y → B) (y : Y) (b : B) :
    (0 : ℝ) ≤ count lab y b := by
  exact_mod_cast count_nonneg lab y b

theorem real_count_one_le_of_ne_zero (lab : (y : Y) → I y → B) (y : Y) (b : B)
    (h : count lab y b ≠ 0) : (1 : ℝ) ≤ count lab y b := by
  unfold count at *
  have hh : (univ.filter (fun i : I y => lab y i = b)).card ≠ 0 := by
    intro he
    apply h
    simp [he]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hh)

/-- Closedness of the actual nonnegative count cone, proved by genuine
bounded coefficient representatives on each bounded output neighbourhood.
Zero count rows are discarded, never treated as positive. -/
theorem realCone_closed (lab : (y : Y) → I y → B) :
    IsClosed ((realCone lab : ConvexCone ℝ (B → ℝ)) : Set (B → ℝ)) := by
  classical
  let K : Set (B → ℝ) := realCone lab
  change IsClosed K
  apply closure_eq_iff_isClosed.mp
  apply Set.Subset.antisymm _ subset_closure
  intro x hx
  let R : ℝ := ‖x‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let S : Set (Y → ℝ) := Set.Icc 0 (fun _ => R)
  have hS : IsCompact S := isCompact_Icc
  have hclosed : IsClosed (realRowMap lab '' S) :=
    (hS.image (rowMap_continuous lab)).isClosed
  have hsub : K ∩ Metric.ball x 1 ⊆ realRowMap lab '' S := by
    intro z hz
    obtain ⟨a,ha,haz⟩ := hz.1
    let a' : Y → ℝ := fun y => if ∀ b, count lab y b = 0 then 0 else a y
    have hmap : realRowMap lab a' = z := by
      rw [← haz]
      funext b
      unfold realRowMap
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hn : ∀ c, count lab y c = 0
      · simp [a',hn,hn b]
      · simp [a',hn]
    have hbnd : ∀ b, z b ≤ R := by
      intro b
      have hh : ‖z - x‖ < 1 := by
        simpa [Metric.mem_ball,dist_eq_norm] using hz.2
      have ht := norm_add_le (z - x) x
      rw [sub_add_cancel] at ht
      have hv := (Real.le_norm_self (z b)).trans (norm_le_pi_norm z b)
      dsimp [R]
      linarith
    refine ⟨a',⟨?_,?_⟩,hmap⟩
    · intro y
      by_cases hn : ∀ b, count lab y b = 0 <;> simp [a',hn,ha]
    · intro y
      by_cases hn : ∀ b, count lab y b = 0
      · simpa [a',hn] using hR
      · obtain ⟨b,hb⟩ := not_forall.mp hn
        have hpos := real_count_one_le_of_ne_zero lab y b hb
        have h1 : a y ≤ a y * (count lab y b : ℝ) := by
          nlinarith [ha y,hpos]
        have h2 : a y * (count lab y b : ℝ) ≤ z b := by
          rw [← haz]
          exact Finset.single_le_sum (f := fun y : Y =>
            a y * (count lab y b : ℝ))
            (fun y _ => mul_nonneg (ha y) (real_count_nonneg lab y b)) (mem_univ y)
        simpa [a',hn] using h1.trans (h2.trans (hbnd b))
  have hlocal : x ∈ closure (K ∩ Metric.ball x 1) := by
    apply mem_closure_iff.mpr
    intro o ho hxo
    have hopen : IsOpen (o ∩ Metric.ball x 1) := ho.inter Metric.isOpen_ball
    have hin : x ∈ o ∩ Metric.ball x 1 := ⟨hxo,Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨z,hz⟩ := mem_closure_iff.mp hx _ hopen hin
    exact ⟨z,⟨hz.1.1,⟨hz.2,hz.1.2⟩⟩⟩
  obtain ⟨a,ha,har⟩ := closure_minimal hsub hclosed hlocal
  exact ⟨a,ha.1,har⟩

theorem real_dot_of_linear_form (f : (B → ℝ) →ₗ[ℝ] ℝ) (a : B → ℝ) :
    f a = realDot a (fun b => f (Pi.single b 1)) := by
  classical
  have ha : a = ∑ b : B, a b • Pi.single (M := fun _ : B => ℝ) b 1 := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite,Finset.sum_ite_eq']
  calc
    f a = f (∑ b : B, a b • Pi.single (M := fun _ : B => ℝ) b 1) := congrArg f ha
    _ = _ := by simp [realDot,map_sum,smul_eq_mul]

theorem realCone_separate (lab : (y : Y) → I y → B) (u : B → ℝ)
    (hu : u ∉ realCone lab) :
    ∃ D : B → ℝ,
      (∀ y, realDot (fun b => (count lab y b : ℝ)) D ≤ 0) ∧ 0 < realDot u D := by
  obtain ⟨f,t,ht,hu'⟩ := geometric_hahn_banach_closed_point
      (realCone lab).convex (realCone_closed lab) hu
  have ht0 : 0 < t := by simpa using ht 0 (realCone_zero lab)
  let D : B → ℝ := fun b => f (Pi.single b 1)
  have hform : ∀ a : B → ℝ, f a = realDot a D :=
    real_dot_of_linear_form f.toLinearMap
  refine ⟨D,?_,?_⟩
  · intro y
    let r : B → ℝ := fun b => (count lab y b : ℝ)
    change realDot r D ≤ 0
    rw [← hform]
    by_contra! h
    let k : ℝ := (t + 1) / f r
    have hk : 0 < k := by dsimp [k]; positivity
    have hm := (realCone lab).smul_mem hk (realCone_row lab y)
    have hh := ht _ hm
    change f (k • r) < t at hh
    rw [map_smul,smul_eq_mul] at hh
    have he : k * f r = t + 1 := by
      dsimp [k]
      rw [div_mul_cancel₀ _ h.ne']
    rw [he] at hh
    linarith
  · rw [← hform]
    exact ht0.trans hu'

theorem realDot_cast (a v : B → ℚ) :
    realDot (fun b => (a b : ℝ)) (fun b => (v b : ℝ)) = (dot a v : ℝ) := by
  simp [realDot,dot,Rat.cast_sum,Rat.cast_mul]

/-- Any real separator for a rational nonnegative target can be lowered
slightly and rationalized, without breaking old weak inequalities.
This is why the counterexample is an attainable rational perturbation. -/
theorem rationalize_separator (lab : (y : Y) → I y → B) (u : B → ℚ)
    (hu : ∀ b, 0 ≤ u b) (D : B → ℝ)
    (hN : ∀ y, realDot (fun b => (count lab y b : ℝ)) D ≤ 0)
    (hD : 0 < realDot (fun b => (u b : ℝ)) D) :
    ∃ v : B → ℚ, (∀ y, mul (count lab) v y ≤ 0) ∧ 0 < dot u v := by
  classical
  let t := realDot (fun b => (u b : ℝ)) D
  let S : ℝ := ∑ b, (u b : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun b _ => by exact_mod_cast hu b)
  let e : ℝ := t / (2 * (S + 1))
  have he : 0 < e := by
    have ht : 0 < t := hD
    dsimp [e]
    positivity
  have hchoose : ∀ b : B, ∃ q : ℚ, D b - e < (q : ℝ) ∧ (q : ℝ) < D b := by
    intro b
    exact exists_rat_btwn (by linarith)
  choose v hv using hchoose
  refine ⟨v,?_,?_⟩
  · intro y
    have hh : realDot (fun b => (count lab y b : ℝ)) (fun b => (v b : ℝ)) ≤
        realDot (fun b => (count lab y b : ℝ)) D := by
      unfold realDot
      exact Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (hv b).2.le (real_count_nonneg lab y b))
    have ht := hh.trans (hN y)
    rw [realDot_cast] at ht
    exact_mod_cast ht
  · have hb : ∑ b, (u b : ℝ) * (D b - e) ≤
        realDot (fun b => (u b : ℝ)) (fun b => (v b : ℝ)) := by
      unfold realDot
      exact Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (hv b).1.le (by exact_mod_cast hu b))
    have h_eq : (∑ b, (u b : ℝ) * (D b - e)) = t - S * e := by
      simp [t,S,realDot,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
    have ht : 0 < t := hD
    have hden : 2 * (S + 1) ≠ 0 := by positivity
    have hprod : e * (2 * (S + 1)) = t := by
      dsimp [e]
      rw [div_mul_cancel₀ _ hden]
    have hpos : 0 < t - S * e := by nlinarith
    rw [h_eq] at hb
    have hh := hpos.trans_le hb
    rw [realDot_cast] at hh
    exact_mod_cast hh

theorem real_row_cone_iff_rational_polar (lab : (y : Y) → I y → B)
    (u : B → ℚ) (hu : ∀ b, 0 ≤ u b) :
    (fun b => (u b : ℝ)) ∈ realCone lab ↔
      ∀ D : B → ℚ, (∀ y, mul (count lab) D y ≤ 0) → dot u D ≤ 0 := by
  constructor
  · rintro ⟨a,ha,hau⟩ D hN
    have hh : realDot (fun b => (u b : ℝ)) (fun b => (D b : ℝ)) ≤ 0 := by
      rw [← hau]
      unfold realDot realRowMap
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have he : (∑ y : Y, ∑ b : B, a y * (count lab y b : ℝ) * (D b : ℝ)) =
          ∑ y : Y, a y * realDot (fun b => (count lab y b : ℝ)) (fun b => (D b : ℝ)) := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [realDot,Finset.mul_sum,mul_assoc]
      rw [he]
      apply Finset.sum_nonpos
      intro y hy
      apply mul_nonpos_of_nonneg_of_nonpos (ha y)
      rw [realDot_cast]
      exact_mod_cast hN y
    rw [realDot_cast] at hh
    exact_mod_cast hh
  · intro h
    by_contra! hm
    obtain ⟨D,hN,hD⟩ := realCone_separate lab _ hm
    obtain ⟨v,hv,hpos⟩ := rationalize_separator lab u hu D hN hD
    exact (not_lt_of_ge (h v hv)) hpos

variable {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]

/-- Exact cone-inclusion test for reuse of directed comparisons on the
entire attainable rational nonnegative-cost family. The cone is over
reals; its necessity supplies an actual rational difference witness. -/
theorem improves_reuse_iff_real_row_cone [∀ b, Fintype (X b)]
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B) (base : (b : B) → X b) :
    (∀ c c' : Charge X, Nonneg c → Nonneg c' → Improves lab c c' → Improves lab' c c') ↔
      ∀ z, (fun b => (count lab' z b : ℝ)) ∈ realCone lab := by
  rw [improves_reuse_iff_polar lab lab' base]
  constructor
  · intro h z
    apply (real_row_cone_iff_rational_polar lab (count lab' z) (count_nonneg lab' z)).mpr
    intro D hN
    exact h D hN z
  · intro h D hN z
    exact (real_row_cone_iff_rational_polar lab (count lab' z) (count_nonneg lab' z)).mp
      (h z) D hN

end GeneralCone


section IntegerWitnesses

abbrev IntCharge (X : B → Type*) := (b : B) → X b → ℤ

def intCastCharge (c : IntCharge X) : Charge X :=
  fun b x => (c b x : ℚ)

theorem intCast_nonneg (c : IntCharge X) (h : ∀ b x, 0 ≤ c b x) :
    Nonneg (intCastCharge c) := by
  intro b x
  change (0 : ℚ) ≤ (c b x : ℚ)
  exact_mod_cast h b x

theorem mul_scale (N : Matrix Y B ℚ) (k : ℚ) (v : B → ℚ) (y : Y) :
    mul N (fun b => k * v b) y = k * mul N v y := by
  unfold mul dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- All rational separating vectors for the homogeneous count tests
have an integral positive scaling, with explicit common denominator. -/
theorem scale_to_integral (v : B → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : B → ℤ, ∀ b, (w b : ℚ) = (k : ℚ) * v b := by
  classical
  let k : ℕ := ∏ b : B, (v b).den
  refine ⟨k,Finset.prod_pos (fun b _ => (v b).den_pos),
    fun b => ((∏ c ∈ univ.erase b, (v c).den : ℕ) : ℤ) * (v b).num,?_⟩
  intro b
  have hk : k = (∏ c ∈ univ.erase b, (v c).den) * (v b).den :=
    (Finset.prod_erase_mul univ (fun c => (v c).den) (mem_univ b)).symm
  rw [hk]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [← (v b).mul_den_eq_num]
  ring

theorem realize_scaled_integral (v : B → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∃ c c' : IntCharge X,
      (∀ b x, 0 < c b x) ∧ (∀ b x, 0 < c' b x) ∧
      diff (intCastCharge c) (intCastCharge c') = fun b _ => (k : ℚ) * v b := by
  obtain ⟨k,hk,w,hw⟩ := scale_to_integral v
  refine ⟨k,hk,fun b _ => 1 + max 0 (-w b),
    fun b _ => 1 + max 0 (-w b) + w b, ?_,?_,?_⟩
  · intro b x
    linarith [le_max_left 0 (-w b)]
  · intro b x
    linarith [le_max_right 0 (-w b)]
  · funext b x
    simp only [diff,intCastCharge,Int.cast_add,Int.cast_one]
    linarith [hw b]

variable {Z : Type*} [Fintype Z] {J : Z → Type*} [∀ z, Fintype (J z)]

/-- Equality-reuse classification for the genuine integral nonnegative cost
arrays, with necessity obtained by actual positive integral charge witnesses. -/
theorem int_fit_reuse_iff_rowSpan
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B)
    (base : (b : B) → X b) (cover : Covered lab) :
    (∀ c c' : IntCharge X, (∀ b x, 0 ≤ c b x) → (∀ b x, 0 ≤ c' b x) →
       Fit lab (intCastCharge c) (intCastCharge c') →
       Fit lab' (intCastCharge c) (intCastCharge c')) ↔
      rowSpan (count lab') ≤ rowSpan (count lab) := by
  constructor
  · intro h
    apply (rowSpan_le_iff_kernel (count lab) (count lab')).mpr
    intro v hv z
    obtain ⟨k,hk,c,c',hc,hc',hd⟩ := realize_scaled_integral (X := X) v
    have ho : Fit lab (intCastCharge c) (intCastCharge c') := by
      rw [fit_iff_zero,hd]
      intro y w
      rw [raw_const,mul_scale,hv y,mul_zero]
    have hn := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    rw [fit_iff_zero,hd] at hn
    have hh := hn z (fun i => base (lab' z i))
    rw [raw_const,mul_scale] at hh
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (mul_eq_zero.mp hh).resolve_left hkq
  · intro h c c' hc hc' ho
    exact (fit_reuse_iff_rowSpan lab lab' base cover).mpr h
      (intCastCharge c) (intCastCharge c') (intCast_nonneg c hc)
      (intCast_nonneg c' hc') ho

/-- Directed full cone classification for the original nonnegative integral
cost arrays. The real cone is exact here; failed reuse has an actual scaled
integer witness rather than merely a real vector. -/
theorem int_improves_reuse_iff_real_row_cone [∀ b, Fintype (X b)]
    (lab : (y : Y) → I y → B) (lab' : (z : Z) → J z → B) (base : (b : B) → X b) :
    (∀ c c' : IntCharge X, (∀ b x, 0 ≤ c b x) → (∀ b x, 0 ≤ c' b x) →
       Improves lab (intCastCharge c) (intCastCharge c') →
       Improves lab' (intCastCharge c) (intCastCharge c')) ↔
      ∀ z, (fun b => (count lab' z b : ℝ)) ∈ realCone lab := by
  constructor
  · intro h z
    apply (real_row_cone_iff_rational_polar lab (count lab' z) (count_nonneg lab' z)).mpr
    intro v hv
    obtain ⟨k,hk,c,c',hc,hc',hd⟩ := realize_scaled_integral (X := X) v
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    have ho : Improves lab (intCastCharge c) (intCastCharge c') := by
      rw [improves_iff_nonpos,hd]
      intro y w
      rw [raw_const,mul_scale]
      exact mul_nonpos_of_nonneg_of_nonpos hkq.le (hv y)
    have hn := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    rw [improves_iff_nonpos,hd] at hn
    have hh := hn z (fun i => base (lab' z i))
    rw [raw_const,mul_scale] at hh
    exact nonpos_of_mul_nonpos_right hh hkq
  · intro h c c' hc hc' ho
    exact (improves_reuse_iff_real_row_cone lab lab' base).mpr h
      (intCastCharge c) (intCastCharge c') (intCast_nonneg c hc)
      (intCast_nonneg c' hc') ho

theorem int_improves_reflects_local_iff_pure [∀ b, Fintype (X b)]
    (lab : (y : Y) → I y → B) (base : (b : B) → X b) :
    (∀ c c' : IntCharge X, (∀ b x, 0 ≤ c b x) → (∀ b x, 0 ≤ c' b x) →
      Improves lab (intCastCharge c) (intCastCharge c') →
      ∀ b x, c' b x ≤ c b x) ↔ ∀ b, PureLabel lab b := by
  constructor
  · intro h b
    by_contra hb
    obtain ⟨v,hv,hN⟩ := missing_pure_separator lab b hb
    obtain ⟨k,hk,c,c',hc,hc',hd⟩ := realize_scaled_integral (X := X) v
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    have ho : Improves lab (intCastCharge c) (intCastCharge c') := by
      rw [improves_iff_nonpos,hd]
      intro y w
      rw [raw_const,mul_scale]
      exact mul_nonpos_of_nonneg_of_nonpos hkq.le (hN y)
    have hh := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho b (base b)
    have he := congrFun (congrFun hd b) (base b)
    change (c' b (base b) : ℚ) - (c b (base b) : ℚ) = (k : ℚ) * v b at he
    rw [hv,mul_one] at he
    have hin : (c' b (base b) : ℚ) ≤ (c b (base b) : ℚ) := by exact_mod_cast hh
    linarith
  · intro h c c' hc hc' ho b x
    have hl := (improves_reflects_local_iff_pure lab base).mpr h
      (intCastCharge c) (intCastCharge c') (intCast_nonneg c hc)
      (intCast_nonneg c' hc') ho b x
    change (c' b x : ℚ) ≤ (c b x : ℚ) at hl
    exact_mod_cast hl

end IntegerWitnesses

section CarrierComparison
variable {X' : B → Type*}

/-- The actual factorable carrier maps feed the original row comparisons
by precomposition, not by equality of unrelated target costs. -/
def pullCharge (h : (b : B) → X b → X' b) (c' : Charge X') : Charge X :=
  fun b x => c' b (h b x)

def mapTuple (lab : (y : Y) → I y → B)
    (h : (b : B) → X b → X' b) (y : Y) (w : Tuple lab X y) : Tuple lab X' y :=
  fun i => h (lab y i) (w i)

theorem raw_pullCharge (lab : (y : Y) → I y → B)
    (h : (b : B) → X b → X' b) (c' : Charge X') (y : Y) (w : Tuple lab X y) :
    raw lab (pullCharge h c') y w = raw lab c' y (mapTuple lab h y w) := rfl

theorem factorable_comparison_iff_max
    (lab : (y : Y) → I y → B) (h : (b : B) → X b → X' b)
    (c : Charge X) (c' : Charge X') (m : (b : B) → X b)
    (hm : ∀ b x, c' b (h b x) - c b x ≤ c' b (h b (m b)) - c b (m b)) :
    (∀ y w, raw lab c' y (mapTuple lab h y w) ≤ raw lab c y w) ↔
      ∀ y, mul (count lab) (fun b => c' b (h b (m b)) - c b (m b)) y ≤ 0 := by
  change Improves lab c (pullCharge h c') ↔ _
  exact improves_iff_attained_max lab c (pullCharge h c') m hm

end CarrierComparison


section MinimalRecords

/-- Dimension of an actual finite set of row vectors over Q. -/
def finiteSpan (S : Finset (B → ℚ)) : Submodule ℚ (B → ℚ) :=
  Submodule.span ℚ (↑S : Set (B → ℚ))

theorem finiteSpan_insert (a : B → ℚ) (S : Finset (B → ℚ)) :
    finiteSpan (insert a S) = (ℚ ∙ a) ⊔ finiteSpan S := by
  classical
  simp [finiteSpan,Submodule.span_insert]

/-- Actual extra row records can be chosen from the demanded rows; their
number is exactly the additional rank. -/
theorem choose_minimal_rows (P : Submodule ℚ (B → ℚ)) (S : Finset (B → ℚ)) :
    ∃ T : Finset (B → ℚ), T ⊆ S ∧ P ⊔ finiteSpan T = P ⊔ finiteSpan S ∧
       Module.finrank ℚ ↥(P ⊔ finiteSpan S) = Module.finrank ℚ ↥P + T.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp, rfl,?_⟩
    have h0 : finiteSpan (∅ : Finset (B → ℚ)) = ⊥ := by
      unfold finiteSpan
      rw [Finset.coe_empty, Submodule.span_empty]
    rw [h0, sup_bot_eq]
    simp
  | insert a S ha ih =>
    obtain ⟨T,hT,heq,hr⟩ := ih
    let R : Submodule ℚ (B → ℚ) := P ⊔ finiteSpan S
    have hR : P ⊔ finiteSpan (insert a S) = R ⊔ (ℚ ∙ a) := by
      rw [finiteSpan_insert]
      dsimp [R]
      ac_rfl
    by_cases hm : a ∈ R
    · have hle : ℚ ∙ a ≤ R := (Submodule.span_singleton_le_iff_mem a R).mpr hm
      have hh : P ⊔ finiteSpan (insert a S) = R := hR.trans (sup_eq_left.mpr hle)
      refine ⟨T,hT.trans (Finset.subset_insert _ _),?_ ,?_⟩
      · exact heq.trans hh.symm
      · rw [hh]
        exact hr
    · have hna : a ∉ T := fun h => ha (hT h)
      have hzero : a ≠ 0 := fun h => hm (h ▸ R.zero_mem)
      have hd : Disjoint R (ℚ ∙ a) := Submodule.disjoint_span_singleton.mpr
        (fun haR => (hm haR).elim)
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq R (ℚ ∙ a)
      rw [hd.eq_bot,finrank_span_singleton hzero] at hdim
      simp only [finrank_bot,add_zero] at hdim
      refine ⟨insert a T,Finset.insert_subset_insert _ hT,?_ ,?_⟩
      · rw [finiteSpan_insert, hR]
        calc
          P ⊔ ((ℚ ∙ a) ⊔ finiteSpan T) =
              (P ⊔ finiteSpan T) ⊔ (ℚ ∙ a) := by ac_rfl
          _ = R ⊔ (ℚ ∙ a) := by rw [heq]
      · rw [hR, Finset.card_insert_of_notMem hna, hdim]
        change Module.finrank ℚ ↥(P ⊔ finiteSpan S) + 1 =
          Module.finrank ℚ ↥P + (T.card + 1)
        rw [hr]
        omega

theorem additional_rank_lower (P : Submodule ℚ (B → ℚ))
    (S G : Finset (B → ℚ)) (h : finiteSpan S ≤ P ⊔ finiteSpan G) :
    Module.finrank ℚ ↥(P ⊔ finiteSpan S) ≤ Module.finrank ℚ ↥P + G.card := by
  have hsub : P ⊔ finiteSpan S ≤ P ⊔ finiteSpan G := sup_le le_sup_left h
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P (finiteSpan G)
  have h3 : Module.finrank ℚ ↥(finiteSpan G) ≤ G.card := finrank_span_finset_le_card G
  omega

variable {Z : Type*} [Fintype Z]

/-- Apply the finite basis result to the actual new count rows, so the
extra tests are genuine demanded rows, not arbitrary abstract directions. -/
theorem choose_actual_new_rows (N : Matrix Y B ℚ) (N' : Matrix Z B ℚ) :
    ∃ T : Finset (B → ℚ), (∀ r ∈ T, ∃ z, r = N' z) ∧
      rowSpan N ⊔ finiteSpan T = rowSpan N ⊔ rowSpan N' ∧
      Module.finrank ℚ ↥(rowSpan N ⊔ rowSpan N') =
        Module.finrank ℚ ↥(rowSpan N) + T.card := by
  classical
  let S : Finset (B → ℚ) := univ.image (fun z => N' z)
  have hs : (↑S : Set (B → ℚ)) = Set.range (fun z : Z => N' z) := by
    ext r
    simp [S]
  have he : finiteSpan S = rowSpan N' := by simp [finiteSpan,rowSpan,hs]
  obtain ⟨T,hT,hEq,hR⟩ := choose_minimal_rows (rowSpan N) S
  refine ⟨T,?_,?_ ,?_⟩
  · intro r hr
    have hm := hT hr
    simp only [S,Finset.mem_image,mem_univ,true_and] at hm
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,hz.symm⟩
  · rwa [he] at hEq
  · rwa [he] at hR

end MinimalRecords


section SharpIntegerReflection

theorem int_fit_reflects_local_iff_top_span (lab : (y : Y) → I y → B)
    (base : (b : B) → X b) (cover : Covered lab) :
    (∀ c c' : IntCharge X, (∀ b x, 0 ≤ c b x) → (∀ b x, 0 ≤ c' b x) →
      Fit lab (intCastCharge c) (intCastCharge c') → c = c') ↔ rowSpan (count lab) = ⊤ := by
  constructor
  · intro h
    apply (rowSpan_top_iff_trivial_kernel (count lab)).mpr
    intro v hv
    obtain ⟨k,hk,c,c',hc,hc',hd⟩ := realize_scaled_integral (X := X) v
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have ho : Fit lab (intCastCharge c) (intCastCharge c') := by
      rw [fit_iff_zero,hd]
      intro y w
      rw [raw_const,mul_scale,hv y,mul_zero]
    have hh := h c c' (fun b x => (hc b x).le) (fun b x => (hc' b x).le) ho
    funext b
    have he := congrFun (congrFun hd b) (base b)
    simp [diff,hh] at he
    exact he.resolve_left hk.ne'
  · intro hs c c' hc hc' ho
    have he := (fit_reflects_local_iff_top_span lab base cover).mpr hs
       (intCastCharge c) (intCastCharge c') (intCast_nonneg c hc)
       (intCast_nonneg c' hc') ho
    funext b x
    have heq := congrFun (congrFun he b) x
    change (c b x : ℚ) = (c' b x : ℚ) at heq
    exact_mod_cast heq

theorem fit_and_local_improvement_forces_equal (lab : (y : Y) → I y → B)
    (base : (b : B) → X b) (cover : Covered lab)
    (c c' : Charge X) (hfit : Fit lab c c') (hle : LocalImproves c c') : c = c' := by
  obtain ⟨v,hv,hN⟩ := (fit_iff_kernel lab base c c' cover).mp hfit
  have hnon : ∀ b, v b ≤ (0 : B → ℚ) b := by
    intro b
    rw [← hv b (base b)]
    exact sub_nonpos.mpr (hle b (base b))
  have hmul : ∀ y, mul (count lab) v y = mul (count lab) (0 : B → ℚ) y := by
    intro y
    rw [hN y]
    simp [mul,dot]
  have hzero := count_fibre_antichain lab cover v 0 hnon hmul
  funext b x
  have hh := hv b x
  simp [hzero] at hh
  linarith

/-- When exact cost reflection fails on a covered family, there really
are two positive integral local families with identical crossed costs
and neither local identity-carrier cost comparison. -/
theorem rank_defect_actual_incomparable (lab : (y : Y) → I y → B)
    (base : (b : B) → X b) (cover : Covered lab)
    (hn : rowSpan (count lab) ≠ ⊤) :
    ∃ c c' : IntCharge X,
      (∀ b x, 0 < c b x) ∧ (∀ b x, 0 < c' b x) ∧
      Fit lab (intCastCharge c) (intCastCharge c') ∧
      ¬ LocalImproves (intCastCharge c) (intCastCharge c') ∧
      ¬ LocalImproves (intCastCharge c') (intCastCharge c) := by
  classical
  have hf : ¬ (∀ v : B → ℚ, (∀ y, mul (count lab) v y = 0) → v = 0) :=
    fun h => hn ((rowSpan_top_iff_trivial_kernel (count lab)).mpr h)
  push_neg at hf
  obtain ⟨v,hv,hne⟩ := hf
  obtain ⟨k,hk,c,c',hc,hc',hd⟩ := realize_scaled_integral (X := X) v
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have ho : Fit lab (intCastCharge c) (intCastCharge c') := by
    rw [fit_iff_zero,hd]
    intro y w
    rw [raw_const,mul_scale,hv y,mul_zero]
  have hdistinct : intCastCharge c ≠ intCastCharge c' := by
    intro he
    apply hne
    funext b
    have hh := congrFun (congrFun hd b) (base b)
    simp [diff,he] at hh
    exact hh.resolve_left hk.ne'
  refine ⟨c,c',hc,hc',ho,?_,?_⟩
  · intro hle
    exact hdistinct (fit_and_local_improvement_forces_equal lab base cover _ _ ho hle)
  · intro hle
    have hr : Fit lab (intCastCharge c') (intCastCharge c) := fun y w => (ho y w).symm
    exact hdistinct (fit_and_local_improvement_forces_equal lab base cover _ _ hr hle).symm

end SharpIntegerReflection

end
end Confluence.Crossing
