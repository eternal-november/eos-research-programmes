import Mathlib

set_option autoImplicit false

/-! The finite exact semantic core: no runtime observations, controller synthesis,
or claims that a source/target actually supplies these rows. An index can carry
one binding, persistent law and authorized resolver; composition never projects it. -/

namespace BinderIndexed

open scoped BigOperators

universe u v
variable {I : Type u} {X Y Z T : Type v}

/-- Supported returns include supported nulls. Adverse marks are a separate
supported grade (e.g. an actual required nonreturn). Weights are unnormalized
physical return masses, not frequencies of logical branches. -/
structure Cut (I : Type u) (X Y : Type v) [Fintype Y] where
  returns : I → X → Y → Prop
  adverse : I → X → Prop
  weight : I → X → Y → ℝ
  nonneg : ∀ i x y, 0 ≤ weight i x y
  supported : ∀ i x y, 0 < weight i x y → returns i x y
  total_le : ∀ i x, (∑ y, weight i x y) ≤ 1

section Finite
variable [Fintype Y] [Fintype Z]

noncomputable def Cut.comp (a : Cut I X Y) (c : Cut I Y Z) : Cut I X Z where
  returns i x z := ∃ y, a.returns i x y ∧ c.returns i y z
  adverse i x := a.adverse i x ∨ ∃ y, a.returns i x y ∧ c.adverse i y
  weight i x z := ∑ y, a.weight i x y * c.weight i y z
  nonneg i x z := Finset.sum_nonneg fun y _ => mul_nonneg (a.nonneg i x y) (c.nonneg i y z)
  supported i x z h := by
    by_contra hn
    have hz : ∀ y, a.weight i x y * c.weight i y z = 0 := by
      intro y
      by_contra hy
      have hp : 0 < a.weight i x y * c.weight i y z :=
        lt_of_le_of_ne (mul_nonneg (a.nonneg i x y) (c.nonneg i y z)) (Ne.symm hy)
      rcases mul_pos_iff.mp hp with hp | hp
      · exact hn ⟨y, a.supported i x y hp.1, c.supported i y z hp.2⟩
      · exact (not_lt_of_ge (a.nonneg i x y)) hp.1
    simp [hz] at h
  total_le i x := by
    calc
      (∑ z, ∑ y, a.weight i x y * c.weight i y z) =
          ∑ y, ∑ z, a.weight i x y * c.weight i y z := Finset.sum_comm
      _ = ∑ y, a.weight i x y * (∑ z, c.weight i y z) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ y, a.weight i x y := by
        apply Finset.sum_le_sum
        intro y _
        simpa using mul_le_mul_of_nonneg_left (c.total_le i y) (a.nonneg i x y)
      _ ≤ 1 := a.total_le i x

def Cut.sureBad (a : Cut I X Y) (U : I → Y → Prop) (i : I) (x : X) : Prop :=
  a.adverse i x ∨ ∃ y, a.returns i x y ∧ U i y

noncomputable def Cut.weighted (a : Cut I X Y) (g : I → Y → ℝ) (i : I) (x : X) : ℝ :=
  ∑ y, a.weight i x y * g i y

noncomputable def indicator (V : I → Y → Prop) (i : I) (y : Y) : ℝ :=
  @ite ℝ (V i y) (Classical.propDecidable _) 1 0

def Cut.positive (a : Cut I X Y) (V : I → Y → Prop) (i : I) (x : X) : Prop :=
  0 < a.weighted (indicator V) i x

/-- A common scalar for every lost outcome, if that is the authored payoff.
Otherwise real terminal marks must be kept in the carrier before scoring. -/
noncomputable def Cut.totalValue (a : Cut I X Y) (g : I → Y → ℝ)
    (missing : I → ℝ) (i : I) (x : X) : ℝ :=
  a.weighted g i x + (1 - a.weighted (fun _ _ => 1) i x) * missing i

theorem Cut.sureBad_comp (a : Cut I X Y) (c : Cut I Y Z)
    (U : I → Z → Prop) (i : I) (x : X) :
    (a.comp c).sureBad U i x ↔ a.sureBad (c.sureBad U) i x := by
  simp only [Cut.sureBad, Cut.comp]
  aesop

theorem Cut.weighted_comp (a : Cut I X Y) (c : Cut I Y Z)
    (g : I → Z → ℝ) (i : I) (x : X) :
    (a.comp c).weighted g i x = a.weighted (c.weighted g) i x := by
  simp only [Cut.weighted, Cut.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Cut.positive_iff (a : Cut I X Y) (V : I → Y → Prop) (i : I) (x : X) :
    a.positive V i x ↔ ∃ y, 0 < a.weight i x y ∧ V i y := by
  classical
  constructor
  · intro h
    by_contra hn
    have hz : ∀ y, a.weight i x y * indicator V i y = 0 := by
      intro y
      by_cases hv : V i y
      · have he : a.weight i x y = 0 :=
          le_antisymm (le_of_not_gt (fun hw => hn ⟨y, hw, hv⟩)) (a.nonneg i x y)
        simp [he]
      · simp [indicator, hv]
    simp [Cut.positive, Cut.weighted, hz] at h
  · rintro ⟨y, hy, hv⟩
    have hle : a.weight i x y * indicator V i y ≤ a.weighted (indicator V) i x := by
      unfold Cut.weighted
      apply Finset.single_le_sum (f := fun t => a.weight i x t * indicator V i t)
      · intro t _
        apply mul_nonneg (a.nonneg i x t)
        by_cases ht : V i t <;> simp [indicator, ht]
      · exact Finset.mem_univ y
    simpa [Cut.positive, indicator, hv] using lt_of_lt_of_le
      (show 0 < a.weight i x y * indicator V i y by simpa [indicator, hv]) hle

theorem Cut.positive_comp (a : Cut I X Y) (c : Cut I Y Z)
    (V : I → Z → Prop) (i : I) (x : X) :
    (a.comp c).positive V i x ↔ a.positive (c.positive V) i x := by
  classical
  simp only [Cut.positive_iff]
  constructor
  · rintro ⟨z, hz, hv⟩
    change 0 < ∑ y, a.weight i x y * c.weight i y z at hz
    by_contra hn
    have he : ∀ y, a.weight i x y * c.weight i y z = 0 := by
      intro y
      by_contra he
      have hp := lt_of_le_of_ne
        (mul_nonneg (a.nonneg i x y) (c.nonneg i y z)) (Ne.symm he)
      rcases mul_pos_iff.mp hp with hp | hp
      · exact hn ⟨y, hp.1, z, hp.2, hv⟩
      · exact (not_lt_of_ge (a.nonneg i x y)) hp.1
    simp [he] at hz
  · rintro ⟨y, hy, z, hz, hv⟩
    refine ⟨z, ?_, hv⟩
    apply lt_of_lt_of_le (mul_pos hy hz)
    exact Finset.single_le_sum
      (f := fun t => a.weight i x t * c.weight i t z)
      (fun t _ => mul_nonneg (a.nonneg i x t) (c.nonneg i t z)) (Finset.mem_univ y)

theorem Cut.totalValue_comp (a : Cut I X Y) (c : Cut I Y Z)
    (g : I → Z → ℝ) (missing : I → ℝ) (i : I) (x : X) :
    (a.comp c).totalValue g missing i x = a.totalValue (c.totalValue g missing) missing i x := by
  rw [Cut.totalValue, Cut.weighted_comp, Cut.weighted_comp, Cut.totalValue]
  simp only [Cut.totalValue, Cut.weighted]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Reflection of a null positive-event test is a zero mass at every
demanded endpoint, not impossibility or absence from the supported relation. -/
theorem Cut.sure_null_iff (a : Cut I X Y) (V : I → Y → Prop) (i : I) (x : X) :
    (a.sureBad V i x ∧ a.weighted (indicator V) i x = 0) ↔
      (a.sureBad V i x ∧ ∀ y, V i y → a.weight i x y = 0) := by
  constructor
  · rintro ⟨hs, hz⟩
    refine ⟨hs, fun y hy => ?_⟩
    apply le_antisymm _ (a.nonneg i x y)
    apply le_of_not_gt
    intro hp
    have hh := (Cut.positive_iff a V i x).mpr ⟨y, hp, hy⟩
    change 0 < a.weighted (indicator V) i x at hh
    rw [hz] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    unfold Cut.weighted
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : V i y
    · simp [indicator, hy, hz y hy]
    · simp [indicator, hy]


/-- A demanded return can be physically supported even though no whole
two-cut route to it has positive mass. The null condition rules out a positive
weight product on every candidate route, while the first conjunct asks for a
supported joint witness, including at zero mass. -/
theorem Cut.supported_null_comp_iff (a : Cut I X Y) (c : Cut I Y Z)
    (V : I → Z → Prop) (i : I) (x : X) :
    ((∃ z, (a.comp c).returns i x z ∧ V i z) ∧ ¬(a.comp c).positive V i x) ↔
      (∃ y z, a.returns i x y ∧ c.returns i y z ∧ V i z) ∧
      (∀ y z, V i z → a.weight i x y = 0 ∨ c.weight i y z = 0) := by
  classical
  have hre : (∃ z, (a.comp c).returns i x z ∧ V i z) ↔
      (∃ y z, a.returns i x y ∧ c.returns i y z ∧ V i z) := by
    change (∃ z, (∃ y, a.returns i x y ∧ c.returns i y z) ∧ V i z) ↔ _
    aesop
  rw [hre, Cut.positive_comp]
  apply and_congr_right
  intro _
  simp only [Cut.positive_iff]
  constructor
  · intro h y z hz
    by_contra hzero
    have ha : a.weight i x y ≠ 0 := fun he => hzero (Or.inl he)
    have hc : c.weight i y z ≠ 0 := fun he => hzero (Or.inr he)
    exact h ⟨y, lt_of_le_of_ne (a.nonneg i x y) (Ne.symm ha),
      z, lt_of_le_of_ne (c.nonneg i y z) (Ne.symm hc), hz⟩
  · rintro h ⟨y, hy, z, hz, hv⟩
    rcases h y z hv with he | he
    · exact hy.ne' he
    · exact hz.ne' he

end Finite


section Charts
variable [Fintype Z]

/-- A proved deterministic proof-coordinate reading of the same actual carry.
It is not a newly delivered observation/command; qualification is external. -/
noncomputable def Cut.chart (q : I → Y → Z) : Cut I Y Z where
  returns i y z := z = q i y
  adverse _ _ := False
  weight i y z := @ite ℝ (z = q i y) (Classical.propDecidable _) 1 0
  nonneg i y z := by
    classical
    by_cases h : z = q i y <;> simp [h]
  supported i y z h := by
    classical
    by_contra hn
    simp [hn] at h
  total_le i y := by
    classical
    simp

theorem Cut.chart_sureBad (q : I → Y → Z) (U : I → Z → Prop) (i : I) (y : Y) :
    (Cut.chart q).sureBad U i y ↔ U i (q i y) := by
  simp [Cut.chart, Cut.sureBad]

theorem Cut.chart_weighted (q : I → Y → Z) (g : I → Z → ℝ) (i : I) (y : Y) :
    (Cut.chart q).weighted g i y = g i (q i y) := by
  classical
  simp [Cut.chart, Cut.weighted, ite_mul]

theorem Cut.chart_positive (q : I → Y → Z) (V : I → Z → Prop) (i : I) (y : Y) :
    (Cut.chart q).positive V i y ↔ V i (q i y) := by
  unfold Cut.positive
  rw [Cut.chart_weighted]
  by_cases h : V i (q i y) <;> simp [indicator, h]

theorem Cut.chart_totalValue (q : I → Y → Z) (g : I → Z → ℝ)
    (missing : I → ℝ) (i : I) (y : Y) :
    (Cut.chart q).totalValue g missing i y = g i (q i y) := by
  simp [Cut.totalValue, Cut.chart_weighted]

end Charts

section Selection
universe w1 w2 w3
variable {B : Type w1} {Theta : Type w2} {Resolver : Type w3}

/-- The actor chooses a binding without a law/resolver argument. The proof may
inspect the complete joint index; its readouts are not actor observations. -/
abbrev Index (B : Type w1) (Theta : Type w2) (Resolver : Type w3) :=
  B × Theta × Resolver

def admissibleChoice (scope : B → Theta → Resolver → Prop)
    (passes : Index B Theta Resolver → Prop) (b : B) : Prop :=
  (∃ θ z, scope b θ z) ∧ ∀ θ z, scope b θ z → passes (b, θ, z)

def select (scope : B → Theta → Resolver → Prop) (pin : B → Prop)
    (passes : Index B Theta Resolver → Prop) : Prop :=
  ∃ b, pin b ∧ admissibleChoice scope passes b

/-- Same binding, admissible law/resolver and actual root, on each side. This
compiles the three authored demands before closing the shared native choice. -/
theorem select_comp [Fintype Y] [Fintype Z]
    (a : Cut (Index B Theta Resolver) X Y) (c : Cut (Index B Theta Resolver) Y Z)
    (scope : B → Theta → Resolver → Prop) (pin : B → Prop)
    (root : Index B Theta Resolver → X)
    (U V : Index B Theta Resolver → Z → Prop) (g : Index B Theta Resolver → Z → ℝ)
    (missing floor : Index B Theta Resolver → ℝ) :
    select scope pin (fun i =>
      ¬(a.comp c).sureBad U i (root i) ∧
      ¬(a.comp c).positive V i (root i) ∧
      floor i ≤ (a.comp c).totalValue g missing i (root i)) ↔
    select scope pin (fun i =>
      ¬a.sureBad (c.sureBad U) i (root i) ∧
      ¬a.positive (c.positive V) i (root i) ∧
      floor i ≤ a.totalValue (c.totalValue g missing) missing i (root i)) := by
  simp only [Cut.sureBad_comp, Cut.positive_comp, Cut.totalValue_comp]

/-- Two independently qualified representations may share the same genuine
proof chart on their cut. For chart-readable continuations, equality of pushed
supported incidence, immediate adverse marks and exact atom weights suffices
for every common legal pin. This does not assert that a qualified chart or
native decoder can be recovered from all closed tests. -/
theorem select_common_chart [Fintype Y] [Fintype Z] [Fintype T]
    (a : Cut (Index B Theta Resolver) X Y) (a' : Cut (Index B Theta Resolver) X T)
    (q : Index B Theta Resolver → Y → Z) (q' : Index B Theta Resolver → T → Z)
    (scope : B → Theta → Resolver → Prop) (pin : B → Prop)
    (root : Index B Theta Resolver → X)
    (U V : Index B Theta Resolver → Z → Prop) (g : Index B Theta Resolver → Z → ℝ)
    (missing floor : Index B Theta Resolver → ℝ)
    (hs : ∀ b θ z, scope b θ z → ∀ t,
      (a.comp (Cut.chart q)).returns (b, θ, z) (root (b, θ, z)) t ↔
      (a'.comp (Cut.chart q')).returns (b, θ, z) (root (b, θ, z)) t)
    (hd : ∀ b θ z, scope b θ z →
      (a.adverse (b, θ, z) (root (b, θ, z)) ↔ a'.adverse (b, θ, z) (root (b, θ, z))))
    (hw : ∀ b θ z, scope b θ z → ∀ t,
      (a.comp (Cut.chart q)).weight (b, θ, z) (root (b, θ, z)) t =
      (a'.comp (Cut.chart q')).weight (b, θ, z) (root (b, θ, z)) t) :
    select scope pin (fun i =>
      ¬a.sureBad (fun j y => U j (q j y)) i (root i) ∧
      ¬a.positive (fun j y => V j (q j y)) i (root i) ∧
      floor i ≤ a.totalValue (fun j y => g j (q j y)) missing i (root i)) ↔
    select scope pin (fun i =>
      ¬a'.sureBad (fun j y => U j (q' j y)) i (root i) ∧
      ¬a'.positive (fun j y => V j (q' j y)) i (root i) ∧
      floor i ≤ a'.totalValue (fun j y => g j (q' j y)) missing i (root i)) := by
  have hlocal (b : B) (θ : Theta) (z : Resolver) (h : scope b θ z) :
      (¬a.sureBad (fun j y => U j (q j y)) (b, θ, z) (root (b, θ, z)) ∧
       ¬a.positive (fun j y => V j (q j y)) (b, θ, z) (root (b, θ, z)) ∧
       floor (b, θ, z) ≤ a.totalValue (fun j y => g j (q j y)) missing (b, θ, z) (root (b, θ, z))) ↔
      (¬a'.sureBad (fun j y => U j (q' j y)) (b, θ, z) (root (b, θ, z)) ∧
       ¬a'.positive (fun j y => V j (q' j y)) (b, θ, z) (root (b, θ, z)) ∧
       floor (b, θ, z) ≤ a'.totalValue (fun j y => g j (q' j y)) missing (b, θ, z) (root (b, θ, z))) := by
    let i : Index B Theta Resolver := (b, θ, z)
    have hbad (d : Cut (Index B Theta Resolver) X Z)
        (d' : Cut (Index B Theta Resolver) X Z)
        (ha : d.adverse i (root i) ↔ d'.adverse i (root i))
        (hr : ∀ t, d.returns i (root i) t ↔ d'.returns i (root i) t) :
        d.sureBad U i (root i) ↔ d'.sureBad U i (root i) := by
      simp only [Cut.sureBad, ha, hr]
    have heqW (pay : Index B Theta Resolver → Z → ℝ) :
        (a.comp (Cut.chart q)).weighted pay i (root i) =
        (a'.comp (Cut.chart q')).weighted pay i (root i) := by
      simp only [Cut.weighted, hw b θ z h, i]
    have h₁ : (a.comp (Cut.chart q)).sureBad U i (root i) ↔
        (a'.comp (Cut.chart q')).sureBad U i (root i) := by
      apply hbad _ _ _ (hs b θ z h)
      simpa [Cut.comp, Cut.chart, i] using hd b θ z h
    have h₂ : (a.comp (Cut.chart q)).positive V i (root i) ↔
        (a'.comp (Cut.chart q')).positive V i (root i) := by
      simp only [Cut.positive, heqW]
    have h₃ : (a.comp (Cut.chart q)).totalValue g missing i (root i) =
        (a'.comp (Cut.chart q')).totalValue g missing i (root i) := by
      simp only [Cut.totalValue, heqW]
    have sc {D : Type v} (r : Index B Theta Resolver → D → Z) :
        (Cut.chart r).sureBad U = fun j y => U j (r j y) := by
      funext j y
      exact propext (Cut.chart_sureBad r U j y)
    have pc {D : Type v} (r : Index B Theta Resolver → D → Z) :
        (Cut.chart r).positive V = fun j y => V j (r j y) := by
      funext j y
      exact propext (Cut.chart_positive r V j y)
    have wc {D : Type v} (r : Index B Theta Resolver → D → Z) :
        (Cut.chart r).totalValue g missing = fun j y => g j (r j y) := by
      funext j y
      exact Cut.chart_totalValue r g missing j y
    simp only [Cut.sureBad_comp, Cut.positive_comp, Cut.totalValue_comp, sc, pc, wc, i] at h₁ h₂ h₃
    simp only [h₁, h₂, h₃]
  constructor
  · rintro ⟨b, hp, he, ha⟩
    exact ⟨b, hp, he, fun θ z h => (hlocal b θ z h).mp (ha θ z h)⟩
  · rintro ⟨b, hp, he, ha⟩
    exact ⟨b, hp, he, fun θ z h => (hlocal b θ z h).mpr (ha θ z h)⟩

end Selection

section Reflection
universe u1 u2 u3
variable {B : Type u1} {D : Type u2} {Q : Type u3}

def covers (profiles : B → D → Prop) (tests : Finset D) (b : B) : Prop :=
  ∀ t ∈ tests, profiles b t

def answer (profiles : B → D → Prop) (tests : Finset D) (pin : B → Prop) : Prop :=
  ∃ b, pin b ∧ covers profiles tests b

/-- No number of closed conjunction tests detects reassignment of original
witness profiles. A singleton restriction distinguishes precisely when it is
authorized *and* separates the original per-binding incidence. -/
theorem closed_reindex_and_pin (profiles : B → D → Prop) (e : B ≃ B) :
    (∀ tests : Finset D,
      answer profiles tests (fun _ => True) ↔
      answer (fun b => profiles (e b)) tests (fun _ => True)) ∧
    (∀ (tests : Finset D) (b : B),
      (answer profiles tests (fun b' => b' = b) ↔
        answer (fun b' => profiles (e b')) tests (fun b' => b' = b)) ↔
      (covers profiles tests b ↔ covers profiles tests (e b))) := by
  constructor
  · intro tests
    constructor
    · rintro ⟨b, _, h⟩
      refine ⟨e.symm b, trivial, ?_⟩
      simpa [covers] using h
    · rintro ⟨b, _, h⟩
      exact ⟨e b, trivial, h⟩
  · intro tests b
    simp [answer, covers]

/-- Fiber answers are precisely the decision information for union-of-fiber
restrictions if the authentic single-fiber pins are actually legal for each
eligible conjunction. The reverse implication gives sufficiency for any
subfamily of the union restrictions, without requiring those pins. -/
theorem fiber_answers_iff_all_restrictions
    (profiles profiles' : B → D → Prop) (q : B → Q) (eligible : Finset D → Prop) :
    (∀ tests, eligible tests → ∀ C : Q → Prop,
      answer profiles tests (fun b => C (q b)) ↔ answer profiles' tests (fun b => C (q b))) ↔
    (∀ tests, eligible tests → ∀ v : Q,
      answer profiles tests (fun b => q b = v) ↔ answer profiles' tests (fun b => q b = v)) := by
  constructor
  · intro h tests he v
    exact h tests he (fun x => x = v)
  · intro h tests he C
    constructor
    · rintro ⟨b, hp, hd⟩
      obtain ⟨b', hq, hd'⟩ := (h tests he (q b)).mp ⟨b, rfl, hd⟩
      exact ⟨b', by simpa only [hq] using hp, hd'⟩
    · rintro ⟨b, hp, hd⟩
      obtain ⟨b', hq, hd'⟩ := (h tests he (q b)).mpr ⟨b, rfl, hd⟩
      exact ⟨b', by simpa only [hq] using hp, hd'⟩

/-- Independently forgetting detail on both sides of a joint cut is exact
against all adverse predicates iff the actual entry set is saturated in the
retained coordinate. Necessity uses singleton successor tests; for lawful
smaller vocabularies saturation is sufficient only. Here B can be a full
law/resolver/carry index, not the actor's observation. -/
theorem projected_hit_exact_iff (entry : B → Prop) (q : B → Q) :
    (∀ bad : B → Prop,
      (∃ x, entry x ∧ bad x) ↔
      (∃ x y, entry x ∧ bad y ∧ q x = q y)) ↔
    (∀ x y, q x = q y → entry x → entry y) := by
  constructor
  · intro h x y hq hx
    obtain ⟨t, ht, he⟩ := (h (fun z => z = y)).mpr ⟨x, y, hx, rfl, hq⟩
    simpa [he] using ht
  · intro h bad
    constructor
    · rintro ⟨x, he, hb⟩
      exact ⟨x, x, he, hb, rfl⟩
    · rintro ⟨x, y, he, hb, hq⟩
      exact ⟨y, h x y hq he, hb⟩

end Reflection

end BinderIndexed
