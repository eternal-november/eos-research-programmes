import Mathlib
namespace NativeQuotientBridge
universe u v w

section QuotientRelations
variable {S : Type*} {T : Type*} {Q : Type*} {R : Type*}
variable (q : S → Q) (r : T → R)
def GraphRel (h : Q → R) (s : S) (t : T) : Prop := r t = h (q s)

def TotalRel (P : S → T → Prop) : Prop := ∀ s, ∃ t, P s t
def Saturated (P : S → T → Prop) : Prop :=
  ∀ s s' t t', q s = q s' → r t = r t' → P s t → P s' t'
def Functional (P : S → T → Prop) : Prop :=
  ∀ s s' t t', q s = q s' → P s t → P s' t' → r t = r t'

theorem graph_total (hr : Function.Surjective r) (h : Q → R) :
    TotalRel (GraphRel q r h) := by
  intro s
  exact hr (h (q s))

theorem graph_saturated (h : Q → R) :
    Saturated q r (GraphRel q r h) := by
  intro s s' t t' hs ht hp
  unfold GraphRel at hp ⊢
  simpa only [← hs,← ht] using hp

theorem graph_functional (h : Q → R) :
    Functional q r (GraphRel q r h) := by
  intro s s' t t' hs hp hp'
  exact (hp.trans (congrArg h hs)).trans hp'.symm

noncomputable def descended (hq : Function.Surjective q) {P : S → T → Prop}
    (ht : TotalRel P) : Q → R :=
  fun a => r (Classical.choose (ht (Classical.choose (hq a))))

theorem descended_represents (hq : Function.Surjective q) {P : S → T → Prop}
    (ht : TotalRel P) (hsat : Saturated q r P) (hfun : Functional q r P)
    (s : S) (t : T) : P s t ↔ GraphRel q r (descended q r hq ht) s t := by
  let s0 := Classical.choose (hq (q s))
  have hs0 : q s0 = q s := Classical.choose_spec (hq (q s))
  let t0 := Classical.choose (ht s0)
  have hp0 : P s0 t0 := Classical.choose_spec (ht s0)
  constructor
  · intro hp
    change r t = r t0
    exact hfun s s0 t t0 hs0.symm hp hp0
  · intro he
    change r t = r t0 at he
    exact hsat s0 s t0 t hs0 he.symm hp0

theorem graph_unique (hq : Function.Surjective q) (hr : Function.Surjective r)
    (h k : Q → R) (he : ∀ s t, GraphRel q r h s t ↔ GraphRel q r k s t) : h = k := by
  funext a
  obtain ⟨s,rfl⟩ := hq a
  obtain ⟨t,ht⟩ := hr (h (q s))
  exact ht.symm.trans ((he s t).mp ht)

variable {U V : Type*} (p : U → V)
theorem composite_witness_fibre (h : Q → R) (k : R → V)
    (s : S) (u : U) (he : p u = k (h (q s))) :
    {t : T | GraphRel q r h s t ∧ GraphRel r p k t u} = {t | r t = h (q s)} := by
  ext t
  simp only [Set.mem_setOf_eq,GraphRel]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,he.trans (congrArg k h).symm⟩

theorem composite_witness_empty (h : Q → R) (k : R → V)
    (s : S) (u : U) (he : p u ≠ k (h (q s))) :
    {t : T | GraphRel q r h s t ∧ GraphRel r p k t u} = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false,Set.mem_setOf_eq,GraphRel,iff_false]
  intro hr
  exact he (hr.2.trans (congrArg k hr.1))

theorem quotient_readout_criterion {V : Type*} (hq : Function.Surjective q)
    (c : S → V) :
    (∃ h : Q → V, c = h ∘ q) ↔ ∀ s s', q s = q s' → c s = c s' := by
  constructor
  · rintro ⟨h,rfl⟩ s s' he
    exact congrArg h he
  · intro h
    classical
    refine ⟨fun a => c (Classical.choose (hq a)),?_⟩
    funext s
    exact h s _ (Classical.choose_spec (hq (q s))).symm
end QuotientRelations

section Actions
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
variable [MulAction G X] [MulAction G Y]
def Equivariant (f : X → Y) : Prop := ∀ (g : G) (x : X), f (g • x) = g • f x

theorem stabilizer_monotone (f : X → Y) (hf : Equivariant (G:=G) f)
    (x : X) (g : G) (h : g • x = x) : g • f x = f x := by
  rw [← hf g x,h]

theorem stabilizer_equal_inj (f : X → Y) (hf : Equivariant (G:=G) f)
    (hi : Function.Injective f) (x : X) (g : G) :
    g • x = x ↔ g • f x = f x := by
  constructor
  · exact stabilizer_monotone f hf x g
  · intro h
    apply hi
    rw [hf g x]
    exact h

theorem translate_well_defined (x0 : X) (y0 : Y)
    (h : ∀ g : G, g • x0 = x0 → g • y0 = y0)
    (a b : G) (he : a • x0 = b • x0) : a • y0 = b • y0 := by
  have h1 := congrArg (fun z : X => a⁻¹ • z) he
  change a⁻¹ • (a • x0) = a⁻¹ • (b • x0) at h1
  have h2 : (a⁻¹ * b) • x0 = x0 := by
    rw [smul_smul,inv_mul_cancel,one_smul,smul_smul] at h1
    exact h1.symm
  have he' := h (a⁻¹*b) h2
  have hh := congrArg (fun z : Y => a • z) he'
  change a • ((a⁻¹ * b) • y0) = a • y0 at hh
  rw [smul_smul,mul_inv_cancel_left] at hh
  exact hh.symm

theorem transitive_map_exists (x0 : X) (y0 : Y)
    (cover : ∀ x : X, ∃ g : G, g • x0 = x)
    (h : ∀ g : G, g • x0 = x0 → g • y0 = y0) :
    ∃ f : X → Y, Equivariant (G:=G) f ∧ f x0 = y0 := by
  classical
  let a : X → G := fun x => Classical.choose (cover x)
  have ha : ∀ x : X, a x • x0 = x := fun x => Classical.choose_spec (cover x)
  let f : X → Y := fun x => a x • y0
  refine ⟨f,?_,?_⟩
  · intro g x
    change a (g • x) • y0 = g • (a x • y0)
    rw [smul_smul]
    apply translate_well_defined x0 y0 h
    rw [ha, mul_smul,ha]
  · change a x0 • y0 = y0
    exact (translate_well_defined x0 y0 h (a x0) 1 (by simp [ha])).trans (one_smul G y0)

theorem equivariant_determined (x0 : X)
    (cover : ∀ x : X, ∃ g : G, g • x0 = x)
    (f g : X → Y) (hf : Equivariant (G:=G) f) (hg : Equivariant (G:=G) g)
    (he : f x0 = g x0) : f = g := by
  funext x
  obtain ⟨a,rfl⟩ := cover x
  rw [hf,hg,he]

theorem transitive_section_iff (q : X → Y) (hq : Equivariant (G:=G) q) (y0 : Y)
    (cover : ∀ y : Y, ∃ g : G, g • y0 = y) :
    (∃ s : Y → X, Equivariant (G:=G) s ∧ q ∘ s = id) ↔
    ∃ x : X, q x = y0 ∧ ∀ g : G, g • y0 = y0 → g • x = x := by
  constructor
  · rintro ⟨s,hs,hi⟩
    refine ⟨s y0,congrFun hi y0,?_⟩
    intro g he
    rw [← hs g y0,he]
  · rintro ⟨x,hx,hs⟩
    obtain ⟨s,hs',he⟩ := transitive_map_exists y0 x cover hs
    refine ⟨s,hs',?_⟩
    apply equivariant_determined y0 cover
    · intro g y
      change q (s (g • y)) = g • q (s y)
      rw [hs',hq]
    · intro g y; rfl
    · change q (s y0) = y0
      rw [he,hx]

theorem transitive_lift_iff {Z : Type*} [MulAction G Z] (r : Y → Z)
    (hr : Equivariant (G:=G) r) (t : X → Z) (ht : Equivariant (G:=G) t)
    (x0 : X) (cover : ∀ x : X, ∃ g : G, g • x0 = x) :
    (∃ f : X → Y, Equivariant (G:=G) f ∧ r ∘ f = t) ↔
    ∃ y : Y, r y = t x0 ∧ ∀ g : G, g • x0 = x0 → g • y = y := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f x0,congrFun he x0,?_⟩
    exact stabilizer_monotone f hf x0
  · rintro ⟨y,hy,hs⟩
    obtain ⟨f,hf,he⟩ := transitive_map_exists x0 y cover hs
    refine ⟨f,hf,?_⟩
    apply equivariant_determined x0 cover
    · intro g x
      change r (f (g • x)) = g • r (f x)
      rw [hf,hr]
    · exact ht
    · change r (f x0) = t x0
      rw [he,hy]

theorem fixed_target_no_section (q : X → Y)
    (y : Y) (g : G) (hy : g • y = y)
    (hn : ∀ x : X, g • x ≠ x) :
    ¬ ∃ s : Y → X, Equivariant (G:=G) s ∧ q ∘ s = id := by
  rintro ⟨s,hs,hi⟩
  exact hn (s y) (by rw [← hs g y,hy])


def FreeAct (G : Type u) [Group G] (X : Type v) [MulAction G X] : Prop :=
  ∀ (g : G) (x : X), g • x = x → g = 1

theorem free_of_equivariant (f : X → Y) (hf : Equivariant (G:=G) f)
    (hy : FreeAct G Y) : FreeAct G X := by
  intro g x hx
  exact hy g (f x) (stabilizer_monotone f hf x g hx)

theorem free_power {I : Type*} [Nonempty I] (hx : FreeAct G X) :
    FreeAct G (I → X) := by
  intro g x h
  obtain ⟨i⟩ := ‹Nonempty I›
  apply hx g (x i)
  simpa using congrFun h i

theorem fixed_point_cannot_embed (f : X → Y) (hf : Equivariant (G:=G) f)
    (hy : FreeAct G Y) (x : X) (g : G) (hg : g ≠ 1) (hx : g • x = x) : False :=
  hg (hy g (f x) (stabilizer_monotone f hf x g hx))


theorem tuple_stabilizer {I : Type*} (x : I → X) (g : G) :
    g • x = x ↔ ∀ i, g • x i = x i := by
  constructor
  · intro h i; exact congrFun h i
  · intro h; funext i; exact h i

def baseExtension {I : Type*} (w : I → X) : Sum X I → X :=
  Sum.elim id w

theorem base_extension_stabilizer {I : Type*} (w : I → X) (g : G) :
    g • baseExtension w = baseExtension w ↔ ∀ x : X, g • x = x := by
  constructor
  · intro h x
    have he := congrFun h (Sum.inl x)
    exact he
  · intro h
    funext i
    exact h (baseExtension w i)

theorem base_extensions_distinct_orbits {I : Type*} (w v : I → X) (g : G)
    (h : g • baseExtension w = baseExtension v) : w = v := by
  have hf : ∀ x : X, g • x = x := by
    intro x; exact congrFun h (Sum.inl x)
  funext i
  have he : g • w i = v i := congrFun h (Sum.inr i)
  exact (hf (w i)).symm.trans he

variable {Q : Type*} {R : Type*} [MulAction G Q] [MulAction G R]
theorem graph_action (q : X → Q) (r : Y → R) (h : Q → R)
    (hq : Equivariant (G:=G) q) (hr : Equivariant (G:=G) r)
    (hh : Equivariant (G:=G) h) (g : G) (x : X) (y : Y)
    (he : GraphRel q r h x y) : GraphRel q r h (g • x) (g • y) := by
  unfold GraphRel at he ⊢
  rw [hq,hr,hh,he]

theorem action_graph_descends (q : X → Q) (r : Y → R) (h : Q → R)
    (hq : Equivariant (G:=G) q) (hr : Equivariant (G:=G) r)
    (sq : Function.Surjective q) (sr : Function.Surjective r)
    (he : ∀ (g : G) (x : X) (y : Y), GraphRel q r h x y → GraphRel q r h (g • x) (g • y)) :
    Equivariant (G:=G) h := by
  intro g a
  obtain ⟨x,rfl⟩ := sq a
  obtain ⟨y,hy⟩ := sr (h (q x))
  have he' := he g x y hy
  unfold GraphRel at he'
  rw [hq,hr,hy] at he'
  exact he'.symm
end Actions

section WeightedEnergy
variable {I : Type*} [Fintype I]
def energy (w x : I → ℝ) := ∑ i, w i * (x i)^2
def pairing (w x y : I → ℝ) := ∑ i, w i * x i * y i

theorem expansion (w x y : I → ℝ) :
    energy w (fun i => x i+y i) = energy w x + energy w y + 2*pairing w x y := by
  unfold energy pairing
  calc
    _ = ∑ i, (w i*(x i)^2 + w i*(y i)^2 + 2*(w i*x i*y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem weighted_nonnegative (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ energy w x := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (sq_nonneg _)

theorem weighted_zero_iff (w x : I → ℝ) (hw : ∀ i, 0 < w i) :
    energy w x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : ∀ i ∈ Finset.univ, w i*(x i)^2=0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))).mp h
    funext i
    have he := h' i (Finset.mem_univ i)
    exact (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (hw i)))
  · rintro rfl; simp [energy]

theorem orthogonal_minimum (w r s : I → ℝ) (hw : ∀ i, 0 < w i)
    (ho : pairing w r s = 0) :
    energy w r ≤ energy w (fun i => r i+s i) ∧
      (energy w r = energy w (fun i => r i+s i) ↔ s=0) := by
  rw [expansion,ho]
  simp only [mul_zero,add_zero]
  constructor
  · linarith [weighted_nonnegative w s (fun i => le_of_lt (hw i))]
  · constructor
    · intro h; exact (weighted_zero_iff w s hw).mp (by linarith)
    · intro h; simp [h,energy]

theorem all_centres_separate (w x y : I → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ b : I → ℝ, energy w (fun i => x i-b i) = energy w (fun i => y i-b i)) :
    x=y := by
  have he := h x
  have hx : (fun i => x i-x i) = 0 := by funext i; simp
  rw [hx] at he
  have he0 : energy w (fun i => y i-x i) = 0 := by simpa [energy] using he.symm
  have hz := (weighted_zero_iff w _ hw).mp he0
  funext i
  have e := congrFun hz i
  change y i-x i=0 at e
  linarith
end WeightedEnergy

section Gauge
def shift {I : Type*} (t : ℝ) (u : I → ℝ) : I → ℝ := fun i => u i + t

theorem shift_zero {I : Type*} (u : I → ℝ) : shift 0 u = u := by
  funext i; simp [shift]

theorem shift_add {I : Type*} (s t : ℝ) (u : I → ℝ) :
    shift s (shift t u) = shift (s+t) u := by
  funext i; simp [shift]; ring

theorem shift_free {I : Type*} [Nonempty I] (t : ℝ) (u : I → ℝ)
    (h : shift t u = u) : t = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have he := congrFun h i
  change u i + t = u i at he
  linarith

theorem no_invariant_choice {I Q : Type*} [Nonempty I] [Nonempty Q]
    (s : Q → I → ℝ) : ¬ ∀ q t, shift t (s q) = s q := by
  intro h
  obtain ⟨q⟩ := ‹Nonempty Q›
  have he := shift_free 1 (s q) (h q 1)
  norm_num at he

variable (u0 u1 u2 u3 : ℝ)
def costA : ℝ := (u1-u0-1)^2 + (u1-u2)^2 + (u3-u2-1)^2 + (u0-u3)^2
def costB : ℝ := (u1-u0)^2 + (u1-u2-1)^2 + (u3-u2)^2 + (u0-u3-1)^2

theorem cycle_law : (u1-u0)-(u1-u2)+(u3-u2)+(u0-u3)=0 := by ring

theorem costA_complete_square :
    costA u0 u1 u2 u3 = 1 + (u1-u0-1/2)^2 + (u1-u2-1/2)^2 +
      (u3-u2-1/2)^2 + (u0-u3+1/2)^2 := by
  unfold costA
  ring

theorem costA_lower : 1 ≤ costA u0 u1 u2 u3 := by
  rw [costA_complete_square]
  linarith [sq_nonneg (u1-u0-1/2),sq_nonneg (u1-u2-1/2),
    sq_nonneg (u3-u2-1/2),sq_nonneg (u0-u3+1/2)]

theorem costB_lower : 0 ≤ costB u0 u1 u2 u3 := by
  unfold costB
  positivity

theorem costA_min_witness (a : ℝ) : costA a (a+1/2) a (a+1/2) = 1 := by
  unfold costA
  ring
theorem costB_min_witness (a : ℝ) : costB a a (a-1) (a-1) = 0 := by
  unfold costB
  ring

theorem costA_exact :
    costA u0 u1 u2 u3 = 1 ↔ u1=u0+1/2 ∧ u2=u0 ∧ u3=u0+1/2 := by
  constructor
  · intro h
    rw [costA_complete_square] at h
    have h₁ : (u1-u0-1/2)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0-1/2),sq_nonneg (u1-u2-1/2),
        sq_nonneg (u3-u2-1/2),sq_nonneg (u0-u3+1/2)]
    have h₂ : (u1-u2-1/2)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0-1/2),sq_nonneg (u1-u2-1/2),
        sq_nonneg (u3-u2-1/2),sq_nonneg (u0-u3+1/2)]
    have h₃ : (u3-u2-1/2)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0-1/2),sq_nonneg (u1-u2-1/2),
        sq_nonneg (u3-u2-1/2),sq_nonneg (u0-u3+1/2)]
    have z₁ : u1-u0-1/2=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₁
    have z₂ : u1-u2-1/2=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₂
    have z₃ : u3-u2-1/2=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact costA_min_witness _

theorem costB_exact :
    costB u0 u1 u2 u3 = 0 ↔ u1=u0 ∧ u2=u0-1 ∧ u3=u0-1 := by
  constructor
  · intro h
    unfold costB at h
    have h₁ : (u1-u0)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0),sq_nonneg (u1-u2-1),sq_nonneg (u3-u2),sq_nonneg (u0-u3-1)]
    have h₂ : (u1-u2-1)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0),sq_nonneg (u1-u2-1),sq_nonneg (u3-u2),sq_nonneg (u0-u3-1)]
    have h₃ : (u3-u2)^2 = 0 := by
      nlinarith [sq_nonneg (u1-u0),sq_nonneg (u1-u2-1),sq_nonneg (u3-u2),sq_nonneg (u0-u3-1)]
    have z₁ : u1-u0=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₁
    have z₂ : u1-u2-1=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₂
    have z₃ : u3-u2=0 := by simpa only [pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] using h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact costB_min_witness _
theorem mixed_lower (l : ℝ) (choice : Bool) :
    min 1 l ≤ if choice then costA u0 u1 u2 u3 else l+costB u0 u1 u2 u3 := by
  cases choice
  · simp only [Bool.false_eq_true,if_false]
    have h := min_le_right (1:ℝ) l
    linarith [costB_lower u0 u1 u2 u3]
  · simp only [if_true]
    exact le_trans (min_le_left _ _) (costA_lower u0 u1 u2 u3)

theorem mixed_minimum_exists (l : ℝ) :
    ∃ (choice : Bool) (a b c d : ℝ),
      (if choice then costA a b c d else l+costB a b c d) = min 1 l := by
  by_cases h : 1 ≤ l
  · refine ⟨true,0,1/2,0,1/2,?_⟩
    simp [costA,min_eq_left h]
    norm_num
  · refine ⟨false,0,0,-1,-1,?_⟩
    have hl : l ≤ 1 := le_of_lt (lt_of_not_ge h)
    simp [costB,min_eq_right hl]

theorem A_can_minimize_iff (l : ℝ) :
    (∃ a b c d, costA a b c d = min 1 l) ↔ 1 ≤ l := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    exact le_trans (by rw [← h]; exact costA_lower _ _ _ _) (min_le_right _ _)
  · intro h
    refine ⟨0,1/2,0,1/2,?_⟩
    rw [min_eq_left h]
    norm_num [costA]

theorem B_can_minimize_iff (l : ℝ) :
    (∃ a b c d, l+costB a b c d = min 1 l) ↔ l ≤ 1 := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    have he := min_le_left (1:ℝ) l
    linarith [costB_lower a b c d]
  · intro h
    refine ⟨0,0,-1,-1,?_⟩
    rw [min_eq_right h]
    simp [costB]

-- Explicit parity quotient automorphism obstruction at the arithmetic level.
theorem odd_lift_not_involution (x : Fin 4) (h : x.val % 2 = 1) :
    (2*x.val) % 4 ≠ 0 := by omega
end Gauge
end NativeQuotientBridge
