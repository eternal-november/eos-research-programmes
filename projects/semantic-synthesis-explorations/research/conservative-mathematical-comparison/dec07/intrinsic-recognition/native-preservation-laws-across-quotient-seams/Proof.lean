import Mathlib

namespace NativeQuotientLaws
open Finset
open scoped BigOperators

section Descent
variable {A B : Type*} {k n : ℕ}

abbrev Op (A : Type*) (k : ℕ) := (Fin k → A) → A

def Respects (q : A → B) (f : Op A k) : Prop :=
  ∀ x y : Fin k → A, (∀ i, q (x i) = q (y i)) → q (f x) = q (f y)

def Descends (q : A → B) (f : Op A k) (g : Op B k) : Prop :=
  ∀ x, q (f x) = g (q ∘ x)

theorem descends_respects (q : A → B) (f : Op A k) (g : Op B k)
    (h : Descends q f g) : Respects q f := by
  intro x y he
  rw [h x, h y]
  congr 1
  funext i
  exact he i

theorem descends_exists (q : A → B) (hq : Function.Surjective q) (f : Op A k)
    (h : Respects q f) : ∃ g : Op B k, Descends q f g := by
  classical
  let s : B → A := fun b => Classical.choose (hq b)
  have hs : ∀ b, q (s b) = b := fun b => Classical.choose_spec (hq b)
  refine ⟨fun x => q (f (s ∘ x)),?_⟩
  intro x
  apply h
  intro i
  simp only [Function.comp_apply]
  exact (hs (q (x i))).symm

theorem descends_unique (q : A → B) (hq : Function.Surjective q) (f : Op A k)
    (g h : Op B k) (hg : Descends q f g) (hh : Descends q f h) : g = h := by
  classical
  funext x
  let y : Fin k → A := fun i => Classical.choose (hq (x i))
  have e : q ∘ y = x := funext (fun i => Classical.choose_spec (hq (x i)))
  have e' := (hg y).symm.trans (hh y)
  rwa [e] at e'

theorem respects_iff_descends (q : A → B) (hq : Function.Surjective q) (f : Op A k) :
    Respects q f ↔ ∃! g : Op B k, Descends q f g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := descends_exists q hq f h
    refine ⟨g,hg,?_⟩
    intro y hy
    exact descends_unique q hq f y g hy hg
  · rintro ⟨g,hg,_⟩
    exact descends_respects q f g hg

def composeOp (f : Op A k) (g : Fin k → Op A n) : Op A n :=
  fun x => f (fun i => g i x)

theorem descends_compose (q : A → B) (f : Op A k) (f' : Op B k)
    (g : Fin k → Op A n) (g' : Fin k → Op B n)
    (hf : Descends q f f') (hg : ∀ i, Descends q (g i) (g' i)) :
    Descends q (composeOp f g) (composeOp f' g') := by
  intro x
  unfold composeOp
  rw [hf]
  congr 1
  funext i
  exact hg i x

theorem descends_proj (q : A → B) (i : Fin k) :
    Descends q (fun x => x i) (fun y => y i) := fun _ => rfl

theorem descends_idem (q : A → B) (hq : Function.Surjective q)
    (f : Op A k) (g : Op B k) (h : Descends q f g)
    (hi : ∀ a : A, f (fun _ => a) = a) : ∀ b : B, g (fun _ => b) = b := by
  intro b
  obtain ⟨a,rfl⟩ := hq b
  exact (h (fun _ => a)).symm.trans (congrArg q (hi a))

theorem descends_symm (q : A → B) (hq : Function.Surjective q)
    (f : A → A → A) (g : B → B → B)
    (h : ∀ x y, q (f x y) = g (q x) (q y))
    (hf : ∀ x y, f x y = f y x) : ∀ x y, g x y = g y x := by
  intro x y
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  rw [← h, ← h, hf]

theorem joint_separation_reflects {S : Type*} {B' : S → Type*}
    (q : ∀ s, A → B' s) (hq : ∀ a b, (∀ s, q s a = q s b) → a = b)
    (f g : Op A k) (h : ∀ s x, q s (f x) = q s (g x)) : f = g := by
  funext x
  exact hq _ _ (fun s => h s x)

theorem product_choice_lifts {S : Type*} {B' : S → Type*}
    (g : ∀ s, Op (B' s) k) (s : S) :
    Descends (fun (a : ∀ i, B' i) => a s)
      (fun x i => g i (fun j => x j i)) (g s) := fun _ => rfl

end Descent

section Relations
variable {A B : Type*} {k n : ℕ}

def Preserves (f : Op A k) (R : Set (Fin n → A)) : Prop :=
  ∀ x : Fin k → Fin n → A, (∀ j, x j ∈ R) → (fun i => f (fun j => x j i)) ∈ R

def Pull (q : Fin n → A → B) (R : Set (Fin n → B)) : Set (Fin n → A) :=
  {x | (fun i => q i (x i)) ∈ R}

def PreserveTyped (f : Fin n → Op B k) (R : Set (Fin n → B)) : Prop :=
  ∀ x : Fin k → Fin n → B, (∀ j, x j ∈ R) → (fun i => f i (fun j => x j i)) ∈ R

theorem native_pull_preservation (q : Fin n → A → B)
    (hq : ∀ i, Function.Surjective (q i)) (f : Op A k)
    (g : Fin n → Op B k) (hg : ∀ i, Descends (q i) f (g i))
    (R : Set (Fin n → B)) :
    Preserves f (Pull q R) ↔ PreserveTyped g R := by
  classical
  constructor
  · intro h y hy
    let x : Fin k → Fin n → A := fun j i => Classical.choose (hq i (y j i))
    have ex : ∀ j i, q i (x j i) = y j i :=
      fun j i => Classical.choose_spec (hq i (y j i))
    have hx : ∀ j, x j ∈ Pull q R := by
      intro j
      change (fun i => q i (x j i)) ∈ R
      rw [funext (ex j)]
      exact hy j
    have h' := h x hx
    change (fun i => q i (f (fun j => x j i))) ∈ R at h'
    have e : (fun i => q i (f (fun j => x j i))) =
        (fun i => g i (fun j => y j i)) := by
      funext i
      rw [hg i]
      congr 1
      funext j
      exact ex j i
    rw [e] at h'
    exact h'
  · intro h x hx
    have h' := h (fun j i => q i (x j i)) hx
    change (fun i => q i (f (fun j => x j i))) ∈ R
    have e : (fun i => q i (f (fun j => x j i))) = (fun i => g i (fun j => q i (x j i))) := by
      funext i
      exact hg i (fun j => x j i)
    rw [e]
    exact h'

theorem preserves_proj (R : Set (Fin n → A)) (i : Fin k) :
    Preserves (fun x => x i) R := fun _ hx => hx i

theorem preserves_compose (R : Set (Fin n → A)) {f : Op A k} {g : Fin k → Op A k}
    (hf : Preserves f R) (hg : ∀ i, Preserves (g i) R) : Preserves (composeOp f g) R := by
  intro x hx
  exact hf (fun j i => g j (fun l => x l i)) (fun j => hg j x hx)

theorem joint_graph_preservation_iff (q : A → B) (f : Op A k) (g : Op B k) :
    (∀ x : Fin k → A, ∀ y : Fin k → B, (∀ i, q (x i) = y i) →
        q (f x) = g y) ↔ Descends q f g := by
  constructor
  · intro h x
    exact h x (q ∘ x) (fun _ => rfl)
  · intro h x y he
    rw [h x]
    congr 1
    funext i
    exact he i

theorem equality_seam_implies_respects {C : Type*}
    (q : A → B) (r : C → B) (hr : Function.Surjective r)
    (f : Op A k) (g : Op C k)
    (h : ∀ x y, (∀ i, q (x i) = r (y i)) → q (f x) = r (g y)) :
    Respects q f := by
  classical
  intro x x' he
  let y : Fin k → C := fun i => Classical.choose (hr (q (x i)))
  have e : ∀ i, r (y i) = q (x i) := fun i => Classical.choose_spec (hr (q (x i)))
  exact (h x y (fun i => (e i).symm)).trans
    (h x' y (fun i => (he i).symm.trans (e i).symm)).symm

theorem equality_seam_common_trace {C : Type*} (q : A → B) (r : C → B)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (f : Op A k) (g : Op C k)
    (h : ∀ x y, (∀ i, q (x i) = r (y i)) → q (f x) = r (g y)) :
    ∃ z : Op B k, Descends q f z ∧ Descends r g z := by
  classical
  obtain ⟨z,hz⟩ := descends_exists q hq f (equality_seam_implies_respects q r hr f g h)
  refine ⟨z,hz,?_⟩
  intro y
  let x : Fin k → A := fun i => Classical.choose (hq (r (y i)))
  have e : ∀ i, q (x i) = r (y i) := fun i => Classical.choose_spec (hq (r (y i)))
  have w := (h x y e).symm.trans (hz x)
  have w' : q ∘ x = r ∘ y := funext e
  rwa [w'] at w

end Relations

section CanonicalTables
variable {S : Type*} {A : S → Type*} {k : ℕ}

abbrev TOp (A : S → Type*) (k : ℕ) := ∀ s : S, Op (A s) k

def alignedProj (j : Fin k) : TOp A k := fun _ x => x j
def super (f : TOp A k) (g : Fin k → TOp A k) : TOp A k :=
  fun s x => f s (fun j => g j s x)

theorem super_proj (f : TOp A k) : super f alignedProj = f := by
  rfl

def Table (H : Set (TOp A k)) : Set (∀ s : S, (Fin k → A s) → A s) := H

def TablePres (f : TOp A k) (T : Set (∀ s : S, (Fin k → A s) → A s)) : Prop :=
  ∀ g : Fin k → TOp A k, (∀ j, g j ∈ T) →
    (fun s x => f s (fun j => g j s x)) ∈ T

theorem native_table_recognition (H : Set (TOp A k))
    (hp : ∀ j, alignedProj (A := A) j ∈ H)
    (hc : ∀ f ∈ H, ∀ g : Fin k → TOp A k, (∀ j, g j ∈ H) → super f g ∈ H)
    (f : TOp A k) : TablePres f (Table H) ↔ f ∈ H := by
  constructor
  · intro h
    have e := h alignedProj hp
    change super f alignedProj ∈ H at e
    simpa only [super_proj] using e
  · intro hf g hg
    exact hc f hf g hg

theorem substitution_assoc (f : TOp A k) (g h : Fin k → TOp A k) :
    super (super f g) h = super f (fun i => super (g i) h) := rfl

end CanonicalTables

section Lift
variable {A B X C : Type*}

def Allowed (q : A → B) (d : C → B) (cls : X → C)
    (R : X → Set A) (c : C) : Set A :=
  {a | q a = d c ∧ ∀ x, cls x = c → a ∈ R x}

def Classwise (cls : X → C) (f : X → A) : Prop :=
  ∀ x y, cls x = cls y → f x = f y

theorem exact_class_lift (q : A → B) (d : C → B)
    (cls : X → C) (hs : Function.Surjective cls) (R : X → Set A) :
    (∃ f : X → A, Classwise cls f ∧ ∀ x, q (f x) = d (cls x) ∧ f x ∈ R x) ↔
      ∀ c, (Allowed q d cls R c).Nonempty := by
  classical
  constructor
  · rintro ⟨f,h,he⟩ c
    obtain ⟨x,rfl⟩ := hs c
    refine ⟨f x,(he x).1,?_⟩
    intro y e
    rw [h x y e.symm]
    exact (he y).2
  · intro h
    let u : C → A := fun c => Classical.choose (h c)
    have hu : ∀ c, u c ∈ Allowed q d cls R c :=
      fun c => Classical.choose_spec (h c)
    refine ⟨u ∘ cls,?_,?_⟩
    · intro x y e
      exact congrArg u e
    · intro x
      exact ⟨(hu (cls x)).1,(hu (cls x)).2 x rfl⟩

theorem pins_conflict {a b : A} (h : a ≠ b) :
    ( {a} ∩ {b} : Set A) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false]
  exact ⟨fun ⟨e,e'⟩ => h (e.symm.trans e'),False.elim⟩

theorem empty_allowed_no_lift (q : A → B) (d : C → B)
    (cls : X → C) (hs : Function.Surjective cls) (R : X → Set A)
    (c : C) (h : Allowed q d cls R c = ∅) :
    ¬ ∃ f : X → A, Classwise cls f ∧ ∀ x, q (f x) = d (cls x) ∧ f x ∈ R x := by
  intro hf
  have he := (exact_class_lift q d cls hs R).mp hf c
  rw [h] at he
  exact Set.not_nonempty_empty he

end Lift

section Boolean

def orient (s x y : Bool) : Bool := if x = y then x else s
def median (s t u : Bool) : Bool := if t = u then t else s

theorem orient_idem : ∀ (s x : Bool), orient s x x = x := by decide
theorem orient_symm : ∀ (s x y : Bool), orient s x y = orient s y x := by decide
theorem orient_assoc : ∀ (s x y z : Bool),
    orient s (orient s x y) z = orient s x (orient s y z) := by decide
theorem orient_complete : ∀ (f : Bool → Bool → Bool),
    (∀ x, f x x = x) → (∀ x y, f x y = f y x) → ∃ s, f = orient s := by
  intro f hi hs
  refine ⟨f false true,?_⟩
  funext x y
  cases x <;> cases y
  · simpa [orient] using hi false
  · rfl
  · simpa [orient] using hs true false
  · simpa [orient] using hi true

theorem orientation_composition : ∀ (s t u x y : Bool),
    orient s (orient t x y) (orient u x y) = orient (median s t u) x y := by decide

theorem orient_preserves_same_iff :
    ∀ (s t : Bool), (∀ (x y : Bool), orient s x y = orient t x y) ↔ s = t := by decide

theorem orient_preserves_opposite_iff :
    ∀ (s t : Bool), (∀ (x y : Bool), orient s (!x) (!y) = !(orient t x y)) ↔ s = !t := by decide

theorem missing_corner_trace :
    ∀ (a b s t : Bool),
      (∀ (x y u v : Bool), ¬(x=a ∧ y=b) → ¬(u=a ∧ v=b) →
        ¬(orient s x u = a ∧ orient t y v=b)) ↔ ¬(s=a ∧ t=b) := by decide

theorem meet_graph_orientation :
    ∀ s : Bool,
      (∀ (a b c d : Bool),
        orient s (a && b) (c && d) =
          (orient s a c && orient s b d)) ↔ s = false := by decide

theorem join_graph_orientation :
    ∀ s : Bool,
      (∀ (a b c d : Bool),
        orient s (a || b) (c || d) =
          (orient s a c || orient s b d)) ↔ s = true := by decide

theorem odd_three_cycle_no_orientation :
    ¬ ∃ (a b c : Bool), (a=b) ∧ (b=c) ∧ (c = !a) := by decide

theorem majority_complement :
    ∀ (s t u : Bool), median (!s) (!t) (!u) = !(median s t u) := by decide

theorem symmetric_selfdual_balance {X : Type*} (f : X → Bool)
    (neg perm : X → X) (x : X)
    (hs : f (perm x) = f x) (hd : ∀ y, f (neg y) = !(f y))
    (h : perm x = neg x) : False := by
  rw [h,hd] at hs
  cases hf : f x <;> simp [hf] at hs

end Boolean

section Projection
variable {I : Type*}

def AndTerm (S : Set I) (x : I → Prop) : Prop := ∀ i ∈ S, x i
def OrTerm (T : Set I) (x : I → Prop) : Prop := ∃ i ∈ T, x i

theorem conjunction_disjunction_common_projection (S T : Set I)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ x, AndTerm S x ↔ OrTerm T x) :
    ∃ i, S = {i} ∧ T = {i} := by
  obtain ⟨i,hi⟩ := hT
  have h' := (h (fun j => j=i)).mpr ⟨i,hi,rfl⟩
  obtain ⟨a,ha⟩ := hS
  have hia : a=i := h' a ha
  have hiS : i ∈ S := hia ▸ ha
  refine ⟨i,?_,?_⟩
  · ext j
    exact ⟨fun hj => Set.mem_singleton_iff.mpr (h' j hj),
      fun hj => (Set.mem_singleton_iff.mp hj).symm ▸ hiS⟩
  · ext j
    constructor
    · intro hj
      have e := (h (fun l => l=j)).mpr ⟨j,hj,rfl⟩
      exact Set.mem_singleton_iff.mpr (e i hiS).symm
    · intro hj
      exact (Set.mem_singleton_iff.mp hj).symm ▸ hi

def leftSiggers (x y z : Bool) : Fin 6 → Bool := ![x,y,z,x,y,z]
def rightSiggers (x y z : Bool) : Fin 6 → Bool := ![y,z,x,z,x,y]

theorem no_projection_siggers : ∀ i : Fin 6,
    ¬ ∀ (x y z : Bool), leftSiggers x y z i = rightSiggers x y z i := by decide

end Projection

section Weights
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

noncomputable def push (q : A → B) (w : A → ℝ) (b : B) : ℝ := by
  classical
  exact ∑ a, if q a = b then w a else 0

omit [Fintype B] in
theorem push_nonneg (q : A → B) (w : A → ℝ) (hw : ∀ a,0 ≤ w a) :
    ∀ b,0 ≤ push q w b := by
  classical
  intro b
  unfold push
  exact Finset.sum_nonneg fun a _ => by
    split_ifs <;> simp [hw]

omit [Fintype B] in
theorem push_add (q : A → B) (u v : A → ℝ) :
    push q (fun a => u a + v a) = fun b => push q u b + push q v b := by
  classical
  funext b
  unfold push
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

omit [Fintype B] in
theorem push_scale (q : A → B) (u : A → ℝ) (r : ℝ) :
    push q (fun a => r * u a) = fun b => r * push q u b := by
  classical
  funext b
  unfold push
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

theorem push_total (q : A → B) (w : A → ℝ) :
    ∑ b, push q w b = ∑ a,w a := by
  classical
  unfold push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem push_readout (q : A → B) (w : A → ℝ) (c : B → ℝ) :
    ∑ b, push q w b * c b = ∑ a, w a * c (q a) := by
  classical
  simp only [push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,zero_mul]
  simp

theorem push_compose (q : A → B) (r : B → C) (w : A → ℝ) :
    push r (push q w) = push (r ∘ q) w := by
  classical
  funext c
  have h := push_readout r (push q w) (fun z => if z = c then 1 else 0)
  have h' := push_readout q w (fun b => if r b = c then 1 else 0)
  have ht : ∀ (x : ℝ) (P : Prop) [Decidable P], x * (if P then 1 else 0) =
      if P then x else 0 := by intro x P _;split_ifs <;> ring
  simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h h'
  change push r (push q w) c = ∑ a, if r (q a) = c then w a else 0
  exact h.trans h'

def Probability (w : A → ℝ) : Prop := (∀ a,0 ≤ w a) ∧ ∑ a,w a = 1

theorem probability_push (q : A → B) (w : A → ℝ) (hw : Probability w) :
    Probability (push q w) := ⟨push_nonneg q w hw.1,(push_total q w).trans hw.2⟩

theorem raw_trace_law_readout (q : A → B) (w : A → ℝ) (c : B → ℝ) (t : ℝ) :
    (∑ a,w a * c (q a)) ≤ t ↔ (∑ b,push q w b * c b) ≤ t := by
  rw [push_readout]

noncomputable def coupling (q : A → C) (r : B → C)
    (μ : A → ℝ) (ν : B → ℝ) (x : A) (y : B) : ℝ := by
  classical
  exact if q x = r y then μ x * ν y / push q μ (q x) else 0

omit [Fintype B] [Fintype C] in
theorem coupling_support (q : A → C) (r : B → C) (μ : A → ℝ) (ν : B → ℝ)
    (x : A) (y : B) (h : q x ≠ r y) : coupling q r μ ν x y = 0 := by
  classical
  simp [coupling,h]

omit [Fintype C] in
theorem push_ge_entry (q : A → C) (μ : A → ℝ) (hμ : ∀ a,0 ≤ μ a) (x : A) :
    μ x ≤ push q μ (q x) := by
  classical
  unfold push
  have h := Finset.single_le_sum
    (f := fun a => if q a = q x then μ a else 0)
    (fun a _ => by
      change 0 ≤ (if q a = q x then μ a else 0)
      split_ifs <;> simp [hμ]) (Finset.mem_univ x)
  simpa using h

omit [Fintype C] in
theorem coupling_left_marginal (q : A → C) (r : B → C)
    (μ : A → ℝ) (ν : B → ℝ) (hμ : ∀ a,0 ≤ μ a)
    (he : push q μ = push r ν) (x : A) :
    ∑ y,coupling q r μ ν x y = μ x := by
  classical
  have e : ∑ y, coupling q r μ ν x y =
      μ x * push r ν (q x) / push q μ (q x) := by
    change (∑ y,coupling q r μ ν x y) =
      μ x * (∑ y, if r y = q x then ν y else 0) / push q μ (q x)
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : q x = r y
    · rw [coupling,if_pos h,if_pos h.symm]
    · rw [coupling,if_neg h,if_neg (Ne.symm h),mul_zero,zero_div]
  rw [e,← he]
  by_cases hn : push q μ (q x) = 0
  · have hh := push_ge_entry q μ hμ x
    rw [hn] at hh
    have : μ x = 0 := le_antisymm hh (hμ _)
    simp [this,hn]
  · exact mul_div_cancel_right₀ _ hn

omit [Fintype C] in
theorem coupling_right_marginal (q : A → C) (r : B → C)
    (μ : A → ℝ) (ν : B → ℝ) (hν : ∀ a,0 ≤ ν a)
    (he : push q μ = push r ν) (y : B) :
    ∑ x,coupling q r μ ν x y = ν y := by
  classical
  have eq : (fun x => coupling q r μ ν x y) =
      (fun x => coupling r q ν μ y x) := by
    funext x
    by_cases h : q x = r y
    · unfold coupling
      rw [if_pos h,if_pos h.symm,he,h,mul_comm]
    · unfold coupling
      rw [if_neg h,if_neg (Ne.symm h)]
  rw [eq]
  exact coupling_left_marginal r q ν μ hν he.symm y

omit [Fintype B] [Fintype C] in
theorem coupling_nonneg (q : A → C) (r : B → C)
    (μ : A → ℝ) (ν : B → ℝ) (hμ : ∀ a,0 ≤ μ a) (hν : ∀ b,0 ≤ ν b)
    (x : A) (y : B) : 0 ≤ coupling q r μ ν x y := by
  classical
  unfold coupling
  split_ifs
  · exact div_nonneg (mul_nonneg (hμ _) (hν _)) (push_nonneg q μ hμ _)
  · exact le_rfl

omit [Fintype C] in
theorem coupling_total (q : A → C) (r : B → C)
    (μ : A → ℝ) (ν : B → ℝ) (hμ : Probability μ)
    (he : push q μ = push r ν) :
    ∑ x,∑ y,coupling q r μ ν x y = 1 := by
  simp only [coupling_left_marginal q r μ ν hμ.1 he]
  exact hμ.2

end Weights

section Cone
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]

inductive ConeSpan (S : Set A) : A → Prop
  | zero : ConeSpan S 0
  | base {x : A} : x ∈ S → ConeSpan S x
  | add {x y : A} : ConeSpan S x → ConeSpan S y → ConeSpan S (x+y)
  | smul {x : A} (r : ℝ) : 0 ≤ r → ConeSpan S x → ConeSpan S (r • x)

theorem cone_forward (S : Set A) (L : A →ₗ[ℝ] B) {x : A}
    (h : ConeSpan S x) : ConeSpan (L '' S) (L x) := by
  induction h with
  | zero => simpa only [map_zero] using ConeSpan.zero (S := L '' S)
  | base hx => exact ConeSpan.base ⟨_,hx,rfl⟩
  | add _ _ h h' => rw [map_add]; exact ConeSpan.add h h'
  | smul r hr _ h => rw [map_smul]; exact ConeSpan.smul r hr h

theorem cone_lift (S : Set A) (L : A →ₗ[ℝ] B) {y : B}
    (h : ConeSpan (L '' S) y) : ∃ x, ConeSpan S x ∧ L x = y := by
  induction h with
  | zero => exact ⟨0,ConeSpan.zero,map_zero L⟩
  | base he =>
    obtain ⟨x,hx,eq⟩ := he
    exact ⟨x,ConeSpan.base hx,eq⟩
  | add _ _ h h' =>
    obtain ⟨x,hx,ex⟩ := h
    obtain ⟨z,hz,ez⟩ := h'
    exact ⟨x+z,ConeSpan.add hx hz,by rw [map_add,ex,ez]⟩
  | smul r hr _ h =>
    obtain ⟨x,hx,ex⟩ := h
    exact ⟨r • x,ConeSpan.smul r hr hx,by rw [map_smul,ex]⟩

theorem cone_image_exact (S : Set A) (L : A →ₗ[ℝ] B) (y : B) :
    ConeSpan (L '' S) y ↔ ∃ x, ConeSpan S x ∧ L x = y := by
  constructor
  · exact cone_lift S L
  · rintro ⟨x,hx,rfl⟩; exact cone_forward S L hx

theorem affine_slice_image_iff (S : Set A) (L : A →ₗ[ℝ] B)
    (p : A) (U : Set A) (V : Set B) (hUV : ∀ a ∈ U,L a ∈ V) :
    L '' {a | ∃ w, ConeSpan S w ∧ a=p+w ∧ a∈U} =
        {b | ∃ v, ConeSpan (L '' S) v ∧ b=L p+v ∧ b∈V} ↔
      (∀ v, ConeSpan (L '' S) v → L p+v ∈ V →
          ∃ w, ConeSpan S w ∧ L w=v ∧ p+w∈U) := by
  classical
  constructor
  · intro h v hv hmem
    have he : L p+v ∈ {b | ∃ v,ConeSpan (L '' S) v ∧ b=L p+v ∧ b∈V} :=
      ⟨v,hv,rfl,hmem⟩
    rw [← h] at he
    obtain ⟨a,⟨w,hw,rfl,hu⟩,eq⟩ := he
    rw [map_add] at eq
    have e := add_left_cancel eq
    exact ⟨w,hw,e,hu⟩
  · intro h
    ext b
    constructor
    · rintro ⟨a,⟨w,hw,rfl,hu⟩,rfl⟩
      exact ⟨L w,cone_forward S L hw,map_add L _ _,hUV _ hu⟩
    · rintro ⟨v,hv,rfl,hmem⟩
      obtain ⟨w,hw,he,hu⟩ := h v hv hmem
      refine ⟨p+w,⟨w,hw,rfl,hu⟩,?_⟩
      rw [map_add,he]

end Cone

section Rectangle
variable {A B C : Type*}

def Rect (q : A → C) (r : B → C) (R : A → B → Prop) : Prop :=
  ∀ a b,q a=r b → R a b

theorem equal_join_closed_under_fiber_maps (q : A → C) (r : B → C)
    (R : A → B → Prop) (h : Rect q r R) (hsub : ∀ a b,R a b → q a = r b)
    (f : A → A) (g : B → B) (hf : ∀ a,q (f a)=q a)
    (hg : ∀ b,r (g b)=r b) {a : A} {b : B} (hr : R a b) :
    R (f a) (g b) := by
  exact h _ _ ((hf _).trans ((hsub _ _ hr).trans (hg _).symm))

theorem fiber_map_exact_rectangle (q : A → C) (r : B → C)
    (R : A → B → Prop)
    (hcover : ∀ a b, q a=r b → ∃ a' b',R a' b' ∧ q a'=q a ∧ r b'=r b)
    (h : ∀ (f : A → A) (g : B → B), (∀ a,q (f a)=q a) →
      (∀ b,r (g b)=r b) → ∀ a b,R a b → R (f a) (g b)) :
    Rect q r R := by
  classical
  intro a b he
  obtain ⟨a',b',hab,ha,hb⟩ := hcover a b he
  let f := fun x => if x=a' then a else x
  let g := fun y => if y=b' then b else y
  have hf : ∀ x,q (f x)=q x := by
    intro x
    dsimp [f]
    split_ifs with e
    · rw [e]; exact ha.symm
    · rfl
  have hg : ∀ y,r (g y)=r y := by
    intro y
    dsimp [g]
    split_ifs with e
    · rw [e]; exact hb.symm
    · rfl
  simpa [f,g] using h f g hf hg a' b' hab

end Rectangle

end NativeQuotientLaws
