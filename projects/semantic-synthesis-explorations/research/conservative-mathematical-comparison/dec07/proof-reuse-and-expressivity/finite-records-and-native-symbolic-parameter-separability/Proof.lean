import Mathlib

namespace ParametricComparison

universe u v w z

def Row {X : Type u} {P : Type v} {Y : Type w}
    (F : X → P → Y) (x : X) : P → Y := F x

def Col {X : Type u} {P : Type v} {Y : Type w}
    (F : X → P → Y) (p : P) : X → Y := fun x => F x p

def Agree {X : Type u} {P : Type v} {Y : Type w}
    (F : X → P → Y) (x y : X) : Prop := ∀ p, F x p = F y p

def SafeCode {X : Type u} {P : Type v} {Y : Type w} {Q : Type z}
    (F : X → P → Y) (q : X → Q) : Prop :=
  ∀ x y, q x = q y → Agree F x y

def ExactCode {X : Type u} {P : Type v} {Y : Type w} {Q : Type z}
    (F : X → P → Y) (q : X → Q) : Prop :=
  ∀ x y, q x = q y ↔ Agree F x y

variable {X : Type u} {P : Type v} {Y : Type w}

theorem agree_iff_row_eq (F : X → P → Y) (x y : X) :
    Agree F x y ↔ Row F x = Row F y := by
  constructor
  · intro h; funext p; exact h p
  · intro h p; exact congrFun h p

theorem agree_refl (F : X → P → Y) (x : X) : Agree F x x :=
  fun _ => rfl

theorem agree_symm (F : X → P → Y) {x y : X} (h : Agree F x y) :
    Agree F y x := fun p => (h p).symm

theorem agree_trans (F : X → P → Y) {x y z : X}
    (h : Agree F x y) (g : Agree F y z) : Agree F x z :=
  fun p => (h p).trans (g p)

theorem row_exact (F : X → P → Y) : ExactCode F (Row F) := by
  intro x y; exact (agree_iff_row_eq F x y).symm

theorem safe_of_factor {Q : Type z} (F : X → P → Y) (q : X → Q)
    (D : Q → P → Y) (h : ∀ x p, F x p = D (q x) p) : SafeCode F q := by
  intro x y e p; rw [h x p, h y p, e]

noncomputable def onRangeDecoder {Q : Type z} (F : X → P → Y)
    (q : X → Q) (c : Set.range q) : P → Y :=
  F (Classical.choose c.property)

theorem decoder_on_range {Q : Type z} (F : X → P → Y) (q : X → Q)
    (h : SafeCode F q) (x : X) (p : P) :
    F x p = onRangeDecoder F q ⟨q x, ⟨x, rfl⟩⟩ p := by
  apply h
  exact (Classical.choose_spec (show ∃ a, q a = q x from ⟨x, rfl⟩)).symm

theorem decoder_unique_on_range {Q : Type z} (F : X → P → Y) (q : X → Q)
    (D D' : Set.range q → P → Y)
    (h : ∀ x p, F x p = D ⟨q x, ⟨x, rfl⟩⟩ p)
    (h' : ∀ x p, F x p = D' ⟨q x, ⟨x, rfl⟩⟩ p) : D = D' := by
  funext c p
  obtain ⟨a,ha⟩ := c.property
  have hc : (⟨q a, ⟨a, rfl⟩⟩ : Set.range q) = c := Subtype.ext ha
  rw [← hc, ← h, ← h']

theorem exact_safe {Q : Type z} (F : X → P → Y) (q : X → Q)
    (h : ExactCode F q) : SafeCode F q := fun x y e => (h x y).mp e

theorem exact_reflection {Q : Type z} (F : X → P → Y) (q : X → Q)
    (h : ExactCode F q) {x y : X} (e : Agree F x y) : q x = q y := (h x y).mpr e

theorem row_difference_obstruction {Q : Type z} (F : X → P → Y) (q : X → Q)
    {x y : X} {p : P} (e : q x = q y) (d : F x p ≠ F y p) : ¬ SafeCode F q :=
  fun h => d (h x y e p)

def FiniteCode (F : X → P → Y) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (q : X → Q), SafeCode F q

theorem finite_rows_safe_code {Q : Type z} (F : X → P → Y) (q : X → Q)
    (h : SafeCode F q) [Finite (Set.range q)] : Finite (Set.range (Row F)) := by
  let d : Set.range q → Set.range (Row F) := fun c =>
    ⟨onRangeDecoder F q c, ⟨Classical.choose c.property, rfl⟩⟩
  apply Finite.of_surjective d
  intro r
  obtain ⟨x,hx⟩ := r.property
  refine ⟨⟨q x, ⟨x,rfl⟩⟩, Subtype.ext ?_⟩
  funext p
  change onRangeDecoder F q ⟨q x,⟨x,rfl⟩⟩ p = r.val p
  rw [← decoder_on_range F q h]
  exact congrFun hx p

theorem finite_rows_code_equiv (F : X → P → Y) :
    FiniteCode F ↔ Finite (Set.range (Row F)) := by
  classical
  constructor
  · rintro ⟨Q,hQ,q,h⟩
    letI : Finite Q := hQ
    exact finite_rows_safe_code F q h
  · intro h
    letI : Finite (Set.range (Row F)) := h
    letI : Fintype (Set.range (Row F)) := Fintype.ofFinite _
    -- Use a finite type of natural-number labels.
    let e := Fintype.equivFin (Set.range (Row F))
    refine ⟨Fin (Fintype.card (Set.range (Row F))), inferInstance,
      fun x => e ⟨Row F x,⟨x,rfl⟩⟩, ?_⟩
    intro x y hxy
    have he : (⟨Row F x,⟨x,rfl⟩⟩ : Set.range (Row F)) = ⟨Row F y,⟨y,rfl⟩⟩ := e.injective hxy
    exact (agree_iff_row_eq F x y).mpr (congrArg Subtype.val he)

def RestrictAgree (F : X → P → Y) (J : Set P) (x y : X) : Prop :=
  ∀ p ∈ J, F x p = F y p

theorem restriction_monotone (F : X → P → Y) {I J : Set P}
    (h : I ⊆ J) {x y : X} (e : RestrictAgree F J x y) :
    RestrictAgree F I x y := fun p hp => e p (h hp)

theorem restriction_union (F : X → P → Y) (I J : Set P) (x y : X) :
    RestrictAgree F (I ∪ J) x y ↔ RestrictAgree F I x y ∧ RestrictAgree F J x y := by
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h,g⟩ p (hp|hp)
    · exact h p hp
    · exact g p hp

theorem finite_pair_separator (F : X → P → Y) (x y : X) (h : ¬ Agree F x y) :
    ∃ p, F x p ≠ F y p := by
  classical
  by_contra hn
  apply h
  intro p
  by_contra he
  exact hn ⟨p,he⟩

theorem row_col_finite (F : X → P → Y)
    [Finite (Set.range (Row F))] [Finite Y] :
    Finite (Set.range (Col F)) := by
  classical
  let u : Set.range (Col F) → (Set.range (Row F) → Y) := fun c r =>
    c.val (Classical.choose r.property)
  apply Finite.of_injective u
  intro c d h
  obtain ⟨p,hp⟩ := c.property
  obtain ⟨q,hq⟩ := d.property
  apply Subtype.ext
  funext x
  let r : Set.range (Row F) := ⟨Row F x,⟨x,rfl⟩⟩
  have he := congrFun h r
  change c.val (Classical.choose r.property) = d.val (Classical.choose r.property) at he
  have hr := Classical.choose_spec r.property
  rw [← hp, ← hq] at he ⊢
  change F (Classical.choose r.property) p = F (Classical.choose r.property) q at he
  change F x p = F x q
  exact (congrFun hr p).symm.trans (he.trans (congrFun hr q))

theorem all_values_finite_of_finite_rows_cols (F : X → P → Y)
    [Finite (Set.range (Row F))] [Finite (Set.range (Col F))] :
    Finite (Set.range (fun a : X × P => F a.1 a.2)) := by
  classical
  let d : Set.range (Row F) × Set.range (Col F) →
      Set.range (fun a : X × P => F a.1 a.2) := fun c =>
    ⟨c.1.val (Classical.choose c.2.property),
      ⟨(Classical.choose c.1.property, Classical.choose c.2.property), by
        exact congrFun (Classical.choose_spec c.1.property) _⟩⟩
  apply Finite.of_surjective d
  rintro ⟨y,⟨⟨x,p⟩,rfl⟩⟩
  let c : Set.range (Col F) := ⟨Col F p,⟨p,rfl⟩⟩
  refine ⟨(⟨Row F x,⟨x,rfl⟩⟩,c),Subtype.ext ?_⟩
  exact congrFun (Classical.choose_spec c.property) x

section FourAxes

variable {A B C D : Type*} {V : Type*}

def CutS (F : A → B → C → D → V) (a : A) (b : B) : C → D → V := F a b
def CutT (F : A → B → C → D → V) (a : A) (c : C) : B → D → V :=
  fun b d => F a b c d
def CutA (F : A → B → C → D → V) (a : A) : B → C → D → V := F a

-- A finite distinguishing family for the first cut transports to one for the intersection,
-- with genuine values of the second code at the pinned coordinates.
theorem intersection_record {I QS QT : Type*}
    (F : A → B → C → D → V) (s : A → B → QS) (t : A → C → QT)
    (c : I → C) (d : I → D)
    (hs : ∀ a b a' b', (∀ i, F a b (c i) (d i) = F a' b' (c i) (d i)) →
      s a b = s a' b')
    (hS : ∀ a b a' b', s a b = s a' b' → CutS F a b = CutS F a' b')
    (hT : ∀ a c a' c', t a c = t a' c' → CutT F a c = CutT F a' c')
    {a a' : A} (h : ∀ i, t a (c i) = t a' (c i)) :
    CutA F a = CutA F a' := by
  funext b c' d'
  have e : s a b = s a' b := hs a b a' b (fun i => congrFun (congrFun (hT a (c i) a' (c i) (h i)) b) (d i))
  exact congrFun (congrFun (hS a b a' b e) c') d'

theorem union_record {QS QT : Type*}
    (F : A → B → C → D → V) (s : A → B → QS) (t : A → C → QT)
    (rA : QS → A) (rB : QS → B)
    (hr : ∀ a b, s (rA (s a b)) (rB (s a b)) = s a b)
    (hS : ∀ a b a' b', s a b = s a' b' → CutS F a b = CutS F a' b')
    (hT : ∀ a c a' c', t a c = t a' c' → CutT F a c = CutT F a' c')
    {a a' : A} {b b' : B} {c c' : C}
    (e : s a b = s a' b')
    (e' : t (rA (s a b)) c = t (rA (s a' b')) c') :
    F a b c = F a' b' c' := by
  funext d
  calc
    F a b c d = F (rA (s a b)) (rB (s a b)) c d :=
      congrFun (congrFun (hS a b _ _ (hr a b).symm) c) d
    _ = F (rA (s a' b')) (rB (s a' b')) c' d := by
      have h := congrFun (congrFun (hT _ _ _ _ e') (rB (s a b))) d
      rwa [e] at h ⊢
    _ = F a' b' c' d := congrFun (congrFun (hS _ _ a' b' (hr a' b')) c') d

variable {K : Type*} [CommSemiring K]

def Separated (F : X → P → K) (ι : Type*) [Fintype ι]
    (u : ι → X → K) (v : ι → P → K) : Prop :=
  ∀ x p, F x p = ∑ i, u i x * v i p

theorem separated_transpose {ι : Type*} [Fintype ι]
    (F : X → P → K) (u : ι → X → K) (v : ι → P → K)
    (h : Separated F ι u v) : Separated (fun p x => F x p) ι v u := by
  intro p x
  change F x p = _
  rw [h x p]
  apply Finset.sum_congr rfl
  intro i _; exact mul_comm _ _

theorem separated_row_same {ι : Type*} [Fintype ι]
    (F : X → P → K) (u : ι → X → K) (v : ι → P → K)
    (h : Separated F ι u v) {x x' : X} (e : ∀ i, u i x = u i x') :
    Agree F x x' := by
  intro p
  rw [h x p, h x' p]
  apply Finset.sum_congr rfl
  intro i _; rw [e]

theorem separated_restrict {ι : Type*} [Fintype ι]
    {X' P' : Type*} (F : X → P → K) (u : ι → X → K) (v : ι → P → K)
    (h : Separated F ι u v) (f : X' → X) (g : P' → P) :
    Separated (fun x p => F (f x) (g p)) ι (fun i x => u i (f x)) (fun i p => v i (g p)) :=
  fun x p => h (f x) (g p)

-- Crossing cuts, retaining an actual slice expansion for the first.
theorem crossing_formula {I J : Type*} [Fintype I] [Fintype J]
    (F : A → B → C → D → K) (c : I → C) (d : I → D)
    (v : I → C → D → K) (u : J → A → C → K) (w : J → B → D → K)
    (hS : ∀ a b c' d', F a b c' d' = ∑ i, F a b (c i) (d i) * v i c' d')
    (hT : ∀ a b c' d', F a b c' d' = ∑ j, u j a c' * w j b d') :
    ∀ a b c' d', F a b c' d' =
      ∑ i, ∑ j, u j a (c i) * (w j b (d i) * v i c' d') := by
  intro a b c' d'
  rw [hS]
  apply Finset.sum_congr rfl
  intro i _
  rw [hT, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem crossing_product_rank {I J : Type*} [Fintype I] [Fintype J]
    (F : A → B → C → D → K) (c : I → C) (d : I → D)
    (v : I → C → D → K) (u : J → A → C → K) (w : J → B → D → K)
    (hS : ∀ a b c' d', F a b c' d' = ∑ i, F a b (c i) (d i) * v i c' d')
    (hT : ∀ a b c' d', F a b c' d' = ∑ j, u j a c' * w j b d') :
    Separated (fun a (bcd : B × C × D) => F a bcd.1 bcd.2.1 bcd.2.2) (I × J)
      (fun ij a => u ij.2 a (c ij.1))
      (fun ij bcd => w ij.2 bcd.1 (d ij.1) * v ij.1 bcd.2.1 bcd.2.2) := by
  intro a bcd
  rw [Fintype.sum_prod_type]
  exact crossing_formula F c d v u w hS hT a bcd.1 bcd.2.1 bcd.2.2

-- Actual-grid reconstruction for three factors, by independent sample expansions.
theorem three_axis_grid {I J : Type*} [Fintype I] [Fintype J]
    (F : A → B → C → K) (a : I → A) (b : J → B)
    (u : I → A → K) (v : J → B → K)
    (hA : ∀ x y z, F x y z = ∑ i, u i x * F (a i) y z)
    (hB : ∀ x y z, F x y z = ∑ j, v j y * F x (b j) z) :
    ∀ x y z, F x y z = ∑ i, ∑ j, u i x * v j y * F (a i) (b j) z := by
  intro x y z
  rw [hA]
  apply Finset.sum_congr rfl
  intro i _
  rw [hB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).symm

end FourAxes

section Marks

variable {M : Type*}

def MarkAgree (R : X → P → M → Prop) (x y : X) : Prop :=
  ∀ p m, R x p m ↔ R y p m

theorem marked_implies_exists (R : X → P → M → Prop) {x y : X}
    (h : MarkAgree R x y) : ∀ p, (∃ m, R x p m) ↔ ∃ m, R y p m := by
  intro p
  constructor
  · rintro ⟨m,hm⟩; exact ⟨m,(h p m).mp hm⟩
  · rintro ⟨m,hm⟩; exact ⟨m,(h p m).mpr hm⟩

theorem singleton_mark_identifies (X : Type*) (x y : X) :
    MarkAgree (fun a (_ : Unit) m => m = a) x y ↔ x = y := by
  constructor
  · intro h; exact (h () x).mp rfl
  · rintro rfl; simp [MarkAgree]

theorem singleton_mark_forget_all (X : Type*) (x : X) :
    ∃ m, (fun a (_ : Unit) m => m = a) x () m := ⟨x,rfl⟩

end Marks

section Differences

variable {K : Type*} [CommRing K]

theorem difference_certificate {ι : Type*} [Fintype ι]
    (f : X → K) (g : ι → X → K) (c : ι → X → X → K)
    (h : ∀ x y, f x - f y = ∑ i, c i x y * (g i x - g i y))
    {x y : X} (e : ∀ i, g i x = g i y) : f x = f y := by
  apply sub_eq_zero.mp
  rw [h]
  apply Finset.sum_eq_zero
  intro i _; rw [e,sub_self,mul_zero]

theorem difference_certificate_compose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : X → K) (g : ι → X → K) (h : κ → X → K)
    (c : ι → X → X → K) (d : ι → κ → X → X → K)
    (hf : ∀ x y, f x - f y = ∑ i, c i x y * (g i x - g i y))
    (hg : ∀ i x y, g i x - g i y = ∑ j, d i j x y * (h j x - h j y))
    {x y : X} (e : ∀ j, h j x = h j y) : f x = f y := by
  apply difference_certificate f g c hf
  intro i
  exact difference_certificate (g i) h (d i) (hg i) e

theorem separate_denom_identity {ι : Type*} [Fintype ι]
    (n d : X → P → K) (a : X → K) (b : P → K)
    (u : ι → X → K) (v : ι → P → K)
    (h : ∀ x p, n x p * (a x * b p) = d x p * ∑ i, u i x * v i p) :
    ∀ x p, d x p ∣ n x p * (a x * b p) :=
  fun x p => ⟨∑ i, u i x * v i p, h x p⟩

end Differences

section Examples

theorem hinge_no_finite_probes (J : Finset ℝ) (hJ : ∀ p ∈ J, 0 < p) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
      (∀ p ∈ J, max (x-p) 0 = max ((0:ℝ)-p) 0) := by
  classical
  have h : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ p ∈ J, ε ≤ p := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
    | @insert p J hp ih =>
      obtain ⟨ε,hε,hε1,hεJ⟩ := ih (fun q hq => hJ q (Finset.mem_insert_of_mem hq))
      have hp' := hJ p (Finset.mem_insert_self p J)
      refine ⟨min ε p, lt_min hε hp', (min_le_left _ _).trans hε1, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεJ q hq)
  obtain ⟨x,hx,hx1,hxJ⟩ := h
  exact ⟨x,hx,hx1, fun p hp => by
    rw [max_eq_right (sub_nonpos.mpr (hxJ p hp)),max_eq_right (by linarith [hJ p hp])]⟩

theorem hinge_full_distinguishes (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (h : ∀ p : ℝ, 0 < p → p ≤ 1 → max (x-p) 0 = max (y-p) 0) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have hp : 0 < (x+y)/2 := by linarith
    have hp1 : (x+y)/2 ≤ 1 := by linarith
    have e := h _ hp hp1
    rw [max_eq_right (by linarith),max_eq_left (by linarith)] at e
    linarith
  · exact he
  · have hp : 0 < (x+y)/2 := by linarith
    have hp1 : (x+y)/2 ≤ 1 := by linarith
    have e := h _ hp hp1
    rw [max_eq_left (by linarith),max_eq_right (by linarith)] at e
    linarith

theorem diagonal_indicator_distinguishes (X : Type*) (x y : X)
    (h : ∀ p : X, (x = p) ↔ (y = p)) : x = y :=
  ((h x).mp rfl).symm

theorem threshold_distinguishes (x y : ℝ) (h : ∀ p : ℝ, x ≤ p ↔ y ≤ p) : x = y :=
  le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

theorem equalities_from_square_real (x y : ℝ) : (x-y)^2 = 0 ↔ x = y := by
  constructor
  · intro h; have hz : x-y = 0 := by nlinarith [sq_nonneg (x-y), sq_nonneg (x-y+1), sq_nonneg (x-y-1)]
    linarith
  · rintro rfl; ring

theorem crossing_delta_sharp_labeled {A C : Type*} [DecidableEq A] [DecidableEq C]
    (a a' : A) (c c' : C)
    (h : ∀ b d, (if a = b then (1:ℕ) else 0)*(if c = d then 1 else 0) =
      (if a' = b then 1 else 0)*(if c' = d then 1 else 0)) :
    a = a' ∧ c = c' := by
  have e := h a c
  by_contra hn
  by_cases ea : a' = a
  · have ec : c' ≠ c := by intro ec; exact hn ⟨ea.symm,ec.symm⟩
    simp [ea,ec] at e
  · simp [ea] at e

end Examples


section NoetherianExtraction

variable {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

theorem finite_native_span (S : Set M) (h : (Submodule.span K S).FG) :
    ∃ T : Finset M, (↑T : Set M) ⊆ S ∧
      Submodule.span K (↑T : Set M) = Submodule.span K S := by
  classical
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  have hmem (i : Fin n) : g i ∈ Submodule.span K S := by
    rw [← hg]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose T hT hTmem using fun i => Submodule.mem_span_finite_of_mem_span (hmem i)
  let U := Finset.univ.biUnion T
  have hU : (↑U : Set M) ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hT i hi
  refine ⟨U,hU,le_antisymm (Submodule.span_mono hU) ?_⟩
  rw [← hg]
  apply Submodule.span_le.mpr
  rintro x ⟨i,rfl⟩
  apply Submodule.span_mono (show (↑(T i) : Set M) ⊆ (↑U : Set M) from by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ht⟩) (hTmem i)

theorem noetherian_native_span [IsNoetherian K M] (S : Set M) :
    ∃ T : Finset M, (↑T : Set M) ⊆ S ∧
      Submodule.span K (↑T : Set M) = Submodule.span K S :=
  finite_native_span S (IsNoetherian.noetherian _)

theorem finite_native_ideal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, (↑T : Set R) ⊆ S ∧
      Ideal.span (↑T : Set R) = Ideal.span S := by
  obtain ⟨T,hT,e⟩ := noetherian_native_span (K := R) S
  exact ⟨T,hT,e⟩

theorem native_ideal_equalities {R Z : Type*} [CommRing R] [CommRing Z]
    (S : Set R) (T : Finset R) (h : Ideal.span (↑T : Set R) = Ideal.span S)
    (φ : R →+* Z) (hT : ∀ t ∈ T, φ t = 0) :
    ∀ s ∈ S, φ s = 0 := by
  have hI : Ideal.span (↑T : Set R) ≤ RingHom.ker φ :=
    Ideal.span_le.mpr (fun t ht => hT t ht)
  intro s hs
  have sm : s ∈ Ideal.span S := Ideal.subset_span hs
  rw [← h] at sm
  exact hI sm

end NoetherianExtraction

section QuantitativeRecordBounds

variable {A B C D V QS QT I : Type*}

theorem intersection_finite_code
    (F : A → B → C → D → V) (s : A → B → QS) (t : A → C → QT)
    (c : I → C) (d : I → D) [Finite I] [Finite QT]
    (hs : ∀ a b a' b', (∀ i, F a b (c i) (d i) = F a' b' (c i) (d i)) →
      s a b = s a' b')
    (hS : ∀ a b a' b', s a b = s a' b' → CutS F a b = CutS F a' b')
    (hT : ∀ a c a' c', t a c = t a' c' → CutT F a c = CutT F a' c') :
    Finite (Set.range (CutA F)) := by
  classical
  let code : A → (I → QT) := fun a i => t a (c i)
  let G : A → (B × C × D) → V := fun a bcd => F a bcd.1 bcd.2.1 bcd.2.2
  have hG : SafeCode G code := by
    intro a a' e bcd
    exact congrFun (congrFun (congrFun
      (intersection_record F s t c d hs hS hT (fun i => congrFun e i))
      bcd.1) bcd.2.1) bcd.2.2
  letI := finite_rows_safe_code G code hG
  let f : Set.range (CutA F) → Set.range (Row G) := fun r =>
    ⟨fun bcd => r.val bcd.1 bcd.2.1 bcd.2.2, by
      obtain ⟨a,ha⟩ := r.property
      exact ⟨a,by funext bcd; exact congrFun (congrFun (congrFun ha bcd.1) bcd.2.1) bcd.2.2⟩⟩
  apply Finite.of_injective f
  intro a a' e
  apply Subtype.ext
  funext b c d
  exact congrFun (congrArg Subtype.val e) (b,c,d)

theorem finite_range_from_vector {F : X → P → Y} {Q : Type*} [Fintype Q]
    (q : X → Q) (h : SafeCode F q) [Fintype (Set.range (Row F))] [Nonempty X] :
    Fintype.card (Set.range (Row F)) ≤ Fintype.card Q := by
  classical
  let rep : Set.range (Row F) → X := fun r => Classical.choose r.property
  let j : Set.range (Row F) → Q := q ∘ rep
  apply Fintype.card_le_of_injective j
  intro a b e
  apply Subtype.ext
  calc
    a.val = Row F (rep a) := (Classical.choose_spec a.property).symm
    _ = Row F (rep b) := (agree_iff_row_eq F _ _).mp (h _ _ e)
    _ = b.val := Classical.choose_spec b.property

theorem finite_profile_bound_from_samples {I : Type*} [Fintype I] [Fintype Y]
    (F : X → P → Y) (p : I → P) [Fintype (Set.range (Row F))]
    (h : ∀ x y, (∀ i, F x (p i) = F y (p i)) → Agree F x y) :
    Fintype.card (Set.range (Row F)) ≤ Fintype.card Y ^ Fintype.card I := by
  classical
  let j : Set.range (Row F) → (I → Y) := fun r i => r.val (p i)
  rw [← Fintype.card_fun]
  apply Fintype.card_le_of_injective j
  intro a b e
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := b.property
  have he : Agree F x y := h x y (fun i => by
    have := congrFun e i
    exact (congrFun hx (p i)).trans (this.trans (congrFun hy (p i)).symm))
  exact Subtype.ext (hx.symm.trans (((agree_iff_row_eq F x y).mp he).trans hy))

end QuantitativeRecordBounds

end ParametricComparison
