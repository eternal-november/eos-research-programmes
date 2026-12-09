import Mathlib
namespace LaxGradeCover
open Set
universe u v w
variable {W : Type u} {V : Type v} {P : Type w}
def Surv (R : P → P → Prop) (A : Set W) (a : W → P) : Set P :=
  {p | ∀ x ∈ A, R p (a x)}
def Opt (R : P → P → Prop) (A : Set W) (a : W → P) : Set W :=
  {x | x ∈ A ∧ a x ∈ Surv R A a}
def RivalRow (R : P → P → Prop) (b : V → P) (p : P) : Set V :=
  {v | R p (b v)}
def ColumnExact (R : P → P → Prop) (r : W → V) (a : W → P) (b : V → P) : Prop :=
  ∀ p v, (∀ x, r x = v → R p (a x)) ↔ R p (b v)
theorem column_exact_iff_all_menus (R : P → P → Prop) (r : W → V)
    (a : W → P) (b : V → P) :
    ColumnExact R r a b ↔ ∀ A : Set V, Surv R (r ⁻¹' A) a = Surv R A b := by
  constructor
  · intro h A
    ext p
    constructor
    · intro hp v hv
      exact (h p v).1 (fun x hx => hp x (by simpa [hx] using hv))
    · intro hp x hx
      exact (h p (r x)).2 (hp (r x) hx) x rfl
  · intro h p v
    have he := Set.ext_iff.mp (h ({v} : Set V)) p
    simpa [Surv] using he
def RowExact (R : P → P → Prop) (r : W → V) (a : W → P) (b : V → P) : Prop :=
  (∀ v, ∃ x, r x = v ∧ RivalRow R b (b v) ⊆ RivalRow R b (a x)) ∧
  (∀ x, R (a x) (b (r x)) → RivalRow R b (a x) ⊆ RivalRow R b (b (r x)))
theorem source_opt_iff (R : P → P → Prop) (r : W → V) (a : W → P) (b : V → P)
    (hc : ColumnExact R r a b) (A : Set V) (x : W) :
    x ∈ Opt R (r ⁻¹' A) a ↔ r x ∈ A ∧ A ⊆ RivalRow R b (a x) := by
  have he := (column_exact_iff_all_menus R r a b).1 hc A
  change (r x ∈ A ∧ a x ∈ Surv R (r ⁻¹' A) a) ↔ _
  rw [he]
  rfl
theorem target_opt_iff (R : P → P → Prop) (b : V → P) (A : Set V) (v : V) :
    v ∈ Opt R A b ↔ v ∈ A ∧ A ⊆ RivalRow R b (b v) := Iff.rfl
theorem row_exact_iff_all_optimizer_images (R : P → P → Prop) (hrefl : Reflexive R)
    (r : W → V) (a : W → P) (b : V → P) (hc : ColumnExact R r a b) :
    RowExact R r a b ↔ ∀ A : Set V, r '' Opt R (r ⁻¹' A) a = Opt R A b := by
  constructor
  · intro h A
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' := (source_opt_iff R r a b hc A x).1 hx
      exact (target_opt_iff R b A (r x)).2 ⟨hx'.1,
        hx'.2.trans (h.2 x (hx'.2 hx'.1))⟩
    · intro hv
      have hv' := (target_opt_iff R b A v).1 hv
      obtain ⟨x,hx,hrow⟩ := h.1 v
      refine ⟨x,(source_opt_iff R r a b hc A x).2 ⟨?_,hv'.2.trans hrow⟩,hx⟩
      simpa [hx] using hv'.1
  · intro h
    constructor
    · intro v
      let A := RivalRow R b (b v)
      have hv : v ∈ Opt R A b := (target_opt_iff R b A v).2 ⟨hrefl _,Subset.rfl⟩
      rw [← h A] at hv
      obtain ⟨x,hx,he⟩ := hv
      exact ⟨x,he,((source_opt_iff R r a b hc A x).1 hx).2⟩
    · intro x hv
      let A := RivalRow R b (a x)
      have hx : x ∈ Opt R (r ⁻¹' A) a :=
        (source_opt_iff R r a b hc A x).2 ⟨hv,Subset.rfl⟩
      have hi : r x ∈ r '' Opt R (r ⁻¹' A) a := ⟨x,hx,rfl⟩
      rw [h A] at hi
      exact ((target_opt_iff R b A (r x)).1 hi).2
theorem row_exact_has_surjective (R : P → P → Prop) (r : W → V)
    (a : W → P) (b : V → P) (h : RowExact R r a b) : Function.Surjective r := by
  intro v
  obtain ⟨x,hx,_⟩ := h.1 v
  exact ⟨x,hx⟩
theorem exact_viable_row (R : P → P → Prop) (hrefl : Reflexive R)
    (r : W → V) (a : W → P) (b : V → P) (h : RowExact R r a b) :
    ∀ v, ∃ x, r x = v ∧ RivalRow R b (a x) = RivalRow R b (b v) := by
  intro v
  obtain ⟨x,hx,hh⟩ := h.1 v
  have hv : R (a x) (b v) := hh (hrefl _)
  have hk : R (a x) (b (r x)) := by simpa [hx] using hv
  have hrev := h.2 x hk
  rw [hx] at hrev
  exact ⟨x,hx,Subset.antisymm hrev hh⟩
theorem column_preorder_iff [Preorder P] (r : W → V) (a : W → P) (b : V → P) :
    ColumnExact (· ≤ ·) r a b ↔
      ∀ v, IsGLB (a '' {x | r x = v}) (b v) := by
  constructor
  · intro hc v
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact (hc (b v) v).2 le_rfl x hx
    · intro p hp
      exact (hc p v).1 (fun x hx => hp ⟨x,hx,rfl⟩)
  · intro h p v
    constructor
    · intro hp
      exact (h v).2 (by rintro _ ⟨x,hx,rfl⟩; exact hp x hx)
    · intro hp x hx
      exact hp.trans ((h v).1 ⟨x,hx,rfl⟩)
theorem row_preorder_iff [Preorder P] (r : W → V) (a : W → P) (b : V → P)
    (hc : ColumnExact (· ≤ ·) r a b) :
    RowExact (· ≤ ·) r a b ↔ ∀ v, ∃ x, r x = v ∧ a x ≤ b v ∧ b v ≤ a x := by
  constructor
  · intro h v
    obtain ⟨x,hx,hrow⟩ := h.1 v
    have h1 : a x ≤ b v := hrow (show v ∈ RivalRow (· ≤ ·) b (b v) from le_rfl)
    exact ⟨x,hx,h1,(hc (b v) v).2 le_rfl x hx⟩
  · intro h
    constructor
    · intro v
      obtain ⟨x,hx,h1,_⟩ := h v
      exact ⟨x,hx,fun t ht => h1.trans ht⟩
    · intro x hx t ht
      exact ((hc (b (r x)) (r x)).2 le_rfl x rfl).trans ht
theorem preorder_exact_fiber [Preorder P] (r : W → V) (a : W → P) (b : V → P)
    (hc : ColumnExact (· ≤ ·) r a b) (A : Set V) (x : W) :
    x ∈ Opt (· ≤ ·) (r ⁻¹' A) a ↔
      r x ∈ Opt (· ≤ ·) A b ∧ a x ≤ b (r x) ∧ b (r x) ≤ a x := by
  rw [source_opt_iff _ r a b hc A x,target_opt_iff]
  constructor
  · rintro ⟨hx,hrow⟩
    have hb := (hc (b (r x)) (r x)).2 le_rfl x rfl
    exact ⟨⟨hx,fun t ht => hb.trans (hrow ht)⟩,hrow hx,hb⟩
  · rintro ⟨⟨hx,hrow⟩,ha,_⟩
    exact ⟨hx,fun t ht => ha.trans (hrow ht)⟩
theorem lower_attained_column [Preorder P] (r : W → V) (a : W → P) (b : V → P)
    (hbound : ∀ x, b (r x) ≤ a x)
    (hatt : ∀ v, ∃ x, r x = v ∧ a x ≤ b v) :
    ColumnExact (· ≤ ·) r a b := by
  intro p v
  constructor
  · intro hp
    obtain ⟨x,hx,ha⟩ := hatt v
    exact (hp x hx).trans ha
  · intro hp x hx
    have hb := hbound x
    rw [hx] at hb
    exact hp.trans hb
theorem lower_attained_row [Preorder P] (r : W → V) (a : W → P) (b : V → P)
    (hbound : ∀ x, b (r x) ≤ a x)
    (hatt : ∀ v, ∃ x, r x = v ∧ a x ≤ b v) :
    RowExact (· ≤ ·) r a b := by
  apply (row_preorder_iff r a b (lower_attained_column r a b hbound hatt)).2
  intro v
  obtain ⟨x,hx,ha⟩ := hatt v
  have hb := hbound x
  rw [hx] at hb
  exact ⟨x,hx,ha,hb⟩
theorem uniform_unique_iff (R : P → P → Prop) (hrefl : Reflexive R)
    (r : W → V) (a : W → P) (b : V → P)
    (hc : ColumnExact R r a b) (hr : RowExact R r a b) :
    (∀ A v, v ∈ Opt R A b → ∃! x, r x = v ∧ x ∈ Opt R (r ⁻¹' A) a) ↔
      (∀ v, ∃! x, r x = v ∧ R (a x) (b v)) := by
  constructor
  · intro h v
    have hv : v ∈ Opt R ({v} : Set V) b :=
      (target_opt_iff R b _ v).2 ⟨by simp,by
        intro t ht
        have he : t = v := by simpa using ht
        subst t
        exact hrefl _⟩
    obtain ⟨x,hx,hu⟩ := h {v} v hv
    have hh := (source_opt_iff R r a b hc {v} x).1 hx.2
    refine ⟨x,⟨hx.1,hh.2 (by simp)⟩,?_⟩
    intro y hy
    apply hu y
    refine ⟨hy.1,(source_opt_iff R r a b hc {v} y).2 ⟨by simp [hy.1],?_⟩⟩
    intro t ht
    have he : t=v := by simpa using ht
    simpa [he] using hy.2
  · intro h A v hv
    have hi := (row_exact_iff_all_optimizer_images R hrefl r a b hc).1 hr A
    rw [← hi] at hv
    obtain ⟨x,hx,he⟩ := hv
    have hx' := (source_opt_iff R r a b hc A x).1 hx
    have hxv : R (a x) (b v) := by simpa [he] using hx'.2 hx'.1
    obtain ⟨z,hz,huniq⟩ := h v
    refine ⟨x,⟨he,hx⟩,?_⟩
    intro y hy
    have hy' := (source_opt_iff R r a b hc A y).1 hy.2
    have hyv : R (a y) (b v) := by simpa [hy.1] using hy'.2 hy'.1
    exact (huniq y ⟨hy.1,hyv⟩).trans (huniq x ⟨he,hxv⟩).symm

section Composition
variable {U : Type*}
theorem exact_columns_comp (R : P → P → Prop) (r : W → V) (s : V → U)
    (a : W → P) (b : V → P) (c : U → P)
    (h1 : ColumnExact R r a b) (h2 : ColumnExact R s b c) :
    ColumnExact R (s ∘ r) a c := by
  apply (column_exact_iff_all_menus R _ a c).2
  intro A
  change Surv R (r ⁻¹' (s ⁻¹' A)) a = Surv R A c
  rw [(column_exact_iff_all_menus R r a b).1 h1,
    (column_exact_iff_all_menus R s b c).1 h2]
theorem exact_rows_comp (R : P → P → Prop) (hrefl : Reflexive R)
    (r : W → V) (s : V → U) (a : W → P) (b : V → P) (c : U → P)
    (h1 : ColumnExact R r a b) (h2 : ColumnExact R s b c)
    (hr1 : RowExact R r a b) (hr2 : RowExact R s b c) :
    RowExact R (s ∘ r) a c := by
  apply (row_exact_iff_all_optimizer_images R hrefl _ a c (exact_columns_comp R r s a b c h1 h2)).2
  intro A
  change (s ∘ r) '' Opt R (r ⁻¹' (s ⁻¹' A)) a = Opt R A c
  rw [Set.image_comp,(row_exact_iff_all_optimizer_images R hrefl r a b h1).1 hr1,
    (row_exact_iff_all_optimizer_images R hrefl s b c h2).1 hr2]
end Composition

namespace Examples
def mapUnit : Bool → Unit := fun _ => ()
def gradeSet (b : Bool) : Set Bool := {b}
def emptyGrade : Unit → Set Bool := fun _ => ∅
theorem finite_column_without_optimizer :
    ColumnExact (· ≤ ·) mapUnit gradeSet emptyGrade ∧
      ¬ RowExact (· ≤ ·) mapUnit gradeSet emptyGrade := by
  have hc : ColumnExact (· ≤ ·) mapUnit gradeSet emptyGrade := by
    intro p v
    constructor
    · intro h z hz
      have h1 := h (!z) rfl hz
      simp [gradeSet] at h1
    · intro h x _
      exact h.trans (Set.empty_subset _)
  refine ⟨hc,?_⟩
  intro hr
  obtain ⟨x,_,hx,_⟩ := (row_preorder_iff mapUnit gradeSet emptyGrade hc).1 hr ()
  have hi : x ∈ gradeSet x := by simp [gradeSet]
  exact hx hi
def RawR (p a : Fin 3) : Prop := p=a ∨ p=2 ∨ (p=0 ∧ a=2)
def RawMap (x : Fin 3) : Bool := x=1
def RawTarget (v : Bool) : Fin 3 := if v then 1 else 0
theorem raw_reflexive : Reflexive RawR := fun _ => Or.inl rfl
theorem raw_column : ColumnExact RawR RawMap id RawTarget := by
  intro p v
  fin_cases p <;> cases v <;> simp [RawR,RawMap,RawTarget] <;> decide
theorem raw_has_target_row : ∀ v, ∃ x, RawMap x = v ∧
    RivalRow RawR RawTarget (RawTarget v) ⊆ RivalRow RawR RawTarget (id x) := by
  intro v
  refine ⟨RawTarget v,?_,Subset.rfl⟩
  cases v <;> decide
theorem raw_false_positive : ¬ RowExact RawR RawMap id RawTarget := by
  intro h
  have hv : RawR (id 2) (RawTarget (RawMap 2)) := by simp [RawR,RawTarget,RawMap]
  have hx : true ∈ RivalRow RawR RawTarget (id 2) := by simp [RivalRow,RawR,RawTarget]
  have hy := h.2 2 hv hx
  exact (by simp [RivalRow,RawR,RawTarget,RawMap] : ¬ true ∈ RivalRow RawR RawTarget (RawTarget (RawMap 2))) hy
end Examples
end LaxGradeCover
