import Mathlib
namespace DependentGrades
def Compatible {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a)) (s : ∀ a, P a) (t : ∀ b, Q b) : Prop :=
  ∀ a, q a (s a) = t (r a)
theorem lift_iff_pointwise {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a)) (t : ∀ b, Q b) :
    (∃ s : ∀ a, P a, Compatible r q s t) ↔ ∀ a, ∃ w : P a, q a w = t (r a) := by
  classical
  constructor
  · rintro ⟨s,hs⟩ a; exact ⟨s a,hs a⟩
  · intro h
    exact ⟨fun a => Classical.choose (h a), fun a => Classical.choose_spec (h a)⟩
theorem all_lift_iff_surj {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a)) (t₀ : ∀ b, Q b) :
    (∀ t : ∀ b, Q b, ∃ s : ∀ a, P a, Compatible r q s t) ↔ ∀ a, Function.Surjective (q a) := by
  classical
  constructor
  · intro h a v
    let t := Function.update t₀ (r a) v
    obtain ⟨s,hs⟩ := h t
    refine ⟨s a, ?_⟩
    exact (hs a).trans (by simp [t])
  · intro h t
    exact (lift_iff_pointwise r q t).2 (fun a => h a (t (r a)))
theorem unique_target {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a)) (s : ∀ a, P a)
    (hr : Function.Surjective r) (t u : ∀ b, Q b)
    (ht : Compatible r q s t) (hu : Compatible r q s u) : t = u := by
  funext b
  obtain ⟨a,rfl⟩ := hr b
  exact (ht a).symm.trans (hu a)
theorem all_lifts_unique_iff_injective {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a))
    (h : ∀ t : ∀ b, Q b, ∃ s : ∀ a, P a, Compatible r q s t)
    (t₀ : ∀ b, Q b) :
    (∀ (t : ∀ b, Q b) (s u : ∀ a, P a), Compatible r q s t → Compatible r q u t → s = u) ↔
      ∀ a, Function.Injective (q a) := by
  classical
  constructor
  · intro uniq a x y hxy
    let t := Function.update t₀ (r a) (q a x)
    obtain ⟨s,hs⟩ := h t
    let sx := Function.update s a x
    let sy := Function.update s a y
    have h1 : Compatible r q sx t := by
      intro b; by_cases hb : b = a
      · subst b; simp [sx,t]
      · simpa [sx, Function.update_of_ne hb] using hs b
    have h2 : Compatible r q sy t := by
      intro b; by_cases hb : b = a
      · subst b; simp [sy,t,hxy]
      · simpa [sy, Function.update_of_ne hb] using hs b
    have e := congrFun (uniq t sx sy h1 h2) a
    simpa [sx,sy] using e
  · intro hi t s u hs hu
    funext a
    exact hi a ((hs a).trans (hu a).symm)
theorem descent_failure_even_fiber_bijective :
    (∀ _a : Bool, Function.Bijective (fun v : Bool => v)) ∧
    ¬ ∃ t : Unit → Bool, Compatible (P := fun _ : Bool => Bool) (Q := fun _ : Unit => Bool)
      (fun _ => ()) (fun _ v => v) (fun a => a) t := by
  constructor
  · intro _; exact Function.bijective_id
  · rintro ⟨t,ht⟩
    have h := (ht true).trans (ht false).symm
    contradiction
theorem product_fiber_equiv {A B : Type*} {P : A → Type*} {Q : B → Type*}
    (r : A → B) (q : ∀ a, P a → Q (r a)) (t : ∀ b, Q b) :
    Nonempty ({s : ∀ a, P a // Compatible r q s t} ≃ (∀ a, {w : P a // q a w = t (r a)})) := by
  exact ⟨{ toFun := fun s a => ⟨s.val a, s.property a⟩
           invFun := fun w => ⟨fun a => (w a).val, fun a => (w a).property⟩
           left_inv := fun s => by apply Subtype.ext; rfl
           right_inv := fun w => by funext a; apply Subtype.ext; rfl }⟩
theorem nondependent_descent_iff {A B V : Type*} (r : A → B)
    (d : A → V) (hr : Function.Surjective r) :
    (∃ t : B → V, ∀ a, d a = t (r a)) ↔ ∀ a b, r a = r b → d a = d b := by
  classical
  constructor
  · rintro ⟨t,ht⟩ a b h; rw [ht,ht,h]
  · intro h
    let t : B → V := fun b => d (Classical.choose (hr b))
    exact ⟨t, fun a => h a _ (Classical.choose_spec (hr (r a))).symm⟩
theorem all_sections_constant_if_cross {A B V : Type*} {P : A → Type*}
    (r : A → B) (q : ∀ a, P a → V) (s₀ : ∀ a,P a)
    (h : ∀ s : ∀ a,P a, ∀ x y, r x = r y → q x (s x) = q y (s y))
    (x y : A) (hne : x ≠ y) (hr : r x = r y) :
    ∀ a : P x, ∀ b : P y, q x a = q y b := by
  classical
  intro a b
  let s := Function.update (Function.update s₀ x a) y b
  have hh := h s x y hr
  simpa [s, Function.update_of_ne hne] using hh
theorem cross_condition_suffices {A B V : Type*} {P : A → Type*}
    (r : A → B) (q : ∀ a, P a → V)
    (h : ∀ x y, x ≠ y → r x = r y → ∀ a : P x, ∀ b : P y, q x a = q y b) :
    ∀ s : ∀ a,P a, ∀ x y, r x = r y → q x (s x) = q y (s y) := by
  intro s x y he
  by_cases hxy : x = y
  · subst y; rfl
  · exact h x y hxy he (s x) (s y)
theorem composite_factor_if_injective {A B C U V : Type*}
    (r : A → B) (e : B → C) (q : A → U) (j : B → U → V) (t : C → V)
    (hr : Function.Surjective r) (hj : ∀ b, Function.Injective (j b))
    (h : ∀ a, j (r a) (q a) = t (e (r a))) :
    ∃ s : B → U, (∀ a, q a = s (r a)) ∧ ∀ b, j b (s b) = t (e b) := by
  have hsame : ∀ x y, r x = r y → q x = q y := by
    intro x y he
    apply hj (r x)
    rw [h x, he, h y]
  obtain ⟨s,hs⟩ := (nondependent_descent_iff r q hr).2 hsame
  refine ⟨s,hs,?_⟩
  intro b; obtain ⟨a,rfl⟩ := hr b
  rw [← hs a, h]
theorem composite_hides_intermediate_failure :
    (∀ a : Bool, (fun _ : Bool => ()) a = ()) ∧
    ¬ ∃ s : Unit → Bool, ∀ a : Bool, a = s () := by
  constructor
  · intro _; rfl
  · rintro ⟨s,h⟩
    have e := (h true).trans (h false).symm
    contradiction
end DependentGrades
