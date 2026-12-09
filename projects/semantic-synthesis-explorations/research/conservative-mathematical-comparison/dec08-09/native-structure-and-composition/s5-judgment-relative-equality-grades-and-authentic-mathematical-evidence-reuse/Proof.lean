import Mathlib
namespace ProofGrade
def Safe {X W : Type*} (A : X → W → Prop) (E : X → X → Prop) : Prop :=
  ∀ x, ∃ w, ∀ y, E x y → A y w
def Pair {X W : Type*} (A : X → W → Prop) (x y : X) : Prop :=
  ∃ w, A x w ∧ A y w
theorem safe_refine {X W : Type*} (A : X → W → Prop) (E F : X → X → Prop)
    (h : ∀ x y, E x y → F x y) : Safe A F → Safe A E := by
  intro hs x
  obtain ⟨w, hw⟩ := hs x
  exact ⟨w, fun y hy => hw y (h x y hy)⟩
theorem safe_pair {X W : Type*} (A : X → W → Prop) (E : X → X → Prop)
    (hr : Reflexive E) (hs : Safe A E) : ∀ x y, E x y → Pair A x y := by
  intro x y h
  obtain ⟨w, hw⟩ := hs x
  exact ⟨w, hw x (hr x), hw y h⟩
theorem choice_kernel_safe {X W : Type*} (A : X → W → Prop) (f : X → W)
    (hf : ∀ x, A x (f x)) : Safe A (fun x y => f x = f y) := by
  intro x; refine ⟨f x, ?_⟩
  intro y h; rw [h]; exact hf y
theorem pair_criterion {X W : Type*} (A : X → W → Prop)
    (ha : ∀ x, ∃ w, A x w) (x y : X) (hp : Pair A x y) :
    ∃ f : X → W, (∀ z, A z (f z)) ∧ f x = f y := by
  classical
  obtain ⟨w,hx,hy⟩ := hp
  let f : X → W := fun z => if z = x ∨ z = y then w else Classical.choose (ha z)
  refine ⟨f, ?_, ?_⟩
  · intro z; by_cases hz : z = x ∨ z = y
    · simp only [f, if_pos hz]; rcases hz with h|h <;> subst z <;> assumption
    · simp only [f, if_neg hz]; exact Classical.choose_spec (ha z)
  · simp [f]
theorem greatest_safe_if_pair_equivalence {X W : Type*} (A : X → W → Prop)
    (he : Equivalence (Pair A)) (hs : Safe A (Pair A)) :
    ∃ E : X → X → Prop, Equivalence E ∧ Safe A E ∧
      ∀ F : X → X → Prop, Equivalence F → Safe A F → ∀ x y, F x y → E x y := by
  exact ⟨Pair A, he, hs, fun F hf hsf => safe_pair A F hf.refl hsf⟩
theorem greatest_safe_only_if_pair {X W : Type*} (A : X → W → Prop)
    (ha : ∀ x, ∃ w, A x w) (E : X → X → Prop)
    (he : Equivalence E) (hs : Safe A E)
    (hg : ∀ F : X → X → Prop, Equivalence F → Safe A F → ∀ x y, F x y → E x y) :
    ∀ x y, E x y ↔ Pair A x y := by
  intro x y; constructor
  · exact safe_pair A E he.refl hs x y
  · intro hp
    obtain ⟨f,hf,hxy⟩ := pair_criterion A ha x y hp
    exact hg (fun a b => f a = f b) ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩ (choice_kernel_safe A f hf) x y hxy
theorem selected_grade_projection {X W G : Type*} (A : X → W → Prop) (q : W → G)
    (E : X → X → Prop) (h : Safe A E) :
    Safe (fun x g => ∃ w, A x w ∧ q w = g) E := by
  intro x
  obtain ⟨w,hw⟩ := h x
  exact ⟨q w, fun y hy => ⟨w, hw y hy, rfl⟩⟩
theorem projected_grade_not_actual :
    Safe (fun x : Bool => fun g : Unit => ∃ w : Bool, x = w ∧ () = g) (fun _ _ => True) ∧
    ¬ Safe (fun x w : Bool => x = w) (fun _ _ => True) := by
  constructor
  · intro x; exact ⟨(), fun y _ => ⟨y,rfl,rfl⟩⟩
  · intro h
    obtain ⟨w,hw⟩ := h true
    have h1 := hw true trivial
    have h2 := hw false trivial
    cases w <;> contradiction
theorem all_pairs_not_common (n : ℕ) (hn : 3 ≤ n) :
    (∀ x y : Fin n, ∃ w : Fin n, w ≠ x ∧ w ≠ y) ∧
    ¬ ∃ w : Fin n, ∀ x : Fin n, w ≠ x := by
  classical
  constructor
  · intro x y
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x,y} := by
      intro w _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hw : w = x
      · exact Or.inl hw
      · exact Or.inr (h w hw)
    have hh := Finset.card_le_card hsub
    have hcard : ({x,y} : Finset (Fin n)).card ≤ 2 := by
      calc
        ({x,y} : Finset (Fin n)).card ≤ ({y} : Finset (Fin n)).card + 1 := Finset.card_insert_le x {y}
        _ = 2 := by simp
    simp at hh
    omega
  · rintro ⟨w,hw⟩; exact hw w rfl
theorem omit_one_uniform (n : ℕ) (a : Fin n) : ∃ w : Fin n, ∀ x, x ≠ a → w ≠ x := by
  exact ⟨a, fun x hx => Ne.symm hx⟩
end ProofGrade
