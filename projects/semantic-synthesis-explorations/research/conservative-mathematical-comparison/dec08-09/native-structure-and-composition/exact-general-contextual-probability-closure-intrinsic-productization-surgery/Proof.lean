import Mathlib
namespace ProductizationClosure
open Set
universe u v w
def Admissible {X : Type u} (E : Set X → Set X) (r : X → X → Prop)
    (D : Set X) : Prop := E D ⊆ D ∧ ∀ x ∈ D, ∀ y, r x y → y ∈ D
def Generated {X : Type u} (E : Set X → Set X) (r : X → X → Prop)
    (A : Set X) : Set X :=
  {x | ∀ D : Set X, A ⊆ D → Admissible E r D → x ∈ D}
theorem generated_extensive {X : Type u} (E : Set X → Set X)
    (r : X → X → Prop) (A : Set X) : A ⊆ Generated E r A := by
  intro x hx D hAD hD
  exact hAD hx
theorem generated_least {X : Type u} (E : Set X → Set X) (r : X → X → Prop)
    {A D : Set X} (hAD : A ⊆ D) (hD : Admissible E r D) :
    Generated E r A ⊆ D := fun _ hx => hx D hAD hD
theorem generated_admissible {X : Type u} {E : Set X → Set X}
    (hE : Monotone E) (r : X → X → Prop) (A : Set X) :
    Admissible E r (Generated E r A) := by
  constructor
  · intro x hx D hAD hD
    exact hD.1 (hE (generated_least E r hAD hD) hx)
  · intro x hx y hxy D hAD hD
    exact hD.2 x (hx D hAD hD) y hxy
theorem generated_mono {X : Type u} (E : Set X → Set X) (r : X → X → Prop) :
    Monotone (Generated E r) := by
  intro A B hAB x hx D hBD hD
  exact hx D (hAB.trans hBD) hD
theorem generated_idem {X : Type u} {E : Set X → Set X}
    (hE : Monotone E) (r : X → X → Prop) (A : Set X) :
    Generated E r (Generated E r A) = Generated E r A :=
  Subset.antisymm
    (generated_least E r Subset.rfl (generated_admissible hE r A))
    (generated_extensive E r _)
theorem generated_majorizes {X : Type u} {E : Set X → Set X}
    (hE : Monotone E) (r : X → X → Prop) (A : Set X) :
    E A ⊆ Generated E r A :=
  (hE (generated_extensive E r A)).trans (generated_admissible hE r A).1
theorem generated_surgery {X : Type u} {E : Set X → Set X}
    (hE : Monotone E) {r : X → X → Prop} {A : Set X}
    {x y : X} (hx : x ∈ A) (h : r x y) : y ∈ Generated E r A :=
  (generated_admissible hE r A).2 x (generated_extensive E r A hx) y h
theorem preimage_admissible {X : Type u} {Y : Type v}
    {E : Set X → Set X} {F : Set Y → Set Y}
    {r : X → X → Prop} {s : Y → Y → Prop} (hF : Monotone F)
    (f : X → Y) (hf : ∀ A, f '' E A ⊆ F (f '' A))
    (hr : ∀ x y, r x y → s (f x) (f y))
    {D : Set Y} (hD : Admissible F s D) :
    Admissible E r (f ⁻¹' D) := by
  constructor
  · intro x hx
    have hsub : f '' (f ⁻¹' D) ⊆ D := by rintro _ ⟨z,hz,rfl⟩; exact hz
    exact hD.1 (hF hsub (hf _ ⟨x,hx,rfl⟩))
  · intro x hx y hxy
    exact hD.2 (f x) hx (f y) (hr _ _ hxy)
theorem image_generated {X : Type u} {Y : Type v}
    {E : Set X → Set X} {F : Set Y → Set Y}
    {r : X → X → Prop} {s : Y → Y → Prop} (hF : Monotone F)
    (f : X → Y) (hf : ∀ A, f '' E A ⊆ F (f '' A))
    (hr : ∀ x y, r x y → s (f x) (f y)) {A : Set X}
    {D : Set Y} (hAD : f '' A ⊆ D) (hD : Admissible F s D) :
    f '' Generated E r A ⊆ D := by
  rintro _ ⟨x,hx,rfl⟩
  exact generated_least E r (fun z hz => hAD ⟨z,hz,rfl⟩)
    (preimage_admissible hF f hf hr hD) hx

section Composition
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {E : Set X → Set X} {F : Set Y → Set Y} {G : Set Z → Set Z}
variable {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
def Composite (H : X → Y → Z → Prop) (A : Set X) (B : Set Y) : Set Z :=
  {z | ∃ a ∈ A, ∃ b ∈ B, H a b z}
theorem markov_pair_image (hG : Monotone G) (m : X → Y → Z)
    (hE : ∀ b A, (fun a => m a b) '' E A ⊆ G ((fun a => m a b) '' A))
    (hF : ∀ a B, m a '' F B ⊆ G (m a '' B))
    (hr : ∀ b a a', r a a' → t (m a b) (m a' b))
    (hs : ∀ a b b', s b b' → t (m a b) (m a b'))
    {A : Set X} {B : Set Y} {D : Set Z} (hD : Admissible G t D)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, m a b ∈ D) :
    ∀ a ∈ Generated E r A, ∀ b ∈ Generated F s B, m a b ∈ D := by
  have h1 : ∀ b ∈ B, ∀ a ∈ Generated E r A, m a b ∈ D := by
    intro b hb a ha
    apply image_generated hG (fun a => m a b) (hE b) (hr b) _ hD
      ⟨a,ha,rfl⟩
    rintro _ ⟨a',ha',rfl⟩
    exact hAB a' ha' b hb
  intro a ha b hb
  apply image_generated hG (m a) (hF a) (hs a) _ hD ⟨b,hb,rfl⟩
  rintro _ ⟨b',hb',rfl⟩
  exact h1 b' hb' a ha
theorem composition_nucleus (hG : Monotone G) (m : X → Y → Z)
    (H : X → Y → Z → Prop) (hm : ∀ a b, H a b (m a b))
    (hsurg : ∀ a b z, H a b z → t (m a b) z)
    (hE : ∀ b A, (fun a => m a b) '' E A ⊆ G ((fun a => m a b) '' A))
    (hF : ∀ a B, m a '' F B ⊆ G (m a '' B))
    (hr : ∀ b a a', r a a' → t (m a b) (m a' b))
    (hs : ∀ a b b', s b b' → t (m a b) (m a b'))
    (A : Set X) (B : Set Y) :
    Composite H (Generated E r A) (Generated F s B) ⊆
      Generated G t (Composite H A B) := by
  rintro z ⟨a,ha,b,hb,hz⟩
  have hD := generated_admissible hG t (Composite H A B)
  have hmark := markov_pair_image hG m hE hF hr hs hD
    (fun a ha b hb => generated_extensive G t (Composite H A B) ⟨a,ha,b,hb,hm a b⟩)
  exact hD.2 (m a b) (hmark a ha b hb) z (hsurg a b z hz)
end Composition
theorem minimality {X : Type u} {E : Set X → Set X} {r : X → X → Prop}
    (j : Set X → Set X) (hj : Monotone j) (hje : ∀ A, A ⊆ j A)
    (hji : ∀ A, j (j A) ⊆ j A) (hmajor : ∀ A, E A ⊆ j A)
    (hs : ∀ x y, r x y → y ∈ j {x}) (A : Set X) :
    Generated E r A ⊆ j A := by
  apply generated_least E r (hje A)
  constructor
  · exact (hmajor _).trans (hji A)
  · intro x hx y hxy
    have hsing : ({x} : Set X) ⊆ j A := by simpa using hx
    exact hji A (hj hsing (hs x y hxy))
end ProductizationClosure

namespace FiniteProductization
open BigOperators
variable {X Y Z I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
def LeftMarginal (p : X → Y → ℝ) (x : X) : ℝ := ∑ y, p x y
def RightMarginal (p : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x y
def Independent (p : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  LeftMarginal p x * RightMarginal p y
def Update (p : X → Y → ℝ) (K : Y → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ y, p x y * K y z
def Mixture (w : I → ℝ) (p : I → X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ i, w i * p i x y
omit [Fintype X] in
theorem update_left (p : X → Y → ℝ) (K : Y → Z → ℝ)
    (hK : ∀ y, ∑ z, K y z = 1) (x : X) :
    LeftMarginal (Update p K) x = LeftMarginal p x := by
  simp only [LeftMarginal,Update]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum,hK,mul_one]
omit [Fintype Z] in
theorem update_right (p : X → Y → ℝ) (K : Y → Z → ℝ) (z : Z) :
    RightMarginal (Update p K) z = ∑ y, RightMarginal p y * K y z := by
  simp only [RightMarginal,Update]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
theorem update_independent (p : X → Y → ℝ) (K : Y → Z → ℝ)
    (hK : ∀ y, ∑ z, K y z = 1) :
    Update (Independent p) K = Independent (Update p K) := by
  funext x z
  simp only [Independent,update_left _ _ hK,update_right,Update]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring
omit [Fintype X] [Fintype Z] in
theorem update_mixture (w : I → ℝ) (p : I → X → Y → ℝ) (K : Y → Z → ℝ) :
    Update (Mixture w p) K = Mixture w (fun i => Update (p i) K) := by
  funext x z
  simp only [Update,Mixture]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring
omit [Fintype X] [Fintype Z] in
theorem update_nonnegative (p : X → Y → ℝ) (K : Y → Z → ℝ)
    (hp : ∀ x y, 0 ≤ p x y) (hK : ∀ y z, 0 ≤ K y z) (x : X) (z : Z) :
    0 ≤ Update p K x z :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (hp x y) (hK y z))
def Surgery (a b : X → Y → ℝ) : Prop :=
  ∃ (w : I → ℝ) (p : I → X → Y → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i x y, 0 ≤ p i x y) ∧ (∀ i, ∑ x, ∑ y, p i x y = 1) ∧
      a = Mixture w (fun i => Independent (p i)) ∧ b = Mixture w p
theorem update_surgery {a b : X → Y → ℝ} (K : Y → Z → ℝ)
    (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1)
    (h : Surgery (I:=I) a b) :
    Surgery (I:=I) (Update a K) (Update b K) := by
  obtain ⟨w,p,hw0,hw1,hp0,hp1,rfl,rfl⟩ := h
  refine ⟨w,(fun i => Update (p i) K),hw0,hw1,?_,?_,?_,?_⟩
  · intro i
    exact update_nonnegative _ _ (hp0 i) hK0
  · intro i
    change (∑ x, LeftMarginal (Update (p i) K) x) = 1
    simp_rw [update_left _ _ hK1]
    exact hp1 i
  · rw [update_mixture]
    simp_rw [update_independent _ _ hK1]
  · exact update_mixture _ _ _
end FiniteProductization
