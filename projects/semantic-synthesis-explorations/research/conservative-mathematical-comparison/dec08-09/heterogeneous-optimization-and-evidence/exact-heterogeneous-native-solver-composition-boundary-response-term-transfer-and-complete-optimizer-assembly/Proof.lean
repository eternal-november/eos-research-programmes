import Mathlib
namespace HeterogeneousBoundary
open Set
variable {X Y B : Type*} {n : ℕ}
def ClosedN (p : (Fin n → X) → X) (A : Set X) :=
  ∀ f : Fin n → X, (∀ i, f i ∈ A) → p f ∈ A
def Response (q : X → B) (p : (Fin n → X) → X) (v : Fin n → B) : Set B :=
  {b | ∃ x : Fin n → X, (∀ i, q (x i) = v i) ∧ q (p x) = b}
def SupportClosed (q : X → B) (p : (Fin n → X) → X) (S : Set B) :=
  ∀ v : Fin n → B, (∀ i, v i ∈ S) → Response q p v ⊆ S
theorem pullback_iff_response (q : X → B) (p : (Fin n → X) → X) (S : Set B) :
    ClosedN p (q ⁻¹' S) ↔ SupportClosed q p S := by
  constructor
  · intro hc v hv b hb
    obtain ⟨x,hx,he⟩ := hb
    rw [← he]
    exact hc x (fun i => by change q (x i) ∈ S; rw [hx i]; exact hv i)
  · intro hc x hx
    exact hc (fun i => q (x i)) hx ⟨x,fun _ => rfl,rfl⟩
theorem response_functional_on_lifts (q : X → B) (p : (Fin n → X) → X)
    (f : (Fin n → B) → B) (h : ∀ x, q (p x) = f (fun i => q (x i)))
    (v : Fin n → B) (hl : ∀ i, ∃ x, q x = v i) :
    Response q p v = {f v} := by
  classical
  ext b
  constructor
  · rintro ⟨x,hx,he⟩
    have hh : (fun i => q (x i)) = v := funext hx
    rw [← he,h x,hh]
    simp
  · intro hb
    have he : b = f v := hb
    choose x hx using hl
    exact ⟨x,hx,by rw [h x,funext hx,he]⟩
theorem intersection_closed (p : (Fin n → X) → X) (A C : Set X)
    (hA : ClosedN p A) (hC : ClosedN p C) : ClosedN p (A ∩ C) :=
  fun x hx => ⟨hA x (fun i => (hx i).1),hC x (fun i => (hx i).2)⟩
theorem support_pullback_import (q : X → B) (p : (Fin n → X) → X) (R : Set X) (S : Set B)
    (hR : ClosedN p R) (hS : SupportClosed q p S) :
    ClosedN p (R ∩ q ⁻¹' S) :=
  intersection_closed p R _ hR ((pullback_iff_response q p S).mpr hS)
inductive Gen3 (p : Y → Y → Y → Y) (A : Set Y) : Y → Prop
  | seed {x} (hx : x ∈ A) : Gen3 p A x
  | step {x y z} (hx : Gen3 p A x) (hy : Gen3 p A y) (hz : Gen3 p A z) :
      Gen3 p A (p x y z)
def Closed3 (p : Y → Y → Y → Y) (A : Set Y) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, p x y z ∈ A
theorem gen_closed (p : Y → Y → Y → Y) (A : Set Y) : Closed3 p {y | Gen3 p A y} :=
  fun _ hx _ hy _ hz => Gen3.step hx hy hz
theorem gen_least (p : Y → Y → Y → Y) (A R : Set Y)
    (hA : A ⊆ R) (hR : Closed3 p R) {y : Y} (hy : Gen3 p A y) :
    y ∈ R := by
  induction hy with
  | seed h => exact hA h
  | step _ _ _ ih1 ih2 ih3 => exact hR _ ih1 _ ih2 _ ih3
def Transfer (q : X → B) (r : Y → B) (p : (Fin n → X) → X) (m : Y → Y → Y → Y) :=
  ∀ R : Set Y, Closed3 m R → ClosedN p (q ⁻¹' (r '' R))
def LocalTransfer (q : X → B) (r : Y → B) (p : (Fin n → X) → X) (m : Y → Y → Y → Y) :=
  ∀ x : Fin n → X, ∀ y : Fin n → Y, (∀ i, q (x i) = r (y i)) →
      ∃ z, Gen3 m (range y) z ∧ q (p x) = r z
theorem universal_transfer_iff_local_term (q : X → B) (r : Y → B)
    (p : (Fin n → X) → X) (m : Y → Y → Y → Y) :
    Transfer q r p m ↔ LocalTransfer q r p m := by
  constructor
  · intro h x y he
    have hh := h {z | Gen3 m (range y) z} (gen_closed m (range y))
    have hp : ∀ i, x i ∈ q ⁻¹' (r '' {z | Gen3 m (range y) z}) := by
      intro i
      exact ⟨y i,Gen3.seed ⟨i,rfl⟩,(he i).symm⟩
    obtain ⟨z,hz,hq⟩ := hh x hp
    exact ⟨z,hz,hq.symm⟩
  · intro h R hR x hx
    classical
    have hh : ∀ i, ∃ y ∈ R, r y = q (x i) := hx
    choose y hy he using hh
    obtain ⟨z,hz,hq⟩ := h x y (fun i => (he i).symm)
    exact ⟨z,gen_least m (range y) R (by rintro _ ⟨i,rfl⟩; exact hy i) hR hz,hq.symm⟩
def Joined (q : X → B) (r : Y → B) (A : Set X) (C : Set Y) : Set (X × Y) :=
  {z | z.1 ∈ A ∧ z.2 ∈ C ∧ q z.1 = r z.2}
theorem left_join_projection (q : X → B) (r : Y → B) (A : Set X) (C : Set Y) :
    Prod.fst '' Joined q r A C = A ∩ q ⁻¹' (r '' C) := by
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,rfl⟩
    exact ⟨hu,⟨v,hv,h.symm⟩⟩
  · rintro ⟨hx,⟨y,hy,h⟩⟩
    exact ⟨(x,y),⟨hx,hy,h.symm⟩,rfl⟩
theorem projected_subproblem_stays_native (q : X → B) (r : Y → B)
    (A : Set X) (C : Set Y) (p : (Fin n → X) → X) (m : Y → Y → Y → Y)
    (hA : ClosedN p A) (hC : Closed3 m C) (h : LocalTransfer q r p m) :
    ClosedN p (Prod.fst '' Joined q r A C) := by
  rw [left_join_projection]
  exact intersection_closed p A _ hA
    ((universal_transfer_iff_local_term q r p m).mpr h C hC)
end HeterogeneousBoundary
