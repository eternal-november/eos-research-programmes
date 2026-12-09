import Mathlib
namespace FactorizationOfComparisons
universe u v w z
variable {X : Type u} {D : Type v} (q : D → X)
variable (A : X → Type w) (B : D → Type z)
variable (m : (d : D) → A (q d) → B d)

def Candidate (e : (d : D) → B d) (x : X) :=
  { a : A x // ∀ (d : D) (h : q d = x), m d (h.symm ▸ a) = e d }

def Factorization (e : (d : D) → B d) :=
  { s : (x : X) → A x // ∀ d, m d (s (q d)) = e d }

def factorEquiv (e : (d : D) → B d) :
    Factorization q A B m e ≃ ((x : X) → Candidate q A B m e x) where
  toFun s x := ⟨s.val x, fun d h => by
    subst x
    exact s.property d⟩
  invFun c := ⟨fun x => (c x).val, fun d => (c (q d)).property d rfl⟩
  left_inv s := by rfl
  right_inv c := by
    funext x
    exact Subtype.ext rfl

theorem factorization_exists_iff (e : (d : D) → B d) :
    Nonempty (Factorization q A B m e) ↔
      Nonempty ((x : X) → Candidate q A B m e x) :=
  (factorEquiv q A B m e).nonempty_congr

theorem factorization_implies_local (e : (d : D) → B d)
    (s : Factorization q A B m e) (d : D) :
    ∃ a : A (q d), m d a = e d :=
  ⟨s.val (q d), s.property d⟩

theorem pointwise_insufficiency :
    (∀ d : Bool, ∃ a : Bool, a = d) ∧
    ¬ ∃ a : Bool, ∀ d : Bool, a = d := by
  constructor
  · intro d
    exact ⟨d, rfl⟩
  · rintro ⟨a, h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))

#print axioms factorEquiv
#print axioms factorization_exists_iff
#print axioms factorization_implies_local
#print axioms pointwise_insufficiency
end FactorizationOfComparisons
