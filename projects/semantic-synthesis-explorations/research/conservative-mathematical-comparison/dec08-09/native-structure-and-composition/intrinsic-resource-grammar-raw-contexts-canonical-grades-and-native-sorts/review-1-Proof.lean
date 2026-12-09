import Mathlib
namespace MultioutputAudit

inductive Circuit : ℕ → ℕ → Type where
  | id (n : ℕ) : Circuit n n
  | unary : Circuit 1 1
  | swap : Circuit 2 2
  | xor : Circuit 2 1
  | comp {a b c : ℕ} : Circuit a b → Circuit b c → Circuit a c
  | tensor {a b c d : ℕ} : Circuit a b → Circuit c d → Circuit (a+c) (b+d)

def usesXor {a b : ℕ} : Circuit a b → Bool
  | .id _ => false
  | .unary => false
  | .swap => false
  | .xor => true
  | .comp f g => usesXor f || usesXor g
  | .tensor f g => usesXor f || usesXor g

theorem width_monotone {a b : ℕ} (c : Circuit a b) : b ≤ a := by
  induction c with
  | id => omega
  | unary => omega
  | swap => omega
  | xor => omega
  | comp f g hf hg => omega
  | tensor f g hf hg => omega

theorem width_preserving_never_merges {a b : ℕ} (c : Circuit a b) (h : a = b) :
    usesXor c = false := by
  induction c with
  | id => rfl
  | unary => rfl
  | swap => rfl
  | xor => omega
  | comp f g hf hg =>
    have h₁ := width_monotone f
    have h₂ := width_monotone g
    have he := hf (by omega)
    have he' := hg (by omega)
    simp [usesXor,he,he']
  | tensor f g hf hg =>
    have h₁ := width_monotone f
    have h₂ := width_monotone g
    have he := hf (by omega)
    have he' := hg (by omega)
    simp [usesXor,he,he']

def controlled (a b : Bool) : Bool × Bool := (a,xor a b)

def Indep (f : Bool → Bool → Bool) : Prop :=
  (∃ g : Bool → Bool, ∀ a b, f a b = g a) ∨
  (∃ g : Bool → Bool, ∀ a b, f a b = g b)

theorem xor_depends_both : ¬ Indep (fun a b => xor a b) := by
  intro h
  rcases h with ⟨g,hg⟩|⟨g,hg⟩
  · have ha := hg false false
    have hb := hg false true
    simp at ha hb
    grind
  · have ha := hg false false
    have hb := hg true false
    simp at ha hb
    grind

theorem controlled_joint : ¬ Indep (fun a b => (controlled a b).2) :=
  xor_depends_both

theorem controlled_involution (a b : Bool) :
    controlled (controlled a b).1 (controlled a b).2 = (a,b) := by
  cases a <;> cases b <;> decide


section Torsion
theorem free_map_annihilated {I : Type*} (f : ℤ →+ (I → ℤ))
    (h : ∀ x : ℤ, f (x+x) = 0) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  funext i
  have he := congrFun (h x) i
  rw [f.map_add] at he
  change f x i + f x i = 0 at he
  change f x i = 0
  omega

theorem torsion_scalar_map_annihilated {A : Type*} [AddGroup A] (f : A →+ ℤ)
    (h : ∀ x : A, x+x+x+x=0) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  have he := congrArg (fun y : A => f y) (h x)
  simp only [map_add,map_zero] at he
  change f x = 0
  omega

theorem cyclic4_double_zero :
    (Finset.univ.filter (fun x : ZMod 4 => x+x=0)).card = 2 := by decide

theorem klein4_double_zero :
    (Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => x+x=0)).card = 4 := by decide

theorem same_cardinal_different_double :
    Fintype.card (ZMod 4) = Fintype.card (ZMod 2 × ZMod 2) ∧
      (Finset.univ.filter (fun x : ZMod 4 => x+x=0)).card ≠
      (Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => x+x=0)).card := by decide
end Torsion

section PartialObservations
variable {A : Type*} (R : A → A → Prop)
def Forward (P : Set A) : Set A := { x | ∃ y ∈ P, R y x }
def Safe (N : Set A) : Set A := { x | ∀ y, R x y → y ∉ N }
def Closed (L : Set A) : Prop := ∀ x y, x ∈ L → R x y → y ∈ L

theorem forward_includes (hr : Reflexive R) (P : Set A) : P ⊆ Forward R P := by
  intro x hx; exact ⟨x,hx,hr x⟩

theorem forward_closes (ht : Transitive R) (P : Set A) : Closed R (Forward R P) := by
  intro x y hx hxy
  obtain ⟨z,hz,hzx⟩ := hx
  exact ⟨z,hz,ht hzx hxy⟩

theorem forward_least (P L : Set A) (hp : P ⊆ L) (hl : Closed R L) :
    Forward R P ⊆ L := by
  intro x hx
  obtain ⟨y,hy,h⟩ := hx
  exact hl y x (hp hy) h

theorem safe_closes (ht : Transitive R) (N : Set A) : Closed R (Safe R N) := by
  intro x y hx hxy z hyz
  exact hx z (ht hxy hyz)

theorem safe_avoids (hr : Reflexive R) (N : Set A) :
    Disjoint (Safe R N) N := by
  rw [Set.disjoint_left]
  intro x hx hn
  exact hx x (hr x) hn

theorem safe_greatest (N L : Set A) (hl : Closed R L) (hd : Disjoint L N) :
    L ⊆ Safe R N := by
  intro x hx y hy
  exact Set.disjoint_left.mp hd (hl x y hx hy)

theorem partial_interpolates (hr : Reflexive R) (ht : Transitive R) (P N : Set A) :
    (∃ L : Set A, P ⊆ L ∧ Closed R L ∧ Disjoint L N) ↔ Disjoint (Forward R P) N := by
  constructor
  · rintro ⟨L,hp,hl,hd⟩
    exact hd.mono_left (forward_least R P L hp hl)
  · intro h
    exact ⟨Forward R P,forward_includes R hr P,forward_closes R ht P,h⟩

theorem partial_interval (hr : Reflexive R) (P N L : Set A) (hl : Closed R L) :
    (P ⊆ L ∧ Disjoint L N) ↔
      (Forward R P ⊆ L ∧ L ⊆ Safe R N) := by
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨forward_least R P L hp hl,safe_greatest R N L hl hd⟩
  · rintro ⟨hp,hn⟩
    exact ⟨(forward_includes R hr P).trans hp,(safe_avoids R hr N).mono_left hn⟩
end PartialObservations
end MultioutputAudit
