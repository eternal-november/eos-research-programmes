import Mathlib

namespace NativeIncidence

variable {I R S : Type*} [AddCommGroup R] [AddCommGroup S]

abbrev Hist (I : Type*) := I →₀ ℤ

def Positive (x : Hist I) : Prop := ∀ i, 0 ≤ x i

noncomputable def pos (x : Hist I) : Hist I :=
  x.mapRange (fun a => max a 0) (by simp)

noncomputable def negp (x : Hist I) : Hist I := pos (-x)

def IdentOn {T U V : Type*} (s : T → Prop) (a : T → U) (q : T → V) : Prop :=
  ∀ x y, s x → s y → a x = a y → q x = q y

def Secant {T : Type*} [AddGroup T] (s : T → Prop) (z : T) : Prop :=
  ∃ x y, s x ∧ s y ∧ z = x - y

theorem positive_pos (x : Hist I) : Positive (pos x) := by
  intro i
  change 0 ≤ max (x i) 0
  exact le_max_right _ _

theorem positive_negp (x : Hist I) : Positive (negp x) := by
  exact positive_pos _

theorem split_hist (x : Hist I) : x = pos x - negp x := by
  ext i
  change x i = max (x i) 0 - max (-(x i)) 0
  omega

theorem positive_secant (x : Hist I) : Secant Positive x := by
  exact ⟨pos x, negp x, positive_pos _, positive_negp _, split_hist _⟩

theorem readout_secant {T : Type*} [AddCommGroup T] (s : T → Prop)
    (a : T →+ R) (q : T →+ S) :
    IdentOn s a q ↔ ∀ z, Secant s z → a z = 0 → q z = 0 := by
  constructor
  · intro h z hz ha
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    rw [map_sub, sub_eq_zero] at ha ⊢
    exact h x y hx hy ha
  · intro h x y hx hy he
    have hz := h (x-y) ⟨x, y, hx, hy, rfl⟩ (by simp [he])
    simpa only [map_sub, sub_eq_zero] using hz

theorem unrestricted_readout (a : Hist I →+ R) (q : Hist I →+ S) :
    IdentOn Positive a q ↔ ∀ z, a z = 0 → q z = 0 := by
  rw [readout_secant]
  constructor
  · intro h z; exact h z (positive_secant _)
  · intro h z _; exact h z

theorem unrestricted_identification (a : Hist I →+ R) :
    IdentOn Positive a (AddMonoidHom.id (Hist I)) ↔ Function.Injective a := by
  rw [unrestricted_readout]
  constructor
  · intro h x y hxy
    exact sub_eq_zero.mp (h (x-y) (by simp [hxy]))
  · intro h z hz
    exact h (by simp [hz])

theorem fibre_displacement {T : Type*} [AddCommGroup T] (s : T → Prop)
    (a : T →+ R) (x y : T) :
    (s y ∧ a y = a x) ↔ ∃ z, a z = 0 ∧ s (x+z) ∧ y = x+z := by
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨y-x, by simp [ha], ?_, ?_⟩
    · simpa [add_comm] using hy
    · abel
  · rintro ⟨z, hz, hy, rfl⟩; exact ⟨hy, by simp [hz]⟩

theorem pointwise_rigidity {T : Type*} [AddCommGroup T] (s : T → Prop)
    (a : T →+ R) (x : T) :
    (∀ y, s y → a y = a x → y = x) ↔
    ∀ z, a z = 0 → s (x+z) → z = 0 := by
  constructor
  · intro h z hz hs
    have e := h (x+z) hs (by simp [hz])
    simpa using e
  · intro h y hy he
    obtain ⟨z, hz, hs, hey⟩ := (fibre_displacement s a x y).mp ⟨hy, he⟩
    simpa [h z hz hs] using hey

theorem bad_pair (a : Hist I →+ R) (q : Hist I →+ S) (z : Hist I)
    (ha : a z = 0) (hq : q z ≠ 0) :
    a (pos z) = a (negp z) ∧ q (pos z) ≠ q (negp z) := by
  have e := split_hist z
  nth_rw 1 [e] at ha hq
  constructor
  · exact sub_eq_zero.mp ((map_sub a _ _).symm.trans ha)
  · intro he; exact hq (by simp [he])

abbrev V := Bool × Bool × Bool
abbrev M := V × V × V

def dot (a b : V) : Bool :=
  xor (a.1 && b.1) (xor (a.2.1 && b.2.1) (a.2.2 && b.2.2))

def mul (a : M) (v : V) : V := (dot a.1 v, dot a.2.1 v, dot a.2.2 v)
def tr (a : M) : M :=
  ((a.1.1, a.2.1.1, a.2.2.1),
   (a.1.2.1, a.2.1.2.1, a.2.2.2.1),
   (a.1.2.2, a.2.1.2.2, a.2.2.2.2))
def pts : List V :=
  [(false,false,true), (false,true,false), (false,true,true), (true,false,false),
   (true,false,true), (true,true,false), (true,true,true)]
def mark (ms : List M) : Nat :=
  (pts.filter (fun v => ms.all (fun m => mul m v == v))).length

def e12 : M := ((true,true,false),(false,true,false),(false,false,true))
def e13 : M := ((true,false,true),(false,true,false),(false,false,true))
theorem seven : pts.length = 7 := by
  decide

theorem pts_exact (v : V) : v ∈ pts ↔ v ≠ (false,false,false) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem one_mark (m : M) : mark [m] = mark [tr m] := by
  rcases m with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  revert a b c d e f g h i
  decide

theorem primal_joint : mark [e12,e13] = 1 := by
  decide

theorem dual_joint : mark [tr e12,tr e13] = 3 := by
  decide

theorem joint_distinct : mark [e12,e13] ≠ mark [tr e12,tr e13] := by
  decide

theorem double_transpose (m : M) : tr (tr m) = m := by
  rfl

theorem swap_no_involution (k : Fin 4) (hk : k.val % 2 = 1) : (2 * k.val) % 4 ≠ 0 := by
  omega

end NativeIncidence
