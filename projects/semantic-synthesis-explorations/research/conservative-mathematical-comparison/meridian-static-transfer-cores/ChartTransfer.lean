import Mathlib

namespace MeridianChart

variable {U V X C D E : Type*}
variable (F : U → V → X ≃ C) (G : U → V → X ≃ D) (K : U → V → X ≃ E)

-- Commands are selected over U alone. V is not visible to the section.
def Matches (e : U → C) (d : U → D) : Prop :=
  ∀ u v, (F u v).symm (e u) = (G u v).symm (d u)

def Transfer : Prop := ∀ e, ∃ d, Matches F G e d

def adapt (u : U) (v : V) : C ≃ D := (F u v).symm.trans (G u v)

def Uniform : Prop := ∀ u v w, adapt F G u v = adapt F G u w

def J (b : V) (u : U) (v : V) : X ≃ X := (F u v).trans (F u b).symm

theorem matches_iff (e : U → C) (d : U → D) :
    Matches F G e d ↔ ∀ u v, adapt F G u v (e u) = d u := by
  constructor
  · intro h u v
    simp only [adapt, Equiv.trans_apply, h u v, Equiv.apply_symm_apply]
  · intro h u v
    rw [← h u v]
    simp only [adapt, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem uniform_of_transfer (h : Transfer F G) : Uniform F G := by
  intro u v w
  apply Equiv.ext
  intro c
  obtain ⟨d, hd⟩ := h (fun _ => c)
  have match' := (matches_iff F G _ _).mp hd
  exact (match' u v).trans (match' u w).symm

def translate (b : V) (e : U → C) : U → D :=
  fun u => adapt F G u b (e u)

theorem match_translate (b : V) (h : Uniform F G) (e : U → C) :
    Matches F G e (translate F G b e) := by
  apply (matches_iff F G _ _).mpr
  intro u v
  rw [h u v b]
  rfl

theorem translation_forced (b : V) (e : U → C) (d : U → D)
    (h : Matches F G e d) : d = translate F G b e := by
  funext u
  exact ((matches_iff F G _ _).mp h u b).symm

theorem unique_match (b : V) (h : Uniform F G) (e : U → C) :
    ∃! d, Matches F G e d :=
  ⟨translate F G b e, match_translate F G b h e, translation_forced F G b e⟩

theorem transfer_iff_uniform (b : V) : Transfer F G ↔ Uniform F G := by
  constructor
  · exact uniform_of_transfer F G
  · intro h e
    exact ⟨_, match_translate F G b h e⟩

theorem pivot (b : V) (u : U) (v : V) :
    adapt F G u v = adapt F G u b ↔ J F b u v = J G b u v := by
  constructor
  · intro h
    apply Equiv.ext
    intro x
    have eq := congrArg (fun f : C ≃ D => f (F u v x)) h
    simp only [adapt, Equiv.trans_apply, Equiv.symm_apply_apply] at eq
    apply (G u b).injective
    simpa only [J, Equiv.trans_apply, Equiv.apply_symm_apply] using eq.symm
  · intro h
    apply Equiv.ext
    intro c
    have eq := congrArg (fun f : X ≃ X => f ((F u v).symm c)) h
    simp only [J, Equiv.trans_apply, Equiv.apply_symm_apply] at eq
    apply (G u b).symm.injective
    simpa only [adapt, Equiv.trans_apply, Equiv.symm_apply_apply] using eq.symm

theorem uniform_iff_normal (b : V) : Uniform F G ↔ J F b = J G b := by
  constructor
  · intro h
    funext u v
    exact (pivot F G b u v).mp (h u v b)
  · intro h u v w
    have step (a : V) : adapt F G u a = adapt F G u b :=
      (pivot F G b u a).mpr (congrFun (congrFun h u) a)
    exact (step v).trans (step w).symm

theorem transfer_iff_normal (b : V) : Transfer F G ↔ J F b = J G b :=
  (transfer_iff_uniform F G b).trans (uniform_iff_normal F G b)

theorem symmetric (b : V) : Transfer F G ↔ Transfer G F := by
  rw [transfer_iff_normal F G b, transfer_iff_normal G F b, eq_comm]

theorem base_independent (b b' : V) :
    J F b = J G b ↔ J F b' = J G b' :=
  (uniform_iff_normal F G b).symm.trans (uniform_iff_normal F G b')

theorem compose (b : V) (e : U → C) :
    translate G K b (translate F G b e) = translate F K b e := by
  funext u
  simp only [translate, adapt, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem round_trip (b : V) (e : U → C) :
    translate G F b (translate F G b e) = e := by
  rw [compose]
  funext u
  simp only [translate, adapt, Equiv.trans_apply, Equiv.apply_symm_apply]

-- For restricted syntax only commands reached by admitted sections need agree.
theorem restricted (b : V) (S : Set (U → C)) (T : Set (U → D)) :
    (∀ e ∈ S, ∃ d ∈ T, Matches F G e d) ↔
    ∀ e ∈ S, translate F G b e ∈ T ∧
      ∀ u v, adapt F G u v (e u) = adapt F G u b (e u) := by
  constructor
  · intro h e he
    obtain ⟨d, hd, hm⟩ := h e he
    have eq := translation_forced F G b e d hm
    subst d
    exact ⟨hd, (matches_iff F G _ _).mp hm⟩
  · intro h e he
    obtain ⟨hd, eq⟩ := h e he
    exact ⟨_, hd, (matches_iff F G _ _).mpr eq⟩

variable {A : Type*} [AddGroup A] (p q : U → V → A)

def shift (u : U) (v : V) : A ≃ A := Equiv.addRight (p u v)

theorem shift_J (b : V) (u : U) (v : V) (a : A) :
    J (shift p) b u v a = a + (p u v - p u b) := by
  simp only [J, shift, Equiv.trans_apply, Equiv.addRight_symm,
    Equiv.coe_addRight, sub_eq_add_neg, add_assoc]

theorem transfer_shifts (b : V) :
    Transfer (shift p) (shift q) ↔
    ∀ u v, p u v - p u b = q u v - q u b := by
  rw [transfer_iff_normal (shift p) (shift q) b]
  constructor
  · intro h u v
    have eq := congrArg (fun f : A ≃ A => f 0) (congrFun (congrFun h u) v)
    simpa only [shift_J, zero_add] using eq
  · intro h
    funext u v
    apply Equiv.ext
    intro a
    rw [shift_J, shift_J, h u v]

end MeridianChart
