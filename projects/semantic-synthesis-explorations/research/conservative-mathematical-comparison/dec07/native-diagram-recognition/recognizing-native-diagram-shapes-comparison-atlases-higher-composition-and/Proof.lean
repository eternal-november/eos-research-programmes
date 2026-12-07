import Mathlib

namespace NativeShapeExpedition
universe u v w
variable {V : Type u} {I : Type v}

def Covered (C : I → Set V) (S : Set V) : Prop := ∃ i, S ⊆ C i

def ObsNative {T : Type w} (F : T → Set (Set V)) (t : T) (S : Set V) : Prop :=
  ∀ b ∈ F t, ¬ b ⊆ S

def Available {T : Type w} (F : T → Set (Set V)) (S : Set V) : Prop :=
  ∃ t, ObsNative F t S

theorem covered_down {C : I → Set V} {S U : Set V} (h : Covered C S) (j : U ⊆ S) : Covered C U := by
  rcases h with ⟨i,hi⟩
  exact ⟨i, j.trans hi⟩

theorem obs_down {T} {F : T → Set (Set V)} {S U : Set V} {t : T} (h : ObsNative F t S) (j : U ⊆ S) : ObsNative F t U := by
  intro b hb sub
  exact h b hb (sub.trans j)

theorem not_available_iff {T} (F : T → Set (Set V)) (S : Set V) :
    ¬ Available F S ↔ ∀ t, ∃ b ∈ F t, b ⊆ S := by
  classical
  simp [Available, ObsNative]

theorem all_obstructions_irredundant {H : Set (Set V)}
    (anti : ∀ a ∈ H, ∀ b ∈ H, a ⊆ b → a = b) {b : Set V} (hb : b ∈ H) :
    (∀ a ∈ H \ {b}, ¬ a ⊆ b) ∧ ¬ (∀ a ∈ H, ¬ a ⊆ b) := by
  constructor
  · intro a ha hsub
    exact ha.2 (anti a ha.1 b hb hsub)
  · intro h
    exact h b hb (by intro x hx; exact hx)


section Descent
variable {R : Type u} {Y : Type v} {W : Type w} {C : I → Set V} {s : R → Set V}
variable (cov : ∀ r, Covered C (s r)) (a : ∀ i r, s r ⊆ C i → Y)

noncomputable def assembled (r : R) : Y :=
  a (Classical.choose (cov r)) r (Classical.choose_spec (cov r))

def Agree (a : ∀ i r, s r ⊆ C i → Y) : Prop :=
  ∀ i j r (hi : s r ⊆ C i) (hj : s r ⊆ C j), a i r hi = a j r hj

theorem assembled_at (h : Agree a) (i : I) (r : R) (hi : s r ⊆ C i) :
    assembled cov a r = a i r hi := by
  exact h _ i r _ hi

theorem assembled_unique (f : R → Y) (h : ∀ i r hi, f r = a i r hi) :
    f = assembled cov a := by
  funext r
  apply h

theorem assembled_rule {P : W → Type u} (input : ∀ w, P w → R) (out : W → R)
    (op : ∀ w, (P w → Y) → Y) (ag : Agree a)
    (inside : ∀ w, ∃ i, s (out w) ⊆ C i ∧ ∀ k, s (input w k) ⊆ C i)
    (pres : ∀ i w (ho : s (out w) ⊆ C i) (hi : ∀ k, s (input w k) ⊆ C i),
        a i (out w) ho = op w (fun k => a i (input w k) (hi k))) (w : W) :
    assembled cov a (out w) = op w (fun k => assembled cov a (input w k)) := by
  rcases inside w with ⟨i, ho, hi⟩
  rw [assembled_at cov a ag i (out w) ho, pres i w ho hi]
  apply congrArg (op w)
  funext k
  exact (assembled_at cov a ag i (input w k) (hi k)).symm


end Descent

section HomogeneousRows
variable {A : Type u} {X : Type v} {Y : Type w}
def Fits (row : X → A) (value : X → Y) (S : Set X) : Prop :=
  ∃ v : A → Y, ∀ x ∈ S, v (row x) = value x

theorem fits_iff [Nonempty Y] (r : X → A) (g : X → Y) (S : Set X) :
    Fits r g S ↔ ∀ x ∈ S, ∀ y ∈ S, r x = r y → g x = g y := by
  classical
  constructor
  · rintro ⟨v,h⟩ x hx y hy he
    rw [← h x hx, ← h y hy, he]
  · intro h
    let p (b : A) := ∃ x, x ∈ S ∧ r x = b
    let v (b : A) := if hb : p b then g (Classical.choose hb) else Classical.choice ‹Nonempty Y›
    refine ⟨v, ?_⟩
    intro x hx
    have hb : p (r x) := ⟨x,hx,rfl⟩
    simp only [v, dif_pos hb]
    exact h _ (Classical.choose_spec hb).1 x hx (Classical.choose_spec hb).2

theorem pair_fits [Nonempty Y] (r : X → A) (g : X → Y) (x y : X) :
    Fits r g ({x,y} : Set X) ↔ (r x = r y → g x = g y) := by
  rw [fits_iff]
  constructor
  · intro h
    exact h x (by simp) y (by simp)
  · intro h a ha b hb he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact h he
    · exact (h he.symm).symm
    · rfl

theorem pair_distinct_iff [Nonempty Y] (r : X → A) {g : X → Y} (inj : Function.Injective g)
    {x y : X} (ne : x ≠ y) : Fits r g ({x,y} : Set X) ↔ r x ≠ r y := by
  rw [pair_fits]
  constructor
  · intro h e
    exact ne (inj (h e))
  · intro h e
    exact (h e).elim


end HomogeneousRows

inductive EdgeWalk {X : Type u} (E : X → X → Prop) : X → X → Type u where
  | empty (x : X) : EdgeWalk E x x
  | step {x y z : X} : EdgeWalk E x y → E y z → EdgeWalk E x z

namespace EdgeWalk
variable {X : Type u} {G : Type v} [Group G] {E : X → X → Prop}

def eval (g : X → X → G) {x y} (p : EdgeWalk E x y) : G := match p with
  | .empty _ => 1
  | @step _ _ _ t j q _ => eval g q * g t j

theorem eval_potential (a : X → G) {x y} (p : EdgeWalk E x y) :
    eval (fun v w => (a v)⁻¹ * a w) p = (a x)⁻¹ * a y := by
  induction p with
  | empty => simp [eval]
  | @step y z p e ih => simp [eval, ih, mul_assoc]

theorem gauge_iff (b : X) (reach : ∀ x, Nonempty (EdgeWalk E b x)) (g : X → X → G) :
    (∃ a : X → G, ∀ x y, E x y → a x * g x y = a y) ↔
    ∀ x (p q : EdgeWalk E b x), eval g p = eval g q := by
  constructor
  · rintro ⟨a,ha⟩
    have hp : ∀ x y (p : EdgeWalk E x y), a x * eval g p = a y := by
      intro x y p
      induction p with
      | empty => simp [eval]
      | @step y z p e ih => rw [eval, ← mul_assoc, ih]; exact ha _ _ e
    intro x p q
    exact mul_left_cancel ((hp _ _ p).trans (hp _ _ q).symm)
  · intro h
    let p (x : X) := Classical.choice (reach x)
    refine ⟨fun x => eval g (p x), ?_⟩
    intro x y e
    exact h y (.step (p x) e) (p y)

theorem potential_agrees (b : X) (reach : ∀ x, Nonempty (EdgeWalk E b x))
    (a c : X → G) (g : X → X → G) (ha : ∀ x y, E x y → a x * g x y = a y)
    (hc : ∀ x y, E x y → c x * g x y = c y) (eqb : a b = c b) :
    a = c := by
  funext x
  obtain ⟨p⟩ := reach x
  have aux : ∀ s t (q : EdgeWalk E s t), a s = c s → a t = c t := by
    intro s t q
    induction q with
    | empty => exact id
    | @step t z q ez ih =>
      intro hs
      rw [← ha t z ez, ← hc t z ez, ih hs]
  exact aux _ _ p eqb


end EdgeWalk

def Principal {X : Type u} (K : Set X) (Good : Set X → Prop) : Prop :=
  ∃ L, L ⊆ K ∧ Good L ∧ ∀ M, M ⊆ K → Good M → M ⊆ L

theorem principal_iff_global {X : Type u} (K : Set X) (Good : Set X → Prop)
    (attained : ∀ x ∈ K, ∃ M, M ⊆ K ∧ Good M ∧ x ∈ M) :
    Principal K Good ↔ Good K := by
  constructor
  · rintro ⟨L,hL,gL,maxL⟩
    have eqn : L = K := Set.Subset.antisymm hL (by
      intro x hx
      obtain ⟨M,sm,gm,hm⟩ := attained x hx
      exact maxL M sm gm hm)
    simpa only [← eqn] using gL
  · intro g
    exact ⟨K,Set.Subset.rfl,g,fun _ hm _ => hm⟩


inductive Reading (J : Type u) where
  | center : J → Reading J
  | left : Bool → Reading J
  | right : Bool → Reading J

inductive Axis where
  | common | leaf : Bool → Axis

def tagL {J} : Reading J → Axis
  | .center _ => .common
  | .left b => .leaf b
  | .right _ => .common

def tagR {J} : Reading J → Axis
  | .center _ => .common
  | .left _ => .common
  | .right b => .leaf b

def Across {J} : Reading J → Reading J → Prop
  | .left _, .right _ => True
  | .right _, .left _ => True
  | _, _ => False

theorem joint_edge_iff {J Y} [Nonempty Y] {value : Reading J → Y}
    (inj : Function.Injective value) (x y : Reading J) (diff : x ≠ y) :
    Fits tagL value ({x,y} : Set (Reading J)) ∧ Fits tagR value ({x,y} : Set (Reading J)) ↔ Across x y := by
  rw [pair_distinct_iff tagL inj diff, pair_distinct_iff tagR inj diff]
  cases x <;> cases y <;> simp [Across, tagL, tagR]

theorem center_isolated {J Y} [Nonempty Y] {value : Reading J → Y} (inj : Function.Injective value)
    (j : J) (x : Reading J) (diff : Reading.center j ≠ x) :
    ¬ (Fits tagL value ({Reading.center j,x} : Set (Reading J)) ∧
       Fits tagR value ({Reading.center j,x} : Set (Reading J))) := by
  rw [joint_edge_iff inj _ _ diff]
  cases x <;> simp [Across]

theorem left_right_glue {J Y} [Nonempty Y] {value : Reading J → Y} (inj : Function.Injective value)
    (a b : Bool) :
    Fits tagL value ({Reading.left a, Reading.right b} : Set (Reading J)) ∧
    Fits tagR value ({Reading.left a, Reading.right b} : Set (Reading J)) := by
  apply (joint_edge_iff inj _ _ (by intro h; cases h)).2
  trivial


section LinearFitting
variable {k U H Y : Type*} [DivisionRing k] [AddCommGroup U] [Module k U]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]

theorem fit_linear_iff (A : U →ₗ[k] H) (b : U →ₗ[k] Y) :
    (∃ c : H →ₗ[k] Y, ∀ u, c (A u) = b u) ↔ A.ker ≤ b.ker := by
  constructor
  · rintro ⟨c,h⟩ u hu
    change b u = 0
    change A u = 0 at hu
    rw [← h u, hu, map_zero]
  · intro h
    obtain ⟨Z,hZ⟩ := A.range.exists_isCompl
    let proj := A.range.linearProjOfIsCompl Z hZ
    let m := A.ker.liftQ b h
    let e := A.quotKerEquivRange
    refine ⟨m.comp (e.symm.toLinearMap.comp proj), ?_⟩
    intro u
    have hp : proj (A u) = A.rangeRestrict u :=
      Submodule.linearProjOfIsCompl_apply_left hZ (A.rangeRestrict u)
    have he : e (Submodule.Quotient.mk u) = A.rangeRestrict u :=
      Subtype.ext (A.quotKerEquivRange_apply_mk u)
    change m (e.symm (proj (A u))) = b u
    rw [hp, ← he, e.symm_apply_apply]
    exact Submodule.liftQ_apply _ _ _

theorem no_fit_linear_iff (A : U →ₗ[k] H) (b : U →ₗ[k] Y) :
    ¬ (∃ c : H →ₗ[k] Y, ∀ u, c (A u) = b u) ↔ ∃ u, A u = 0 ∧ b u ≠ 0 := by
  rw [fit_linear_iff]
  constructor
  · contrapose!
    intro h u hu
    exact h u hu
  · rintro ⟨u,hu,hn⟩ h
    exact hn (h hu)


end LinearFitting

def Panel (n : ℕ) := Fin 3 × (Fin n → Fin 2)
instance (n : ℕ) : Fintype (Panel n) := inferInstanceAs (Fintype (Fin 3 × (Fin n → Fin 2)))
def omitPoint {X} (x : X) : Set X := {y | y ≠ x}

theorem panel_card (n : ℕ) : Fintype.card (Panel n) = 3 * 2 ^ n := by
  change Fintype.card (Fin 3 × (Fin n → Fin 2)) = _
  simp

theorem proper_covered_iff {X : Type u} (S : Set X) :
    Covered omitPoint S ↔ S ≠ Set.univ := by
  classical
  constructor
  · rintro ⟨i,hi⟩ rfl
    exact (hi (Set.mem_univ i)) rfl
  · intro hn
    have h : ∃ x, x ∉ S := by
      by_contra! hall
      exact hn (Set.eq_univ_of_forall hall)
    obtain ⟨x,hx⟩ := h
    exact ⟨x,fun y hy eqn => hx (eqn ▸ hy)⟩

section OptimalFibers
variable {X : Type*} (r : X → X → Prop) (s W : Set X)
def MinOn : Set X := {x | x ∈ s ∧ ∀ y ∈ s, ¬ r y x}

theorem marked_minima_of_certificates (tr : ∀ a b c, r a b → r b c → r a c)
    (ant : ∀ a ∈ W ∩ s, ∀ b ∈ W ∩ s, ¬ r a b)
    (down : ∀ x ∈ s, x ∉ W → ∃ w ∈ W ∩ s, r w x) :
    MinOn r s = W ∩ s := by
  ext x
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨?_, hs⟩
    by_contra hn
    obtain ⟨w, hw, hlt⟩ := down x hs hn
    exact hm w hw.2 hlt
  · intro hx
    refine ⟨hx.2, ?_⟩
    intro y hy hlt
    by_cases h : y ∈ W
    · exact ant y ⟨h,hy⟩ x hx hlt
    · obtain ⟨z,hz,hr⟩ := down y hy h
      exact ant z hz x hx (tr _ _ _ hr hlt)
end OptimalFibers

end NativeShapeExpedition
