import Mathlib
namespace TransportInference
universe u v w
section Pruning
variable {I : Type u} {T : I → Type v}
abbrev Tables (T : I → Type v) := ∀ i, Set (T i)
variable (E : I → I → Prop) (M : ∀ i j, T i → T j → Prop)
def prune (R : Tables T) : Tables T := fun i =>
  {x | x ∈ R i ∧ ∀ j, E i j → ∃ y ∈ R j, M i j x y}
def LeT (P Q : Tables T) : Prop := ∀ i, P i ⊆ Q i
def Stable (R : Tables T) : Prop := ∀ i (x : T i), x ∈ R i → ∀ j, E i j → ∃ y ∈ R j, M i j x y
def survivors (R : Tables T) : Tables T := fun i =>
  {x | ∃ Q : Tables T, LeT Q R ∧ Stable E M Q ∧ x ∈ Q i}
def Global (R : Tables T) (a : ∀ i, T i) : Prop :=
  (∀ i, a i ∈ R i) ∧ ∀ i j, E i j → M i j (a i) (a j)
def projection (R : Tables T) : Tables T := fun i =>
  {x | ∃ a : ∀ i, T i, Global E M R a ∧ a i = x}

theorem prune_down (R : Tables T) : LeT (prune E M R) R := by
  intro i x h
  exact h.1

theorem prune_mono {P Q : Tables T} (h : LeT P Q) :
    LeT (prune E M P) (prune E M Q) := by
  intro i x hx
  refine ⟨h i hx.1, ?_⟩
  intro j e
  obtain ⟨y,hy,hm⟩ := hx.2 j e
  exact ⟨y,h j hy,hm⟩

theorem stable_iff_fixed (R : Tables T) : Stable E M R ↔ prune E M R = R := by
  constructor
  · intro h; funext i; ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx,h i x hx⟩⟩
  · intro h i x hx
    have h' : x ∈ prune E M R i := by simpa only [h] using hx
    exact h'.2

theorem survivors_down (R : Tables T) : LeT (survivors E M R) R := by
  intro i x hx
  obtain ⟨Q,h,_,hx⟩ := hx
  exact h i hx

theorem survivors_stable (R : Tables T) : Stable E M (survivors E M R) := by
  intro i x hx j e
  obtain ⟨Q,h,s,hx⟩ := hx
  obtain ⟨y,hy,hm⟩ := s i x hx j e
  exact ⟨y,⟨Q,h,s,hy⟩,hm⟩

theorem survivors_fixed (R : Tables T) : prune E M (survivors E M R) = survivors E M R := by
  exact (stable_iff_fixed E M _).mp (survivors_stable E M R)

theorem survivors_greatest (R Q : Tables T) (h : LeT Q R) (s : Stable E M Q) :
    LeT Q (survivors E M R) := by
  intro i x hx
  exact ⟨Q,h,s,hx⟩

theorem survivors_mono {R S : Tables T} (h : LeT R S) :
    LeT (survivors E M R) (survivors E M S) := by
  apply survivors_greatest
  · intro i x hx; exact h i (survivors_down E M R i hx)
  · exact survivors_stable E M R

theorem survivors_idem (R : Tables T) : survivors E M (survivors E M R) = survivors E M R := by
  funext i; ext x
  constructor
  · intro hx; exact survivors_down E M _ i hx
  · intro hx; exact survivors_greatest E M _ _ (fun _ _ h => h) (survivors_stable E M R) i hx

theorem projection_down (R : Tables T) : LeT (projection E M R) R := by
  intro i x hx
  obtain ⟨a,ha,rfl⟩ := hx
  exact ha.1 i

theorem projection_stable (R : Tables T) : Stable E M (projection E M R) := by
  intro i x hx j e
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a j,⟨a,ha,rfl⟩,ha.2 i j e⟩

theorem global_survives (R : Tables T) : LeT (projection E M R) (survivors E M R) := by
  exact survivors_greatest E M _ _ (projection_down E M R) (projection_stable E M R)

theorem empty_no_global (R : Tables T) (i : I) (h : survivors E M R i = ∅) :
    ¬ ∃ a, Global E M R a := by
  rintro ⟨a,ha⟩
  have he := global_survives E M R i (show a i ∈ projection E M R i from ⟨a,ha,rfl⟩)
  rw [h] at he
  exact he
end Pruning

section Layered
variable {N : ℕ → Type u}
variable {T : ∀ n, N n → Type v}
variable (p : ∀ n, N (n+1) → N n)
variable (R : ∀ n (i : N n), Set (T n i))
variable (m : ∀ n (j : N (n+1)), T n (p n j) → T (n+1) j → Prop)
variable (h : ∀ n (j : N (n+1)) (x : T n (p n j)), x ∈ R n (p n j) → ∃ y ∈ R (n+1) j, m n j x y)
variable (init : ∀ i : N 0, {x : T 0 i // x ∈ R 0 i})
noncomputable def packed : ∀ n (i : N n), {x : T n i // x ∈ R n i}
  | 0 => init
  | n+1 => fun j =>
    let v := packed n (p n j)
    ⟨Classical.choose (h n j v.val v.property), (Classical.choose_spec (h n j v.val v.property)).1⟩
noncomputable def choice (n : ℕ) (i : N n) : T n i := (packed p R m h init n i).val

theorem chosen_init (i : N 0) : choice p R m h init 0 i = (init i).val := by rfl

theorem chosen_allowed (n : ℕ) (i : N n) : choice p R m h init n i ∈ R n i :=
  (packed p R m h init n i).property

theorem chosen_compatible (n : ℕ) (j : N (n+1)) :
    m n j (choice p R m h init n (p n j)) (choice p R m h init (n+1) j) := by
  unfold choice
  rw [packed]
  exact (Classical.choose_spec (h n j _ (packed p R m h init n (p n j)).property)).2
end Layered

section Gluing
variable {V : Type w} {I : Type u} {D : V → Type v}
variable (bag : I → Set V)
abbrev Local (bag : I → Set V) (D : V → Type v) := ∀ i (x : bag i), D x.1
variable (t : Local bag D)
def agree (i j : I) : Prop :=
  ∀ (v : V) (hi : v ∈ bag i) (hj : v ∈ bag j), t i ⟨v,hi⟩ = t j ⟨v,hj⟩
variable (E : I → I → Prop)
def StepAt (v : V) (i j : I) : Prop := E i j ∧ v ∈ bag i ∧ v ∈ bag j

theorem path_agreement {v : V} {i j : I} (hi : v ∈ bag i) (hj : v ∈ bag j)
    (edges : ∀ a b, E a b → agree bag t a b)
    (path : Relation.ReflTransGen (StepAt bag E v) i j) :
    t i ⟨v,hi⟩ = t j ⟨v,hj⟩ := by
  induction path with
  | refl => rfl
  | tail hp hs ih =>
    obtain ⟨e,hk,hj'⟩ := hs
    exact (ih hk).trans (edges _ _ e v hk hj')
variable (cover : ∀ v : V, ∃ i, v ∈ bag i)
noncomputable def glued (v : V) : D v :=
  t (Classical.choose (cover v)) ⟨v,Classical.choose_spec (cover v)⟩

theorem glue_restrict (hmatches : ∀ i j, agree bag t i j) (i : I) (v : bag i) :
    glued bag t cover v.1 = t i v := by
  exact hmatches _ i v.1 (Classical.choose_spec (cover v.1)) v.2

theorem glue_unique (f : ∀ v, D v) (res : ∀ i (v : bag i), f v.1 = t i v) :
    f = glued bag t cover := by
  funext v; exact res _ ⟨v,Classical.choose_spec (cover v)⟩

theorem glue_on_cover (edges : ∀ i j, E i j → agree bag t i j)
    (conn : ∀ v i j, v ∈ bag i → v ∈ bag j →
      Relation.ReflTransGen (StepAt bag E v) i j) :
    ∀ i (v : bag i), glued bag t cover v.1 = t i v := by
  apply glue_restrict
  intro i j v hi hj
  exact path_agreement bag t E hi hj edges (conn v i j hi hj)
end Gluing
section OrdinalRay
open Ordinal
def rayStage (lam xi : Ordinal) : Set (Ordinal × Ordinal) :=
  {x | x.1 < lam ∧ x.2 < x.1 ∧ xi ≤ x.2}
def rayPrune (R : Set (Ordinal × Ordinal)) : Set (Ordinal × Ordinal) :=
  {x | x ∈ R ∧ (∃ y ∈ R, y.1 = x.2) ∧ (∃ z ∈ R, z.2 = x.1)}

theorem ray_step (lam xi : Ordinal) (hl : Order.IsSuccLimit lam) :
    rayPrune (rayStage lam xi) = rayStage lam (Order.succ xi) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨h₁,h₂,h₃⟩,⟨y,hy,he⟩,hz⟩ := hx
    rcases hy with ⟨hy1,hy2,hy3⟩
    refine ⟨h₁,h₂,Order.succ_le_iff.mpr ?_⟩
    rw [← he]
    exact lt_of_le_of_lt hy3 hy2
  · intro hx
    rcases hx with ⟨h₁,h₂,h₃⟩
    refine ⟨⟨h₁,h₂,le_trans (Order.le_succ _) h₃⟩,?_,?_⟩
    · refine ⟨(x.2,xi), ?_,rfl⟩
      exact ⟨lt_trans h₂ h₁,Order.succ_le_iff.mp h₃,le_rfl⟩
    · refine ⟨(Order.succ x.1,x.1),?_,rfl⟩
      exact ⟨hl.succ_lt h₁, Order.lt_succ _, le_trans (le_trans (Order.le_succ _) h₃) (le_of_lt h₂)⟩

theorem ray_limit (lam xi : Ordinal) (hl : Order.IsSuccLimit xi) (hp : 0 < xi) :
    rayStage lam xi = {x | ∀ a < xi, x ∈ rayStage lam a} := by
  ext x
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ a ha
    exact ⟨h₁,h₂,le_trans (le_of_lt ha) h₃⟩
  · intro hx
    obtain ⟨h₁,h₂,_⟩ := hx 0 hp
    refine ⟨h₁,h₂,le_of_not_gt ?_⟩
    intro hh
    have h := hx (Order.succ x.2) (hl.succ_lt hh)
    rcases h with ⟨_,_,h₃⟩
    exact (not_lt_of_ge h₃) (Order.lt_succ _)

theorem ray_nonempty (lam xi : Ordinal) (hl : Order.IsSuccLimit lam) (h : xi < lam) :
    (rayStage lam xi).Nonempty := by
  exact ⟨(Order.succ xi,xi),hl.succ_lt h,Order.lt_succ _,le_rfl⟩

theorem ray_empty (lam : Ordinal) : rayStage lam lam = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  rcases h with ⟨h₁,h₂,h₃⟩
  exact (not_lt_of_ge h₃) (lt_trans h₂ h₁)

theorem no_descending (x : ℕ → Ordinal) : ¬ ∀ n, x (n+1) < x n := by
  intro h
  have hn : (Set.range x).Nonempty := ⟨x 0,⟨0,rfl⟩⟩
  obtain ⟨a,ha,hmin⟩ := Ordinal.lt_wf.has_min (Set.range x) hn
  obtain ⟨n,rfl⟩ := ha
  exact hmin (x (n+1)) ⟨n+1,rfl⟩ (h n)
end OrdinalRay
section LinearObstruction
variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
open Finset
theorem omit_sum (x : J → K) (i : J) :
    ∑ j ∈ univ.erase i, x j = (∑ j, x j) - x i := by
  exact eq_sub_of_add_eq (Finset.sum_erase_add univ x (Finset.mem_univ i))
theorem leave_one_total (x : J → K) :
    (∑ i, ∑ j ∈ univ.erase i, x j) = ((Fintype.card J : K) - 1) * (∑ j, x j) := by
  simp_rw [omit_sum]
  rw [Finset.sum_sub_distrib]
  simp [sub_mul]
theorem incompatible_omission (b : J → K) (hn : (Fintype.card J : K) - 1 = 0)
    (hb : (∑ i, b i) ≠ 0) :
    ¬ ∃ x : J → K, ∀ i, ∑ j ∈ univ.erase i, x j = b i := by
  rintro ⟨x,hx⟩
  have h : (∑ i, ∑ j ∈ univ.erase i, x j) = ∑ i, b i := Finset.sum_congr rfl (fun i _ => hx i)
  rw [leave_one_total,hn,zero_mul] at h
  exact hb h.symm
end LinearObstruction
end TransportInference
