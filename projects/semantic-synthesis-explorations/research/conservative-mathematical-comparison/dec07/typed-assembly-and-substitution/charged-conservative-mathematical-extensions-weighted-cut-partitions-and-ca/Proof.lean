import Mathlib

namespace AuxiliaryRepresentation
universe u v w z
variable {A : Type u} {B : Type v} {Z : Type w} {C : Type z}

def Joined (L : A → Z → Prop) (R : B → Z → Prop) (a : A) (b : B) (z : Z) :=
  L a z ∧ R b z

def Projects (F : A → B → Prop) (L : A → Z → Prop) (R : B → Z → Prop) : Prop :=
  ∀ a b, F a b ↔ ∃ z, Joined L R a b z

def UniqueLift (L : A → Z → Prop) (R : B → Z → Prop) : Prop :=
  ∀ a b z z', Joined L R a b z → Joined L R a b z' → z = z'

def ExactCost (L : A → Z → Prop) (R : B → Z → Prop) (c : A → B → ℝ)
    (l : A → Z → ℝ) (r : B → Z → ℝ) : Prop :=
  ∀ a b z, Joined L R a b z → c a b = l a z + r b z

theorem joined_splice (L : A → Z → Prop) (R : B → Z → Prop)
    (a a' : A) (b b' : B) (z : Z)
    (h : Joined L R a b z) (h' : Joined L R a' b' z) :
    Joined L R a b' z ∧ Joined L R a' b z :=
  ⟨⟨h.1,h'.2⟩,⟨h'.1,h.2⟩⟩

theorem feasible_splice (F : A → B → Prop) (L : A → Z → Prop) (R : B → Z → Prop)
    (hF : Projects F L R) (a a' : A) (b b' : B) (z : Z)
    (h : Joined L R a b z) (h' : Joined L R a' b' z) :
    F a b' ∧ F a' b :=
  ⟨(hF _ _).mpr ⟨z,(joined_splice L R a a' b b' z h h').1⟩,
    (hF _ _).mpr ⟨z,(joined_splice L R a a' b b' z h h').2⟩⟩

theorem cost_rectangle (L : A → Z → Prop) (R : B → Z → Prop)
    (c : A → B → ℝ) (l : A → Z → ℝ) (r : B → Z → ℝ)
    (hc : ExactCost L R c l r) (a a' : A) (b b' : B) (z : Z)
    (h : Joined L R a b z) (h' : Joined L R a' b' z) :
    c a b + c a' b' = c a b' + c a' b := by
  obtain ⟨h1,h2⟩ := joined_splice L R a a' b b' z h h'
  rw [hc a b z h,hc a' b' z h',hc a b' z h1,hc a' b z h2]
  ring

theorem unique_state_disjoint (L : A → Z → Prop) (R : B → Z → Prop)
    (hu : UniqueLift L R) (z z' : Z) (hn : z ≠ z') :
    ¬ ∃ a b, Joined L R a b z ∧ Joined L R a b z' := by
  rintro ⟨a,b,h,h'⟩
  exact hn (hu a b z z' h h')

def Sound (F : A → B → Prop) (L : A → Z → Prop) (R : B → Z → Prop) :=
  ∀ a b z, Joined L R a b z → F a b

theorem unique_projection_iff (F : A → B → Prop) (L : A → Z → Prop) (R : B → Z → Prop) :
    Projects F L R ∧ UniqueLift L R ↔
      Sound F L R ∧ ∀ a b, F a b → ∃! z, Joined L R a b z := by
  constructor
  · rintro ⟨hp,hu⟩
    refine ⟨fun a b z hz => (hp a b).mpr ⟨z,hz⟩,?_⟩
    intro a b hf
    obtain ⟨z,hz⟩ := (hp a b).mp hf
    exact ⟨z,hz,fun z' hz' => hu a b z' z hz' hz⟩
  · rintro ⟨hs,hc⟩
    constructor
    · intro a b
      constructor
      · intro hf
        obtain ⟨z,hz,_⟩ := hc a b hf
        exact ⟨z,hz⟩
      · rintro ⟨z,hz⟩
        exact hs a b z hz
    · intro a b z z' hz hz'
      obtain ⟨t,_,ht⟩ := hc a b (hs a b z hz)
      exact (ht z hz).trans (ht z' hz').symm

section Residual

def RowEq (F : A → B → Prop) (c : A → B → ℝ) (a a' : A) : Prop :=
  (∀ b, F a b ↔ F a' b) ∧
    ∃ k : ℝ, ∀ b, F a b → c a b - c a' b = k

theorem roweq_refl (F : A → B → Prop) (c : A → B → ℝ) (a : A) :
    RowEq F c a a :=
  ⟨fun _ => Iff.rfl,⟨0,fun b _ => sub_self (c a b)⟩⟩

theorem roweq_symm (F : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (h : RowEq F c a a') : RowEq F c a' a := by
  obtain ⟨hF,k,hk⟩ := h
  refine ⟨fun b => (hF b).symm,⟨-k,?_⟩⟩
  intro b hb
  have he := hk b ((hF b).mpr hb)
  linarith

theorem roweq_trans (F : A → B → Prop) (c : A → B → ℝ)
    (a a' a'' : A) (h : RowEq F c a a') (h' : RowEq F c a' a'') :
    RowEq F c a a'' := by
  obtain ⟨hF,k,hk⟩ := h
  obtain ⟨hF',k',hk'⟩ := h'
  refine ⟨fun b => (hF b).trans (hF' b),⟨k+k',?_⟩⟩
  intro b hb
  have h1 := hk b hb
  have h2 := hk' b ((hF b).mp hb)
  linarith

theorem roweq_equivalence (F : A → B → Prop) (c : A → B → ℝ) :
    Equivalence (RowEq F c) :=
  ⟨roweq_refl F c, roweq_symm F c _ _, roweq_trans F c _ _ _⟩

theorem roweq_rectangular_cost (F : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (b b' : B) (h : RowEq F c a a')
    (hb : F a b) (hb' : F a b') :
    c a b + c a' b' = c a b' + c a' b := by
  obtain ⟨_,k,hk⟩ := h
  have h1 := hk b hb
  have h2 := hk b' hb'
  linarith

theorem deterministic_state_refines (F : A → B → Prop) (c : A → B → ℝ)
    (σ : A → Z) (R : B → Z → Prop) (l : A → ℝ) (r : B → Z → ℝ)
    (hF : ∀ a b, F a b ↔ R b (σ a))
    (hc : ∀ a b, F a b → c a b = l a + r b (σ a))
    (a a' : A) (h : σ a = σ a') :
    RowEq F c a a' := by
  refine ⟨fun b => ?_,⟨l a-l a',?_⟩⟩
  · rw [hF,hF,h]
  · intro b hb
    have hb' : F a' b := by
      apply (hF a' b).mpr
      rw [← h]
      exact (hF a b).mp hb
    have h1 := hc a b hb
    have h2 := hc a' b hb'
    rw [h] at h1
    linarith

theorem roweq_supported_partial (F : A → B → C → Prop) (c : A → B → C → ℝ)
    (a a' : A) (b : B)
    (h : RowEq (fun (a : A) (p : B × C) => F a p.1 p.2)
      (fun (a : A) (p : B × C) => c a p.1 p.2) a a') :
    RowEq (fun p : A × B => F p.1 p.2) (fun p : A × B => c p.1 p.2)
      (a,b) (a',b) := by
  obtain ⟨hF,k,hk⟩ := h
  refine ⟨fun t => hF (b,t),⟨k,?_⟩⟩
  intro t ht
  exact hk (b,t) ht

theorem residual_state_representation (F : A → B → Prop) (c : A → B → ℝ)
    (σ : A → Z) (pick : Z → A)
    (h : ∀ a, RowEq F c a (pick (σ a))) :
    ∃ (L : A → ℝ) (R : B → Z → ℝ),
      (∀ a b, F a b ↔ F (pick (σ a)) b) ∧
      (∀ a b, F a b → c a b = L a + R b (σ a)) := by
  classical
  choose k hk using fun a => (h a).2
  refine ⟨k,fun b z => c (pick z) b,fun a b => (h a).1 b,?_⟩
  intro a b hb
  have he := hk a b hb
  linarith

theorem quotient_state_exists_unique (F : A → B → Prop) (c : A → B → ℝ)
    (σ : A → Z) (hσ : Function.Surjective σ)
    (h : ∀ a a', σ a = σ a' → RowEq F c a a') :
    ∃! f : Z → Quot (RowEq F c), ∀ a, f (σ a) = Quot.mk _ a := by
  classical
  choose pick hp using hσ
  let f : Z → Quot (RowEq F c) := fun z => Quot.mk _ (pick z)
  have hf : ∀ a, f (σ a) = Quot.mk _ a := by
    intro a
    exact Quot.sound (h (pick (σ a)) a (hp (σ a)))
  refine ⟨f,hf,?_⟩
  intro g hg
  funext z
  rw [← hp z]
  exact (hg (pick z)).trans (hf (pick z)).symm

end Residual

section Path
variable {U : Type*} {V : Type*}

def PathLeft (F : A → B → C → Prop) (s : A → B → C → U) (a : A) (u : U) :=
  ∃ b c, F a b c ∧ s a b c = u

def PathMid (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) (b : B) (u : U) (v : V) :=
  ∃ a c, F a b c ∧ s a b c = u ∧ t a b c = v

def PathRight (F : A → B → C → Prop) (t : A → B → C → V) (c : C) (v : V) :=
  ∃ a b, F a b c ∧ t a b c = v

def SpliceLeft (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) :=
  ∀ a b c a' b' c', F a b c → F a' b' c' →
    s a b c = s a' b' c' →
    F a b' c' ∧ s a b' c' = s a b c ∧ t a b' c' = t a' b' c'

def SpliceRight (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) :=
  ∀ a b c a' b' c', F a b c → F a' b' c' →
    t a b c = t a' b' c' →
    F a b c' ∧ s a b c' = s a b c ∧ t a b c' = t a' b' c'

theorem path_projection_sound (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) (a : A) (b : B) (c : C)
    (h : F a b c) :
    PathLeft F s a (s a b c) ∧ PathMid F s t b (s a b c) (t a b c) ∧
      PathRight F t c (t a b c) :=
  ⟨⟨b,c,h,rfl⟩,⟨a,c,h,rfl,rfl⟩,⟨a,b,h,rfl⟩⟩

theorem path_join_graph (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) (hs : SpliceLeft F s t) (ht : SpliceRight F s t)
    (a : A) (b : B) (c : C) (u : U) (v : V) :
    (PathLeft F s a u ∧ PathMid F s t b u v ∧ PathRight F t c v) ↔
      (F a b c ∧ s a b c = u ∧ t a b c = v) := by
  constructor
  · rintro ⟨⟨b1,c1,h1,hs1⟩,⟨a2,c2,h2,hs2,ht2⟩,⟨a3,b3,h3,ht3⟩⟩
    obtain ⟨h4,hs4,ht4⟩ := hs a b1 c1 a2 b c2 h1 h2 (hs1.trans hs2.symm)
    obtain ⟨h5,hs5,ht5⟩ := ht a b c2 a3 b3 c h4 h3
      (ht4.trans (ht2.trans ht3.symm))
    exact ⟨h5,hs5.trans (hs4.trans hs1),ht5.trans ht3⟩
  · rintro ⟨h, rfl, rfl⟩
    exact path_projection_sound F s t a b c h

theorem path_unique_state (F : A → B → C → Prop) (s : A → B → C → U)
    (t : A → B → C → V) (hs : SpliceLeft F s t) (ht : SpliceRight F s t)
    (a : A) (b : B) (c : C) (u u' : U) (v v' : V)
    (h1 : PathLeft F s a u ∧ PathMid F s t b u v ∧ PathRight F t c v)
    (h2 : PathLeft F s a u' ∧ PathMid F s t b u' v' ∧ PathRight F t c v') :
    u = u' ∧ v = v' := by
  obtain ⟨_,hu,hv⟩ := (path_join_graph F s t hs ht a b c u v).mp h1
  obtain ⟨_,hu',hv'⟩ := (path_join_graph F s t hs ht a b c u' v').mp h2
  exact ⟨hu.symm.trans hu',hv.symm.trans hv'⟩

end Path

section Examples
theorem min_diagonal_nonrectangular (x y : ℝ) (h : x < y) :
    min x x + min y y ≠ min x y + min y x := by
  simp only [min_self,min_eq_left (le_of_lt h),min_eq_right (le_of_lt h)]
  intro he
  linarith

theorem min_cost_diagonal_states_distinct (L : ℝ → Z → Prop) (R : ℝ → Z → Prop)
    (l : ℝ → Z → ℝ) (r : ℝ → Z → ℝ)
    (hc : ExactCost L R min l r) (a b : ℝ) (z : Z)
    (hab : a < b) (h1 : Joined L R a a z) (h2 : Joined L R b b z) : False :=
  min_diagonal_nonrectangular a b hab (cost_rectangle L R min l r hc a b a b z h1 h2)

theorem min_two_factor (x y : ℝ) : min (x + 0) (0 + y) = min x y := by simp

theorem definition_chain_unique {D : Type*} (f : ℕ → D → D)
    (a b : ℕ → D) (h0 : a 0 = b 0)
    (ha : ∀ n, a (n+1) = f n (a n)) (hb : ∀ n, b (n+1) = f n (b n)) :
    a = b := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => simp [ha,hb,ih]

theorem state_image_card_le {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (h : Function.Surjective f) :
    Fintype.card V ≤ Fintype.card U :=
  Fintype.card_le_of_surjective f h


theorem min_cover_diagonal_bound {I Z : Type*} [Fintype I] [Fintype Z]
    (x : I → ℝ) (hx : Function.Injective x)
    (L : ℝ → Z → Prop) (R : ℝ → Z → Prop)
    (l : ℝ → Z → ℝ) (r : ℝ → Z → ℝ)
    (hc : ExactCost L R min l r)
    (hcover : ∀ i, ∃ z, Joined L R (x i) (x i) z) :
    Fintype.card I ≤ Fintype.card Z := by
  classical
  choose s hs using hcover
  apply Fintype.card_le_of_injective s
  intro i j hij
  by_contra hne
  have hne' : x i ≠ x j := fun hh => hne (hx hh)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact min_cost_diagonal_states_distinct L R l r hc (x i) (x j) (s i)
      hlt (hs i) (hij.symm ▸ hs j)
  · exact min_cost_diagonal_states_distinct L R l r hc (x j) (x i) (s j)
      hgt (hs j) (hij ▸ hs i)

def LShape (a : Bool) (_ : Unit) (c : Bool) : Prop := c = false ∨ a = true

theorem independent_path_rows_spurious :
    PathLeft LShape (fun _ _ c => c) false false ∧
    PathMid LShape (fun _ _ c => c) (fun a _ _ => a) () false true ∧
    PathRight LShape (fun a _ _ => a) true true ∧
    ¬ LShape false () true := by
  refine ⟨⟨(),false,Or.inl rfl,rfl⟩,
    ⟨true,false,Or.inl rfl,rfl,rfl⟩,
    ⟨true,(),Or.inr rfl,rfl⟩,?_⟩
  simp [LShape]

theorem independent_path_not_splice :
    ¬ SpliceLeft LShape (fun _ _ c => c) (fun a _ _ => a) := by
  intro h
  have h' := h false () false true () false (Or.inl rfl) (Or.inl rfl) rfl
  exact Bool.false_ne_true h'.2.2

theorem row_state_quotient_surj (F : A → B → Prop) (c : A → B → ℝ)
    (σ : A → Z) (f : Z → Quot (RowEq F c))
    (h : ∀ a, f (σ a) = Quot.mk _ a) :
    Function.Surjective f := by
  intro y
  refine Quot.inductionOn y ?_
  intro a
  exact ⟨σ a,h a⟩


end Examples
end AuxiliaryRepresentation
