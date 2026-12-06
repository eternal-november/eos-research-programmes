import Mathlib
namespace TwoSidedAmalgam
universe u v u' v'
section Polarity
variable {P : Type u} {T : Type v}
variable (R : P → T → Prop)
def Up (A : Set P) : Set T := {t | ∀ p ∈ A, R p t}
def Down (B : Set T) : Set P := {p | ∀ t ∈ B, R p t}
def CloseP (A : Set P) : Set P := Down R (Up R A)
def CloseT (B : Set T) : Set T := Up R (Down R B)
def Col (t : T) : Set P := {p | R p t}
def Row (p : P) : Set T := {t | R p t}
theorem galois (A : Set P) (B : Set T) : A ⊆ Down R B ↔ B ⊆ Up R A := by
  constructor <;> intro h x hx y hy
  · exact h hy x hx
  · exact h hy x hx
theorem up_antitone {A B : Set P} (h : A ⊆ B) : Up R B ⊆ Up R A := by
  intro t ht p hp
  exact ht p (h hp)
theorem down_antitone {A B : Set T} (h : A ⊆ B) : Down R B ⊆ Down R A := by
  intro p hp t ht
  exact hp t (h ht)
theorem closeP_extensive (A : Set P) : A ⊆ CloseP R A := by
  intro p hp t ht
  exact ht p hp
theorem closeT_extensive (B : Set T) : B ⊆ CloseT R B := by
  intro t ht p hp
  exact hp t ht
theorem closeP_mono {A B : Set P} (h : A ⊆ B) : CloseP R A ⊆ CloseP R B :=
  down_antitone R (up_antitone R h)
theorem closeT_mono {A B : Set T} (h : A ⊆ B) : CloseT R A ⊆ CloseT R B :=
  up_antitone R (down_antitone R h)
theorem up_closeP (A : Set P) : Up R (CloseP R A) = Up R A := by
  apply Set.Subset.antisymm
  · exact up_antitone R (closeP_extensive R A)
  · exact closeT_extensive R (Up R A)
theorem down_closeT (B : Set T) : Down R (CloseT R B) = Down R B := by
  apply Set.Subset.antisymm
  · exact down_antitone R (closeT_extensive R B)
  · exact closeP_extensive R (Down R B)
theorem closeP_idem (A : Set P) : CloseP R (CloseP R A) = CloseP R A := by
  unfold CloseP
  change Down R (Up R (CloseP R A)) = _
  rw [up_closeP]
theorem closeT_idem (B : Set T) : CloseT R (CloseT R B) = CloseT R B := by
  change Up R (Down R (CloseT R B)) = _
  rw [down_closeT]
  rfl
theorem column_closed (t : T) : CloseP R (Col R t) = Col R t := by
  apply Set.Subset.antisymm
  · intro p hp
    apply hp t
    intro x hx
    exact hx
  · exact closeP_extensive R _
theorem row_closed (p : P) : CloseT R (Row R p) = Row R p := by
  apply Set.Subset.antisymm
  · intro t ht
    apply ht p
    intro y hy
    exact hy
  · exact closeT_extensive R _
theorem closed_bound {A X : Set P} (h : A ⊆ X) (hx : CloseP R X = X) :
    CloseP R A ⊆ X := by
  rw [← hx]
  exact closeP_mono R h
theorem empty_up : Up R ∅ = Set.univ := by ext t; simp [Up]
theorem empty_down : Down R ∅ = Set.univ := by ext p; simp [Down]
end Polarity

section Conservativity
variable {P : Type u} {T : Type v} {A : Type u'} {B : Type v'}
variable (R : P → T → Prop) (i : A → P) (j : B → T)
def Local : A → B → Prop := fun a b => R (i a) (j b)
def LeftConservative : Prop := ∀ X : Set A,
    i ⁻¹' CloseP R (i '' X) = CloseP (Local R i j) X
def RightConservative : Prop := ∀ Y : Set B,
    j ⁻¹' CloseT R (j '' Y) = CloseT (Local R i j) Y
def StableColumns : Prop := ∀ t : T,
    CloseP (Local R i j) (i ⁻¹' Col R t) = i ⁻¹' Col R t
def StableRows : Prop := ∀ p : P,
    CloseT (Local R i j) (j ⁻¹' Row R p) = j ⁻¹' Row R p
theorem closeP_restrict_le (X : Set A) :
    i ⁻¹' CloseP R (i '' X) ⊆ CloseP (Local R i j) X := by
  intro a ha b hb
  apply ha (j b)
  rintro _ ⟨x,hx,rfl⟩
  exact hb x hx
theorem closeT_restrict_le (Y : Set B) :
    j ⁻¹' CloseT R (j '' Y) ⊆ CloseT (Local R i j) Y := by
  intro b hb a ha
  apply hb (i a)
  rintro _ ⟨y,hy,rfl⟩
  exact ha y hy
theorem conservative_iff_columns : LeftConservative R i j ↔ StableColumns R i j := by
  constructor
  · intro h t
    apply Set.Subset.antisymm
    · rw [← h (i ⁻¹' Col R t)]
      intro a ha
      apply ha t
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    · exact closeP_extensive _ _
  · intro h X
    apply Set.Subset.antisymm (closeP_restrict_le R i j X)
    intro a ha t ht
    have hs : X ⊆ i ⁻¹' Col R t := by
      intro x hx
      exact ht (i x) ⟨x,hx,rfl⟩
    exact closed_bound _ hs (h t) ha
theorem conservative_iff_rows : RightConservative R i j ↔ StableRows R i j := by
  constructor
  · intro h p
    apply Set.Subset.antisymm
    · rw [← h (j ⁻¹' Row R p)]
      intro b hb
      apply hb p
      rintro _ ⟨y,hy,rfl⟩
      exact hy
    · exact closeT_extensive _ _
  · intro h Y
    apply Set.Subset.antisymm (closeT_restrict_le R i j Y)
    intro b hb p hp
    have hs : Y ⊆ j ⁻¹' Row R p := by
      intro y hy
      exact hp (j y) ⟨y,hy,rfl⟩
    have hh := closeT_mono (Local R i j) hs hb
    rw [h p] at hh
    exact hh
def Low (X : Set A) : Set P := CloseP R (i '' X)
def High (X : Set A) : Set P := Down R (j '' Up (Local R i j) X)
theorem low_le_high (X : Set A) : Low R i X ⊆ High R i j X := by
  intro p hp t ht
  rcases ht with ⟨b,hb,rfl⟩
  apply hp (j b)
  rintro _ ⟨a,ha,rfl⟩
  exact hb a ha
theorem high_closed (X : Set A) : CloseP R (High R i j X) = High R i j X := by
  change Down R (CloseT R (j '' Up (Local R i j) X)) = _
  rw [down_closeT]
  rfl
theorem high_restrict (X : Set A) :
    i ⁻¹' High R i j X = CloseP (Local R i j) X := by
  ext a
  constructor
  · intro ha b hb
    exact ha (j b) ⟨b,hb,rfl⟩
  · intro ha t ht
    rcases ht with ⟨b,hb,rfl⟩
    exact ha b hb
theorem low_restrict (h : LeftConservative R i j) {X : Set A}
    (hx : CloseP (Local R i j) X = X) : i ⁻¹' Low R i X = X :=
  (h X).trans hx
theorem up_low_restrict (X : Set A) :
    j ⁻¹' Up R (Low R i X) = Up (Local R i j) X := by
  unfold Low
  rw [up_closeP]
  ext b
  constructor
  · intro hb a ha
    exact hb (i a) ⟨a,ha,rfl⟩
  · intro hb p hp
    rcases hp with ⟨a,ha,rfl⟩
    exact hb a ha
theorem up_high_restrict (h : RightConservative R i j) (X : Set A) :
    j ⁻¹' Up R (High R i j X) = Up (Local R i j) X := by
  change j ⁻¹' CloseT R (j '' Up (Local R i j) X) = _
  rw [h]
  exact up_closeP _ _
def Seam (X : Set A) : Prop :=
  ∀ p ∈ High R i j X, ∀ t ∈ Up R (i '' X), R p t
theorem seam_iff_low_high (X : Set A) : Seam R i j X ↔ Low R i X = High R i j X := by
  constructor
  · intro h
    exact Set.Subset.antisymm (low_le_high R i j X) h
  · intro h p hp t ht
    rw [← h] at hp
    exact hp t ht
theorem extension_between {X : Set A} {Z : Set P}
    (hz : CloseP R Z = Z) (h1 : i ⁻¹' Z = X)
    (h2 : j ⁻¹' Up R Z = Up (Local R i j) X) :
    Low R i X ⊆ Z ∧ Z ⊆ High R i j X := by
  constructor
  · apply closed_bound R _ hz
    rintro _ ⟨a,ha,rfl⟩
    rw [← h1] at ha
    exact ha
  · intro p hp t ht
    rcases ht with ⟨b,hb,rfl⟩
    rw [← h2] at hb
    exact hb p hp
theorem between_has_exact_restrictions
    (hL : LeftConservative R i j) (hR : RightConservative R i j)
    {X : Set A} (hx : CloseP (Local R i j) X = X) {Z : Set P}
    (hl : Low R i X ⊆ Z) (hu : Z ⊆ High R i j X) :
    i ⁻¹' Z = X ∧ j ⁻¹' Up R Z = Up (Local R i j) X := by
  constructor
  · apply Set.Subset.antisymm
    · rw [← hx,← high_restrict R i j X]
      exact Set.preimage_mono hu
    · rw [← low_restrict R i j hL hx]
      exact Set.preimage_mono hl
  · apply Set.Subset.antisymm
    · rw [← up_low_restrict R i j X]
      exact Set.preimage_mono (up_antitone R hl)
    · rw [← up_high_restrict R i j hR X]
      exact Set.preimage_mono (up_antitone R hu)
end Conservativity

section Context
variable {P : Type u} {T : Type v}
variable (R : P → T → Prop) (c : P → P) (d : T → T)
variable (h : ∀ p t, R (c p) t ↔ R p (d t))
include h
theorem context_column (t : T) : c ⁻¹' Col R t = Col R (d t) := by
  ext p
  exact h p t
theorem context_down (B : Set T) : c ⁻¹' Down R B = Down R (d '' B) := by
  ext p
  constructor
  · intro hp t ht
    rcases ht with ⟨s,hs,rfl⟩
    exact (h p s).1 (hp s hs)
  · intro hp t ht
    exact (h p t).2 (hp (d t) ⟨t,ht,rfl⟩)
theorem context_preimage_closed {X : Set P} (hx : CloseP R X = X) :
    CloseP R (c ⁻¹' X) = c ⁻¹' X := by
  rw [← hx,show c ⁻¹' CloseP R X = Down R (d '' Up R X) from context_down R c d h _]
  change Down R (CloseT R (d '' Up R X)) = _
  rw [down_closeT]
theorem context_closure_image (A : Set P) :
    CloseP R (c '' CloseP R A) = CloseP R (c '' A) := by
  apply Set.Subset.antisymm
  · apply closed_bound R _ (closeP_idem R _)
    rintro _ ⟨p,hp,rfl⟩
    have ha : A ⊆ c ⁻¹' CloseP R (c '' A) := by
      intro a haa
      exact closeP_extensive R _ ⟨a,haa,rfl⟩
    exact closed_bound R ha (context_preimage_closed R c d h (closeP_idem R _)) hp
  · apply closeP_mono
    exact Set.image_mono (closeP_extensive R A)
omit h in
theorem context_adjoint {A X : Set P} (hx : CloseP R X = X) :
    CloseP R (c '' A) ⊆ X ↔ A ⊆ c ⁻¹' X := by
  constructor
  · intro hh a ha
    exact hh (closeP_extensive R _ ⟨a,ha,rfl⟩)
  · intro hh
    apply closed_bound R _ hx
    rintro _ ⟨a,ha,rfl⟩
    exact hh ha
end Context

section Rules
variable {X : Type u}
structure Rule where
  premise : Set X
  conclusion : X
def RuleClosed (S : Set (Rule (X := X))) (A : Set X) : Prop :=
  ∀ r ∈ S, r.premise ⊆ A → r.conclusion ∈ A
def Generated (S : Set (Rule (X := X))) (A : Set X) : Set X :=
  {x | ∀ B : Set X, A ⊆ B → RuleClosed S B → x ∈ B}
theorem generated_extensive (S : Set (Rule (X := X))) (A : Set X) :
    A ⊆ Generated S A := by intro x hx B hB _; exact hB hx
theorem generated_closed (S : Set (Rule (X := X))) (A : Set X) :
    RuleClosed S (Generated S A) := by
  intro r hr hp B hB hC
  apply hC r hr
  intro x hx
  exact hp hx B hB hC
theorem generated_le {S : Set (Rule (X := X))} {A B : Set X}
    (ha : A ⊆ B) (hb : RuleClosed S B) : Generated S A ⊆ B :=
  fun _ h => h B ha hb
theorem generated_idem (S : Set (Rule (X := X))) (A : Set X) :
    Generated S (Generated S A) = Generated S A := by
  apply Set.Subset.antisymm
  · exact generated_le (fun _ h => h) (generated_closed S A)
  · exact generated_extensive S _
theorem protected_feasibility (S : Set (Rule (X := X))) (A B : Set X) :
    (∃ M : Set X, A ⊆ M ∧ M ⊆ B ∧ RuleClosed S M) ↔ Generated S A ⊆ B := by
  constructor
  · rintro ⟨M,hm,hb,hc⟩
    exact (generated_le hm hc).trans hb
  · intro hb
    exact ⟨Generated S A,generated_extensive S A,hb,generated_closed S A⟩
theorem obstruction_from_forced_negative (S : Set (Rule (X := X))) (A B : Set X)
    {x : X} (hx : x ∈ Generated S A) (hn : x ∉ B) :
    ¬ ∃ M : Set X, A ⊆ M ∧ M ⊆ B ∧ RuleClosed S M := by
  intro h
  exact hn ((protected_feasibility S A B).1 h hx)
end Rules

section AtomTuples
variable {I : Type u} (U : I → Type v)
def Cylinder (Ω : Set (∀ i, U i)) (i : I) (A : Set (U i)) : Set (∀ i,U i) :=
  {x | x ∈ Ω ∧ x i ∈ A}
def Covered (Ω : Set (∀ i, U i)) : Prop := ∀ i a, ∃ x ∈ Ω, x i = a
theorem cylinder_order_reflect {Ω : Set (∀ i,U i)} (h : Covered U Ω) (i : I)
    (A B : Set (U i)) : Cylinder U Ω i A ⊆ Cylinder U Ω i B ↔ A ⊆ B := by
  constructor
  · intro hc a ha
    obtain ⟨x,hx,he⟩ := h i a
    have hxa : x ∈ Cylinder U Ω i A := ⟨hx,by rwa [he]⟩
    have hxb := (hc hxa).2
    rw [he] at hxb
    exact hxb
  · intro hab x hx
    exact ⟨hx.1,hab hx.2⟩
theorem cylinder_injective {Ω : Set (∀ i,U i)} (h : Covered U Ω) (i : I) :
    Function.Injective (Cylinder U Ω i) := by
  intro A B he
  apply Set.Subset.antisymm
  · exact (cylinder_order_reflect U h i A B).1 (by rw [he])
  · exact (cylinder_order_reflect U h i B A).1 (by rw [he])
theorem cylinder_cross_iff (Ω : Set (∀ i,U i)) (i j : I) (A : Set (U i)) (B : Set (U j)) :
    Cylinder U Ω i A ⊆ Cylinder U Ω j B ↔ ∀ x ∈ Ω, x i ∈ A → x j ∈ B := by
  constructor
  · intro h x hx ha
    exact (h ⟨hx,ha⟩).2
  · intro h x hx
    exact ⟨hx.1,h x hx.1 hx.2⟩
theorem cylinder_negative_iff (Ω : Set (∀ i,U i)) (i j : I) (A : Set (U i)) (B : Set (U j)) :
    (¬ Cylinder U Ω i A ⊆ Cylinder U Ω j B) ↔
      ∃ x ∈ Ω, x i ∈ A ∧ x j ∉ B := by
  rw [cylinder_cross_iff]
  push_neg
  rfl
theorem cylinder_union (Ω : Set (∀ i,U i)) (i : I) (A B : Set (U i)) :
    Cylinder U Ω i (A ∪ B) = Cylinder U Ω i A ∪ Cylinder U Ω i B := by
  ext x; simp only [Cylinder,Set.mem_setOf_eq,Set.mem_union]; tauto
theorem cylinder_inter (Ω : Set (∀ i,U i)) (i : I) (A B : Set (U i)) :
    Cylinder U Ω i (A ∩ B) = Cylinder U Ω i A ∩ Cylinder U Ω i B := by
  ext x; simp only [Cylinder,Set.mem_setOf_eq,Set.mem_inter_iff]; tauto
theorem cover_monotone {Ω Γ : Set (∀ i,U i)} (h : Ω ⊆ Γ)
    (hc : Covered U Ω) : Covered U Γ := by
  intro i a
  obtain ⟨x,hx,he⟩ := hc i a
  exact ⟨x,h hx,he⟩
end AtomTuples

section Chain
variable {L : Type u} [Preorder L]
theorem chain_le (a : Nat → L) (n : Nat) (h : ∀ k < n, a k ≤ a (k+1)) :
    a 0 ≤ a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact le_trans (ih (fun k hk => h k (by omega))) (h n (by omega))
theorem chain_negative_obstructs (a : Nat → L) (b : L) (n : Nat)
    (h : ∀ k < n, a k ≤ a (k+1)) (hfinal : a n ≤ b) (hn : ¬ a 0 ≤ b) : False :=
  hn (le_trans (chain_le a n h) hfinal)
end Chain

section Witnesses
theorem commute_preserves_fixed {X : Type u} (f g : X → X)
    (hc : ∀ x, f (g x) = g (f x)) {x : X} (hx : g x = x) : g (f x) = f x := by
  rw [← hc,hx]
theorem swap_other_fixed (f : Fin 3 → Fin 3)
    (h : ∀ (a b x : Fin 3), f (Equiv.swap a b x) = Equiv.swap a b (f x)) :
    ∀ x, f x = x := by
  intro x
  fin_cases x
  · change f (0 : Fin 3) = 0
    have hh := commute_preserves_fixed f (Equiv.swap (1 : Fin 3) 2) (h 1 2) (x := 0) (by decide)
    generalize hf : f (0 : Fin 3) = y at hh ⊢
    fin_cases y <;> first | rfl | exact False.elim ((by decide : ¬ Equiv.swap (1 : Fin 3) 2 _ = _) hh)
  · change f (1 : Fin 3) = 1
    have hh := commute_preserves_fixed f (Equiv.swap (0 : Fin 3) 2) (h 0 2) (x := 1) (by decide)
    generalize hf : f (1 : Fin 3) = y at hh ⊢
    fin_cases y <;> first | rfl | exact False.elim ((by decide : ¬ Equiv.swap (0 : Fin 3) 2 _ = _) hh)
  · change f (2 : Fin 3) = 2
    have hh := commute_preserves_fixed f (Equiv.swap (0 : Fin 3) 1) (h 0 1) (x := 2) (by decide)
    generalize hf : f (2 : Fin 3) = y at hh ⊢
    fin_cases y <;> first | rfl | exact False.elim ((by decide : ¬ Equiv.swap (0 : Fin 3) 1 _ = _) hh)
end Witnesses
end TwoSidedAmalgam
