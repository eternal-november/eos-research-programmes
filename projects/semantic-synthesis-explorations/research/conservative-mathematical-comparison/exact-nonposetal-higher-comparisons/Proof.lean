import Mathlib
namespace ExactHigherComparison

section RelationalSeam
variable {A B C D : Type*}

def Comp (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

def UniqueMiddle (R : A → B → Prop) (S : B → C → Prop) : Prop :=
  ∀ a b b' c, R a b → S b c → R a b' → S b' c → b = b'

abbrev Seam (R : A → B → Prop) (S : B → C → Prop) :=
  {p : A × B × C // R p.1 p.2.1 ∧ S p.2.1 p.2.2}

abbrev ArrowRecord (T : A → C → Prop) := {p : A × C // T p.1 p.2}

def outer {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, Comp R S a c → T a c)
    (p : Seam R S) : ArrowRecord T :=
  ⟨(p.1.1, p.1.2.2), h _ _ ⟨p.1.2.1,p.2⟩⟩

theorem seam_outer_endpoints {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, Comp R S a c → T a c)
    (p : Seam R S) : (outer h p).1 = (p.1.1,p.1.2.2) := rfl

theorem outer_surj_iff {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, Comp R S a c → T a c) :
    Function.Surjective (outer h) ↔ ∀ a c, T a c → Comp R S a c := by
  constructor
  · intro H a c hc
    obtain ⟨p,hp⟩ := H ⟨(a,c),hc⟩
    have ha : p.1.1=a := congrArg (fun x : ArrowRecord T => x.1.1) hp
    have he : p.1.2.2=c := congrArg (fun x : ArrowRecord T => x.1.2) hp
    exact ⟨p.1.2.1,ha ▸ p.2.1,he ▸ p.2.2⟩
  · intro H p
    obtain ⟨b,hb⟩ := H _ _ p.2
    exact ⟨⟨(p.1.1,b,p.1.2),hb⟩,Subtype.ext (by cases p with | mk v hv => cases v; rfl)⟩

theorem outer_inj_iff {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, Comp R S a c → T a c) :
    Function.Injective (outer h) ↔ UniqueMiddle R S := by
  constructor
  · intro H a b b' c hab hbc hab' hb'c
    let p: Seam R S := ⟨(a,b,c),⟨hab,hbc⟩⟩
    let q: Seam R S := ⟨(a,b',c),⟨hab',hb'c⟩⟩
    have eq : outer h p = outer h q := Subtype.ext rfl
    exact congrArg (fun x : Seam R S => x.1.2.1) (H eq)
  · intro H p q eq
    have ha : p.1.1=q.1.1 := congrArg (fun x : ArrowRecord T => x.1.1) eq
    have hc : p.1.2.2=q.1.2.2 := congrArg (fun x : ArrowRecord T => x.1.2) eq
    have hb := H p.1.1 p.1.2.1 q.1.2.1 p.1.2.2 p.2.1 p.2.2
      (ha.symm ▸ q.2.1) (hc.symm ▸ q.2.2)
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))

theorem outer_bij_iff {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, Comp R S a c → T a c) :
    Function.Bijective (outer h) ↔
      UniqueMiddle R S ∧ (∀ a c, T a c ↔ Comp R S a c) := by
  constructor
  · intro H
    exact ⟨(outer_inj_iff h).1 H.1,fun a c => ⟨(outer_surj_iff h).1 H.2 a c,h a c⟩⟩
  · rintro ⟨hu,he⟩
    exact ⟨(outer_inj_iff h).2 hu,(outer_surj_iff h).2 fun a c => (he a c).1⟩

theorem unique_middle_is_unique_witness {R : A → B → Prop} {S : B → C → Prop}
    {T : A → C → Prop} (h : ∀ a c, T a c ↔ Comp R S a c)
    (U : UniqueMiddle R S) (a : A) (c : C) (hc : T a c) :
    ∃! b, R a b ∧ S b c := by
  obtain ⟨b,hb⟩ := (h a c).1 hc
  exact ⟨b,hb,fun b' hb' => U a b' b c hb'.1 hb'.2 hb.1 hb.2⟩

theorem comp_assoc (R : A → B → Prop) (S : B → C → Prop) (T : C → D → Prop)
    (a : A) (d : D) :
    Comp (Comp R S) T a d ↔ Comp R (Comp S T) a d := by
  constructor
  · rintro ⟨c,⟨b,hb,hc⟩,hd⟩
    exact ⟨b,hb,c,hc,hd⟩
  · rintro ⟨b,hb,c,hc,hd⟩
    exact ⟨c,⟨b,hb,hc⟩,hd⟩

def Diag (A : Type*) : A → A → Prop := Eq

theorem diag_comp (R : A → B → Prop) (a : A) (b : B) :
    Comp (Diag A) R a b ↔ R a b := by
  constructor
  · rintro ⟨a',rfl,h⟩
    exact h
  · intro h
    exact ⟨a,rfl,h⟩

theorem comp_diag (R : A → B → Prop) (a : A) (b : B) :
    Comp R (Diag B) a b ↔ R a b := by
  constructor
  · rintro ⟨b',h,rfl⟩
    exact h
  · intro h
    exact ⟨b,h,rfl⟩

theorem diag_unique (R : A → B → Prop) : UniqueMiddle (Diag A) R := by
  intro a b b' c h _ h' _
  exact h.symm.trans h'

theorem unique_diag (R : A → B → Prop) : UniqueMiddle R (Diag B) := by
  intro a b b' c _ h _ h'
  exact h.trans h'.symm

theorem comp_unique_chain (R : A → B → Prop) (S : B → C → Prop) (T : C → D → Prop)
    (h₁ : UniqueMiddle R S) (h₂ : UniqueMiddle (Comp R S) T)
    (a : A) (d : D) (h : Comp (Comp R S) T a d) :
    ∃! p : B × C, R a p.1 ∧ S p.1 p.2 ∧ T p.2 d := by
  obtain ⟨c,⟨b,hb,hbc⟩,hcd⟩ := h
  refine ⟨(b,c),⟨hb,hbc,hcd⟩,?_⟩
  rintro ⟨b',c'⟩ ⟨hb',hb'c',hc'd⟩
  have hc : c'=c := h₂ a c' c d ⟨b',hb',hb'c'⟩ hc'd ⟨b,hb,hbc⟩ hcd
  subst c'
  exact Prod.ext (h₁ a b' b c hb' hb'c' hb hbc) rfl

theorem triple_composition_law (R : A → B → Prop) (S : B → C → Prop)
    (T : C → D → Prop) (U : A → C → Prop) (V : A → D → Prop)
    (h₁ : ∀ a c, U a c ↔ Comp R S a c)
    (h₂ : ∀ a d, V a d ↔ Comp U T a d) (a : A) (d : D) :
    V a d ↔ ∃ b c, R a b ∧ S b c ∧ T c d := by
  rw [h₂]
  constructor
  · rintro ⟨c,hac,hcd⟩
    obtain ⟨b,hab,hbc⟩ := (h₁ a c).1 hac
    exact ⟨b,c,hab,hbc,hcd⟩
  · rintro ⟨b,c,hab,hbc,hcd⟩
    exact ⟨c,(h₁ a c).2 ⟨b,hab,hbc⟩,hcd⟩

theorem arrow_map_forced (R : A → B → Prop) {A' B' : Type*}
    (R' : A' → B' → Prop) (u : A → A') (v : B → B')
    (f g : ArrowRecord R → ArrowRecord R')
    (hf : ∀ p, (f p).1 = (u p.1.1,v p.1.2))
    (hg : ∀ p, (g p).1 = (u p.1.1,v p.1.2)) : f=g := by
  funext p
  exact Subtype.ext ((hf p).trans (hg p).symm)

theorem arrow_map_iff (R : A → B → Prop) {A' B' : Type*}
    (R' : A' → B' → Prop) (u : A → A') (v : B → B') :
    (∀ a b, R a b → R' (u a) (v b)) ↔
    (∃ f : ArrowRecord R → ArrowRecord R', ∀ p, (f p).1=(u p.1.1,v p.1.2)) := by
  constructor
  · intro h
    exact ⟨fun p => ⟨(u p.1.1,v p.1.2),h _ _ p.2⟩,fun _ => rfl⟩
  · rintro ⟨f,h⟩ a b hab
    let p : ArrowRecord R := ⟨(a,b),hab⟩
    have h' := (f p).2
    rw [h p] at h'
    exact h'

theorem support_noncompatible (R : A → B → Prop) (S : B → C → Prop)
    (h : ∀ a b c, R a b → ¬ S b c) (a : A) (c : C) : ¬ Comp R S a c := by
  rintro ⟨b,hb,hc⟩
  exact h a b c hb hc

end RelationalSeam

section BasicGrades
variable {A B C : Type*}
def diag (x : A) : A × A := (x,x)

theorem diagonal_bij_iff : Function.Bijective (diag : A → A×A) ↔ Subsingleton A := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨x,hx⟩ := h.2 (a,b)
    exact (congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx)
  · intro h
    refine ⟨fun a b e => congrArg Prod.fst e,?_⟩
    rintro ⟨a,b⟩
    exact ⟨a,Prod.ext rfl (Subsingleton.elim a b)⟩

theorem map_to_subsingleton_inj_iff [Subsingleton B] (f : A → B) :
    Function.Injective f ↔ Subsingleton A := by
  constructor
  · intro hf
    exact ⟨fun a a' => hf (Subsingleton.elim _ _)⟩
  · intro h
    exact fun _ _ _ => Subsingleton.elim _ _

theorem map_to_subterminal_no_retention [Subsingleton B] (f : A → B)
    (h : ∃ a a' : A, a ≠ a') : ¬ Function.Injective f := by
  rintro hf
  obtain ⟨a,a',hne⟩ := h
  exact hne (hf (Subsingleton.elim _ _))

theorem bij_to_subsingleton [Subsingleton B] (f : A → B)
    (h : Function.Bijective f) : Subsingleton A :=
  (map_to_subsingleton_inj_iff f).1 h.1

theorem endpoint_subsingleton [Subsingleton B] [Subsingleton C]
    (f : A → B × C) (h : Function.Injective f) : Subsingleton A :=
  (map_to_subsingleton_inj_iff f).1 h

theorem full_endpoint_exists (f : A → B × C) (h : Function.Surjective f) :
    Nonempty A ↔ Nonempty B ∧ Nonempty C := by
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨(f a).1⟩,⟨(f a).2⟩⟩
  · rintro ⟨⟨b⟩,⟨c⟩⟩
    obtain ⟨a,_⟩ := h (b,c)
    exact ⟨a⟩

abbrev Pull (f : A → C) (g : B → C) :=
  {p : A × B // f p.1 = g p.2}

def graph (f : A → B) : A → A × B := fun a => (a,f a)

theorem graph_injective (f : A → B) : Function.Injective (graph f) :=
  fun _ _ h => congrArg Prod.fst h

theorem pull_endpoint_injective (f : A → C) (g : B → C) :
    Function.Injective (Subtype.val : Pull f g → A × B) := Subtype.val_injective

theorem pull_endpoint_image (f : A → C) (g : B → C) (a : A) (b : B) :
    (∃ p : Pull f g, p.1=(a,b)) ↔ f a=g b := by
  constructor
  · rintro ⟨p,hp⟩
    have hp' := p.2
    rw [hp] at hp'
    exact hp'
  · intro h
    exact ⟨⟨(a,b),h⟩,rfl⟩

theorem graph_seam (f : A → C) (g : B → C) (a : A) (b : B) :
    Comp (fun a c => f a=c) (fun c b => c=g b) a b ↔ f a=g b := by
  constructor
  · rintro ⟨c,h,h'⟩
    exact h.trans h'
  · intro h
    exact ⟨f a,rfl,h⟩

theorem graph_seam_unique (f : A → C) (g : B → C) :
    UniqueMiddle (fun a c => f a=c) (fun c b => c=g b) := by
  intro a c c' b h _ h' _
  exact h.symm.trans h'

theorem normalized_endpoint_mono {D : Type*} (f : A → D) (g : B → D)
    (h : C → Pull f g) (hh : Function.Injective h) :
    Function.Injective (fun c => (h c).1) :=
  fun _ _ he => hh (Subtype.ext he)

theorem normalized_endpoint_full [Subsingleton C] (f : A → C) (g : B → C) :
    Function.Bijective (Subtype.val : Pull f g → A×B) := by
  exact ⟨Subtype.val_injective,fun p => ⟨⟨p,Subsingleton.elim _ _⟩,rfl⟩⟩

theorem literal_factor (f : A → B) :
    ∃ i : A → A×B, Function.Injective i ∧ ∀ a, (i a).2=f a :=
  ⟨graph f,graph_injective f,fun _ => rfl⟩

theorem actual_target_merge_persists (f : A → C) (i : A → B) (g : B → C)
    (h : ∀ a, g (i a)=f a) {a b : A} (he : f a=f b) : g (i a)=g (i b) := by
  rw [h,h,he]

end BasicGrades


section SupportClosure
variable {E : Type*}
variable (Tri : E → E → E → Prop)

def Closed (S : Set E) : Prop :=
  (∀ f g h, Tri f g h → h ∈ S → f ∈ S ∧ g ∈ S) ∧
    (∀ f g h, Tri f g h → f ∈ S → g ∈ S → h ∈ S)

inductive Force (S : Set E) : E → Prop
  | seed {x} : x ∈ S → Force S x
  | left {f g h} : Tri f g h → Force S h → Force S f
  | right {f g h} : Tri f g h → Force S h → Force S g
  | long {f g h} : Tri f g h → Force S f → Force S g → Force S h

def close (S : Set E) : Set E := {x | Force Tri S x}

theorem close_extensive (S : Set E) : S ⊆ close Tri S := fun _ h => Force.seed h

theorem close_closed (S : Set E) : Closed Tri (close Tri S) := by
  constructor
  · intro f g h ht hh
    exact ⟨Force.left ht hh,Force.right ht hh⟩
  · intro f g h ht hf hg
    exact Force.long ht hf hg

theorem close_least {S U : Set E} (hU : Closed Tri U) (hS : S ⊆ U) :
    close Tri S ⊆ U := by
  intro x hx
  change Force Tri S x at hx
  induction hx with
  | seed h => exact hS h
  | left ht _ ih => exact (hU.1 _ _ _ ht ih).1
  | right ht _ ih => exact (hU.1 _ _ _ ht ih).2
  | long ht _ _ hf hg => exact hU.2 _ _ _ ht hf hg

theorem close_mono {S U : Set E} (h : S ⊆ U) : close Tri S ⊆ close Tri U :=
  close_least Tri (close_closed Tri U) (fun _ hS => close_extensive Tri U (h hS))

theorem close_idem (S : Set E) : close Tri (close Tri S) = close Tri S :=
  Set.Subset.antisymm (close_least Tri (close_closed Tri S) (fun _ h=>h))
    (close_extensive Tri (close Tri S))

theorem close_fixed_iff (S : Set E) : close Tri S=S ↔ Closed Tri S := by
  constructor
  · intro h
    rw [← h]
    exact close_closed Tri S
  · intro h
    exact Set.Subset.antisymm (close_least Tri h (fun _ hx=>hx)) (close_extensive Tri S)

theorem close_avoids_iff (S N : Set E) :
    Disjoint (close Tri S) N ↔
    ∃ U : Set E, S ⊆ U ∧ Closed Tri U ∧ Disjoint U N := by
  constructor
  · intro h
    exact ⟨close Tri S,close_extensive Tri S,close_closed Tri S,h⟩
  · rintro ⟨U,hs,hu,hn⟩
    exact Disjoint.mono_left (close_least Tri hu hs) hn

theorem forced_forbidden (S U N : Set E) (hU : Closed Tri U) (hS : S ⊆ U)
    {x : E} (hx : x ∈ close Tri S) (hn : x ∈ N) : ¬ Disjoint U N := by
  intro h
  exact Set.disjoint_left.1 h (close_least Tri hU hS hx) hn

def step (S : Set E) : Set E :=
  {x | x ∈ S ∨ (∃ g h, Tri x g h ∧ h∈S) ∨
      (∃ f h, Tri f x h ∧ h∈S) ∨ (∃ f g, Tri f g x ∧ f∈S ∧ g∈S)}

theorem step_extensive (S : Set E) : S ⊆ step Tri S := fun _ h => Or.inl h

theorem step_mono {S U : Set E} (hs : S ⊆ U) : step Tri S ⊆ step Tri U := by
  intro x hx
  rcases hx with h|⟨g,h,ht,hh⟩|⟨f,h,ht,hh⟩|⟨f,g,ht,hf,hg⟩
  · exact Or.inl (hs h)
  · exact Or.inr (Or.inl ⟨g,h,ht,hs hh⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f,h,ht,hs hh⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f,g,ht,hs hf,hs hg⟩))

theorem step_le_closed {S U : Set E} (hs : S ⊆ U) (hu : Closed Tri U) :
    step Tri S ⊆ U := by
  intro x hx
  rcases hx with h|⟨g,h,ht,hh⟩|⟨f,h,ht,hh⟩|⟨f,g,ht,hf,hg⟩
  · exact hs h
  · exact (hu.1 _ _ _ ht (hs hh)).1
  · exact (hu.1 _ _ _ ht (hs hh)).2
  · exact hu.2 _ _ _ ht (hs hf) (hs hg)

def stage (S : Set E) : ℕ → Set E
  | 0 => S
  | n+1 => step Tri (stage S n)

theorem stage_succ (S : Set E) (n : ℕ) : stage Tri S n ⊆ stage Tri S (n+1) :=
  step_extensive Tri _

theorem stage_mono (S : Set E) : Monotone (stage Tri S) :=
  monotone_nat_of_le_succ (stage_succ Tri S)

theorem stage_subset_close (S : Set E) (n : ℕ) : stage Tri S n ⊆ close Tri S := by
  induction n with
  | zero => exact close_extensive Tri S
  | succ n ih => exact step_le_closed Tri ih (close_closed Tri S)

theorem force_has_finite_stage (S : Set E) {x : E} (hx : Force Tri S x) :
    ∃ n, x ∈ stage Tri S n := by
  induction hx with
  | seed h => exact ⟨0,h⟩
  | left ht _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,Or.inr (Or.inl ⟨_,_,ht,hn⟩)⟩
  | right ht _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,Or.inr (Or.inr (Or.inl ⟨_,_,ht,hn⟩))⟩
  | long ht _ _ ih₁ ih₂ =>
    obtain ⟨n,hn⟩ := ih₁
    obtain ⟨m,hm⟩ := ih₂
    have h₁ := stage_mono Tri S (Nat.le_max_left n m) hn
    have h₂ := stage_mono Tri S (Nat.le_max_right n m) hm
    exact ⟨max n m+1,Or.inr (Or.inr (Or.inr ⟨_,_,ht,h₁,h₂⟩))⟩

theorem close_omega (S : Set E) (x : E) :
    x ∈ close Tri S ↔ ∃ n, x ∈ stage Tri S n := by
  constructor
  · exact force_has_finite_stage Tri S
  · rintro ⟨n,hn⟩
    exact stage_subset_close Tri S n hn

end SupportClosure

section ConvexHull
variable {V : Type*} [Preorder V]

def Convex (U : Set V) : Prop :=
  ∀ a b c : V, a ∈ U → c ∈ U → a ≤ b → b ≤ c → b ∈ U

def Hull (U : Set V) : Set V :=
  {y | ∃ a c, a ∈ U ∧ c ∈ U ∧ a ≤ y ∧ y ≤ c}

theorem hull_extensive (U : Set V) : U ⊆ Hull U :=
  fun y hy => ⟨y,y,hy,hy,le_rfl,le_rfl⟩

theorem hull_convex (U : Set V) : Convex (Hull U) := by
  rintro a b c ⟨x,z,hx,hz,hxa,haz⟩ ⟨x',z',hx',hz',hx'c,hcz'⟩ hab hbc
  exact ⟨x,z',hx,hz',hxa.trans hab,hbc.trans hcz'⟩

theorem hull_least {U W : Set V} (hw : Convex W) (h : U ⊆ W) :
    Hull U ⊆ W := by
  rintro b ⟨a,c,ha,hc,hab,hbc⟩
  exact hw a b c (h ha) (h hc) hab hbc

theorem hull_mono {U W : Set V} (h : U ⊆ W) : Hull U ⊆ Hull W :=
  hull_least (hull_convex W) (fun _ hu => hull_extensive W (h hu))

theorem hull_idem (U : Set V) : Hull (Hull U)=Hull U :=
  Set.Subset.antisymm (hull_least (hull_convex U) (fun _ h=>h)) (hull_extensive _)

theorem convex_fixed_iff (U : Set V) : Convex U ↔ Hull U=U := by
  constructor
  · intro h
    exact Set.Subset.antisymm (hull_least h (fun _ h=>h)) (hull_extensive U)
  · intro h
    rw [← h]
    exact hull_convex U

theorem forbidden_convex_iff (U N : Set V) :
    Disjoint (Hull U) N ↔ ∃ W : Set V, U ⊆ W ∧ Convex W ∧ Disjoint W N := by
  constructor
  · intro h
    exact ⟨Hull U,hull_extensive U,hull_convex U,h⟩
  · rintro ⟨W,hs,hc,hn⟩
    exact Disjoint.mono_left (hull_least hc hs) hn

theorem hull_empty : Hull (∅ : Set V)=∅ := by
  ext x
  constructor
  · rintro ⟨a,c,ha,_,_,_⟩
    exact ha.elim
  · intro h
    exact h.elim

def Cover {J : Type*} (U : J → Set V) : Set V := {x | ∃ j, x∈U j}

omit [Preorder V] in
theorem chart_in_cover {J : Type*} (U : J→Set V) (j : J) : U j ⊆ Cover U :=
  fun _ h => ⟨j,h⟩

theorem pair_cover_convex {J : Type*} (U : J → Set V)
    (hc : ∀ j, Convex (U j))
    (hp : ∀ a c : V, a∈Cover U → c∈Cover U → a≤c →
          ∃ j, a∈U j ∧ c∈U j) : Convex (Cover U) := by
  intro a b c ha hc' hab hbc
  obtain ⟨j,ha',hc''⟩ := hp a c ha hc' (hab.trans hbc)
  exact ⟨j,hc j a b c ha' hc'' hab hbc⟩

theorem chart_triangle_support {J : Type*} (U : J→Set V) (hc : ∀ j, Convex (U j))
    (a b c : V) (hab : a≤b) (hbc : b≤c) (j : J) :
    (a∈U j ∧ c∈U j) → (a∈U j ∧ b∈U j) ∧ (b∈U j ∧ c∈U j) := by
  rintro ⟨ha,hc'⟩
  have hb := hc j a b c ha hc' hab hbc
  exact ⟨⟨ha,hb⟩,⟨hb,hc'⟩⟩

theorem convex_preimage {W : Type*} [Preorder W] (f : W→V) (hf : Monotone f)
    {U : Set V} (hu : Convex U) : Convex (f ⁻¹' U) := by
  intro a b c ha hc hab hbc
  exact hu _ _ _ ha hc (hf hab) (hf hbc)

end ConvexHull


section ShapeBoundary
variable {J : Type*} {j : J}

def Upward (Rel : J→J→Prop) (U : Set J) : Prop :=
  ∀ {i j}, Rel i j → i∈U → j∈U

theorem up_inter (Rel : J→J→Prop) {U V : Set J}
    (hu : Upward Rel U) (hv : Upward Rel V) : Upward Rel (U ∩ V) := by
  intro i j hr hi
  exact ⟨hu hr hi.1,hv hr hi.2⟩

theorem up_union (Rel : J→J→Prop) {U V : Set J}
    (hu : Upward Rel U) (hv : Upward Rel V) : Upward Rel (U ∪ V) := by
  intro i j hr hi
  exact hi.elim (fun hi=>Or.inl (hu hr hi)) (fun hi=>Or.inr (hv hr hi))

theorem disjoint_cosieves_no_arrow (Rel : J→J→Prop) {U V : Set J}
    (hu : Upward Rel U) (hv : Upward Rel V) (hd : Disjoint U V)
    {x y : J} (hx : x∈U) (hy : y∈V) : ¬ Rel x y ∧ ¬ Rel y x := by
  refine ⟨fun hr=> Set.disjoint_left.1 hd (hu hr hx) hy,
    fun hr=>Set.disjoint_left.1 hd hx (hv hr hy)⟩

theorem principal_upward [Preorder J] (x : J) :
    Upward (fun i j : J=>i≤j) {j | x≤j} := by
  intro i j h hi
  exact hi.trans h

theorem no_arrow_outside (Rel : J→J→Prop) {U : Set J} (h : Upward Rel U)
    {i j : J} (hi : i∈U) (hj : j∉U) : ¬ Rel i j :=
  fun he=>hj (h he hi)

theorem support_pair_eq {X : Type*} (U : J→Set X) (x z : X) :
    {j | x∈U j ∧ z∈U j} = {j | x∈U j} ∩ {j | z∈U j} := rfl

theorem pair_chart_nonempty_iff {X : Type*} (U : J→Set X) (x z : X) :
    Nonempty {j : J // x∈U j ∧ z∈U j} ↔ ∃ j, x∈U j ∧ z∈U j := by
  constructor
  · rintro ⟨i⟩
    exact ⟨i.1,i.2⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i,hi⟩⟩

inductive RightZero
  | one
  | a
  | b
  deriving DecidableEq

def RightZero.mul (x y : RightZero) : RightZero :=
  match y with
  | .one => x
  | .a => .a
  | .b => .b

theorem rz_left_unit (x : RightZero) : RightZero.mul .one x=x := by cases x <;> rfl

theorem rz_right_unit (x : RightZero) : RightZero.mul x .one=x := rfl

theorem rz_assoc (x y z : RightZero) :
    RightZero.mul (RightZero.mul x y) z= RightZero.mul x (RightZero.mul y z) := by
  cases z <;> rfl

theorem rz_rightzero_a (x : RightZero) : RightZero.mul x .a=.a := rfl

theorem rz_rightzero_b (x : RightZero) : RightZero.mul x .b=.b := rfl

theorem rz_not_equalizable : ¬ ∃ h : RightZero, RightZero.mul h .a=RightZero.mul h .b := by
  rintro ⟨h,he⟩
  change RightZero.a=RightZero.b at he
  cases he

end ShapeBoundary

section SieveZero
variable {V : Type*} [Preorder V]
def VertexArrow (U : Set V) (a b : V) : Prop := a∈U ∧ b∈U ∧ a≤b

theorem convex_factor_sieve {U : Set V} (h : Convex U)
    (x a b z : V) (hxz : VertexArrow U x z) (hxa : x≤a)
    (hab : a≤b) (hbz : b≤z) : VertexArrow U a b := by
  have ha := h x a z hxz.1 hxz.2.1 hxa (hab.trans hbz)
  have hb := h x b z hxz.1 hxz.2.1 (hxa.trans hab) hbz
  exact ⟨ha,hb,hab⟩

theorem sieve_condition_convex {U : Set V}
    (h : ∀ x a b z, VertexArrow U x z → x≤a → a≤b → b≤z → VertexArrow U a b) :
    Convex U := by
  intro a b c ha hc hab hbc
  exact (h a b b c ⟨ha,hc,hab.trans hbc⟩ hab le_rfl hbc).1

theorem convex_iff_factor_sieve (U : Set V) :
    Convex U ↔
    ∀ x a b z, VertexArrow U x z → x≤a → a≤b → b≤z → VertexArrow U a b :=
  ⟨convex_factor_sieve,sieve_condition_convex⟩

theorem empty_extension_seam {U : Set V} (h : Convex U) (a b c : V)
    (hab : a≤b) (hbc : b≤c) :
    VertexArrow U a c ↔ VertexArrow U a b ∧ VertexArrow U b c := by
  constructor
  · intro hac
    have hb := h a b c hac.1 hac.2.1 hab hbc
    exact ⟨⟨hac.1,hb,hab⟩,⟨hb,hac.2.1,hbc⟩⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.1,h₂.2.1,hab.trans hbc⟩

end SieveZero
end ExactHigherComparison
