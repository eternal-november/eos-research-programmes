import Mathlib
namespace RefineSpec
def May {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : Prop := ∃ c, p c = b ∧ P c
def Must {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : Prop := ∀ c, p c = b → P c
def FiberCover {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) : Prop :=
  ∀ b' c, p c = e b' → ∃ c', p' c' = b' ∧ r c' = c
def HasWitness {C W : Type*} (q : W → C) (c : C) : Prop := ∃ w, q w = c
theorem may_monotone {B C : Type*} (p : C → B) (P Q : C → Prop) (h : ∀ c, P c → Q c) (b : B) : May p P b → May p Q b := by
  intro ⟨c,hc,hp⟩; exact ⟨c,hc,h c hp⟩

theorem must_monotone {B C : Type*} (p : C → B) (P Q : C → Prop) (h : ∀ c, P c → Q c) (b : B) : Must p P b → Must p Q b := by
  intro hm c hc; exact h c (hm c hc)

theorem no_may_iff_must_not {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : ¬ May p P b ↔ Must p (fun c => ¬ P c) b := by
  constructor
  · intro h c hc hp; exact h ⟨c,hc,hp⟩
  · intro h ⟨c,hc,hp⟩; exact h c hc hp

theorem must_iff_no_negative {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : Must p P b ↔ ¬ May p (fun c => ¬ P c) b := by
  classical
  constructor
  · intro h ⟨c,hc,hn⟩; exact hn (h c hc)
  · intro h c hc; by_contra hn; exact h ⟨c,hc,hn⟩

theorem vacuous_both_iff_empty {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : (Must p P b ∧ Must p (fun c => ¬ P c) b) ↔ ¬ ∃ c, p c = b := by
  constructor
  · intro h ⟨c,hc⟩; exact h.2 c hc (h.1 c hc)
  · intro h; exact ⟨fun c hc => False.elim (h ⟨c,hc⟩), fun c hc => False.elim (h ⟨c,hc⟩)⟩

theorem mixed_iff_neither_forced {B C : Type*} (p : C → B) (P : C → Prop) (b : B) : (May p P b ∧ May p (fun c => ¬ P c) b) ↔ (¬ Must p P b ∧ ¬ Must p (fun c => ¬ P c) b) := by
  classical
  rw [must_iff_no_negative, ← no_may_iff_must_not]
  tauto

theorem may_change_one_sided {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) (square : ∀ c', p (r c') = e (p' c')) (P : C → Prop) (b' : B') : May p' (P ∘ r) b' → May p P (e b') := by
  intro ⟨c',h,hP⟩; exact ⟨r c', (square c').trans (congrArg e h),hP⟩

theorem must_change_one_sided {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) (square : ∀ c', p (r c') = e (p' c')) (P : C → Prop) (b' : B') : Must p P (e b') → Must p' (P ∘ r) b' := by
  intro h c' hc'; exact h (r c') ((square c').trans (congrArg e hc'))

theorem may_exact_iff_fiber_coverage {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) (sq : ∀ c', p (r c') = e (p' c')) : (∀ (P : C → Prop) b', May p' (P ∘ r) b' ↔ May p P (e b')) ↔ FiberCover p p' r e := by
  constructor
  · intro h b' c hc
    obtain ⟨c',hh,he⟩ := (h (fun d => d = c) b').2 ⟨c,hc,rfl⟩
    exact ⟨c',hh,he⟩
  · intro h P b'; constructor
    · exact may_change_one_sided p p' r e sq P b'
    · intro ⟨c,hc,hP⟩
      obtain ⟨c',hc',he⟩ := h b' c hc
      exact ⟨c',hc',by change P (r c'); rwa [he]⟩

theorem must_exact_iff_fiber_coverage {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) (sq : ∀ c', p (r c') = e (p' c')) : (∀ (P : C → Prop) b', Must p' (P ∘ r) b' ↔ Must p P (e b')) ↔ FiberCover p p' r e := by
  classical
  constructor
  · intro h b' c hc
    by_contra hn
    have h' : Must p' ((fun d => d ≠ c) ∘ r) b' := by
      intro c' hc' he; exact hn ⟨c',hc',he⟩
    exact (h (fun d => d ≠ c) b').1 h' c hc rfl
  · intro h P b'; constructor
    · intro hm c hc
      obtain ⟨c',hc',he⟩ := h b' c hc
      have hh := hm c' hc'; change P (r c') at hh; rwa [he] at hh
    · exact must_change_one_sided p p' r e sq P b'

theorem coverage_composes {B B' B'' C C' C'' : Type*} (p : C → B) (p' : C' → B') (p'' : C'' → B'') (r : C' → C) (s : C'' → C') (e : B' → B) (f : B'' → B') (h : FiberCover p p' r e) (k : FiberCover p' p'' s f) : FiberCover p p'' (r ∘ s) (e ∘ f) := by
  intro b'' c hc
  obtain ⟨c',hc',he⟩ := h (f b'') c hc
  obtain ⟨c'',hc'',hf⟩ := k b'' c' hc'
  exact ⟨c'',hc'',by change r (s c'') = c; rw [hf,he]⟩

theorem may_or {B C : Type*} (p : C → B) (P Q : C → Prop) (b : B) : May p (fun c => P c ∨ Q c) b ↔ May p P b ∨ May p Q b := by
  constructor
  · rintro ⟨c,hc,hp|hq⟩
    · exact Or.inl ⟨c,hc,hp⟩
    · exact Or.inr ⟨c,hc,hq⟩
  · rintro (⟨c,hc,hp⟩|⟨c,hc,hq⟩)
    · exact ⟨c,hc,Or.inl hp⟩
    · exact ⟨c,hc,Or.inr hq⟩

theorem must_and {B C : Type*} (p : C → B) (P Q : C → Prop) (b : B) : Must p (fun c => P c ∧ Q c) b ↔ Must p P b ∧ Must p Q b := by
  constructor
  · intro h; exact ⟨fun c hc => (h c hc).1,fun c hc => (h c hc).2⟩
  · intro h c hc; exact ⟨h.1 c hc,h.2 c hc⟩

theorem may_and_not_from_marginals : May (fun _ : Bool => ()) (fun b => b = true) () ∧ May (fun _ : Bool => ()) (fun b => b = false) () ∧ ¬ May (fun _ : Bool => ()) (fun b => b = true ∧ b = false) () := by
  refine ⟨⟨true,rfl,rfl⟩,⟨false,rfl,rfl⟩,?_⟩
  rintro ⟨b,_,ht,hf⟩; cases b <;> simp_all

theorem witness_status_forward {C C' W W' : Type*} (q : W → C) (q' : W' → C') (r : C' → C) (s : W' → W) (sq : ∀ w', q (s w') = r (q' w')) (c' : C') : HasWitness q' c' → HasWitness q (r c') := by
  intro ⟨w',hw'⟩; exact ⟨s w',(sq w').trans (congrArg r hw')⟩

theorem witness_grade_exact_iff {C C' W W' : Type*} (q : W → C) (q' : W' → C') (r : C' → C) (s : W' → W) (sq : ∀ w', q (s w') = r (q' w')) : (∀ (P : W → Prop) c', May q' (P ∘ s) c' ↔ May q P (r c')) ↔ FiberCover q q' s r := by
  exact may_exact_iff_fiber_coverage q q' s r sq

theorem uniform_implies_pointwise {C W : Type*} (R : C → W → Prop) : (∃ w, ∀ c, R c w) → (∀ c, ∃ w, R c w) := by
  intro ⟨w,h⟩ c; exact ⟨w,h c⟩

theorem uniform_strict : (∀ c : Bool, ∃ w : Bool, c = w) ∧ ¬ (∃ w : Bool, ∀ c : Bool, c = w) := by
  constructor
  · intro c; exact ⟨c,rfl⟩
  · rintro ⟨w,h⟩; cases w
    · have := h true; contradiction
    · have := h false; contradiction

theorem determinacy_independent_of_availability : (∀ _b : Unit, ∀ i j : Bool, (fun x => x) i = (fun x => x) j) = False ∧ (∀ _i : Bool, ∃ w : Unit, w = ()) := by
  classical
  constructor
  · apply propext; constructor
    · intro h; have := h () true false; contradiction
    · intro h; exact False.elim h
  · intro _; exact ⟨(),rfl⟩

theorem no_equivariant_choice_on_two : ¬ ∃ w : Bool, (!w) = w := by
  rintro ⟨w,h⟩; cases w <;> contradiction

theorem filter_change_preserves_determined {I G : Type*} (v : I → G) (P Q : I → Prop) (h : ∀ i, Q i → P i) (d : ∀ i j, P i → P j → v i = v j) : ∀ i j, Q i → Q j → v i = v j := by
  intro i j hi hj; exact d i j (h i hi) (h j hj)

theorem determinacy_factor_iff {B I G : Type*} (p : I → B) (v : I → G) (surj : Function.Surjective p) : (∀ i j, p i = p j → v i = v j) ↔ ∃ f : B → G, ∀ i, f (p i) = v i := by
  classical
  constructor
  · intro h
    let f : B → G := fun b => v (Classical.choose (surj b))
    refine ⟨f, ?_⟩
    intro i
    exact h _ i (Classical.choose_spec (surj (p i)))
  · rintro ⟨f,h⟩ i j hij
    rw [← h i, ← h j, hij]

theorem determinacy_factor_unique {B I G : Type*} (p : I → B) (v : I → G) (surj : Function.Surjective p) (f g : B → G) (hf : ∀ i, f (p i) = v i) (hg : ∀ i, g (p i) = v i) : f = g := by
  funext b
  obtain ⟨i,rfl⟩ := surj b
  exact (hf i).trans (hg i).symm

theorem evidence_indexed_uniformity {B C W : Type*} (p : C → B) (R : C → W → Prop) : (∃ f : B → W, ∀ c, R c (f (p c))) ↔ (∀ b, ∃ w, ∀ c, p c = b → R c w) := by
  classical
  constructor
  · rintro ⟨f,h⟩ b
    refine ⟨f b,?_⟩
    intro c hc
    rw [← hc]
    exact h c
  · intro h
    let f : B → W := fun b => Classical.choose (h b)
    exact ⟨f, fun c => Classical.choose_spec (h (p c)) c rfl⟩

theorem pointwise_feasible_not_uniform_by_information : (∀ c : Bool, ∃ w : Bool, c = w) ∧ ¬ (∃ f : Unit → Bool, ∀ c : Bool, c = f ()) := by
  constructor
  · intro c; exact ⟨c,rfl⟩
  · rintro ⟨f,h⟩
    exact uniform_strict.2 ⟨f (), h⟩

theorem every_query_exact_iff_observable_hit {B B' C C' : Type*} (p : C → B) (p' : C' → B') (r : C' → C) (e : B' → B) (sq : ∀ c', p (r c') = e (p' c')) (U : Set (C → Prop)) : (∀ P ∈ U, ∀ b', May p' (P ∘ r) b' ↔ May p P (e b')) ↔ (∀ P ∈ U, ∀ b', (∃ c, p c = e b' ∧ P c) → ∃ c', p' c' = b' ∧ P (r c')) := by
  constructor
  · intro h P hp b' hc
    exact (h P hp b').2 hc
  · intro h P hp b'; constructor
    · exact may_change_one_sided p p' r e sq P b'
    · exact h P hp b'
end RefineSpec
