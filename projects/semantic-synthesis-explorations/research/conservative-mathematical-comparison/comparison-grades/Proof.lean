import Mathlib

set_option autoImplicit false
namespace ComparisonGrades

universe u v w z

def Refines {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : X → B) : Prop :=
  ∀ x y, a x = a y → b x = b y

theorem refines_refl {X : Type u} {A : Type v} (a : X → A) :
    Refines a a := by
  intro x y h
  exact h

theorem refines_trans {X : Type u} {A : Type v} {B : Type w}
    {D : Type z} {a : X → A} {b : X → B} {d : X → D}
    (h : Refines a b) (k : Refines b d) : Refines a d := by
  intro x y hxy
  exact k x y (h x y hxy)

theorem refinement_factor {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : X → B) :
    Refines a b ↔ ∃ g : Set.range a → B,
      ∀ x, g ⟨a x, ⟨x,rfl⟩⟩ = b x := by
  classical
  constructor
  · intro h
    let g : Set.range a → B := fun p => b (Classical.choose p.property)
    refine ⟨g, ?_⟩
    intro x
    exact h _ _ (Classical.choose_spec
      (show a x ∈ Set.range a from ⟨x,rfl⟩))
  · rintro ⟨g,hg⟩ x y hxy
    rw [← hg x, ← hg y]
    congr 1
    exact Subtype.ext hxy

theorem refinement_factor_unique {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : X → B) (g h : Set.range a → B)
    (hg : ∀ x, g ⟨a x, ⟨x,rfl⟩⟩ = b x)
    (hh : ∀ x, h ⟨a x, ⟨x,rfl⟩⟩ = b x) : g = h := by
  funext p
  rcases p with ⟨q, x, rfl⟩
  exact (hg x).trans (hh x).symm

theorem pair_refines_left {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : X → B) :
    Refines (fun x => (a x,b x)) a := by
  intro x y h
  exact congrArg Prod.fst h

theorem pair_refines_right {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : X → B) :
    Refines (fun x => (a x,b x)) b := by
  intro x y h
  exact congrArg Prod.snd h

theorem refines_pair {X : Type u} {A : Type v} {B : Type w}
    {D : Type z} {a : X → A} {b : X → B} {d : X → D}
    (h : Refines d a) (k : Refines d b) :
    Refines d (fun x => (a x,b x)) := by
  intro x y e
  exact Prod.ext (h x y e) (k x y e)

def Hit {X : Type u} (A U : Set X) : Prop :=
  ∃ x, x ∈ A ∧ x ∈ U

def SameHits {X : Type u} (T : Set (Set X)) (A B : Set X) : Prop :=
  ∀ U ∈ T, Hit A U ↔ Hit B U

theorem hits_refl {X : Type u} (T : Set (Set X)) (A : Set X) :
    SameHits T A A := by
  intro U h
  rfl

theorem hits_symm {X : Type u} {T : Set (Set X)} {A B : Set X}
    (h : SameHits T A B) : SameHits T B A := by
  intro U hU
  exact (h U hU).symm

theorem hits_trans {X : Type u} {T : Set (Set X)} {A B C : Set X}
    (h : SameHits T A B) (k : SameHits T B C) : SameHits T A C := by
  intro U hU
  exact (h U hU).trans (k U hU)

theorem hit_insert {X : Type u} (x : X) (A U : Set X) :
    Hit (insert x A) U ↔ x ∈ U ∨ Hit A U := by
  constructor
  · rintro ⟨z,hz,hu⟩
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact Or.inl (h ▸ hu)
    · exact Or.inr ⟨z,h,hu⟩
  · rintro (hx | ⟨z,hz,hu⟩)
    · exact ⟨x,Set.mem_insert x A,hx⟩
    · exact ⟨z,Set.mem_insert_of_mem x hz,hu⟩

def HitDetermined {X : Type u} (F T : Set (Set X)) (U : Set X) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, SameHits T A B → (Hit A U ↔ Hit B U)

theorem hit_recovery {X : Type u} (F T : Set (Set X)) (U : Set X)
    (hF : ∀ (B : Set X), B ∈ F → ∀ x : X, insert x B ∈ F) :
    HitDetermined F T U ↔
      ∀ x ∈ U, ∀ B ∈ F, ¬ Hit B U →
        ∃ D ∈ T, x ∈ D ∧ ¬ Hit B D := by
  classical
  constructor
  · intro h x hx B hB havoid
    by_contra hn
    have hEq : SameHits T (insert x B) B := by
      intro D hD
      rw [hit_insert]
      constructor
      · rintro (hxd | hHit)
        · by_contra hNo
          exact hn ⟨D,hD,hxd,hNo⟩
        · exact hHit
      · exact Or.inr
    have hhit : Hit (insert x B) U :=
      ⟨x,Set.mem_insert x B,hx⟩
    exact havoid ((h _ (hF B hB x) _ hB hEq).mp hhit)
  · intro h A hA B hB hEq
    have one : ∀ (C D : Set X), C ∈ F → D ∈ F →
        SameHits T C D → Hit C U → Hit D U := by
      intro C D _ hD hh hhit
      by_contra havoid
      obtain ⟨x,hxC,hxU⟩ := hhit
      obtain ⟨P,hP,hxP,hNo⟩ := h x hxU D hD havoid
      exact hNo ((hh P hP).mp ⟨x,hxC,hxP⟩)
    exact ⟨one A B hA hB hEq, one B A hB hA (hits_symm hEq)⟩

theorem hit_arbitrary_supports {X : Type u} (T : Set (Set X)) (U : Set X) :
    HitDetermined Set.univ T U ↔
      ∀ x ∈ U, ∃ D ∈ T, x ∈ D ∧ D ⊆ U := by
  rw [hit_recovery _ _ _ (by intros; trivial)]
  constructor
  · intro h x hx
    obtain ⟨D,hD,hxD,havoid⟩ := h x hx Uᶜ (by trivial) (by
      rintro ⟨z,hz,hu⟩
      exact hz hu)
    refine ⟨D,hD,hxD,?_⟩
    intro z hz
    by_contra hn
    exact havoid ⟨z,hn,hz⟩
  · intro h x hx B _ hNo
    obtain ⟨D,hD,hxd,hsub⟩ := h x hx
    refine ⟨D,hD,hxd,?_⟩
    rintro ⟨z,hzb,hzd⟩
    exact hNo ⟨z,hzb,hsub hzd⟩

theorem hit_singleton {X : Type u} (A : Set X) (x : X) :
    Hit A {x} ↔ x ∈ A := by
  constructor
  · rintro ⟨z,hz,h⟩
    simpa [Set.mem_singleton_iff.mp h] using hz
  · intro h
    exact ⟨x,h,rfl⟩

theorem all_singletons_recover {X : Type u} (T : Set (Set X))
    (hT : ∀ x, ({x} : Set X) ∈ T) {A B : Set X}
    (h : SameHits T A B) : A = B := by
  ext x
  exact (hit_singleton A x).symm.trans
    ((h _ (hT x)).trans (hit_singleton B x))

theorem arbitrary_label_recovery_iff {X : Type u} (T : Set (Set X)) :
    (∀ A B, SameHits T A B → A = B) ↔
      ∀ x, ({x} : Set X) ∈ T := by
  constructor
  · intro h x
    have hd : HitDetermined Set.univ T {x} := by
      intro A _ B _ hEq
      rw [h A B hEq]
    obtain ⟨D,hD,hxD,hsub⟩ := (hit_arbitrary_supports T {x}).mp hd x (by simp)
    have eq : D = {x} := by
      apply Set.Subset.antisymm hsub
      intro z hz
      simpa [Set.mem_singleton_iff.mp hz] using hxD
    rwa [eq] at hD
  · intro h A B hh
    exact all_singletons_recover T h hh

theorem finite_insertion_closed {X : Type u} :
    ∀ (B : Set X), B ∈ {C : Set X | C.Finite} →
      ∀ x : X, insert x B ∈ {C : Set X | C.Finite} := by
  intro B hB x
  exact Set.Finite.insert x hB

theorem finite_label_recovery_iff {X : Type u} (T : Set (Set X)) :
    (∀ A B, A.Finite → B.Finite → SameHits T A B → A = B) ↔
      ∀ x : X, ∀ B : Set X, B.Finite → x ∉ B →
        ∃ D ∈ T, x ∈ D ∧ ¬ Hit B D := by
  constructor
  · intro h x
    have hd : HitDetermined {C : Set X | C.Finite} T {x} := by
      intro A hA B hB hh
      rw [h A B hA hB hh]
    intro B hB hn
    apply (hit_recovery _ _ _ finite_insertion_closed).mp hd x (by simp) B hB
    rw [hit_singleton]
    exact hn
  · intro h A B hA hB hh
    ext x
    have hd : HitDetermined {C : Set X | C.Finite} T {x} := by
      apply (hit_recovery _ _ _ finite_insertion_closed).mpr
      intro z hz C hC hn
      have e : z = x := Set.mem_singleton_iff.mp hz
      rw [e]
      apply h x C hC
      rwa [hit_singleton] at hn
    simpa only [hit_singleton] using hd A hA B hB hh

section Contexts

variable {I : Type u} {X : I → Type v} {Y : Type w}

theorem finite_coordinate_recovery [Fintype I] [DecidableEq I]
    (r : ∀ i, X i → X i → Prop) (g : (∀ i, X i) → Y)
    (hstep : ∀ (a b : ∀ i, X i) (i : I),
      (∀ j, j ≠ i → a j = b j) →
      r i (a i) (b i) → g a = g b)
    (a b : ∀ i, X i) (h : ∀ i, r i (a i) (b i)) :
    g a = g b := by
  classical
  let cut : Finset I → (∀ i, X i) :=
    fun S i => if i ∈ S then b i else a i
  have hh : ∀ S : Finset I, g a = g (cut S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have eq : cut ∅ = a := by
        funext i
        simp [cut]
      rw [eq]
    | @insert i S hi ih =>
      apply ih.trans
      apply hstep _ _ i
      · intro j hj
        simp [cut, hj]
      · simpa [cut,hi] using h i
  have eq : cut Finset.univ = b := by
    funext i
    simp [cut]
  rw [← eq]
  exact hh Finset.univ

theorem coordinate_criterion [Fintype I] [DecidableEq I]
    (r : ∀ i, X i → X i → Prop)
    (hrefl : ∀ i (a : X i), r i a a)
    (g : (∀ i, X i) → Y) :
    (∀ a b, (∀ i, r i (a i) (b i)) → g a = g b) ↔
    (∀ a b (i : I), (∀ j, j ≠ i → a j = b j) →
      r i (a i) (b i) → g a = g b) := by
  constructor
  · intro h a b i hOther hI
    apply h
    intro j
    by_cases e : j = i
    · subst j
      exact hI
    · rw [hOther j e]
      apply hrefl
  · intro h a b hh
    exact finite_coordinate_recovery r g h a b hh

end Contexts

section Cone

variable {V : Type u} {W : Type v} {Z : Type w}
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]

def NumericDetermined (C : Set V) (A : V →+ W) (b : V →+ Z) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, A x = A y → b x = b y

theorem numeric_annihilator (C : Set V) (A : V →+ W) (b : V →+ Z)
    (hgen : ∀ d : V, ∃ x ∈ C, ∃ y ∈ C, d = x - y) :
    NumericDetermined C A b ↔ ∀ d : V, A d = 0 → b d = 0 := by
  constructor
  · intro h d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := hgen d
    rw [map_sub, sub_eq_zero] at hd ⊢
    exact h x hx y hy hd
  · intro h x _ y _ hxy
    have hd := h (x-y) (by simp [hxy])
    rwa [map_sub,sub_eq_zero] at hd

def ZeroDetermined (C : Set V) (A : V →+ W) (f : V →+ Z) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, A x = A y → (f x = 0 ↔ f y = 0)

def ZeroFace (C : Set V) (f : V →+ Z) : Set V :=
  {x | x ∈ C ∧ f x = 0}

theorem zeroFace_zero (C : Set V) (h0 : (0 : V) ∈ C) (f : V →+ Z) :
    (0 : V) ∈ ZeroFace C f := by
  exact ⟨h0,map_zero f⟩

theorem zeroFace_add (C : Set V) (f : V →+ Z)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    {x y : V} (hx : x ∈ ZeroFace C f) (hy : y ∈ ZeroFace C f) :
    x+y ∈ ZeroFace C f := by
  exact ⟨hadd x hx.1 y hy.1,by simp [hx.2,hy.2]⟩

theorem cone_zero_criterion (C : Set V) (A : V →+ W) (f : V →+ Z)
    (h0 : (0 : V) ∈ C)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C) :
    ZeroDetermined C A f ↔
    ∀ d : V, A d = 0 →
      ∀ c ∈ C, ∀ u ∈ ZeroFace C f, ∀ v ∈ ZeroFace C f,
        d = c+u-v → f d = 0 := by
  constructor
  · intro h d hd c hc u hu v hv he
    have eq : A (c+u) = A v := by
      rw [he,map_sub,sub_eq_zero] at hd
      exact hd
    have hz : f (c+u) = 0 :=
      (h (c+u) (hadd c hc u hu.1) v hv.1 eq).mpr hv.2
    simp [he,hz,hv.2]
  · intro h x hx y hy eq
    have one : ∀ (a b : V), a ∈ C → b ∈ C →
        A a = A b → f b = 0 → f a = 0 := by
      intro a b ha hb hab hfb
      have hd : A (a-b) = 0 := by simp [hab]
      have hz := h (a-b) hd a ha 0 (zeroFace_zero C h0 f)
        b ⟨hb,hfb⟩ (by simp)
      simpa [hfb] using hz
    exact ⟨one y x hy hx eq.symm,one x y hx hy eq⟩

theorem numerical_implies_zero {C : Set V} {A : V →+ W} {f : V →+ Z}
    (h : NumericDetermined C A f) :
    ZeroDetermined C A f := by
  intro x hx y hy e
  rw [h x hx y hy e]

theorem zero_iff_positive (C : Set V) (A : V →+ W) (f : V →+ ℝ)
    (hnonneg : ∀ x ∈ C, 0 ≤ f x) :
    ZeroDetermined C A f ↔
    ∀ x ∈ C, ∀ y ∈ C, A x = A y → (0 < f x ↔ 0 < f y) := by
  have hz : ∀ x ∈ C, (0 < f x ↔ ¬ f x = 0) := by
    intro x hx
    constructor
    · exact fun h e => (ne_of_gt h) e
    · exact fun h => lt_of_le_of_ne (hnonneg x hx) (Ne.symm h)
  constructor
  · intro h x hx y hy he
    rw [hz x hx,hz y hy, h x hx y hy he]
  · intro h x hx y hy he
    simpa [hz x hx,hz y hy] using not_congr (h x hx y hy he)

theorem positivity_kernel_separation (A : V →+ W) (f : V →+ ℝ)
    (C : Set V) (h0 : (0 : V) ∈ C)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hnonneg : ∀ x ∈ C, 0 ≤ f x) :
    (∀ x ∈ C, ∀ y ∈ C, A x = A y → (0 < f x ↔ 0 < f y)) ↔
    ¬ ∃ d : V, A d = 0 ∧ ∃ c ∈ C, 0 < f c ∧
      ∃ u ∈ ZeroFace C f, ∃ v ∈ ZeroFace C f, d = c+u-v := by
  rw [← zero_iff_positive C A f hnonneg,cone_zero_criterion C A f h0 hadd]
  constructor
  · rintro h ⟨d,hd,c,hc,hp,u,hu,v,hv,he⟩
    have hz := h d hd c hc u hu v hv he
    have eq : f d = f c := by simp [he,hu.2,hv.2]
    linarith
  · intro h d hd c hc u hu v hv he
    have eq : f d = f c := by simp [he,hu.2,hv.2]
    by_contra hn
    have hp : 0 < f c := lt_of_le_of_ne (hnonneg c hc) (by
      intro h0'
      apply hn
      rw [eq,← h0'])
    exact h ⟨d,hd,c,hc,hp,u,hu,v,hv,he⟩

end Cone

section Forgetting

theorem independent_payload_obstruction {X : Type u} {A : Type v} {B : Type w}
    (a : X → A) (b : B → ℝ) (x : X) :
    Refines (fun p : X × B => a p.1) (fun p => b p.2) ↔
      ∀ s t : B, b s = b t := by
  constructor
  · intro h s t
    exact h (x,s) (x,t) rfl
  · intro h p q _
    exact h p.2 q.2

theorem unweighted_payload_not_numeric :
    ¬ Refines (fun p : Unit × ℝ => p.1) (fun p => p.2) := by
  intro h
  have bad := h ((),1) ((),2) rfl
  norm_num at bad

theorem arbitrary_coordinate_counterexample :
    let r : ℕ → Bool → Bool → Prop := fun _ _ _ => True
    let g : (ℕ → Bool) → Prop := fun a => {i | a i = true}.Infinite
    (∀ a b (i : ℕ), (∀ j, j ≠ i → a j = b j) →
      r i (a i) (b i) → g a = g b) ∧
    ¬ (∀ a b, (∀ i, r i (a i) (b i)) → g a = g b) := by
  classical
  dsimp
  constructor
  · intro a b i h _
    apply propext
    have hAB : {j | a j = true} ⊆ insert i {j | b j = true} := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      · exact Set.mem_insert_of_mem i (by simpa [h j e] using hj)
    have hBA : {j | b j = true} ⊆ insert i {j | a j = true} := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      · exact Set.mem_insert_of_mem i (by simpa [← h j e] using hj)
    constructor
    · intro hi hn
      exact hi (hn.insert i |>.subset hAB)
    · intro hi hn
      exact hi (hn.insert i |>.subset hBA)
  · intro h
    have bad := h (fun _ => false) (fun _ => true) (fun _ => trivial)
    have ht : ({i : ℕ | (true : Bool) = true}).Infinite := by
      simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    have hf : ¬ ({i : ℕ | (false : Bool) = true}).Infinite := by simp
    apply hf
    rw [bad]
    exact ht

end Forgetting

section StableContext

variable {X : Type u} {A : Type v}

/-- Readout equality after every specified unary mathematical context. -/
def CtxEq (C : Set (X → X)) (a : X → A) (x y : X) : Prop :=
  ∀ c ∈ C, a (c x) = a (c y)

theorem ctx_refl (C : Set (X → X)) (a : X → A) (x : X) :
    CtxEq C a x x := by
  intro c hc
  rfl

theorem ctx_symm (C : Set (X → X)) (a : X → A) {x y : X}
    (h : CtxEq C a x y) : CtxEq C a y x := by
  intro c hc
  exact (h c hc).symm

theorem ctx_trans (C : Set (X → X)) (a : X → A) {x y z : X}
    (h : CtxEq C a x y) (k : CtxEq C a y z) : CtxEq C a x z := by
  intro c hc
  exact (h c hc).trans (k c hc)

theorem ctx_refines (C : Set (X → X)) (a : X → A)
    (hid : id ∈ C) {x y : X} (h : CtxEq C a x y) :
    a x = a y := by
  exact h id hid

theorem ctx_stable (C : Set (X → X)) (a : X → A)
    (hcomp : ∀ c ∈ C, ∀ d ∈ C, c ∘ d ∈ C)
    {x y : X} (h : CtxEq C a x y) (d : X → X) (hd : d ∈ C) :
    CtxEq C a (d x) (d y) := by
  intro c hc
  exact h (c ∘ d) (hcomp c hc d hd)

theorem ctx_greatest (C : Set (X → X)) (a : X → A) (r : X → X → Prop)
    (href : ∀ x y, r x y → a x = a y)
    (hstab : ∀ x y, r x y → ∀ c ∈ C, r (c x) (c y)) :
    ∀ x y, r x y → CtxEq C a x y := by
  intro x y h c hc
  exact href _ _ (hstab _ _ h _ hc)

theorem ctx_factor_joint (C : Set (X → X)) (a : X → A)
    {B : Type w} (b : X → B) :
    CtxEq C (fun x => (a x,b x)) =
      (fun x y => CtxEq C a x y ∧ CtxEq C b x y) := by
  funext x y
  apply propext
  constructor
  · intro h
    exact ⟨fun c hc => congrArg Prod.fst (h c hc),
      fun c hc => congrArg Prod.snd (h c hc)⟩
  · rintro ⟨h,k⟩ c hc
    exact Prod.ext (h c hc) (k c hc)

theorem ctx_monotone (C D : Set (X → X)) (a : X → A)
    (h : C ⊆ D) {x y : X} (k : CtxEq D a x y) :
    CtxEq C a x y := by
  exact fun c hc => k c (h hc)

end StableContext

theorem cofinite_probes_finite_recovery :
    ∀ A B : Set ℕ, A.Finite → B.Finite →
      SameHits {U : Set ℕ | Uᶜ.Finite} A B → A = B := by
  apply (finite_label_recovery_iff _).mpr
  intro x B hB hx
  refine ⟨Bᶜ,by simpa using hB,hx,?_⟩
  rintro ⟨z,hzb,hzc⟩
  exact hzc hzb

theorem cofinite_probes_not_unrestricted :
    ¬ (∀ A B : Set ℕ,
      SameHits {U : Set ℕ | Uᶜ.Finite} A B → A = B) := by
  intro h
  have hs := (arbitrary_label_recovery_iff _).mp h 0
  have hfin : ({(0 : ℕ)}ᶜ : Set ℕ).Finite := hs
  have hu : (Set.univ : Set ℕ) = insert 0 {(0 : ℕ)}ᶜ := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  have hInf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  rw [hu] at hInf
  exact hInf (hfin.insert 0)

section RelationalSections

variable {X : Type u} {Y : Type v}

def JointHit (r : X → Y → Prop) (A : Set X) (B : Set Y) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, r x y

theorem left_section_hit {r : X → Y → Prop} (A : Set X) (y : Y) :
    JointHit r A {y} ↔ Hit A {x | r x y} := by
  constructor
  · rintro ⟨x,hx,z,hz,hr⟩
    exact ⟨x,hx,(Set.mem_singleton_iff.mp hz) ▸ hr⟩
  · rintro ⟨x,hx,hr⟩
    exact ⟨x,hx,y,by simp,hr⟩

theorem right_section_hit {r : X → Y → Prop} (x : X) (B : Set Y) :
    JointHit r {x} B ↔ Hit B {y | r x y} := by
  constructor
  · rintro ⟨z,hz,y,hy,hr⟩
    exact ⟨y,hy,(Set.mem_singleton_iff.mp hz) ▸ hr⟩
  · rintro ⟨y,hy,hr⟩
    exact ⟨x,by simp,y,hy,hr⟩

theorem relational_residual_criterion
    (r : X → Y → Prop) (F : Set (Set X)) (G : Set (Set Y))
    (T : Set (Set X)) (U : Set (Set Y))
    (hF : ∀ x : X, ({x} : Set X) ∈ F)
    (hG : ∀ y : Y, ({y} : Set Y) ∈ G) :
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ G, ∀ D ∈ G,
       SameHits T A B → SameHits U C D →
        (JointHit r A C ↔ JointHit r B D)) ↔
      (∀ y, HitDetermined F T {x | r x y}) ∧
      (∀ x, HitDetermined G U {y | r x y}) := by
  constructor
  · intro h
    constructor
    · intro y A hA B hB hh
      simpa only [left_section_hit] using
        h A hA B hB {y} (hG y) {y} (hG y) hh (hits_refl U {y})
    · intro x C hC D hD hh
      simpa only [right_section_hit] using
        h {x} (hF x) {x} (hF x) C hC D hD (hits_refl T {x}) hh
  · rintro ⟨hleft,hright⟩ A hA B hB C hC D hD hAB hCD
    have left : JointHit r A C ↔ JointHit r B C := by
      constructor
      · rintro ⟨x,hx,y,hy,hr⟩
        obtain ⟨z,hz,hzr⟩ := (hleft y A hA B hB hAB).mp ⟨x,hx,hr⟩
        exact ⟨z,hz,y,hy,hzr⟩
      · rintro ⟨x,hx,y,hy,hr⟩
        obtain ⟨z,hz,hzr⟩ := (hleft y A hA B hB hAB).mpr ⟨x,hx,hr⟩
        exact ⟨z,hz,y,hy,hzr⟩
    have right : JointHit r B C ↔ JointHit r B D := by
      constructor
      · rintro ⟨x,hx,y,hy,hr⟩
        obtain ⟨z,hz,hzr⟩ := (hright x C hC D hD hCD).mp ⟨y,hy,hr⟩
        exact ⟨x,hx,z,hz,hzr⟩
      · rintro ⟨x,hx,y,hy,hr⟩
        obtain ⟨z,hz,hzr⟩ := (hright x C hC D hD hCD).mpr ⟨y,hy,hr⟩
        exact ⟨x,hx,z,hz,hzr⟩
    exact left.trans right

end RelationalSections

section Bilinear

variable {𝕜 : Type u} [Field 𝕜]
variable {V W E V' W' : Type v}
  [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]
  [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup V'] [Module 𝕜 V']
  [AddCommGroup W'] [Module 𝕜 W']

theorem bilinear_generator_criterion
    (A : V →ₗ[𝕜] V') (B : W →ₗ[𝕜] W')
    (L : V →ₗ[𝕜] W →ₗ[𝕜] E)
    (S : Set V) (T : Set W)
    (hS : Submodule.span 𝕜 S = ⊤)
    (hT : Submodule.span 𝕜 T = ⊤) :
    (∀ x x' y y', A x = A x' → B y = B y' → L x y = L x' y') ↔
     (∀ d : V, A d = 0 → ∀ t ∈ T, L d t = 0) ∧
     (∀ d : W, B d = 0 → ∀ s ∈ S, L s d = 0) := by
  constructor
  · intro h
    constructor
    · intro d hd t _
      simpa using h d 0 t t (by simpa using hd) rfl
    · intro d hd s _
      simpa using h s s d 0 rfl (by simpa using hd)
  · rintro ⟨h1,h2⟩ x x' y y' hx hy
    have K1 : T ⊆ LinearMap.ker (L (x-x')) := by
      intro t ht
      exact LinearMap.mem_ker.mpr (h1 _ (by simp [hx]) t ht)
    have K2 : S ⊆ LinearMap.ker (L.flip (y-y')) := by
      intro s hs
      exact LinearMap.mem_ker.mpr (h2 _ (by simp [hy]) s hs)
    have hsub1 := Submodule.span_le.mpr K1
    have hsub2 := Submodule.span_le.mpr K2
    rw [hT] at hsub1
    rw [hS] at hsub2
    have z1 := LinearMap.mem_ker.mp
      (hsub1 (show y ∈ (⊤ : Submodule 𝕜 W) from trivial))
    have z2 := LinearMap.mem_ker.mp
      (hsub2 (show x' ∈ (⊤ : Submodule 𝕜 V) from trivial))
    have eq1 : L x y = L x' y := by
      simpa [map_sub,sub_eq_zero] using z1
    have eq2 : L x' y = L x' y' := by
      simpa [LinearMap.flip_apply,map_sub,sub_eq_zero] using z2
    exact eq1.trans eq2

theorem bilinear_extend_from_generating_carriers
    (A : V →ₗ[𝕜] V') (B : W →ₗ[𝕜] W')
    (L : V →ₗ[𝕜] W →ₗ[𝕜] E)
    (C : Set V) (D : Set W)
    (hC : ∀ d : V, ∃ a ∈ C, ∃ b ∈ C, d = a-b)
    (hD : ∀ d : W, ∃ a ∈ D, ∃ b ∈ D, d = a-b) :
    (∀ x ∈ C, ∀ x' ∈ C, ∀ y ∈ D, ∀ y' ∈ D,
        A x = A x' → B y = B y' → L x y = L x' y') ↔
    (∀ x x' y y', A x = A x' → B y = B y' → L x y = L x' y') := by
  constructor
  · intro h x x' y y' hx hy
    obtain ⟨a,ha,b,hb,hab⟩ := hC (x-x')
    obtain ⟨c,hc,d,hd,hcd⟩ := hD y
    have eab : A a = A b := by
      have z : A (x-x') = 0 := by simp [hx]
      rwa [hab,map_sub,sub_eq_zero] at z
    have ha1 := h a ha b hb c hc c hc eab rfl
    have ha2 := h a ha b hb d hd d hd eab rfl
    have z1 : L (x-x') y = 0 := by simp [hab,hcd,map_sub,ha1,ha2]
    obtain ⟨a',ha',b',hb',hab'⟩ := hC x'
    obtain ⟨c',hc',d',hd',hcd'⟩ := hD (y-y')
    have ecd : B c' = B d' := by
      have z : B (y-y') = 0 := by simp [hy]
      rwa [hcd',map_sub,sub_eq_zero] at z
    have hb1 := h a' ha' a' ha' c' hc' d' hd' rfl ecd
    have hb2 := h b' hb' b' hb' c' hc' d' hd' rfl ecd
    have z2 : L x' (y-y') = 0 := by simp [hab',hcd',map_sub,hb1,hb2]
    have eq1 : L x y = L x' y := by simpa [map_sub,sub_eq_zero] using z1
    have eq2 : L x' y = L x' y' := by simpa [map_sub,sub_eq_zero] using z2
    exact eq1.trans eq2
  · intro h x _ x' _ y _ y' _ hx hy
    exact h x x' y y' hx hy

end Bilinear

section InfiniteCounts

variable {X : Type u}

noncomputable def countReadout (w : X → ENat) (U : Set X) : ENat :=
  open Classical in
  ⨆ (S : Finset X), ∑ x ∈ S, if x ∈ U then w x else 0

theorem count_ge_entry (w : X → ENat) (U : Set X) (x : X)
    (hx : x ∈ U) : w x ≤ countReadout w U := by
  classical
  unfold countReadout
  have h := le_iSup
      (fun S : Finset X => ∑ z ∈ S, if z ∈ U then w z else 0) {x}
  simpa [hx] using h

theorem count_top (w : X → ENat) (U : Set X) (x : X)
    (hx : x ∈ U) (ht : w x = ⊤) : countReadout w U = ⊤ := by
  exact top_unique (ht ▸ count_ge_entry w U x hx)

theorem count_zero (w : X → ENat) (U : Set X)
    (h : ∀ z ∈ U, w z = 0) : countReadout w U = 0 := by
  classical
  apply le_antisymm _ (zero_le _)
  unfold countReadout
  apply iSup_le
  intro S
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z ∈ U
  · simp [hz,h z hz]
  · simp [hz]

theorem count_isolates (w : X → ENat) (U : Set X) (x : X)
    (hx : x ∈ U) (h : ∀ z ∈ U, z ≠ x → w z = 0) :
    countReadout w U = w x := by
  classical
  apply le_antisymm _ (count_ge_entry w U x hx)
  unfold countReadout
  apply iSup_le
  intro S
  by_cases hS : x ∈ S
  · apply le_of_eq
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro z _ hz
      by_cases hu : z ∈ U
      · simp [hu,h z hu hz]
      · simp [hu]
    · exact fun hn => False.elim (hn hS)
  · have hz : (∑ z ∈ S, if z ∈ U then w z else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z hzS
      by_cases hu : z ∈ U
      · have ne : z ≠ x := by
          intro e
          subst z
          exact hS hzS
        simp [hu,h z hu ne]
      · simp [hu]
    rw [hz]
    exact zero_le _

theorem count_singleton (w : X → ENat) (x : X) :
    countReadout w {x} = w x := by
  apply count_isolates
  · simp
  · intro z hz ne
    exact False.elim (ne (Set.mem_singleton_iff.mp hz))

def Active {X : Type u} (w : X → ENat) : Set X := {x | w x ≠ 0}

def SameCounts (T : Set (Set X)) (w v : X → ENat) : Prop :=
  ∀ D ∈ T, countReadout w D = countReadout v D

theorem count_masking_obstruction (T : Set (Set X)) (x : X) (B : Set X)
    (hx : x ∉ B)
    (hmask : ∀ D ∈ T, x ∈ D → Hit B D) :
    ∃ w v : X → ENat, Active w ⊆ B ∧ Active v ⊆ insert x B ∧
      SameCounts T w v ∧ w x ≠ v x := by
  classical
  let w : X → ENat := fun z => if z ∈ B then ⊤ else 0
  let v : X → ENat := fun z => if z = x then 1 else w z
  refine ⟨w,v,?_,?_,?_,?_⟩
  · intro z hz
    by_contra h
    exact hz (by simp [w,h])
  · intro z hz
    by_contra hn
    have ne : z ≠ x := by
      intro e
      subst z
      exact hn (Set.mem_insert x B)
    have nb : z ∉ B := fun hb => hn (Set.mem_insert_of_mem x hb)
    exact hz (by simp [v,w,ne,nb])
  · intro D hD
    by_cases hh : Hit B D
    · obtain ⟨z,hzb,hzd⟩ := hh
      have ht : w z = ⊤ := by simp [w,hzb]
      have ne : z ≠ x := fun e => hx (e ▸ hzb)
      have ht' : v z = ⊤ := by simp [v,ne,ht]
      rw [count_top w D z hzd ht,count_top v D z hzd ht']
    · have hnx : x ∉ D := fun hxd => hh (hmask D hD hxd)
      have zw : ∀ z ∈ D, w z = 0 := by
        intro z hz
        have nb : z ∉ B := fun hb => hh ⟨z,hb,hz⟩
        simp [w,nb]
      have zv : ∀ z ∈ D, v z = 0 := by
        intro z hz
        have ne : z ≠ x := fun e => hnx (e ▸ hz)
        simp [v,ne,zw z hz]
      rw [count_zero w D zw,count_zero v D zv]
  · simp [w,v,hx]

theorem count_finite_support_recovery_iff (T : Set (Set X)) :
    (∀ w v : X → ENat, (Active w).Finite → (Active v).Finite →
      SameCounts T w v → w = v) ↔
    (∀ x : X, ∀ B : Set X, B.Finite → x ∉ B →
      ∃ D ∈ T, x ∈ D ∧ ¬ Hit B D) := by
  classical
  constructor
  · intro h x B hB hx
    by_contra hn
    have hm : ∀ D ∈ T, x ∈ D → Hit B D := by
      intro D hD hxD
      by_contra hh
      exact hn ⟨D,hD,hxD,hh⟩
    obtain ⟨w,v,hw,hv,he,hn⟩ := count_masking_obstruction T x B hx hm
    exact hn (congrFun (h w v (hB.subset hw) ((hB.insert x).subset hv) he) x)
  · intro h w v hw hv hh
    funext x
    let B := (Active w ∪ Active v) \ {x}
    have hf : B.Finite := (hw.union hv).subset Set.diff_subset
    have hx : x ∉ B := by simp [B]
    obtain ⟨D,hD,hxd,havoid⟩ := h x B hf hx
    have zeroW : ∀ z ∈ D, z ≠ x → w z = 0 := by
      intro z hz ne
      by_contra hn
      have hb : z ∈ B := ⟨Or.inl hn,ne⟩
      exact havoid ⟨z,hb,hz⟩
    have zeroV : ∀ z ∈ D, z ≠ x → v z = 0 := by
      intro z hz ne
      by_contra hn
      have hb : z ∈ B := ⟨Or.inr hn,ne⟩
      exact havoid ⟨z,hb,hz⟩
    have e := hh D hD
    rwa [count_isolates w D x hxd zeroW,
      count_isolates v D x hxd zeroV] at e

theorem count_arbitrary_support_recovery_iff (T : Set (Set X)) :
    (∀ w v : X → ENat, SameCounts T w v → w = v) ↔
    (∀ x : X, ({x} : Set X) ∈ T) := by
  classical
  constructor
  · intro h x
    by_contra hn
    have hmask : ∀ D ∈ T, x ∈ D → Hit ({x}ᶜ : Set X) D := by
      intro D hD hx
      by_contra no
      apply hn
      have e : D = {x} := by
        ext z
        constructor
        · intro hz
          by_contra hm
          exact no ⟨z,hm,hz⟩
        · intro hz
          simpa [Set.mem_singleton_iff.mp hz] using hx
      rwa [e] at hD
    obtain ⟨w,v,_,_,he,hneq⟩ := count_masking_obstruction T x {x}ᶜ (by simp) hmask
    exact hneq (congrFun (h w v he) x)
  · intro h w v hh
    funext x
    have e := hh {x} (h x)
    rwa [count_singleton w x,count_singleton v x] at e

end InfiniteCounts

end ComparisonGrades
