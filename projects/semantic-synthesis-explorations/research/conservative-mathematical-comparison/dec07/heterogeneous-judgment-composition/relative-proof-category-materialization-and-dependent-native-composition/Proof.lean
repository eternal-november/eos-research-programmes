import Mathlib
set_option autoImplicit false
namespace ProofRelevantNative

section Generated
variable {M W : Type*} [Monoid M]
variable (Law : M → W → W → Prop)

inductive Eqv : M × W → M × W → Prop
  | step (g m : M) (w v : W) : Law m w v →
      Eqv (g*m,w) (g,v)
  | refl (x : M × W) : Eqv x x
  | symm {x y : M × W} : Eqv x y → Eqv y x
  | trans {x y z : M × W} : Eqv x y → Eqv y z → Eqv x z

def freeSetoid : Setoid (M × W) where
  r := Eqv Law
  iseqv := ⟨Eqv.refl,Eqv.symm,Eqv.trans⟩

def mulWord (m : M) (x : M × W) : M × W := (m*x.1,x.2)

theorem mul_word_one (x : M × W) : mulWord 1 x = x := by
  rcases x with ⟨m,w⟩
  simp [mulWord]
theorem mul_word_mul (a b : M) (x : M × W) :
    mulWord (a*b) x = mulWord a (mulWord b x) := by
  rcases x with ⟨m,w⟩
  simp [mulWord,mul_assoc]

theorem eqv_mul (m : M) {x y : M × W} (h : Eqv Law x y) :
    Eqv Law (mulWord m x) (mulWord m y) := by
  induction h with
  | step g a w v h =>
    simpa [mulWord,mul_assoc] using (Eqv.step (Law:=Law) (m*g) a w v h)
  | refl x => exact Eqv.refl _
  | symm _ ih => exact Eqv.symm ih
  | trans _ _ ih1 ih2 => exact Eqv.trans ih1 ih2

abbrev Completion := Quotient (freeSetoid Law)
def gen (w : W) : Completion Law := Quotient.mk (freeSetoid Law) (1,w)
def act (m : M) : Completion Law → Completion Law :=
  Quotient.map (mulWord m) (fun _ _ h => eqv_mul Law m h)

theorem act_mk (m : M) (x : M × W) :
    act Law m (Quotient.mk (freeSetoid Law) x) =
    Quotient.mk (freeSetoid Law) (mulWord m x) := rfl

theorem act_one (x : Completion Law) : act Law 1 x = x := by
  refine Quotient.inductionOn x ?_
  intro y
  rw [act_mk,mul_word_one]
theorem act_mul (a b : M) (x : Completion Law) :
    act Law (a*b) x = act Law a (act Law b x) := by
  refine Quotient.inductionOn x ?_
  intro y
  simp only [act_mk,mul_word_mul]

theorem act_gen (m : M) (w : W) :
    act Law m (gen Law w) = Quotient.mk (freeSetoid Law) (m,w) := by
  simp [gen,act_mk,mulWord]

theorem generator_law {m : M} {w v : W} (h : Law m w v) :
    act Law m (gen Law w) = gen Law v := by
  rw [act_gen]
  apply Quotient.sound
  simpa [gen] using (Eqv.step (Law:=Law) 1 m w v h)

theorem generator_eq_iff (w v : W) :
    gen Law w = gen Law v ↔ Eqv Law (1,w) (1,v) :=
  ⟨fun h => @Quotient.exact (M×W) (freeSetoid Law) _ _ h,
   fun h => @Quotient.sound (M×W) (freeSetoid Law) _ _ h⟩

theorem every_element_generated (x : Completion Law) :
    ∃ m : M, ∃ w : W, x = act Law m (gen Law w) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨m,w⟩
  exact ⟨m,w,(act_gen Law m w).symm⟩

variable {X : Type*}
def IsAction (a : M → X → X) : Prop :=
  (∀ x, a 1 x = x) ∧ (∀ m n x, a (m*n) x = a m (a n x))
def Realizes (a : M → X → X) (j : W → X) : Prop :=
  ∀ m w v, Law m w v → a m (j w) = j v

theorem eqv_evaluate (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) {x y : M×W}
    (h : Eqv Law x y) : a x.1 (j x.2) = a y.1 (j y.2) := by
  induction h with
  | step g m w v hh =>
    change a (g*m) (j w) = a g (j v)
    rw [ha.2,hj m w v hh]
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def evaluate (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) : Completion Law → X :=
  Quotient.lift (fun x : M×W => a x.1 (j x.2))
    (fun _ _ h => eqv_evaluate Law a j ha hj h)

theorem eval_gen (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) (w : W) :
    evaluate Law a j ha hj (gen Law w) = j w := ha.1 _

theorem eval_act (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) (m : M) (x : Completion Law) :
    evaluate Law a j ha hj (act Law m x) =
      a m (evaluate Law a j ha hj x) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨n,w⟩
  exact ha.2 m n (j w)

theorem eval_unique (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) (h : Completion Law → X)
    (hgen : ∀ w, h (gen Law w) = j w)
    (hact : ∀ m x, h (act Law m x) = a m (h x)) :
    h = evaluate Law a j ha hj := by
  funext x
  obtain ⟨m,w,rfl⟩ := every_element_generated Law x
  rw [hact,hgen,eval_act,eval_gen]

theorem collision_forced (a : M → X → X) (j : W → X)
    (ha : IsAction a) (hj : Realizes Law a j) {w v : W}
    (h : gen Law w = gen Law v) : j w = j v := by
  have hh := congrArg (evaluate Law a j ha hj) h
  simpa only [eval_gen] using hh

def StableRetraction (r : Completion Law → W) : Prop :=
  (∀ w, r (gen Law w) = w) ∧
  (∀ m x, r (act Law m x) = r (act Law m (gen Law (r x))))

def installedAction (r : Completion Law → W) (m : M) (w : W) : W :=
  r (act Law m (gen Law w))

theorem installed_one (r : Completion Law → W) (hr : StableRetraction Law r)
    (w : W) : installedAction Law r 1 w = w := by
  rw [installedAction,act_one,hr.1]

theorem installed_mul (r : Completion Law → W) (hr : StableRetraction Law r)
    (m n : M) (w : W) :
    installedAction Law r (m*n) w =
      installedAction Law r m (installedAction Law r n w) := by
  unfold installedAction
  rw [act_mul]
  exact hr.2 _ _

theorem installed_law (r : Completion Law → W) (hr : StableRetraction Law r)
    {m : M} {w v : W} (h : Law m w v) :
    installedAction Law r m w = v := by
  rw [installedAction,generator_law Law h,hr.1]

theorem actual_iff_stable_retraction :
    (∃ a : M → W → W, IsAction a ∧ Realizes Law a id) ↔
      ∃ r : Completion Law → W, StableRetraction Law r := by
  constructor
  · rintro ⟨a,ha,hj⟩
    refine ⟨evaluate Law a id ha hj,?_⟩
    constructor
    · exact fun w => eval_gen Law a id ha hj w
    · intro m x
      rw [eval_act,eval_act,eval_gen]
      rfl
  · rintro ⟨r,hr⟩
    exact ⟨installedAction Law r,
      ⟨installed_one Law r hr,installed_mul Law r hr⟩,
      fun m w v h => installed_law Law r hr h⟩

theorem retraction_implies_injective (r : Completion Law → W)
    (hr : StableRetraction Law r) : Function.Injective (gen Law) := by
  intro w v h
  simpa only [hr.1] using congrArg r h

section Marks
variable {K : Type*}
variable (mark : W → K)
variable (hmark : ∀ m w v, Law m w v → mark w = mark v)
include hmark in
theorem eqv_mark {x y : M×W} (h : Eqv Law x y) : mark x.2 = mark y.2 := by
  induction h with
  | step g m w v hh => exact hmark m w v hh
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def completionMark : Completion Law → K :=
  Quotient.lift (fun x : M×W => mark x.2) (fun _ _ h => eqv_mark Law mark hmark h)
theorem completion_mark_gen (w : W) :
    completionMark Law mark hmark (gen Law w) = mark w := rfl
theorem completion_mark_act (m : M) (x : Completion Law) :
    completionMark Law mark hmark (act Law m x) = completionMark Law mark hmark x := by
  refine Quotient.inductionOn x ?_
  intro y
  rfl

theorem installed_mark (r : Completion Law → W)
    (hr : ∀ x, mark (r x) = completionMark Law mark hmark x) (m : M) (w : W) :
    mark (installedAction Law r m w) = mark w := by
  rw [installedAction,hr,completion_mark_act,completion_mark_gen]
end Marks
end Generated

section SingleLaw
variable {M : Type*} [Monoid M]
def singleLaw (g : M) (m : M) (w v : Bool) : Prop :=
  m = g ∧ w = false ∧ v = true

def singleMark (g : M) (w : Bool) : M := if w then g else 1

theorem regular_action : IsAction (fun m n : M => m*n) :=
  ⟨one_mul,fun m n x => mul_assoc m n x⟩

theorem single_realization (g : M) :
    Realizes (singleLaw g) (fun m n : M => m*n) (singleMark g) := by
  intro m w v h
  obtain ⟨rfl,rfl,rfl⟩ := h
  simp [singleMark]

theorem single_collision_iff (g : M) :
    gen (singleLaw g) false = gen (singleLaw g) true ↔ g = 1 := by
  constructor
  · intro h
    have hh := collision_forced (singleLaw g) _ (singleMark g)
      regular_action (single_realization g) h
    simpa [singleMark] using hh.symm
  · intro h
    have hh : singleLaw g (1:M) false true := ⟨h.symm,rfl,rfl⟩
    simpa only [act_one] using generator_law (singleLaw g) hh
end SingleLaw

section InfiniteActual
theorem shift_not_surj (f : ℕ → ℕ) (h : ∀ n, f n = n+1) :
    ¬ Function.Surjective f := by
  intro hs
  obtain ⟨n,hn⟩ := hs 0
  rw [h] at hn
  omega

def cyclic (k n : ℕ) : ℕ :=
  if n < k then n+1 else if n=k then 0 else n
def anticyclic (k n : ℕ) : ℕ :=
  if n=0 then k else if n≤k then n-1 else n

theorem cyclic_lower (k n : ℕ) (h : n < k) : cyclic k n = n+1 := by
  simp [cyclic,h]

theorem cyclic_left_inverse (k : ℕ) :
    Function.LeftInverse (anticyclic k) (cyclic k) := by
  intro n
  unfold cyclic
  split
  · rename_i h
    unfold anticyclic
    split
    · omega
    · split <;> omega
  · rename_i h
    split
    · simp [anticyclic]
      omega
    · unfold anticyclic
      split
      · omega
      · split <;> omega

theorem cyclic_right_inverse (k : ℕ) :
    Function.RightInverse (anticyclic k) (cyclic k) := by
  intro n
  unfold anticyclic
  split
  · rename_i h
    simp [h,cyclic]
  · rename_i h
    split
    · rename_i hh
      have hlt : n-1 < k := by omega
      rw [cyclic_lower _ _ hlt]
      omega
    · unfold cyclic
      split
      · omega
      · split <;> omega

theorem cyclic_bijective (k : ℕ) : Function.Bijective (cyclic k) :=
  ⟨(cyclic_left_inverse k).injective,(cyclic_right_inverse k).surjective⟩

theorem finite_shift_extension (S : Finset ℕ) :
    ∃ f : ℕ → ℕ, Function.Bijective f ∧ ∀ n ∈ S, f n = n+1 := by
  refine ⟨cyclic ((S.sup id)+1),cyclic_bijective _,?_⟩
  intro n hn
  apply cyclic_lower
  have hh : n ≤ S.sup id := Finset.le_sup (f := id) hn
  omega
end InfiniteActual

section TwoSidedMonoid
variable {M E F : Type*} [Monoid M] [Monoid E] [Monoid F]

structure LeftNative where
  run : M → E → E
  oid : ∀ x, run 1 x = x
  om : ∀ g h x, run (g*h) x = run g (run h x)
  mid : ∀ g, run g 1 = 1
  mm : ∀ g x y, run g (x*y) = run g x * run g y
structure RightNative where
  run : M → F → F
  oid : ∀ x, run 1 x = x
  om : ∀ g h x, run (g*h) x = run h (run g x)
  mid : ∀ g, run g 1 = 1
  mm : ∀ g x y, run g (x*y) = run g x * run g y

variable (L : LeftNative (M:=M) (E:=E)) (R : RightNative (M:=M) (F:=F))
def Arrow := M × E × F
def combine (x y : Arrow (M:=M) (E:=E) (F:=F)) : Arrow (M:=M) (E:=E) (F:=F) :=
  (y.1*x.1, y.2.1*L.run y.1 x.2.1, R.run x.1 y.2.2*x.2.2)
def vert (e : E) (f : F) : Arrow (M:=M) (E:=E) (F:=F) := (1,e,f)
def transport (m : M) : Arrow (M:=M) (E:=E) (F:=F) := (m,1,1)

theorem combine_assoc (x y z : Arrow (M:=M) (E:=E) (F:=F)) :
    combine L R (combine L R x y) z = combine L R x (combine L R y z) := by
  rcases x with ⟨g,a,b⟩
  rcases y with ⟨h,c,d⟩
  rcases z with ⟨k,e,f⟩
  simp only [combine,L.om,L.mm,R.om,R.mm,mul_assoc]

theorem combine_left_unit (x : Arrow (M:=M) (E:=E) (F:=F)) :
    combine L R (vert 1 1) x = x := by
  rcases x with ⟨g,a,b⟩
  simp [combine,vert,L.mid,R.oid]
theorem combine_right_unit (x : Arrow (M:=M) (E:=E) (F:=F)) :
    combine L R x (vert 1 1) = x := by
  rcases x with ⟨g,a,b⟩
  simp [combine,vert,L.oid,R.mid]
theorem combine_vertical (a c : E) (b d : F) :
    combine L R (vert a b) (vert c d) = vert (c*a) (d*b) := by
  simp [combine,vert,L.oid,R.oid]
theorem combine_transport (g h : M) :
    combine L R (transport g) (transport h) = transport (h*g) := by
  simp [combine,transport,L.mid,R.mid]

omit [Monoid E] [Monoid F] in
theorem vertical_injective (a c : E) (b d : F)
    (h : vert (M:=M) a b = vert c d) : a = c ∧ b = d := by
  exact ⟨congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2) h⟩

theorem arrow_factor (g : M) (a : E) (b : F) :
    combine L R (combine L R (vert 1 b) (transport g)) (vert a 1) =
      (g,a,b) := by
  simp [combine,vert,transport,L.mid,R.mid]

theorem left_balancing (g : M) (a : E) :
    combine L R (vert a 1) (transport g) =
    combine L R (transport g) (vert (L.run g a) 1) := by
  simp [combine,vert,transport,L.mid,R.mid]
theorem right_balancing (g : M) (b : F) :
    combine L R (transport g) (vert 1 b) =
    combine L R (vert 1 (R.run g b)) (transport g) := by
  simp [combine,vert,transport,L.mid,R.mid]

variable {N : Type*} [Monoid N]
variable (q : Arrow (M:=M) (E:=E) (F:=F) → N)
variable (qcomp : ∀ x y, q (combine L R x y) = q y * q x)
variable (qkill : ∀ g, q (transport g) = 1)

include qcomp qkill in
theorem killing_left_action (g : M) (a : E) :
    q (vert a 1) = q (vert (L.run g a) 1) := by
  have h := congrArg q (left_balancing L R g a)
  simp only [qcomp,qkill,one_mul,mul_one] at h
  exact h

include qcomp qkill in
theorem killing_right_action (g : M) (b : F) :
    q (vert 1 b) = q (vert 1 (R.run g b)) := by
  have h := congrArg q (right_balancing L R g b)
  simp only [qcomp,qkill,one_mul,mul_one] at h
  exact h

include qcomp qkill in
theorem killing_retains_left_only_if_trivial
    (hinj : Function.Injective (fun a : E => q (vert a 1))) (g : M) (a : E) :
    L.run g a = a :=
  (hinj (killing_left_action L R q qcomp qkill g a)).symm

include qcomp qkill in
theorem killing_retains_right_only_if_trivial
    (hinj : Function.Injective (fun b : F => q (vert 1 b))) (g : M) (b : F) :
    R.run g b = b :=
  (hinj (killing_right_action L R q qcomp qkill g b)).symm

include qcomp qkill in
theorem killed_arrow_image (g : M) (a : E) (b : F) :
    q (g,a,b) = q (vert a 1) * q (vert 1 b) := by
  rw [←arrow_factor L R g a b, qcomp, qcomp,qkill,one_mul]

end TwoSidedMonoid

section FreeAt
variable {G X : Type*} [Group G]
variable (a : G → X → X) (ha : IsAction a)

def FreeAt (x : X) : Prop := ∀ g : G, a g x = x → g = 1

include ha in
theorem action_injective (g : G) : Function.Injective (a g) := by
  intro x y h
  have hh := congrArg (a g⁻¹) h
  simpa only [←ha.2, inv_mul_cancel,ha.1] using hh

include ha in
theorem action_surjective (g : G) : Function.Surjective (a g) := by
  intro x
  refine ⟨a g⁻¹ x,?_⟩
  rw [←ha.2,mul_inv_cancel,ha.1]

include ha in
theorem orbit_arrow_unique {x y : X} (hx : FreeAt a x)
    (g h : G) (hg : a g x = y) (hh : a h x = y) : g = h := by
  have he : a (h⁻¹*g) x = x := by
    rw [ha.2,hg,←hh,←ha.2,inv_mul_cancel,ha.1]
  have heq := hx (h⁻¹*g) he
  calc
    g = h * (h⁻¹*g) := by simp [←mul_assoc]
    _ = h := by simp [heq]

include ha in
theorem free_at_transport {x : X} (hx : FreeAt a x) (g : G) :
    FreeAt a (a g x) := by
  intro h hh
  have he : a (g⁻¹*h*g) x = x := by
    rw [ha.2,ha.2,hh,←ha.2,inv_mul_cancel,ha.1]
  have h1 := hx _ he
  have h2 := congrArg (fun k : G => g*k*g⁻¹) h1
  simpa [mul_assoc,←mul_assoc g] using h2

end FreeAt

section Retracts
variable {X : Type*}
def Fixed (f : X → X) : Set X := {x | f x = x}
def IdempotentMap (f : X → X) : Prop := ∀ x, f (f x) = f x

theorem fixed_range (f : X → X) (hf : IdempotentMap f) :
    Fixed f = Set.range f := by
  ext x
  constructor
  · intro h
    exact ⟨x,h⟩
  · rintro ⟨y,rfl⟩
    exact hf y

theorem fixed_comp_inter (f g : X → X) (hf : IdempotentMap f)
    (hg : IdempotentMap g) (hc : ∀ x, f (g x) = g (f x)) :
    Fixed (f ∘ g) = Fixed f ∩ Fixed g := by
  ext x
  constructor
  · intro h
    change f (g x) = x at h
    constructor
    · change f x = x
      calc
        f x = f (f (g x)) := congrArg f h.symm
        _ = f (g x) := hf _
        _ = x := h
    · change g x = x
      calc
        g x = g (f (g x)) := congrArg g h.symm
        _ = f (g (g x)) := (hc _).symm
        _ = f (g x) := congrArg f (hg _)
        _ = x := h
  · rintro ⟨h1,h2⟩
    change f x = x at h1
    change g x = x at h2
    change f (g x) = x
    rw [h2,h1]

theorem retract_idempotent {Y : Type*} (i : Y → X) (r : X → Y)
    (h : Function.LeftInverse r i) : IdempotentMap (i ∘ r) := by
  intro x
  change i (r (i (r x))) = i (r x)
  rw [h]
theorem fixed_retract (i : X → X) (h : IdempotentMap i) (x : X) :
    i x ∈ Fixed i := h x

theorem simultaneous_image_inter {Y Z : Type*}
    (i : Y → X) (r : X → Y) (j : Z → X) (s : X → Z)
    (hi : Function.LeftInverse r i) (hj : Function.LeftInverse s j)
    (hc : ∀ x, (i∘r) ((j∘s) x) = (j∘s) ((i∘r) x)) :
    Set.range ((i∘r)∘(j∘s)) = Set.range i ∩ Set.range j := by
  have h1 : IdempotentMap (i∘r) := retract_idempotent i r hi
  have h2 : IdempotentMap (j∘s) := retract_idempotent j s hj
  have hh : IdempotentMap ((i∘r)∘(j∘s)) := by
    intro x
    change i (r (j (s (i (r (j (s x))))))) = i (r (j (s x)))
    have hh' := hc (j (s x))
    change i (r (j (s (j (s x))))) = j (s (i (r (j (s x))))) at hh'
    rw [hj] at hh'
    rw [←hh',hi]
  rw [←fixed_range _ hh, fixed_comp_inter _ _ h1 h2 hc,
    fixed_range _ h1,fixed_range _ h2]
  congr 1
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨r y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨i y,by simp [hi y]⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨s y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨j y,by simp [hj y]⟩

theorem union_card_bound {X : Type*} [DecidableEq X] [Fintype X]
    (A B : Finset X) : A.card + B.card ≤ Fintype.card X + (A∩B).card := by
  have hh := Finset.card_union_add_card_inter A B
  have hle := Finset.card_le_univ (A∪B)
  omega
theorem triple_min_bound {X : Type*} [DecidableEq X] [Fintype X]
    (A B : Finset X) (ha : A.card = 2) (hb : B.card = 2)
    (hi : (A∩B).card = 1) : 3 ≤ Fintype.card X := by
  have hh := union_card_bound A B
  omega
end Retracts
end ProofRelevantNative
