import Mathlib
open CategoryTheory
namespace ConservativeAmalgam
universe u v w u'
variable {V : Type u} {H : V → V → Type v} {R : V → V → Prop}

structure Local (H : V → V → Type v) (R : V → V → Prop) where
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  support : ∀ {x y}, H x y → R x y
  id : ∀ x, H x x
  comp : ∀ {x y z}, H x y → H y z → R x z → H x z

inductive Word (H : V → V → Type v) : V → V → Type (max u v)
| nil (x : V) : Word H x x
| cons {x y z : V} (f : H x y) (p : Word H y z) : Word H x z
namespace Word
def one {x y : V} (f : H x y) : Word H x y := .cons f (.nil y)
def length {x y : V} : Word H x y → Nat
| .nil _ => 0
| .cons _ p => p.length + 1
def append {x y z : V} : Word H x y → Word H y z → Word H x z
| .nil _, q => q
| .cons f p, q => .cons f (p.append q)
theorem nil_append {x y : V} (p : Word H x y) : (Word.nil x).append p = p := rfl
theorem append_nil {x y : V} (p : Word H x y) : p.append (.nil y) = p := by
  induction p with
  | nil => rfl
  | cons f p ih => exact congrArg (Word.cons f) ih
theorem append_assoc {a b c d : V} (p : Word H a b) (q : Word H b c)
    (r : Word H c d) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons f p ih => exact congrArg (Word.cons f) (ih q)
theorem length_append {x y z : V} (p : Word H x y) (q : Word H y z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append,length]
  | cons f p ih => simp only [append,length,ih]; omega

def vertex {x y : V} : Word H x y → Nat → V
| .nil x, _ => x
| .cons (x := x) _ _, 0 => x
| .cons _ p, n+1 => p.vertex n
theorem vertex_zero {x y : V} (p : Word H x y) : p.vertex 0 = x := by
  cases p <;> rfl
theorem vertex_end {x y : V} (p : Word H x y) : p.vertex p.length = y := by
  induction p with
  | nil => rfl
  | cons f p ih => exact ih
theorem vertex_adjacent (L : Local H R) {x y : V} (p : Word H x y)
    (i : Nat) (hi : i < p.length) : R (p.vertex i) (p.vertex (i+1)) := by
  induction p generalizing i with
  | nil => simp [length] at hi
  | cons f p ih =>
    cases i with
    | zero =>
      simpa only [vertex,vertex_zero] using (L.support f)
    | succ i =>
      change R (p.vertex i) (p.vertex (i+1))
      exact ih i (by simp [length] at hi; omega)
end Word

def ChordlessForbidden (R : V → V → Prop) : Prop :=
  ∀ (n : Nat) (v : Nat → V), 3 ≤ n →
  (∀ i < n, R (v i) (v (i+1))) → R (v 0) (v n) →
  (∀ i j, i+2 ≤ j → j ≤ n → j-i < n → ¬ R (v i) (v j)) → False

theorem ear_of_chordlessForbidden (h : ChordlessForbidden R)
    (v : Nat → V) (n : Nat) (hn : 2 ≤ n)
    (path : ∀ i < n, R (v i) (v (i+1))) (hend : R (v 0) (v n)) :
    ∃ i, i+2 ≤ n ∧ R (v i) (v (i+2)) := by
  classical
  let P : Nat → Prop := fun d => 2 ≤ d ∧ ∃ i, i+d ≤ n ∧ R (v i) (v (i+d))
  have hP : ∃ d, P d := ⟨n,hn,0,by omega,by simpa using hend⟩
  let d := Nat.find hP
  have hd : P d := Nat.find_spec hP
  obtain ⟨hd2,i,hi,hr⟩ := hd
  by_cases h2 : d = 2
  · exact ⟨i,by omega,by simpa [h2] using hr⟩
  · exfalso
    apply h d (fun j => v (i+j)) (by omega)
    · intro j hj
      simpa [Nat.add_assoc] using path (i+j) (by omega)
    · simpa using hr
    · intro a b hab hb hbd hedge
      have hsmall : P (b-a) := ⟨by omega,i+a,by omega,by
        have heq : i+a+(b-a) = i+b := by omega
        simpa [heq] using hedge⟩
      exact (Nat.find_min' hP hsmall).not_gt hbd

inductive Reduction (L : Local H R) : {x y : V} → Word H x y → Word H x y → Prop
| head {x y z t : V} (f : H x y) (g : H y z) (q : Word H z t) (h : R x z) :
    Reduction L (.cons f (.cons g q)) (.cons (L.comp f g h) q)
| under {x y z : V} (f : H x y) {p q : Word H y z} :
    Reduction L p q → Reduction L (.cons f p) (.cons f q)

theorem reduction_length (L : Local H R) {x y : V} {p q : Word H x y}
    (h : Reduction L p q) : q.length + 1 = p.length := by
  induction h with
  | head => rfl
  | under f h ih => simp only [Word.length]; omega

theorem reduction_of_vertex_ear (L : Local H R) {x y : V} (p : Word H x y)
    (i : Nat) (hi : i+2 ≤ p.length) (h : R (p.vertex i) (p.vertex (i+2))) :
    ∃ q, Reduction L p q := by
  induction p generalizing i with
  | nil x => simp [Word.length] at hi
  | @cons a b c f p ih =>
    cases i with
    | zero =>
      cases p with
      | nil b => simp [Word.length] at hi
      | @cons b t c g q =>
        have ht : R a t := by
          change R a (q.vertex 0) at h
          rwa [Word.vertex_zero] at h
        exact ⟨_,Reduction.head f g q ht⟩
    | succ i =>
      have hv : R (p.vertex i) (p.vertex (i+2)) := h
      obtain ⟨q,hq⟩ := ih i (by simp [Word.length] at hi; omega) hv
      exact ⟨_,Reduction.under f hq⟩

theorem chordal_reduction (L : Local H R) (h : ChordlessForbidden R)
    {x y : V} (p : Word H x y) (hn : 2 ≤ p.length) (hr : R x y) :
    ∃ q, Reduction L p q := by
  have he : R (p.vertex 0) (p.vertex p.length) := by simpa only [Word.vertex_zero,Word.vertex_end]
  obtain ⟨i,hi,he⟩ := ear_of_chordlessForbidden h p.vertex p.length hn
    (fun i hi => Word.vertex_adjacent L p i hi) he
  exact reduction_of_vertex_ear L p i hi he

def Extra (H : V → V → Type v) := ∀ {x y : V}, Word H x y → Word H x y → Prop

inductive Congr (L : Local H R) (E : Extra H) :
    {x y : V} → Word H x y → Word H x y → Prop
| refl {x y : V} (p : Word H x y) : Congr L E p p
| symm {x y : V} {p q : Word H x y} : Congr L E p q → Congr L E q p
| trans {x y : V} {p q r : Word H x y} :
    Congr L E p q → Congr L E q r → Congr L E p r
| identity (x : V) : Congr L E (.nil x) (Word.one (L.id x))
| compose {x y z : V} (f : H x y) (g : H y z) (h : R x z) :
    Congr L E ((Word.one f).append (Word.one g)) (Word.one (L.comp f g h))
| context {x y z : V} {p p' : Word H x y} {q q' : Word H y z} :
    Congr L E p p' → Congr L E q q' → Congr L E (p.append q) (p'.append q')
| extra {x y : V} {p q : Word H x y} : E p q → Congr L E p q

theorem congr_cons (L : Local H R) (E : Extra H) {x y z : V} (f : H x y)
    {p q : Word H y z} (h : Congr L E p q) : Congr L E (.cons f p) (.cons f q) :=
  Congr.context (Congr.refl (Word.one f)) h

theorem reduction_congr (L : Local H R) (E : Extra H) {x y : V} {p q : Word H x y}
    (h : Reduction L p q) : Congr L E p q := by
  induction h with
  | head f g q h =>
     exact Congr.context (Congr.compose f g h) (Congr.refl q)
  | under f h ih => exact congr_cons L E f ih

theorem normalize (L : Local H R) (E : Extra H) (h : ChordlessForbidden R)
    {x y : V} (p : Word H x y) (hr : R x y) :
    ∃ f : H x y, Congr L E p (Word.one f) := by
  let P := fun n => ∀ {a b : V} (p : Word H a b), p.length = n → R a b →
    ∃ f : H a b, Congr L E p (Word.one f)
  have aux : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b p hp hab
      cases p with
      | nil a => exact ⟨L.id a,Congr.identity a⟩
      | @cons a c b f q =>
        cases q with
        | nil c => exact ⟨f,Congr.refl _⟩
        | cons g t =>
          let p := Word.cons f (Word.cons g t)
          have hlen : p.length = n := hp
          have h2 : 2 ≤ p.length := by simp [p,Word.length]
          obtain ⟨q,hq⟩ := chordal_reduction L h p h2 hab
          have hlt : q.length < n := by have hh := reduction_length L hq; omega
          obtain ⟨f,hf⟩ := ih q.length hlt q rfl hab
          exact ⟨f,Congr.trans (reduction_congr L E hq) hf⟩
  exact aux p.length p rfl hr

def PathSetoid (L : Local H R) (E : Extra H) (x y : V) : Setoid (Word H x y) where
  r := Congr L E
  iseqv := ⟨Congr.refl,Congr.symm,Congr.trans⟩
def HomQ (L : Local H R) (E : Extra H) (x y : V) := Quotient (PathSetoid L E x y)
def qword (L : Local H R) (E : Extra H) {x y : V} (p : Word H x y) : HomQ L E x y :=
  Quotient.mk _ p
def qold (L : Local H R) (E : Extra H) {x y : V} (f : H x y) : HomQ L E x y :=
  qword L E (Word.one f)

theorem qword_congr (L : Local H R) (E : Extra H) {x y : V} {p q : Word H x y}
    (h : Congr L E p q) : qword L E p = qword L E q := Quotient.sound h
theorem qword_eq_iff (L : Local H R) (E : Extra H) {x y : V} (p q : Word H x y) :
    qword L E p = qword L E q ↔ Congr L E p q := by
  constructor
  · intro h
    exact Quotient.exact h
  · exact qword_congr L E

theorem chordal_full (L : Local H R) (E : Extra H) (h : ChordlessForbidden R)
    {x y : V} (hr : R x y) : Function.Surjective (qold L E (x:=x) (y:=y)) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  obtain ⟨f,hf⟩ := normalize L E h p hr
  exact ⟨f,qword_congr L E hf.symm⟩

def FaithfulLocal (L : Local H R) (E : Extra H) : Prop :=
  ∀ x y, Function.Injective (qold L E (x:=x) (y:=y))

theorem faithful_iff_no_collapse (L : Local H R) (E : Extra H) :
    FaithfulLocal L E ↔ ∀ {x y} {f g : H x y},
      Congr L E (Word.one f) (Word.one g) → f=g := by
  constructor
  · intro h x y f g hfg
    exact h x y (qword_congr L E hfg)
  · intro h x y f g hfg
    exact h ((qword_eq_iff L E _ _).mp hfg)

theorem triangle_assoc_forces_equality (L : Local H R) (E : Extra H)
    {a b c d : V} (f : H a b) (g : H b c) (h : H c d)
    (rac : R a c) (rbd : R b d) (rad : R a d) :
    qold L E (L.comp (L.comp f g rac) h rad) =
      qold L E (L.comp f (L.comp g h rbd) rad) := by
  let p := Word.cons f (Word.cons g (Word.one h))
  have h1 : Congr L E p (Word.one (L.comp (L.comp f g rac) h rad)) :=
    Congr.trans (Congr.context (Congr.compose f g rac) (Congr.refl (Word.one h)))
      (Congr.compose (L.comp f g rac) h rad)
  have h2 : Congr L E p (Word.one (L.comp f (L.comp g h rbd) rad)) :=
    Congr.trans (congr_cons L E f (Congr.compose g h rbd))
      (Congr.compose f (L.comp g h rbd) rad)
  exact qword_congr L E (Congr.trans h1.symm h2)
theorem quadruple_obstruction (L : Local H R) (E : Extra H)
    {a b c d : V} (f : H a b) (g : H b c) (h : H c d)
    (rac : R a c) (rbd : R b d) (rad : R a d)
    (hne : L.comp (L.comp f g rac) h rad ≠ L.comp f (L.comp g h rbd) rad) :
    ¬ FaithfulLocal L E := fun hf => hne (hf a d (triangle_assoc_forces_equality L E f g h rac rbd rad))

theorem absence_obstruction (L : Local H R) (E : Extra H) {x y : V}
    (p : Word H x y) (hempty : IsEmpty (H x y)) :
    ¬ Function.Surjective (qold L E (x:=x) (y:=y)) := by
  intro h
  obtain ⟨f,_⟩ := h (qword L E p)
  exact hempty.false f

def Assignment (H : V → V → Type v) (R : V → V → Prop) :=
  ∀ {x y : V}, R x y → Word H x y → H x y
def assignmentExtra (s : Assignment H R) : Extra H :=
  fun {_ _} p q => ∃ hr : R _ _, q = Word.one (s hr p)

theorem assignment_full (L : Local H R) (s : Assignment H R) {x y : V} (hr : R x y) :
    Function.Surjective (qold L (assignmentExtra s) (x:=x) (y:=y)) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  refine ⟨s hr p,?_⟩
  exact (qword_congr L _ (Congr.extra ⟨hr,rfl⟩)).symm
theorem assignment_exact (L : Local H R) (s : Assignment H R)
    (hf : FaithfulLocal L (assignmentExtra s)) {x y : V} (hr : R x y) :
    Function.Bijective (qold L (assignmentExtra s) (x:=x) (y:=y)) :=
  ⟨hf x y,assignment_full L s hr⟩
theorem assigned_old_identity (L : Local H R) (s : Assignment H R)
    (hf : FaithfulLocal L (assignmentExtra s)) {x y : V} (f : H x y) (hr : R x y) :
    s hr (Word.one f) = f :=
  hf x y ((qword_congr L _ (Congr.extra ⟨hr,rfl⟩)).symm)
theorem assignment_const_on_congr (L : Local H R) (s : Assignment H R)
    (hf : FaithfulLocal L (assignmentExtra s)) {x y : V} (hr : R x y)
    {p q : Word H x y} (hc : Congr L (assignmentExtra s) p q) :
    s hr p = s hr q := by
  apply hf x y
  exact (qword_congr L _ (Congr.extra ⟨hr,rfl⟩)).symm.trans
    ((qword_congr L _ hc).trans (qword_congr L _ (Congr.extra ⟨hr,rfl⟩)))


def InducedCycleForbidden (R : V → V → Prop) : Prop :=
  ∀ (n : Nat) (v : Nat → V), 3 ≤ n →
  (∀ i < n, R (v i) (v (i+1))) → R (v 0) (v n) →
  (∀ i j, i ≤ n → j ≤ n → v i = v j → i=j) →
  (∀ i j, i+2 ≤ j → j ≤ n → j-i < n → ¬ R (v i) (v j)) → False

theorem chordless_vertices_distinct (Rrefl : ∀ x, R x x) (Rsymm : ∀ {x y},R x y → R y x)
    (n : Nat) (v : Nat → V) (hn : 3 ≤ n)
    (path : ∀ i < n, R (v i) (v (i+1)))
    (noChord : ∀ i j, i+2 ≤ j → j ≤ n → j-i < n → ¬ R (v i) (v j)) :
    ∀ i j, i ≤ n → j ≤ n → v i = v j → i=j := by
  have aux : ∀ i j, i < j → j ≤ n → v i ≠ v j := by
    intro i j hij hj h
    by_cases hgap : i+2 ≤ j
    · by_cases hspan : j-i < n
      · exact noChord i j hgap hj hspan (h ▸ Rrefl (v i))
      · have hi0 : i=0 := by omega
        have hjn : j=n := by omega
        subst i
        subst j
        have hr : R (v 1) (v n) := by rw [← h]; exact Rsymm (path 0 (by omega))
        exact noChord 1 n (by omega) (by omega) (by omega) hr
    · have hj' : j=i+1 := by omega
      subst j
      by_cases hlt : i+1 < n
      · have hr : R (v i) (v (i+2)) := by rw [h]; exact path (i+1) hlt
        exact noChord i (i+2) (by omega) (by omega) (by omega) hr
      · have hi : 1 ≤ i := by omega
        have hp := path (i-1) (by omega)
        have heq : i-1+1 = i := by omega
        rw [heq,h] at hp
        exact noChord (i-1) (i+1) (by omega) (by omega) (by omega) hp
  intro i j hi hj h
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hij | hji
  · exact aux i j hij hj h
  · exact aux j i hji hi h.symm

theorem chordal_walk_iff (Rrefl : ∀ x, R x x) (Rsymm : ∀ {x y},R x y → R y x) :
    InducedCycleForbidden R ↔ ChordlessForbidden R := by
  constructor
  · intro h n v hn hp he hc
    exact h n v hn hp he (chordless_vertices_distinct Rrefl Rsymm n v hn hp hc) hc
  · intro h n v hn hp he _ hc
    exact h n v hn hp he hc

def qappend (L : Local H R) (E : Extra H) {x y z : V}
    (p : HomQ L E x y) (q : HomQ L E y z) : HomQ L E x z :=
  Quotient.liftOn₂ p q (fun p q => qword L E (p.append q))
    (fun _ _ _ _ hp hq => qword_congr L E (Congr.context hp hq))

theorem qappend_word (L : Local H R) (E : Extra H) {x y z : V}
    (p : Word H x y) (q : Word H y z) :
    qappend L E (qword L E p) (qword L E q) = qword L E (p.append q) := rfl
theorem qappend_identity_left (L : Local H R) (E : Extra H) {x y : V}
    (q : HomQ L E x y) : qappend L E (qword L E (.nil x)) q = q := by
  refine Quotient.inductionOn q ?_
  intro p; rfl
theorem qappend_identity_right (L : Local H R) (E : Extra H) {x y : V}
    (q : HomQ L E x y) : qappend L E q (qword L E (.nil y)) = q := by
  refine Quotient.inductionOn q ?_
  intro p
  change qword L E (p.append (.nil y)) = qword L E p
  rw [Word.append_nil]
theorem qappend_assoc (L : Local H R) (E : Extra H) {a b c d : V}
    (p : HomQ L E a b) (q : HomQ L E b c) (r : HomQ L E c d) :
    qappend L E (qappend L E p q) r = qappend L E p (qappend L E q r) := by
  refine Quotient.inductionOn p ?_
  intro p
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn r ?_
  intro r
  change qword L E ((p.append q).append r) = qword L E (p.append (q.append r))
  rw [Word.append_assoc]
theorem qold_identity (L : Local H R) (E : Extra H) (x : V) :
    qold L E (L.id x) = qword L E (.nil x) :=
  qword_congr L E (Congr.identity x).symm
theorem qold_composition (L : Local H R) (E : Extra H) {x y z : V}
    (f : H x y) (g : H y z) (h : R x z) :
    qappend L E (qold L E f) (qold L E g) = qold L E (L.comp f g h) :=
  qword_congr L E (Congr.compose f g h)

section Model
variable {D : Type w} [Category.{u'} D]
structure Model (L : Local H R) (D : Type w) [Category.{u'} D] where
  obj : V → D
  arr : ∀{x y}, H x y → (obj x ⟶ obj y)
  id : ∀ x, arr (L.id x) = 𝟙 (obj x)
  comp : ∀ {x y z} (f : H x y) (g : H y z) (h : R x z),
    arr (L.comp f g h) = arr f ≫ arr g

def Model.eval {L : Local H R} (M : Model L D) {x y : V} :
    Word H x y → (M.obj x ⟶ M.obj y)
| .nil _ => 𝟙 _
| .cons f p => M.arr f ≫ M.eval p

theorem eval_one {L : Local H R} (M : Model L D) {x y : V} (f : H x y) :
    M.eval (Word.one f) = M.arr f := by simp [Model.eval,Word.one]
theorem eval_append {L : Local H R} (M : Model L D) {x y z : V}
    (p : Word H x y) (q : Word H y z) : M.eval (p.append q) = M.eval p ≫ M.eval q := by
  induction p with
  | nil => simp [Model.eval,Word.append]
  | cons f p ih => simp [Model.eval,Word.append,ih,Category.assoc]
theorem eval_congr {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    {x y : V} {p q : Word H x y} (h : Congr L E p q) :
    M.eval p = M.eval q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | identity x => simp [Model.eval,eval_one,M.id]
  | compose f g h => simp [eval_append,eval_one,M.comp]
  | context _ _ ih ih' => rw [eval_append,eval_append,ih,ih']
  | extra h => exact hE h

def Model.desc {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    {x y : V} (q : HomQ L E x y) : M.obj x ⟶ M.obj y :=
  Quotient.liftOn q M.eval (fun _ _ h => eval_congr M E hE h)

theorem desc_old {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    {x y : V} (f : H x y) : M.desc E hE (qold L E f) = M.arr f := eval_one M f

theorem desc_comp {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    {x y z : V} (p : HomQ L E x y) (q : HomQ L E y z) :
    M.desc E hE (qappend L E p q) = M.desc E hE p ≫ M.desc E hE q := by
  refine Quotient.inductionOn p ?_
  intro p
  refine Quotient.inductionOn q ?_
  intro q
  exact eval_append M p q

theorem model_faithful_no_collapse {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    (hinj : ∀ x y, Function.Injective (M.arr (x:=x) (y:=y))) :
    FaithfulLocal L E := by
  rw [faithful_iff_no_collapse]
  intro x y f g h
  apply hinj x y
  simpa only [eval_one] using eval_congr M E hE h

noncomputable def modelAssignment {L : Local H R} (M : Model L D)
    (hbij : ∀ x y, R x y → Function.Bijective (M.arr (x:=x) (y:=y))) :
    Assignment H R :=
  fun {x y} h p => (Equiv.ofBijective _ (hbij x y h)).symm (M.eval p)
theorem eval_modelAssignment {L : Local H R} (M : Model L D)
    (hbij : ∀ x y, R x y → Function.Bijective (M.arr (x:=x) (y:=y)))
    {x y : V} (h : R x y) (p : Word H x y) :
    M.arr (modelAssignment M hbij h p) = M.eval p :=
  (Equiv.ofBijective _ (hbij x y h)).apply_symm_apply _
theorem modelAssignment_faithful {L : Local H R} (M : Model L D)
    (hbij : ∀ x y, R x y → Function.Bijective (M.arr (x:=x) (y:=y))) :
    FaithfulLocal L (assignmentExtra (modelAssignment M hbij)) := by
  apply model_faithful_no_collapse M
  · intro x y p q h
    obtain ⟨hr,rfl⟩ := h
    rw [eval_one,eval_modelAssignment]
  · intro x y f g hfg
    exact (hbij x y (L.support f)).1 hfg

theorem desc_unique {L : Local H R} (M : Model L D) (E : Extra H)
    (hE : ∀ {x y} {p q : Word H x y}, E p q → M.eval p = M.eval q)
    (F : ∀{x y : V}, HomQ L E x y → (M.obj x ⟶ M.obj y))
    (hId : ∀ x, F (qword L E (.nil x)) = 𝟙 (M.obj x))
    (hOld : ∀ {x y : V} (f : H x y), F (qold L E f) = M.arr f)
    (hComp : ∀ {x y z : V} (p : HomQ L E x y) (q : HomQ L E y z),
      F (qappend L E p q) = F p ≫ F q)
    {x y : V} (q : HomQ L E x y) : F q = M.desc E hE q := by
  refine Quotient.inductionOn q ?_
  intro p
  change F (qword L E p) = M.eval p
  clear q
  induction p with
  | nil x => exact hId x
  | cons f p ih =>
    change F (qappend L E (qold L E f) (qword L E p)) = M.arr f ≫ M.eval p
    rw [hComp,hOld,ih]
end Model

theorem assignment_compatibility_forced (L : Local H R) (s t : Assignment H R)
    (hf : FaithfulLocal L (assignmentExtra t))
    (F : ∀{x y : V}, HomQ L (assignmentExtra s) x y →
      HomQ L (assignmentExtra t) x y)
    (hword : ∀ {x y : V} (p : Word H x y),
      F (qword L (assignmentExtra s) p) = qword L (assignmentExtra t) p)
    {x y : V} (hr : R x y) (p : Word H x y) : s hr p = t hr p := by
  apply hf x y
  have hs := qword_congr L (assignmentExtra s) (Congr.extra (show assignmentExtra s p (Word.one (s hr p)) from ⟨hr,rfl⟩))
  have ht := qword_congr L (assignmentExtra t) (Congr.extra (show assignmentExtra t p (Word.one (t hr p)) from ⟨hr,rfl⟩))
  have h := congrArg F hs
  rw [hword,hword] at h
  exact h.symm.trans ht

end ConservativeAmalgam
