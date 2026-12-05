import Mathlib

/-!
Relative proof-presentation completion and stable tactic assessments.
The actual typed scopes, accepted equations, evidence, rule templates,
and operation/probe qualifications are supplied. No arbitrary elaborator,
proof search completeness for external semantics, or native claim.
-/

namespace RelativeTermModel

universe u
variable {I : Type u}

/-- Finitary total-on-typed-arguments many-sorted signature. -/
structure Signature (I : Type u) where
  Symbol : Type u
  arity : Symbol → ℕ
  input : (o : Symbol) → Fin (arity o) → I
  output : Symbol → I

inductive Term (S : Signature I) (H : I → Type u) : I → Type u
  | hole (i : I) (x : H i) : Term S H i
  | app (o : S.Symbol) (a : ∀ j : Fin (S.arity o), Term S H (S.input o j)) :
      Term S H (S.output o)

structure Algebra (S : Signature I) where
  Carrier : I → Type u
  act : (o : S.Symbol) → (∀ j : Fin (S.arity o), Carrier (S.input o j)) →
    Carrier (S.output o)

variable {S : Signature I} {H K : I → Type u}

def Term.subst (σ : ∀ i, H i → Term S K i) : ∀ {i}, Term S H i → Term S K i
  | _, .hole i x => σ i x
  | _, .app o a => .app o (fun j => Term.subst σ (a j))

def Term.eval (M : Algebra S) (a : ∀ i, H i → M.Carrier i) :
    ∀ {i}, Term S H i → M.Carrier i
  | _, .hole i x => a i x
  | _, .app o ts => M.act o (fun j => Term.eval M a (ts j))

theorem eval_subst (M : Algebra S) (a : ∀ i, K i → M.Carrier i)
    (σ : ∀ i, H i → Term S K i) {i : I} (t : Term S H i) :
    Term.eval M a (Term.subst σ t) =
      Term.eval M (fun i x => Term.eval M a (σ i x)) t := by
  induction t with
  | hole i x => rfl
  | app o ts ih =>
    simp only [Term.subst, Term.eval]
    congr 1
    funext j
    exact ih j

/-- Universally typed language equations, as opposed to local
    distinguished-generator constraints. -/
structure Laws (S : Signature I) where
  Rule : Type u
  vars : Rule → I → Type u
  sort : Rule → I
  lhs : (r : Rule) → Term S (vars r) (sort r)
  rhs : (r : Rule) → Term S (vars r) (sort r)

def Constraints (S : Signature I) (H : I → Type u) :=
  ∀ i, Term S H i → Term S H i → Prop

def Lawful (M : Algebra S) (L : Laws S) : Prop :=
  ∀ r (a : ∀ i, L.vars r i → M.Carrier i),
    Term.eval M a (L.lhs r) = Term.eval M a (L.rhs r)

def Satisfies (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (K : Constraints S H) : Prop :=
  ∀ i t t', K i t t' → Term.eval M a t = Term.eval M a t'

/-- Only the generated congruence: language law instances are
    substituted, local constraints are NOT universally instantiated. -/
inductive Eqv (L : Laws S) (C : Constraints S H) :
    ∀ i, Term S H i → Term S H i → Prop
  | refl (i) (t) : Eqv L C i t t
  | symm {i t t'} : Eqv L C i t t' → Eqv L C i t' t
  | trans {i t t' t''} : Eqv L C i t t' → Eqv L C i t' t'' → Eqv L C i t t''
  | app (o : S.Symbol) (a b : ∀ j : Fin (S.arity o), Term S H (S.input o j))
      (h : ∀ j, Eqv L C _ (a j) (b j)) :
      Eqv L C _ (.app o a) (.app o b)
  | law (r : L.Rule) (σ : ∀ i, L.vars r i → Term S H i) :
      Eqv L C _ (Term.subst σ (L.lhs r)) (Term.subst σ (L.rhs r))
  | constraint (i) (t t') (h : C i t t') : Eqv L C i t t'

def termSetoid (L : Laws S) (C : Constraints S H) (i : I) : Setoid (Term S H i) where
  r := Eqv L C i
  iseqv := ⟨Eqv.refl i, Eqv.symm, Eqv.trans⟩

theorem eqv_sound (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (L : Laws S) (C : Constraints S H) (hm : Lawful M L) (hc : Satisfies M a C)
    {i : I} {t t' : Term S H i} (h : Eqv L C i t t') :
    Term.eval M a t = Term.eval M a t' := by
  induction h with
  | refl => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | app o x y h ih =>
    simp only [Term.eval]
    congr 1
    funext j
    exact ih j
  | law r σ =>
    rw [eval_subst, eval_subst]
    exact hm r _
  | constraint i t t' h => exact hc i t t' h

def FreeCarrier (L : Laws S) (C : Constraints S H) (i : I) :=
  Quotient (termSetoid L C i)

def quote (L : Laws S) (C : Constraints S H) {i : I} (t : Term S H i) :
    FreeCarrier L C i := Quotient.mk _ t

/-- The actual quotient algebra, with representatives used only for
    mathematical construction. No algorithmic choice claim. -/
noncomputable def freeAlgebra (L : Laws S) (C : Constraints S H) : Algebra S where
  Carrier := FreeCarrier L C
  act o a := quote L C (.app o (fun j => Quotient.out (a j)))

theorem quote_app (L : Laws S) (C : Constraints S H) (o : S.Symbol)
    (a : ∀ j : Fin (S.arity o), Term S H (S.input o j)) :
    (freeAlgebra L C).act o (fun j => quote L C (a j)) = quote L C (.app o a) := by
  apply Quotient.sound
  apply Eqv.app
  intro j
  exact Quotient.exact (Quotient.out_eq (quote L C (a j)))

/-- Evaluation on any free-context assignment lifted to actual terms. -/
theorem eval_free_substitution (L : Laws S) (C : Constraints S H)
    (σ : ∀ i, K i → Term S H i) {i : I} (t : Term S K i) :
    Term.eval (freeAlgebra L C) (fun i x => quote L C (σ i x)) t =
      quote L C (Term.subst σ t) := by
  induction t with
  | hole i x => rfl
  | app o a ih =>
    simp only [Term.eval, Term.subst]
    rw [← quote_app]
    congr 1
    funext j
    exact ih j

/-- The relative model itself satisfies EVERY language equation,
    including every typed assignment into the quotient. -/
theorem free_lawful (L : Laws S) (C : Constraints S H) : Lawful (freeAlgebra L C) L := by
  intro r a
  let σ : ∀ i, L.vars r i → Term S H i := fun i x => Quotient.out (a i x)
  have ha : a = fun i x => quote L C (σ i x) := by
    funext i x
    exact (Quotient.out_eq (a i x)).symm
  rw [ha, eval_free_substitution, eval_free_substitution]
  exact Quotient.sound (Eqv.law r σ)

def gen (L : Laws S) (C : Constraints S H) : ∀ i, H i → (freeAlgebra L C).Carrier i :=
  fun i x => quote L C (.hole i x)

theorem eval_gen (L : Laws S) (C : Constraints S H) {i : I} (t : Term S H i) :
    Term.eval (freeAlgebra L C) (gen L C) t = quote L C t := by
  induction t with
  | hole i x => rfl
  | app o a ih =>
    simp only [Term.eval]
    rw [← quote_app]
    congr 1
    funext j
    exact ih j

theorem free_satisfies (L : Laws S) (C : Constraints S H) :
    Satisfies (freeAlgebra L C) (gen L C) C := by
  intro i t t' h
  rw [eval_gen, eval_gen]
  exact Quotient.sound (Eqv.constraint i t t' h)

structure AlgHom (M N : Algebra S) where
  map : ∀ i, M.Carrier i → N.Carrier i
  act_map : ∀ (o : S.Symbol) (a : ∀ j, M.Carrier (S.input o j)),
    map _ (M.act o a) = N.act o (fun j => map _ (a j))

theorem hom_eval {M N : Algebra S} (f : AlgHom M N)
    (a : ∀ i, H i → M.Carrier i) {i : I} (t : Term S H i) :
    f.map i (Term.eval M a t) = Term.eval N (fun i x => f.map i (a i x)) t := by
  induction t with
  | hole i x => rfl
  | app o ts ih =>
    simp only [Term.eval]
    rw [f.act_map]
    congr 1
    funext j
    exact ih j

noncomputable def interpret (L : Laws S) (C : Constraints S H)
    (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (hm : Lawful M L) (hc : Satisfies M a C) : AlgHom (freeAlgebra L C) M where
  map i := Quotient.lift (Term.eval M a) (fun _ _ h => eqv_sound M a L C hm hc h)
  act_map o b := by
    change Term.eval M a (.app o (fun j => Quotient.out (b j))) =
      M.act o (fun j => (Quotient.lift (Term.eval M a)
        (fun _ _ h => eqv_sound M a L C hm hc h)) (b j))
    simp only [Term.eval]
    congr 1
    funext j
    have q := congrArg (Quotient.lift (Term.eval M a)
      (fun _ _ h => eqv_sound M a L C hm hc h)) (Quotient.out_eq (b j))
    exact q

theorem interpret_gen (L : Laws S) (C : Constraints S H)
    (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (hm : Lawful M L) (hc : Satisfies M a C) :
    ∀ i x, (interpret L C M a hm hc).map i (gen L C i x) = a i x := by
  intro i x
  rfl

theorem hom_ext_gen (L : Laws S) (C : Constraints S H) (M : Algebra S)
    (f g : AlgHom (freeAlgebra L C) M)
    (h : ∀ i x, f.map i (gen L C i x) = g.map i (gen L C i x)) : f = g := by
  have hm : f.map = g.map := by
    funext i q
    induction q using Quotient.inductionOn with
    | _ t =>
      change f.map i (quote L C t) = g.map i (quote L C t)
      rw [← eval_gen, hom_eval, hom_eval]
      congr 1
      funext j x
      exact h j x
  cases f
  cases g
  cases hm
  rfl

/-- Universal property of the actual free relative quotient, with
    the SAME distinguished hole assignment and local constraints. -/
theorem free_universal (L : Laws S) (C : Constraints S H)
    (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (hm : Lawful M L) (hc : Satisfies M a C) :
    ∃! f : AlgHom (freeAlgebra L C) M, ∀ i x, f.map i (gen L C i x) = a i x := by
  refine ⟨interpret L C M a hm hc, interpret_gen L C M a hm hc, ?_⟩
  intro g hg
  apply hom_ext_gen L C M
  intro i x
  exact (hg i x).trans (interpret_gen L C M a hm hc i x).symm

/-- Equation reflection in the FULL typed model class follows by
    taking the genuine relative free algebra at its distinguished generators. -/
theorem full_models_reflect (L : Laws S) (C : Constraints S H)
    {i : I} (t t' : Term S H i) :
    Eqv L C i t t' ↔ ∀ (M : Algebra S) (a : ∀ i, H i → M.Carrier i),
      Lawful M L → Satisfies M a C → Term.eval M a t = Term.eval M a t' := by
  constructor
  · intro h M a hm hc
    exact eqv_sound M a L C hm hc h
  · intro h
    have he := h (freeAlgebra L C) (gen L C) (free_lawful L C) (free_satisfies L C)
    rw [eval_gen, eval_gen] at he
    exact Quotient.exact he

/-- Equation activation: a newly permitted actual assignment to an OLD
    law context can establish an equality previously separated. -/
theorem activation_from_new_assignment (L : Laws S) (C : Constraints S H)
    (r : L.Rule) (σ : ∀ i, L.vars r i → Term S H i)
    (t t' : Term S H (L.sort r))
    (hl : Eqv L C _ t (Term.subst σ (L.lhs r)))
    (hr : Eqv L C _ (Term.subst σ (L.rhs r)) t') :
    quote L C t = quote L C t' := by
  exact Quotient.sound (Eqv.trans hl (Eqv.trans (Eqv.law r σ) hr))

/-- A lawful old model separating the compared records is genuine
    syntactic evidence of their distinction, not absence of search. -/
theorem separated_not_equal (L : Laws S) (C : Constraints S H)
    (M : Algebra S) (a : ∀ i, H i → M.Carrier i)
    (hm : Lawful M L) (hc : Satisfies M a C)
    {i : I} (t t' : Term S H i)
    (h : Term.eval M a t ≠ Term.eval M a t') :
    quote L C t ≠ quote L C t' := by
  intro he
  exact h (eqv_sound M a L C hm hc (Quotient.exact he))


/-- Exact loss of old equation reflection: a genuine lawful old model
    separates two old records, but a supplied NEW lawful substitution
    activates an equation whose two actual translated terms are these
    records. The map below is the actual comparison at that sort. -/
theorem activation_reflection_failure {S₀ S₁ : Signature I}
    {H₀ H₁ : I → Type u} (L₀ : Laws S₀) (C₀ : Constraints S₀ H₀)
    (L₁ : Laws S₁) (C₁ : Constraints S₁ H₁) (r : L₁.Rule)
    (σ : ∀ i, L₁.vars r i → Term S₁ H₁ i)
    (t t' : Term S₀ H₀ (L₁.sort r))
    (M : Algebra S₀) (a : ∀ i, H₀ i → M.Carrier i)
    (hm : Lawful M L₀) (hc : Satisfies M a C₀)
    (hsep : Term.eval M a t ≠ Term.eval M a t')
    (f : FreeCarrier L₀ C₀ (L₁.sort r) → FreeCarrier L₁ C₁ (L₁.sort r))
    (h₁ : f (quote L₀ C₀ t) = quote L₁ C₁ (Term.subst σ (L₁.lhs r)))
    (h₂ : f (quote L₀ C₀ t') = quote L₁ C₁ (Term.subst σ (L₁.rhs r))) :
    ¬ Function.Injective f := by
  intro hf
  apply separated_not_equal L₀ C₀ M a hm hc t t' hsep
  apply hf
  exact h₁.trans ((Quotient.sound (Eqv.law r σ)).trans h₂.symm)

/-- For a SAME-signature extension of accepted equations/constraints,
    genuine old-model expansion at the actual open relative presentation
    supplies the corresponding free-model retraction. -/
def inclusion (L₀ L₁ : Laws S) (C₀ C₁ : Constraints S H)
    (h : ∀ i (t t' : Term S H i), Eqv L₀ C₀ i t t' → Eqv L₁ C₁ i t t') (i : I) :
    FreeCarrier L₀ C₀ i → FreeCarrier L₁ C₁ i :=
  Quotient.lift (quote L₁ C₁) (fun t t' he => Quotient.sound (h i t t' he))

theorem old_model_expansion_retract (L₀ L₁ : Laws S) (C₀ C₁ : Constraints S H)
    (h : ∀ i (t t' : Term S H i), Eqv L₀ C₀ i t t' → Eqv L₁ C₁ i t t')
    (hl : Lawful (freeAlgebra L₀ C₀) L₁)
    (hc : Satisfies (freeAlgebra L₀ C₀) (gen L₀ C₀) C₁) (i : I) :
    Function.LeftInverse
      ((interpret L₁ C₁ (freeAlgebra L₀ C₀) (gen L₀ C₀) hl hc).map i)
      (inclusion L₀ L₁ C₀ C₁ h i) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ t =>
    change Term.eval (freeAlgebra L₀ C₀) (gen L₀ C₀) t = quote L₀ C₀ t
    exact eval_gen L₀ C₀ t


theorem hom_assignment_satisfies (L : Laws S) (C : Constraints S H) (M : Algebra S)
    (f : AlgHom (freeAlgebra L C) M) :
    Satisfies M (fun i x => f.map i (gen L C i x)) C := by
  intro i t t' h
  rw [← hom_eval, ← hom_eval]
  exact congrArg (f.map i) (free_satisfies L C i t t' h)

/-- Proof-bearing free-presentation universal bijection. Local
    constraints are borne by the genuine assignment, not globally
    inserted as universally quantified new axioms. -/
noncomputable def freeAssignmentEquiv (L : Laws S) (C : Constraints S H)
    (M : Algebra S) (hm : Lawful M L) :
    AlgHom (freeAlgebra L C) M ≃
      {a : ∀ i, H i → M.Carrier i // Satisfies M a C} where
  toFun f := ⟨fun i x => f.map i (gen L C i x), hom_assignment_satisfies L C M f⟩
  invFun a := interpret L C M a.val hm a.property
  left_inv f := by
    apply hom_ext_gen L C M
    intro i x
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i x
    rfl

end RelativeTermModel

namespace RelativeTermModel
universe u
variable {I : Type u} {S : Signature I}

/-- Unconstrained free contexts, used for generic argument reconstruction. -/
def noConstraints (S : Signature I) (H : I → Type u) : Constraints S H :=
  fun _ _ _ => False

def GenericArgs {n : ℕ} (arg : Fin n → I) (i : I) : Type u :=
  ULift {j : Fin n // arg j = i}

noncomputable def freeSubstitution (L : Laws S) {H K : I → Type u}
    (σ : ∀i, H i → FreeCarrier L (noConstraints S K) i) :
    AlgHom (freeAlgebra L (noConstraints S H)) (freeAlgebra L (noConstraints S K)) :=
  interpret L (noConstraints S H) (freeAlgebra L (noConstraints S K)) σ
    (free_lawful L _) (by intro i t t' h; exact False.elim h)

theorem freeSubstitution_gen (L : Laws S) {H K : I → Type u}
    (σ : ∀i, H i → FreeCarrier L (noConstraints S K) i) (i : I) (x : H i) :
    (freeSubstitution L σ).map i (gen L (noConstraints S H) i x) = σ i x := by
  rfl

def argumentAssignment (L : Laws S) {n : ℕ} (arg : Fin n → I) {H : I → Type u}
    (a : ∀ j, FreeCarrier L (noConstraints S H) (arg j)) :
    ∀ i, GenericArgs arg i → FreeCarrier L (noConstraints S H) i :=
  fun _ j => j.down.property ▸ a j.down.val

/-- Natural operations on all genuine free contexts under term
    substitutions are obtained from their value at the generic arguments.
    No assumption that arbitrary dependent domains are representable. -/
theorem generic_operation (L : Laws S) {n : ℕ} (arg : Fin n → I) (out : I)
    (θ : ∀ H : I → Type u, (∀ j, FreeCarrier L (noConstraints S H) (arg j)) →
      FreeCarrier L (noConstraints S H) out)
    (hn : ∀ (H K : I → Type u) (σ : ∀ i, H i → FreeCarrier L (noConstraints S K) i)
        (a : ∀ j, FreeCarrier L (noConstraints S H) (arg j)),
      θ K (fun j => (freeSubstitution L σ).map (arg j) (a j)) =
        (freeSubstitution L σ).map out (θ H a)) :
    ∃ t : FreeCarrier L (noConstraints S (GenericArgs arg)) out,
      ∀ (H : I → Type u) (a : ∀ j, FreeCarrier L (noConstraints S H) (arg j)),
        θ H a = (freeSubstitution L (argumentAssignment L arg a)).map out t := by
  let a0 : ∀ j, FreeCarrier L (noConstraints S (GenericArgs arg)) (arg j) :=
    fun j => gen L _ (arg j) ⟨⟨j,rfl⟩⟩
  refine ⟨θ (GenericArgs arg) a0, ?_⟩
  intro H a
  have he := hn (GenericArgs arg) H (argumentAssignment L arg a) a0
  have harg : (fun j => (freeSubstitution L (argumentAssignment L arg a)).map
      (arg j) (a0 j)) = a := by
    funext j
    simp only [a0, freeSubstitution_gen]
    rfl
  rwa [harg] at he

end RelativeTermModel

namespace FiniteRefinement
universe u v w
variable {J : Type u} {R : Type v}

structure Grammar (J : Type u) (R : Type v) where
  premise : R → List J
  conclude : R → J

/-- Finite proof-bearing derivation trees with actual ordered premises,
    not merely a truth fixed point. A is the genuine hypothesis scope. -/
inductive Deriv (G : Grammar J R) (A : Set J) : J → Type (max u v)
  | hypothesis (j : J) (h : j ∈ A) : Deriv G A j
  | rule (r : R) (a : ∀ k : Fin (G.premise r).length,
      Deriv G A (G.premise r)[k]) : Deriv G A (G.conclude r)

def Provable (G : Grammar J R) (A : Set J) : Set J := {j | Nonempty (Deriv G A j)}

def Closed (G : Grammar J R) (A P : Set J) : Prop :=
  A ⊆ P ∧ ∀ r, (∀ k : Fin (G.premise r).length, (G.premise r)[k] ∈ P) →
    G.conclude r ∈ P

theorem provable_closed (G : Grammar J R) (A : Set J) :
    Closed G A (Provable G A) := by
  refine ⟨?_,?_⟩
  · intro j h
    exact ⟨Deriv.hypothesis j h⟩
  · intro r h
    classical
    exact ⟨Deriv.rule r (fun k => Classical.choice (h k))⟩

theorem provable_least (G : Grammar J R) (A P : Set J) (h : Closed G A P) :
    Provable G A ⊆ P := by
  rintro j ⟨d⟩
  induction d with
  | hypothesis j hj => exact h.1 hj
  | rule r a ih => exact h.2 r ih

/-- Actual positive rule closure at finite stages. -/
def step (G : Grammar J R) (A S : Set J) : Set J :=
  A ∪ {j | ∃ r, G.conclude r = j ∧
    ∀ k : Fin (G.premise r).length, (G.premise r)[k] ∈ S}

def stage (G : Grammar J R) (A : Set J) : ℕ → Set J
  | 0 => ∅
  | n+1 => step G A (stage G A n)

theorem step_mono (G : Grammar J R) (A : Set J) : Monotone (step G A) := by
  intro S T h j hj
  rcases hj with hj | ⟨r,hr,hp⟩
  · exact Or.inl hj
  · exact Or.inr ⟨r,hr,fun k => h (hp k)⟩

theorem stage_mono (G : Grammar J R) (A : Set J) : Monotone (stage G A) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => exact step_mono G A ih

theorem stage_provable (G : Grammar J R) (A : Set J) (n : ℕ) :
    stage G A n ⊆ Provable G A := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    intro j hj
    rcases hj with hj | ⟨r,hr,hp⟩
    · exact (provable_closed G A).1 hj
    · rw [← hr]
      exact (provable_closed G A).2 r (fun k => ih (hp k))

/-- Finite-premise closure is reached at a finite stage for each
    generated proof, regardless of the total judgment space. -/
theorem provable_iff_finite_stage (G : Grammar J R) (A : Set J) (j : J) :
    j ∈ Provable G A ↔ ∃ n, j ∈ stage G A n := by
  constructor
  · rintro ⟨d⟩
    induction d with
    | hypothesis j h =>
      exact ⟨1, Or.inl h⟩
    | rule r a ih =>
      classical
      choose n hn using ih
      let N := Finset.univ.sup n
      refine ⟨N+1, Or.inr ⟨r,rfl,?_⟩⟩
      intro k
      exact stage_mono G A (Finset.le_sup (f := n) (Finset.mem_univ k)) (hn k)
  · rintro ⟨n,hn⟩
    exact stage_provable G A n hn

/-- A local conservative template for each actual extended inference.
    Old side evidence is encoded by the hypothesis and template types;
    no arbitrary old-proof search oracle is assumed. -/
structure Reconstruction {J₀ : Type u} {J₁ : Type w}
    {R₀ : Type v} {R₁ : Type v}
    (G₀ : Grammar J₀ R₀) (G₁ : Grammar J₁ R₁)
    (A₀ : Set J₀) (A₁ : Set J₁) (d : J₁ → J₀) where
  hyp : ∀ j, j ∈ A₁ → Deriv G₀ A₀ (d j)
  rule : ∀ r : R₁, (∀ k : Fin (G₁.premise r).length,
    Deriv G₀ A₀ (d (G₁.premise r)[k])) → Deriv G₀ A₀ (d (G₁.conclude r))

def reconstruct {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (M : Reconstruction G₀ G₁ A₀ A₁ d) :
    ∀ {j}, Deriv G₁ A₁ j → Deriv G₀ A₀ (d j)
  | _, .hypothesis j h => M.hyp j h
  | _, .rule r a => M.rule r (fun k => reconstruct M (a k))

/-- Reconstruction on each actual prior premise yields old proof-
    existence reflection at the same old boundary, not just soundness. -/
theorem conservative_old_boundary {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (M : Reconstruction G₀ G₁ A₀ A₁ d) (i : J₀ → J₁) (hi : d ∘ i = id)
    (j : J₀) (h : i j ∈ Provable G₁ A₁) : j ∈ Provable G₀ A₀ := by
  obtain ⟨p⟩ := h
  have q : Deriv G₀ A₀ (d (i j)) := reconstruct M p
  have he : d (i j) = j := congrFun hi j
  rw [he] at q
  exact ⟨q⟩

/-- Finite proof support: under a natural-number indexed increasing
    family of actual rule/hypothesis permissions, every proof using
    only eventually supplied instances belongs to some stage. -/
def Allowed (G : Grammar J R) (A : Set J) (H : ℕ → Set J) (K : ℕ → Set R)
    (n : ℕ) : ∀ {j}, Deriv G A j → Prop
  | _, .hypothesis j _ => j ∈ H n
  | _, .rule r a => r ∈ K n ∧ ∀ k, Allowed G A H K n (a k)

theorem allowed_mono (G : Grammar J R) (A : Set J) (H : ℕ → Set J) (K : ℕ → Set R)
    (hh : Monotone H) (hk : Monotone K) {n m : ℕ} (hnm : n ≤ m) {j : J}
    (d : Deriv G A j) (hd : Allowed G A H K n d) :
    Allowed G A H K m d := by
  induction d with
  | hypothesis j _ => exact hh hnm hd
  | rule r a ih => exact ⟨hk hnm hd.1, fun k => ih k (hd.2 k)⟩

theorem finite_proof_support (G : Grammar J R) (A : Set J) (H : ℕ → Set J) (K : ℕ → Set R)
    (hh : Monotone H) (hk : Monotone K)
    (hH : ∀ j ∈ A, ∃ n, j ∈ H n) (hK : ∀ r, ∃ n, r ∈ K n)
    {j : J} (d : Deriv G A j) : ∃ n, Allowed G A H K n d := by
  induction d with
  | hypothesis j hj => exact hH j hj
  | rule r a ih =>
    classical
    choose n hn using ih
    obtain ⟨m,hm⟩ := hK r
    let N := max m (Finset.univ.sup n)
    refine ⟨N, hk (le_max_left _ _) hm, ?_⟩
    intro k
    exact allowed_mono G A H K hh hk
      ((Finset.le_sup (f := n) (Finset.mem_univ k)).trans (le_max_right _ _)) (a k) (hn k)

end FiniteRefinement

namespace FiniteRefinement
universe u v w w'
variable {J : Type u} {R : Type v}

/-- A literal finite old derivation with distinguished typed premise
    slots. This restricts local reconstruction to genuine old syntax,
    rather than an arbitrary function returning a proof. -/
inductive Template (G : Grammar J R) (A : Set J)
    {n : ℕ} (P : Fin n → J) : J → Type (max u v)
  | arg (i : Fin n) : Template G A P (P i)
  | hypothesis (j : J) (h : j ∈ A) : Template G A P j
  | rule (r : R) (a : ∀k : Fin (G.premise r).length,
      Template G A P (G.premise r)[k]) : Template G A P (G.conclude r)

def Template.instantiate {G : Grammar J R} {A : Set J} {n : ℕ} {P : Fin n → J}
    (a : ∀ i, Deriv G A (P i)) : ∀ {j}, Template G A P j → Deriv G A j
  | _, .arg i => a i
  | _, .hypothesis j h => .hypothesis j h
  | _, .rule r ts => .rule r (fun k => instantiate a (ts k))

def Template.graft {G : Grammar J R} {A : Set J} {n m : ℕ}
    {P : Fin n → J} {Q : Fin m → J}
    (a : ∀ i, Template G A Q (P i)) : ∀ {j}, Template G A P j → Template G A Q j
  | _, .arg i => a i
  | _, .hypothesis j h => .hypothesis j h
  | _, .rule r ts => .rule r (fun k => graft a (ts k))

def Template.fromDeriv {G : Grammar J R} {A : Set J} {n : ℕ} {P : Fin n → J} :
    ∀ {j}, Deriv G A j → Template G A P j
  | _, .hypothesis j h => .hypothesis j h
  | _, .rule r ts => .rule r (fun k => fromDeriv (ts k))

theorem instantiate_fromDeriv {G : Grammar J R} {A : Set J} {n : ℕ} {P : Fin n → J}
    (a : ∀ i, Deriv G A (P i)) {j : J} (d : Deriv G A j) :
    Template.instantiate a (Template.fromDeriv d) = d := by
  induction d with
  | hypothesis j h => rfl
  | rule r ts ih =>
    simp only [Template.fromDeriv, Template.instantiate]
    congr 1
    funext k
    exact ih k

/-- Typed leaf substitution gives literal template composition. -/
theorem instantiate_graft {G : Grammar J R} {A : Set J} {n m : ℕ}
    {P : Fin n → J} {Q : Fin m → J}
    (a : ∀ i, Template G A Q (P i)) (b : ∀ j, Deriv G A (Q j))
    {j : J} (t : Template G A P j) :
    Template.instantiate b (Template.graft a t) =
      Template.instantiate (fun i => Template.instantiate b (a i)) t := by
  induction t with
  | arg i => rfl
  | hypothesis j h => rfl
  | rule r ts ih =>
    simp only [Template.graft, Template.instantiate]
    congr 1
    funext k
    exact ih k

structure LocalTemplates {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} (G₀ : Grammar J₀ R₀) (G₁ : Grammar J₁ R₁)
    (A₀ : Set J₀) (A₁ : Set J₁) (d : J₁ → J₀) where
  hyp : ∀ j, j ∈ A₁ → Deriv G₀ A₀ (d j)
  rule : ∀ (r : R₁), Template G₀ A₀
      (fun k : Fin (G₁.premise r).length => d (G₁.premise r)[k]) (d (G₁.conclude r))

def LocalTemplates.toReconstruction {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (T : LocalTemplates G₀ G₁ A₀ A₁ d) : Reconstruction G₀ G₁ A₀ A₁ d where
  hyp := T.hyp
  rule r a := Template.instantiate a (T.rule r)

theorem conservative_of_finite_templates {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (T : LocalTemplates G₀ G₁ A₀ A₁ d) (i : J₀ → J₁) (hi : d ∘ i = id)
    (j : J₀) (h : i j ∈ Provable G₁ A₁) : j ∈ Provable G₀ A₀ :=
  conservative_old_boundary T.toReconstruction i hi j h

/-- Translation of a finite open derivation template, retaining its
    actual typed premise slots, not a completed intermediate proof. -/
def LocalTemplates.translateTemplate {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (T : LocalTemplates G₀ G₁ A₀ A₁ d) {n : ℕ} {P : Fin n → J₁} :
    ∀ {j}, Template G₁ A₁ P j → Template G₀ A₀ (d ∘ P) (d j)
  | _, .arg i => .arg i
  | _, .hypothesis j h => Template.fromDeriv (T.hyp j h)
  | _, .rule r ts => Template.graft (fun k => T.translateTemplate (ts k)) (T.rule r)

theorem translateTemplate_replay {J₀ : Type u} {J₁ : Type w}
    {R₀ R₁ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {A₀ : Set J₀} {A₁ : Set J₁} {d : J₁ → J₀}
    (T : LocalTemplates G₀ G₁ A₀ A₁ d) {n : ℕ} {P : Fin n → J₁}
    (a : ∀ i, Deriv G₁ A₁ (P i)) {j : J₁} (t : Template G₁ A₁ P j) :
    Template.instantiate (fun i => reconstruct T.toReconstruction (a i))
      (T.translateTemplate t) =
    reconstruct T.toReconstruction (Template.instantiate a t) := by
  induction t with
  | arg i => rfl
  | hypothesis j h =>
    simp [LocalTemplates.translateTemplate, Template.instantiate, reconstruct,
      LocalTemplates.toReconstruction, instantiate_fromDeriv]
  | rule r ts ih =>
    simp only [LocalTemplates.translateTemplate, instantiate_graft, Template.instantiate, reconstruct,
      LocalTemplates.toReconstruction]
    congr 1
    funext k
    exact ih k

/-- Compatible extension modules compose their actual local templates
    by translating open syntax, without reselecting intermediate premises. -/
def LocalTemplates.compose {J₀ : Type u} {J₁ : Type w} {J₂ : Type w'}
    {R₀ R₁ R₂ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {G₂ : Grammar J₂ R₂} {A₀ : Set J₀} {A₁ : Set J₁} {A₂ : Set J₂}
    {d₁ : J₁ → J₀} {d₂ : J₂ → J₁}
    (T₁ : LocalTemplates G₀ G₁ A₀ A₁ d₁)
    (T₂ : LocalTemplates G₁ G₂ A₁ A₂ d₂) :
    LocalTemplates G₀ G₂ A₀ A₂ (d₁ ∘ d₂) where
  hyp j h := reconstruct T₁.toReconstruction (T₂.hyp j h)
  rule r := T₁.translateTemplate (T₂.rule r)

theorem composite_reconstruction_replay {J₀ : Type u} {J₁ : Type w} {J₂ : Type w'}
    {R₀ R₁ R₂ : Type v} {G₀ : Grammar J₀ R₀} {G₁ : Grammar J₁ R₁}
    {G₂ : Grammar J₂ R₂} {A₀ : Set J₀} {A₁ : Set J₁} {A₂ : Set J₂}
    {d₁ : J₁ → J₀} {d₂ : J₂ → J₁}
    (T₁ : LocalTemplates G₀ G₁ A₀ A₁ d₁)
    (T₂ : LocalTemplates G₁ G₂ A₁ A₂ d₂)
    {j : J₂} (a : Deriv G₂ A₂ j) :
    reconstruct (T₁.compose T₂).toReconstruction a =
      reconstruct T₁.toReconstruction (reconstruct T₂.toReconstruction a) := by
  induction a with
  | hypothesis j h => rfl
  | rule r ts ih =>
    change Template.instantiate (fun k => reconstruct (T₁.compose T₂).toReconstruction (ts k))
      (T₁.translateTemplate (T₂.rule r)) =
      reconstruct T₁.toReconstruction (Template.instantiate
        (fun k => reconstruct T₂.toReconstruction (ts k)) (T₂.rule r))
    rw [← translateTemplate_replay T₁ (fun k => reconstruct T₂.toReconstruction (ts k)) (T₂.rule r)]
    congr 1
    funext k
    exact ih k

end FiniteRefinement

open CategoryTheory CategoryTheory.Limits
namespace RelativeFamilies

universe u v w
variable {C : Type u} [Category.{v} C]

/-- Genuine witness family with an explicit branch tag. -/
def familyFunctor {I : Type w} (A : I → C) : C ⥤ Type (max v w) where
  obj M := Σ i, A i ⟶ M
  map f x := ⟨x.1, x.2 ≫ f⟩
  map_id M := by
    funext x
    rcases x with ⟨i,f⟩
    change (⟨i, f ≫ 𝟙 M⟩ : Σ i, A i ⟶ M) = ⟨i,f⟩
    simp
  map_comp f g := by
    funext x
    rcases x with ⟨i,m⟩
    change (⟨i, m ≫ (f ≫ g)⟩ : Σ i, A i ⟶ _) = ⟨i,(m ≫ f) ≫ g⟩
    rw [Category.assoc]

/-- Use C = a genuine category of relative presentations under B
    for the relative-model theorem. Actual generic probes are required. -/
structure FamilyMap {I J : Type w} (A : I → C) (B : J → C) where
  tag : I → J
  arrow : ∀ i, B (tag i) ⟶ A i

def FamilyMap.toNat {I J : Type w} {A : I → C} {B : J → C}
    (m : FamilyMap A B) : familyFunctor A ⟶ familyFunctor B where
  app _ x := ⟨m.tag x.1, m.arrow x.1 ≫ x.2⟩
  naturality := by
    intro M N f
    ext x
    simp [familyFunctor, Category.assoc]

def fromNat {I J : Type w} {A : I → C} {B : J → C}
    (η : familyFunctor A ⟶ familyFunctor B) : FamilyMap A B where
  tag i := (η.app (A i) ⟨i,𝟙 (A i)⟩).1
  arrow i := (η.app (A i) ⟨i,𝟙 (A i)⟩).2

theorem family_generic_evaluation {I J : Type w} {A : I → C} {B : J → C}
    (η : familyFunctor A ⟶ familyFunctor B) (M : C)
    (i : I) (f : A i ⟶ M) :
    η.app M ⟨i,f⟩ = ⟨(fromNat η).tag i, (fromNat η).arrow i ≫ f⟩ := by
  have h := η.naturality_apply f (⟨i, 𝟙 (A i)⟩ : (familyFunctor A).obj (A i))
  change η.app M ⟨i, 𝟙 (A i) ≫ f⟩ = ⟨(η.app (A i) ⟨i,𝟙 (A i)⟩).1,
    (η.app (A i) ⟨i,𝟙 (A i)⟩).2 ≫ f⟩ at h
  simpa [fromNat] using h

theorem toNat_fromNat {I J : Type w} {A : I → C} {B : J → C}
    (η : familyFunctor A ⟶ familyFunctor B) : (fromNat η).toNat = η := by
  apply NatTrans.ext
  funext M
  ext x
  rcases x with ⟨i,f⟩
  exact (family_generic_evaluation η M i f).symm

theorem fromNat_toNat {I J : Type w} {A : I → C} {B : J → C}
    (m : FamilyMap A B) : fromNat m.toNat = m := by
  cases m with
  | mk tag arrow =>
    change (⟨tag, fun i => arrow i ≫ 𝟙 (A i)⟩ : FamilyMap A B) =
      ⟨tag,arrow⟩
    simp

/-- The actual generic tag/arrow data, not merely terminal truth. -/
def familyNaturalEquiv {I J : Type w} (A : I → C) (B : J → C) :
    (familyFunctor A ⟶ familyFunctor B) ≃ FamilyMap A B where
  toFun := fromNat
  invFun := FamilyMap.toNat
  left_inv := toNat_fromNat
  right_inv := fromNat_toNat

def FamilyMap.thenMap {I J K : Type w} {A : I → C} {B : J → C} {D : K → C}
    (m : FamilyMap A B) (n : FamilyMap B D) : FamilyMap A D where
  tag := n.tag ∘ m.tag
  arrow i := n.arrow (m.tag i) ≫ m.arrow i

theorem family_comp {I J K : Type w} {A : I → C} {B : J → C} {D : K → C}
    (m : FamilyMap A B) (n : FamilyMap B D) :
    (m.thenMap n).toNat = m.toNat ≫ n.toNat := by
  apply NatTrans.ext
  funext M
  ext x
  rcases x with ⟨i,f⟩
  simp [FamilyMap.thenMap, FamilyMap.toNat, Category.assoc]

/-- Shared conjunction uses the actual same base assignment, so the
    representing construction is the genuine pushout over that base. -/
noncomputable def sharedPushoutEquiv {B A D M : C} (a : B ⟶ A) (b : B ⟶ D) (β : B ⟶ M)
    [HasPushout a b] :
    {k : pushout a b ⟶ M // a ≫ pushout.inl a b ≫ k = β} ≃
      {pair : (A ⟶ M) × (D ⟶ M) // a ≫ pair.1 = β ∧ b ≫ pair.2 = β} where
  toFun k := ⟨(pushout.inl a b ≫ k.val, pushout.inr a b ≫ k.val),
    k.property, by rw [← Category.assoc, ← pushout.condition, Category.assoc, k.property]⟩
  invFun p := ⟨pushout.desc p.val.1 p.val.2 (p.property.1.trans p.property.2.symm), by
    rw [pushout.inl_desc, p.property.1]⟩
  left_inv k := by
    apply Subtype.ext
    apply pushout.hom_ext
    · simp
    · simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> simp

/-- Even a natural SURJECTION from one representable cannot realize
    a genuinely tagged branch family whose distinct tags are both
    witnessed at lawful product probes. -/
theorem no_single_representable_surjection {I : Type v} (A : I → C)
    (M N : C) (i j : I) (hne : i ≠ j)
    (m : A i ⟶ M) (n : A j ⟶ N) [HasBinaryProduct M N]
    (R : C) (η : coyoneda.obj (Opposite.op R) ⟶ familyFunctor A)
    (hcov : ∀ X, Function.Surjective (η.app X)) : False := by
  obtain ⟨f,hf⟩ := hcov M ⟨i,m⟩
  obtain ⟨g,hg⟩ := hcov N ⟨j,n⟩
  let l : R ⟶ M ⨯ N := prod.lift f g
  have em := η.naturality_apply (prod.fst : M ⨯ N ⟶ M) l
  have en := η.naturality_apply (prod.snd : M ⨯ N ⟶ N) l
  change η.app M (l ≫ prod.fst) = ⟨(η.app (M ⨯ N) l).1,
    (η.app (M ⨯ N) l).2 ≫ prod.fst⟩ at em
  change η.app N (l ≫ prod.snd) = ⟨(η.app (M ⨯ N) l).1,
    (η.app (M ⨯ N) l).2 ≫ prod.snd⟩ at en
  have e₁ : l ≫ prod.fst = f := by simp [l]
  have e₂ : l ≫ prod.snd = g := by simp [l]
  rw [e₁,hf] at em
  rw [e₂,hg] at en
  have hm : (η.app (M ⨯ N) l).1 = i := (congrArg Sigma.fst em).symm
  have hn : (η.app (M ⨯ N) l).1 = j := (congrArg Sigma.fst en).symm
  exact hne (hm.symm.trans hn)

end RelativeFamilies

namespace StableAssessment
open CategoryTheory
universe u v w u' v' w'
variable {C : Type u} [Category.{v} C]

/-- Actual indexed partially ordered proof assessments with lawful
    substitution, not an inferred family of hidden proof values. -/
structure Restrictions (D : C → Type w) [∀ p, PartialOrder (D p)] where
  subst : ∀ {p q : C}, (q ⟶ p) → D p → D q
  mono : ∀ {p q} (u : q ⟶ p), Monotone (subst u)
  ident : ∀ p a, subst (𝟙 p) a = a
  comp : ∀ {p q r} (u : q ⟶ p) (v : r ⟶ q) (a : D p),
    subst (v ≫ u) a = subst v (subst u a)

variable {D : C → Type w} [∀ p, PartialOrder (D p)]

def StableAt (R : Restrictions D) (τ : ∀ p, D p) (p : C) (a : D p) : Prop :=
  ∀ (q : C) (u : q ⟶ p), R.subst u a ≤ τ q

def StableDownset (R : Restrictions D) (τ : ∀ p, D p) (p : C) : Set (D p) :=
  {a | StableAt R τ p a}

def Lax (R : Restrictions D) (τ : ∀ p, D p) : Prop :=
  ∀ (p q : C) (u : q ⟶ p), R.subst u (τ p) ≤ τ q

theorem stable_bound (R : Restrictions D) (τ : ∀ p, D p) (p : C) {a : D p}
    (h : StableAt R τ p a) : a ≤ τ p := by
  simpa [R.ident] using h p (𝟙 p)

theorem stable_downward (R : Restrictions D) (τ : ∀ p, D p) (p : C) {a b : D p}
    (hab : a ≤ b) (hb : StableAt R τ p b) : StableAt R τ p a := by
  intro q u
  exact (R.mono u hab).trans (hb q u)

theorem stable_under_substitution (R : Restrictions D) (τ : ∀ p, D p)
    {p q : C} (u : q ⟶ p) {a : D p} (ha : StableAt R τ p a) :
    StableAt R τ q (R.subst u a) := by
  intro r v
  rw [← R.comp u v]
  exact ha r (v ≫ u)

/-- The greatest downset-family stable below the actual tactic table.
    The claim applies even to competing nonprincipal local records. -/
theorem greatest_stable_family (R : Restrictions D) (τ : ∀ p, D p) :
    (∀ p, IsLowerSet (StableDownset R τ p)) ∧
    (∀ p, StableDownset R τ p ⊆ Set.Iic (τ p)) ∧
    (∀ p q (u : q ⟶ p), Set.MapsTo (R.subst u) (StableDownset R τ p) (StableDownset R τ q)) ∧
    (∀ K : ∀ p, Set (D p), (∀ p, K p ⊆ Set.Iic (τ p)) →
      (∀ p q (u : q ⟶ p), Set.MapsTo (R.subst u) (K p) (K q)) →
      ∀ p, K p ⊆ StableDownset R τ p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a b hab hb
    exact stable_downward R τ p hab hb
  · intro p a ha
    exact stable_bound R τ p ha
  · intro p q u a ha
    exact stable_under_substitution R τ u ha
  · intro K hbound hsub p a ha q u
    exact hbound q (hsub p q u ha)

/-- Principality on every true scope gives the greatest lax-natural
    assessment family, not a selection of a favorable proof. -/
theorem principal_greatest_lax (R : Restrictions D) (τ : ∀ p, D p)
    (a : ∀ p, D p) (ha : ∀ p, IsGreatest (StableDownset R τ p) (a p)) :
    Lax R a ∧ (∀ p, a p ≤ τ p) ∧
      ∀ b : ∀ p, D p, Lax R b → (∀ p, b p ≤ τ p) → ∀ p, b p ≤ a p := by
  refine ⟨?_,?_,?_⟩
  · intro p q u
    exact (ha q).2 (stable_under_substitution R τ u (ha p).1)
  · intro p
    exact stable_bound R τ p (ha p).1
  · intro b hb hc p
    exact (ha p).2 (show StableAt R τ p (b p) from fun q u => (hb p q u).trans (hc q))

/-- Converse with the actual extension/coverage of local stable
    assessments by global lax sections; not true from a chosen
    greatest global section alone without this extra premise. -/
theorem principal_from_global_with_local_extension
    (R : Restrictions D) (τ a : ∀ p, D p)
    (ha : Lax R a) (hb : ∀ p, a p ≤ τ p)
    (hmax : ∀ b : ∀ p, D p, Lax R b → (∀ p, b p ≤ τ p) → ∀ p, b p ≤ a p)
    (hext : ∀ p x, StableAt R τ p x →
      ∃ b : ∀ q, D q, Lax R b ∧ (∀ q, b q ≤ τ q) ∧ x ≤ b p) :
    ∀ p, IsGreatest (StableDownset R τ p) (a p) := by
  intro p
  refine ⟨?_,?_⟩
  · exact fun q u => (ha p q u).trans (hb q)
  · intro x hx
    obtain ⟨b,hl,hu,hle⟩ := hext p x hx
    exact hle.trans (hmax b hl hu p)

section Complete
variable {D' : C → Type w} [∀p, CompleteLattice (D' p)]

/-- The right-adjoint infimum formula in genuine complete fibers. -/
theorem greatest_right_adjoint_formula (R : Restrictions D') (τ : ∀ p, D' p)
    (right : ∀ {p q}, (q ⟶ p) → D' q → D' p)
    (hadj : ∀ {p q} (u : q ⟶ p), GaloisConnection (R.subst u) (right u)) (p : C) :
    IsGreatest (StableDownset R τ p) (⨅ (q : C) (u : q ⟶ p), right u (τ q)) := by
  constructor
  · intro q u
    apply (hadj u _ _).mpr
    exact (iInf_le _ q).trans (iInf_le _ u)
  · intro x hx
    apply le_iInf
    intro q
    apply le_iInf
    intro u
    exact (hadj u _ _).mp (hx q u)

end Complete

section Flat
variable [∀p, OrderBot (D p)]

/-- An actual flat grade has a true bottom residual; no claim that
    arbitrary divergence is this explicit returned assessment. -/
theorem flat_stable_greatest (R : Restrictions D) (τ : ∀ p, D p)
    (hb : ∀ (p q : C) (u : q ⟶ p), R.subst u ⊥ = ⊥)
    (p : C) (hflat : ∀ a : D p, a ≤ τ p → a = ⊥ ∨ a = τ p)
    (hbad : ¬ StableAt R τ p (τ p)) :
    IsGreatest (StableDownset R τ p) (⊥ : D p) := by
  constructor
  · intro q u
    rw [hb]
    exact bot_le
  · intro a ha
    rcases hflat a (stable_bound R τ p ha) with h | h
    · rw [h]
    · exfalso
      apply hbad
      rwa [h] at ha

end Flat

theorem settled_stable_greatest (R : Restrictions D) (τ : ∀ p, D p)
    (p : C) (h : StableAt R τ p (τ p)) :
    IsGreatest (StableDownset R τ p) (τ p) :=
  ⟨h, fun _ ha => stable_bound R τ p ha⟩

/-- Selected branch output. Both branch term families here are supplied;
    only the corresponding selected branch is used. -/
def selectBranch (c : C → Bool) (primary fallback : ∀ p, D p)
    (p : C) : D p := if c p then fallback p else primary p

theorem branch_switch_iff (R : Restrictions D) (c : C → Bool)
    (primary fallback : ∀ p, D p)
    (h00 : ∀ p q (u : q ⟶ p), c p = false → c q = false →
      R.subst u (primary p) ≤ primary q)
    (h11 : ∀ p q (u : q ⟶ p), c p = true → c q = true →
      R.subst u (fallback p) ≤ fallback q) :
    Lax R (selectBranch c primary fallback) ↔
      ((∀ p q (u : q ⟶ p), c p = true → c q = false →
        R.subst u (fallback p) ≤ primary q) ∧
       (∀ p q (u : q ⟶ p), c p = false → c q = true →
        R.subst u (primary p) ≤ fallback q)) := by
  constructor
  · intro h
    constructor
    · intro p q u hp hq
      simpa [selectBranch, hp,hq] using h p q u
    · intro p q u hp hq
      simpa [selectBranch, hp,hq] using h p q u
  · rintro ⟨h10,h01⟩ p q u
    cases hp : c p <;> cases hq : c q
    · simpa [selectBranch,hp,hq] using h00 p q u hp hq
    · simpa [selectBranch,hp,hq] using h01 p q u hp hq
    · simpa [selectBranch,hp,hq] using h10 p q u hp hq
    · simpa [selectBranch,hp,hq] using h11 p q u hp hq

section Heterogeneous
variable {C' : Type u'} [Category.{v'} C']
variable {D' : C' → Type w'} [∀ p, PartialOrder (D' p)]

/-- Directed stable transport through the actual matched substitutions. -/
theorem stable_transport_sound (U : C ⥤ C') (R : Restrictions D) (R' : Restrictions D')
    (τ : ∀ p, D p) (τ' : ∀ p, D' p) (d : ∀ p, D' (U.obj p) → D p)
    (hm : ∀ p, Monotone (d p))
    (hn : ∀ p q (u : q ⟶ p) a, R.subst u (d p a) = d q (R'.subst (U.map u) a))
    (hout : ∀ p, d p (τ' (U.obj p)) = τ p)
    (p : C) :
    d p '' StableDownset R' τ' (U.obj p) ⊆ StableDownset R τ p := by
  rintro a ⟨e,he,rfl⟩ q u
  rw [hn, ← hout q]
  exact hm q (he (U.obj q) (U.map u))

/-- Extra target substitutions need their own independently stable
    tail. Lifting one record works uniformly at ALL target scopes. -/
theorem stable_transport_exact (U : C ⥤ C') (R : Restrictions D) (R' : Restrictions D')
    (τ : ∀ p, D p) (τ' : ∀ p, D' p) (d : ∀ p, D' (U.obj p) → D p)
    (hm : ∀ p, Monotone (d p))
    (hn : ∀ p q (u : q ⟶ p) a, R.subst u (d p a) = d q (R'.subst (U.map u) a))
    (hout : ∀ p, d p (τ' (U.obj p)) = τ p)
    (hreflect : ∀ p (a b : D' (U.obj p)), d p a ≤ d p b → a ≤ b)
    (hcover : ∀ p a, StableAt R τ p a → ∃ e, d p e = a)
    (htail : ∀ (p : C) (q' : C') (v : q' ⟶ U.obj p),
      ∃ (q : C) (u : q ⟶ p) (h : q' ⟶ U.obj q),
        h ≫ U.map u = v ∧ R'.subst h (τ' (U.obj q)) ≤ τ' q')
    (p : C) :
    d p '' StableDownset R' τ' (U.obj p) = StableDownset R τ p := by
  apply Set.Subset.antisymm (stable_transport_sound U R R' τ τ' d hm hn hout p)
  intro a ha
  obtain ⟨e,he⟩ := hcover p a ha
  refine ⟨e, ?_, he⟩
  intro q' v
  obtain ⟨q,u,h,hv,hs⟩ := htail p q' v
  have hmatch : R'.subst (U.map u) e ≤ τ' (U.obj q) := by
    apply hreflect q
    rw [← hn p q u, he, hout q]
    exact ha q u
  rw [← hv, R'.comp]
  exact (R'.mono h hmatch).trans hs

theorem greatest_image_eq_of_exact (U : C ⥤ C') (R : Restrictions D) (R' : Restrictions D')
    (τ : ∀ p, D p) (τ' : ∀ p, D' p) (d : ∀p, D' (U.obj p) → D p)
    (p : C) (hm : Monotone (d p))
    (heq : d p '' StableDownset R' τ' (U.obj p) = StableDownset R τ p)
    (a : D p) (b : D' (U.obj p))
    (ha : IsGreatest (StableDownset R τ p) a)
    (hb : IsGreatest (StableDownset R' τ' (U.obj p)) b) : d p b = a := by
  apply le_antisymm
  · apply ha.2
    rw [← heq]
    exact ⟨b,hb.1,rfl⟩
  · have hh : a ∈ d p '' StableDownset R' τ' (U.obj p) := heq.symm ▸ ha.1
    obtain ⟨e,he,hh⟩ := hh
    rw [← hh]
    exact hm (hb.2 he)

end Heterogeneous
end StableAssessment

namespace ProofMacroPaths
universe u v u' w
variable {M : Type w}

/-- Actual finite paths of proof operations with ordered protected
    word and number of genuine steps as separate indices. -/
inductive Path {S : Type u} (R : S → List M → S → Prop) :
    S → List M → S → ℕ → Type (max u w)
  | nil (p : S) : Path R p [] p 0
  | cons {p q z : S} {a b : List M} {n : ℕ}
      (edge : R p a q) (tail : Path R q b z n) :
      Path R p (a ++ b) z (n+1)

noncomputable def Path.concat {S : Type u} {R : S → List M → S → Prop}
    {p q : S} {a : List M} {n : ℕ} (x : Path R p a q n)
    {z : S} {b : List M} {m : ℕ} (y : Path R q b z m) :
    Path R p (a ++ b) z (n+m) := by
  induction x with
  | nil p => simpa using y
  | cons edge tail ih =>
    simpa [List.append_assoc, Nat.succ_add, Nat.add_assoc, Nat.add_comm 1] using Path.cons edge (ih y)

def LiftResult {P : Type u} {Q : Type v}
    (T : Q → List M → Q → Prop) (B : P → Q → Prop)
    (p : P) (q : Q) (a : List M) :=
  Σ q' : Q, Σ n : ℕ, {_r : Path T q a q' n // B p q'}

/-- Local constructive path supplier at a given related state.
    This is a qualified primitive proof operation, not a global
    response oracle. Actual reply/control state can be in P,Q. -/
structure Recipe {P : Type u} {Q : Type v}
    (R : P → List M → P → Prop) (T : Q → List M → Q → Prop)
    (B : P → Q → Prop) where
  edgeLift : ∀ {p p' : P} {a : List M}, R p a p' →
    ∀ q : Q, B p q → LiftResult T B p' q a

/-- Finite contextual expansion retains the actual output boundary
    of each checked primitive recipe for its next proof operation. -/
noncomputable def liftPath {P : Type u} {Q : Type v}
    {R : P → List M → P → Prop} {T : Q → List M → Q → Prop}
    {B : P → Q → Prop} (m : Recipe R T B)
    {p p' : P} {a : List M} {n : ℕ} (r : Path R p a p' n)
    (q : Q) (hq : B p q) : LiftResult T B p' q a := by
  induction r generalizing q with
  | nil p => exact ⟨q, 0, .mk (.nil q) hq⟩
  | cons edge tail ih =>
    obtain ⟨q₁,n₁,x⟩ := m.edgeLift edge q hq
    obtain ⟨q₂,n₂,y⟩ := ih q₁ x.property
    exact ⟨q₂,n₁+n₂,⟨x.val.concat y.val,y.property⟩⟩

/-- Two translations use the SAME actual intermediate path and
    initial state, not two existential independently matched paths. -/
theorem two_stage_path {P : Type u} {Q : Type v} {Z : Type u'}
    {R : P → List M → P → Prop} {T : Q → List M → Q → Prop}
    {V : Z → List M → Z → Prop} {B : P → Q → Prop} {D : Q → Z → Prop}
    (m₁ : Recipe R T B) (m₂ : Recipe T V D)
    {p p' : P} {a : List M} {n : ℕ} (r : Path R p a p' n)
    (q : Q) (z : Z) (hq : B p q) (hz : D q z) :
    ∃ (q' : Q) (z' : Z) (k l : ℕ),
      Nonempty (Path T q a q' k) ∧
      Nonempty (Path V z a z' l) ∧ B p' q' ∧ D q' z' := by
  obtain ⟨q',k,x⟩ := liftPath m₁ r q hq
  obtain ⟨z',l,y⟩ := liftPath m₂ x.val z hz
  exact ⟨q',z',k,l,⟨x.val⟩,⟨y.val⟩,x.property,y.property⟩


/-- The actual pair of typed paths. The second component's domain
    names the very intermediate path produced by the first. -/
noncomputable def stagedLift {P : Type u} {Q : Type v} {Z : Type u'}
    {R : P → List M → P → Prop} {T : Q → List M → Q → Prop}
    {V : Z → List M → Z → Prop} {B : P → Q → Prop} {D : Q → Z → Prop}
    (m₁ : Recipe R T B) (m₂ : Recipe T V D)
    {p p' : P} {a : List M} {n : ℕ} (r : Path R p a p' n)
    (q : Q) (z : Z) (hq : B p q) (hz : D q z) :
    Σ x : LiftResult T B p' q a, LiftResult V D x.1 z a :=
  let x := liftPath m₁ r q hq
  ⟨x, liftPath m₂ x.2.2.val z hz⟩

/-- Genuine target step count, not number of protected events. -/
def prefixCount (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixCount len n + len n

theorem prefixCount_mono (len : ℕ → ℕ) : Monotone (prefixCount len) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [prefixCount]

theorem prefixCount_zero_tail (len : ℕ → ℕ) (k : ℕ)
    (h : ∀ i ≥ k, len i = 0) (n : ℕ) (hn : k ≤ n) :
    prefixCount len n = prefixCount len k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simp
  | succ j ih =>
    have hz := h (k+j) (Nat.le_add_right _ _)
    show prefixCount len (k+j+1) = _
    rw [prefixCount, hz, Nat.add_zero, ih (Nat.le_add_right _ _)]

/-- Exact quantitative guard criterion on a supplied coherent
    sequence of macro paths: no eventual zero-step tail iff their
    cumulative genuine step count is unbounded. -/
theorem guard_iff_unbounded_count (len : ℕ → ℕ) :
    (∀ k, ∃ i ≥ k, 0 < len i) ↔
      ∀ b, ∃ n, b < prefixCount len n := by
  constructor
  · intro h
    have hu : ∀ b, ∃ n, b ≤ prefixCount len n := by
      intro b
      induction b with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ b ih =>
        obtain ⟨n,hn⟩ := ih
        obtain ⟨i,hi,hpos⟩ := h n
        have hh := prefixCount_mono len hi
        refine ⟨i+1,?_⟩
        rw [prefixCount]
        omega
    intro b
    obtain ⟨n,hn⟩ := hu (b+1)
    exact ⟨n,by omega⟩
  · intro h k
    by_contra ht
    push_neg at ht
    have hz : ∀ i ≥ k, len i = 0 := by
      intro i hi
      have hh := ht i hi
      omega
    obtain ⟨n,hn⟩ := h (prefixCount len k)
    by_cases hnk : k ≤ n
    · rw [prefixCount_zero_tail len k hz n hnk] at hn
      omega
    · have hh := prefixCount_mono len (by omega : n ≤ k)
      omega

/-- A decreasing rank on all actual zero-expansion transitions
    discharges the guard, independently of ranks INSIDE a recipe. -/
theorem rank_guard (len rank : ℕ → ℕ)
    (hr : ∀ i, len i = 0 → rank (i+1) < rank i) :
    ∀ b, ∃ n, b < prefixCount len n := by
  apply (guard_iff_unbounded_count len).mp
  intro k
  by_contra ht
  push_neg at ht
  have hz : ∀ i ≥ k, len i = 0 := by
    intro i hi
    have hh := ht i hi
    omega
  have hdec : ∀ j, rank (k+j) + j ≤ rank k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hr (k+j) (hz (k+j) (Nat.le_add_right _ _))
      have ee : k + (j+1) = k+j+1 := by omega
      rw [ee]
      omega
  have hbad := hdec (rank k + 1)
  omega

end ProofMacroPaths
