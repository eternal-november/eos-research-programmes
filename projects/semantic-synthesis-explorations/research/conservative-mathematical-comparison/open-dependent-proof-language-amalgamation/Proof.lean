import Mathlib

/-!
Scoped core of dependent generic-premise conservativity and
proof-record amalgamation. The actual formed scope/substitution categories,
typed rule boundaries, and valid local record interpretations are inputs.
No unrestricted dependent type theory formation or operational completeness.
-/

open CategoryTheory
open CategoryTheory.Limits

namespace GenericPremises

universe u v w
variable {C : Type u} [Category.{v} C]

/-- Actual judgement codes indexed by the lawful scope category. -/
abbrev Judgments (C : Type u) [Category.{v} C] := Cᵒᵖ ⥤ Type w

structure Rule (J : Judgments C) where
  scope : C
  arity : ℕ
  premise : Fin arity → J.obj (Opposite.op scope)
  conclusion : J.obj (Opposite.op scope)

/-- Finitely branching generated derivations with local distinguished
    hypotheses; a rule is instantiated by one actual shared substitution. -/
inductive Deriv (J : Judgments C) (S : Set (Rule J))
    (Γ : C) (H : Set (J.obj (Opposite.op Γ))) :
    J.obj (Opposite.op Γ) → Prop
  | hyp {a} : a ∈ H → Deriv J S Γ H a
  | infer (r : Rule J) (hr : r ∈ S) (σ : Γ ⟶ r.scope)
      (hs : ∀ i, Deriv J S Γ H (J.map σ.op (r.premise i))) :
      Deriv J S Γ H (J.map σ.op r.conclusion)

variable {J : Judgments C} {S T : Set (Rule J)}

theorem deriv_mono {Γ : C} {H : Set (J.obj (Opposite.op Γ))}
    {a : J.obj (Opposite.op Γ)} (hST : S ⊆ T)
    (d : Deriv J S Γ H a) : Deriv J T Γ H a := by
  induction d with
  | hyp h => exact .hyp h
  | infer r hr σ hs ih => exact .infer r (hST hr) σ ih

/-- The actual substitution/cut law, not a template axiom. -/
theorem deriv_subst {Γ Δ : C} {H : Set (J.obj (Opposite.op Γ))}
    {K : Set (J.obj (Opposite.op Δ))} {a : J.obj (Opposite.op Γ)}
    (σ : Δ ⟶ Γ) (d : Deriv J S Γ H a)
    (h : ∀ b ∈ H, Deriv J S Δ K (J.map σ.op b)) :
    Deriv J S Δ K (J.map σ.op a) := by
  induction d with
  | hyp ha => exact h _ ha
  | infer r hr τ hs ih =>
    have e : ∀ x : J.obj (Opposite.op r.scope),
        J.map (σ ≫ τ).op x = J.map σ.op (J.map τ.op x) := by
      intro x
      simp [FunctorToTypes.map_comp_apply]
    rw [← e]
    apply Deriv.infer r hr (σ ≫ τ)
    intro i
    rw [e]
    exact ih i

def premises (r : Rule J) : Set (J.obj (Opposite.op r.scope)) :=
  Set.range r.premise

/-- The generic premise context is actually expressible in this fragment. -/
theorem generic_rule_derives (r : Rule J) (hr : r ∈ S) :
    Deriv J S r.scope (premises r) r.conclusion := by
  have h := Deriv.infer (H := premises r) r hr (𝟙 r.scope)
    (fun i => by
      apply Deriv.hyp
      exact ⟨i, by simp⟩)
  simpa using h

def Conservative (J : Judgments C) (S T : Set (Rule J)) : Prop :=
  ∀ (Γ : C) (H : Set (J.obj (Opposite.op Γ))) (a : J.obj (Opposite.op Γ)),
    Deriv J T Γ H a → Deriv J S Γ H a

def Envelope (J : Judgments C) (S : Set (Rule J)) : Set (Rule J) :=
  {r | Deriv J S r.scope (premises r) r.conclusion}

/-- Exact criterion for a family of added rules, including their genuine
    generic premise presentations. -/
theorem conservative_iff (S N : Set (Rule J)) :
    Conservative J S (S ∪ N) ↔ N ⊆ Envelope J S := by
  constructor
  · intro h r hr
    exact h _ _ _ (generic_rule_derives r (Or.inr hr))
  · intro hn Γ H a d
    induction d with
    | hyp h => exact .hyp h
    | infer r hr σ ds ih =>
      rcases hr with ho | hnew
      · exact .infer r ho σ ih
      · apply deriv_subst σ (hn hnew)
        intro b hb
        rcases hb with ⟨i, rfl⟩
        exact ih i

theorem old_in_envelope (S : Set (Rule J)) : S ⊆ Envelope J S := by
  intro r hr
  exact generic_rule_derives r hr

theorem envelope_conservative (S : Set (Rule J)) :
    Conservative J S (Envelope J S) := by
  have h := (conservative_iff S (Envelope J S)).mpr (fun _ hr => hr)
  intro Γ H a d
  exact h Γ H a (deriv_mono (fun _ hr => Or.inr hr) d)

theorem envelope_maximal (S T : Set (Rule J)) :
    Conservative J S T ↔ T ⊆ Envelope J S := by
  constructor
  · intro h r hr
    exact h _ _ _ (generic_rule_derives r hr)
  · intro h Γ H a d
    exact envelope_conservative S Γ H a (deriv_mono h d)

/-- Arbitrary compatible unions remain conservative; no finiteness
    assumption on the rule list, only on generated proof trees. -/
theorem union_of_conservative (S : Set (Rule J)) {ι : Type*}
    (T : ι → Set (Rule J)) (h : ∀ i, Conservative J S (T i)) :
    Conservative J S (⋃ i, T i) := by
  apply (envelope_maximal S _).mpr
  intro r hr
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
  exact (envelope_maximal S _).mp (h i) hi

theorem envelope_idempotent (S : Set (Rule J)) :
    Envelope J (Envelope J S) = Envelope J S := by
  apply Set.Subset.antisymm
  · intro r hr
    exact envelope_conservative S _ _ _ hr
  · exact old_in_envelope _

/-- Restrict conservativity to genuinely admitted local premise scopes.
    Sufficiency uses no excluded scopes as tests; necessity needs the
    actual generic premise presentation of every added rule admitted. -/
def ConservativeOn (J : Judgments C) (S T : Set (Rule J))
    (allowed : ∀ Γ : C, Set (J.obj (Opposite.op Γ)) → Prop) : Prop :=
  ∀ Γ H, allowed Γ H → ∀ a, Deriv J T Γ H a → Deriv J S Γ H a

theorem conservativeOn_iff (S T : Set (Rule J))
    (allowed : ∀ Γ : C, Set (J.obj (Opposite.op Γ)) → Prop)
    (ha : ∀ r ∈ T, allowed r.scope (premises r)) :
    ConservativeOn J S T allowed ↔ T ⊆ Envelope J S := by
  constructor
  · intro h r hr
    exact h _ _ (ha r hr) _ (generic_rule_derives r hr)
  · intro h Γ H _ a d
    exact (envelope_maximal S T).mpr h Γ H a d

end GenericPremises

namespace ConditionalCancellation

universe u

/-- Free one-sorted unary term syntax in normal form: variable and depth. -/
abbrev Term (X : Type u) := X × ℕ

def shift {X : Type u} (t : Term X) : Term X := (t.1, t.2 + 1)

theorem shift_injective {X : Type u} : Function.Injective (@shift X) := by
  intro a b h
  cases a
  cases b
  simp [shift] at h
  exact Prod.ext h.1 h.2

/-- Local premises are distinguished term pairs, NOT universally quantified
    equations. The Boolean authorizes the conditional cancellation rule. -/
inductive EqProof {X : Type u} (H : Term X → Term X → Prop)
    (cancel : Bool) : Term X → Term X → Prop
  | refl (t) : EqProof H cancel t t
  | hyp {s t} : H s t → EqProof H cancel s t
  | symm {s t} : EqProof H cancel s t → EqProof H cancel t s
  | trans {s t z} : EqProof H cancel s t → EqProof H cancel t z → EqProof H cancel s z
  | cong {s t} : EqProof H cancel s t → EqProof H cancel (shift s) (shift t)
  | cancelRule {s t} : cancel = true → EqProof H cancel (shift s) (shift t) →
      EqProof H cancel s t

theorem free_context_unchanged {X : Type u} (c : Bool) (s t : Term X) :
    EqProof (fun _ _ => False) c s t ↔ s = t := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | hyp h => exact h.elim
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong _ ih => exact congrArg shift ih
    | cancelRule _ _ ih => exact shift_injective ih
  · rintro rfl
    exact .refl _

/-- Soundness for any old unary algebra, without unjustified injectivity. -/
theorem old_sound {X Y : Type u} (H : Term X → Term X → Prop)
    (ev : Term X → Y) (f : Y → Y)
    (step : ∀ t, ev (shift t) = f (ev t))
    (prem : ∀ s t, H s t → ev s = ev t) {s t}
    (d : EqProof H false s t) : ev s = ev t := by
  induction d with
  | refl => rfl
  | hyp h => exact prem _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong _ ih => rw [step, step, ih]
  | cancelRule h _ _ => cases h

/-- A constant unary algebra supplies the relative separating semantics. -/
def constEval {X : Type u} (a : X) (t : Term X) : X :=
  if t.2 = 0 then t.1 else a

theorem constEval_shift {X : Type u} (a : X) (t : Term X) :
    constEval a (shift t) = a := by
  simp [constEval, shift]

def localPrem {X : Type u} (x y : X) (s t : Term X) : Prop :=
  s = shift (x, 0) ∧ t = shift (y, 0)

theorem constrained_context_separates {X : Type u} (x y : X) (hne : x ≠ y) :
    EqProof (localPrem x y) true (x, 0) (y, 0) ∧
    ¬ EqProof (localPrem x y) false (x, 0) (y, 0) := by
  constructor
  · exact .cancelRule rfl (.hyp ⟨rfl, rfl⟩)
  · intro d
    have h := old_sound (localPrem x y) (constEval x) (fun _ => x)
      (constEval_shift x) (fun s t h => by
        rcases h with ⟨rfl, rfl⟩
        rw [constEval_shift, constEval_shift]) d
    exact hne (by simpa [constEval] using h)

/-- Conjunctive separation, not a premise-free old rule failure. -/
theorem free_conservative_not_relative {X : Type u} (x y : X) (hne : x ≠ y) :
    (∀ s t : Term X,
      EqProof (fun _ _ => False) true s t ↔ EqProof (fun _ _ => False) false s t) ∧
    EqProof (localPrem x y) true (x, 0) (y, 0) ∧
    ¬ EqProof (localPrem x y) false (x, 0) (y, 0) := by
  refine ⟨?_, constrained_context_separates x y hne⟩
  intro s t
  rw [free_context_unchanged, free_context_unchanged]

end ConditionalCancellation

namespace ProofPresheaf

open CategoryTheory
open Opposite

universe u
variable {A B C : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} C]

abbrev PSh (D : Type u) [Category.{u} D] := Dᵒᵖ ⥤ Type u

/-- The genuinely admitted restriction probes into a mixed scope. -/
def Probe (j : A ⥤ B) (x : B) : PSh A :=
  j.op ⋙ yoneda.obj x

/-- The actual coherent-family right extension, represented by the
    restricted Yoneda presheaf, not a list of independent values. -/
def RightExt (j : A ⥤ B) (W : PSh A) : PSh B where
  obj x := Probe j (unop x) ⟶ W
  map f := fun v => (Functor.whiskerLeft j.op (yoneda.map f.unop)) ≫ v
  map_id x := by
    funext v
    ext a s
    simp [Probe]
  map_comp f g := by
    funext v
    ext a s
    simp [Probe]

def readAt (j : A ⥤ B) (W : PSh A) (a : A)
    (v : (RightExt j W).obj (op (j.obj a))) : W.obj (op a) :=
  v.app (op a) (𝟙 (j.obj a))

noncomputable def extendAt (j : A ⥤ B) [j.Full] [j.Faithful]
    (W : PSh A) (a : A) (w : W.obj (op a)) :
    (RightExt j W).obj (op (j.obj a)) where
  app b := fun s => W.map (j.preimage s).op w
  naturality := by
    intro b c f
    funext s
    change W.map (j.preimage (j.map f.unop ≫ s)).op w =
      W.map f (W.map (j.preimage s).op w)
    rw [Functor.preimage_comp, Functor.preimage_map]
    simp [FunctorToTypes.map_comp_apply]

theorem read_extend (j : A ⥤ B) [j.Full] [j.Faithful]
    (W : PSh A) (a : A) (w : W.obj (op a)) :
    readAt j W a (extendAt j W a w) = w := by
  change W.map (j.preimage (𝟙 (j.obj a))).op w = w
  simp

theorem extend_read (j : A ⥤ B) [j.Full] [j.Faithful]
    (W : PSh A) (a : A) (v : (RightExt j W).obj (op (j.obj a))) :
    extendAt j W a (readAt j W a v) = v := by
  apply NatTrans.ext
  funext b s
  change W.map (j.preimage s).op (v.app (op a) (𝟙 (j.obj a))) = v.app b s
  have hh := FunctorToTypes.naturality _ _ v (j.preimage s).op (𝟙 (j.obj a))
  change v.app b (j.map (j.preimage s) ≫ 𝟙 _) =
    W.map (j.preimage s).op (v.app (op a) (𝟙 _)) at hh
  simpa using hh.symm

/-- Identity recovery on local scopes is a natural isomorphism. -/
noncomputable def localEquiv (j : A ⥤ B) [j.Full] [j.Faithful]
    (W : PSh A) (a : A) :
    (RightExt j W).obj (op (j.obj a)) ≃ W.obj (op a) :=
  ⟨readAt j W a, extendAt j W a, extend_read j W a, read_extend j W a⟩

noncomputable def localIso (j : A ⥤ B) [j.Full] [j.Faithful]
    (W : PSh A) : j.op ⋙ RightExt j W ≅ W :=
  NatIso.ofComponents (fun a => (localEquiv j W (unop a)).toIso) (by
    intro a b f
    funext v
    change v.app b (𝟙 (j.obj (unop b)) ≫ j.map f.unop) =
      W.map f (v.app a (𝟙 (j.obj (unop a))))
    have hh := FunctorToTypes.naturality _ _ v f (𝟙 (j.obj (unop a)))
    change v.app b (j.map f.unop ≫ 𝟙 (j.obj (unop a))) =
      W.map f (v.app a (𝟙 _)) at hh
    simpa using hh)

/-- Coherent probes for an actual supplied global presheaf, using its
    given restriction/evidence actions. -/
def compare (j : A ⥤ B) (V : PSh B) : V ⟶ RightExt j (j.op ⋙ V) where
  app x := fun v =>
    { app := fun a s => V.map s.op v
      naturality := by
        intro a b f
        funext s
        change V.map (j.map f.unop ≫ s).op v =
          V.map (j.map f.unop).op (V.map s.op v)
        simp [FunctorToTypes.map_comp_apply] }
  naturality := by
    intro x y f
    funext v
    change (_ : Probe j (unop y) ⟶ (j.op ⋙ V)) = _
    ext a s
    change V.map s.op (V.map f v) = V.map (s ≫ f.unop).op v
    simp [FunctorToTypes.map_comp_apply]

/-- A true natural family restricts to the actual old record. -/
theorem compare_read (j : A ⥤ B) (V : PSh B) (a : A)
    (v : V.obj (op (j.obj a))) :
    readAt j (j.op ⋙ V) a ((compare j V).app (op (j.obj a)) v) = v := by
  change V.map (𝟙 (j.obj a)).op v = v
  simp

/-- Tagged full image: objects remain old tags, arrows are the actual
    combined-context substitutions, including additional equalities. -/
abbrev Tagged (u : A ⥤ B) := InducedCategory B u.obj

def toTagged (u : A ⥤ B) : A ⥤ Tagged u where
  obj a := a
  map f := ⟨u.map f⟩
  map_id a := by
    apply InducedCategory.hom_ext
    exact u.map_id a
  map_comp f g := by
    apply InducedCategory.hom_ext
    exact u.map_comp f g

abbrev taggedInclusion (u : A ⥤ B) : Tagged u ⥤ B := inducedFunctor u.obj

theorem tagged_factor (u : A ⥤ B) :
    toTagged u ⋙ taggedInclusion u = u := by
  rfl

/-- Exact extension iff the old record action extends to ALL actual
    old-to-old arrows in the tagged full image. -/
theorem old_scope_extension_iff (u : A ⥤ B) (W : PSh A) :
    (∃ V : PSh B, Nonempty (W ≅ u.op ⋙ V)) ↔
      ∃ W' : PSh (Tagged u), Nonempty (W ≅ (toTagged u).op ⋙ W') := by
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    refine ⟨(taggedInclusion u).op ⋙ V, ⟨?_⟩⟩
    exact e
  · rintro ⟨W', ⟨e⟩⟩
    refine ⟨RightExt (taggedInclusion u) W', ⟨?_⟩⟩
    exact e.trans (Functor.isoWhiskerLeft (toTagged u).op (localIso (taggedInclusion u) W').symm)

/-- If combination identifies two actual old substitutions, local
    record actions must already agree. -/
theorem forced_arrow_equality (u : A ⥤ B) (W : PSh A)
    (V : PSh B) (e : W ≅ u.op ⋙ V) {a b : A} (f g : a ⟶ b)
    (h : u.map f = u.map g) :
    W.map f.op = W.map g.op := by
  apply (cancel_mono (e.hom.app (op a))).mp
  rw [e.hom.naturality, e.hom.naturality]
  congr 1
  change V.map (u.map f).op = V.map (u.map g).op
  rw [h]

/-- The actual counit of coherent-family extension, irrespective
    of full faithfulness. -/
def restrictRead (j : A ⥤ B) (W : PSh A) :
    j.op ⋙ RightExt j W ⟶ W where
  app a := fun v => readAt j W (unop a) v
  naturality := by
    intro a b f
    funext v
    change v.app b (𝟙 (j.obj (unop b)) ≫ j.map f.unop) =
      W.map f (v.app a (𝟙 (j.obj (unop a))))
    have hh := FunctorToTypes.naturality _ _ v f (𝟙 (j.obj (unop a)))
    change v.app b (j.map f.unop ≫ 𝟙 (j.obj (unop a))) =
      W.map f (v.app a (𝟙 _)) at hh
    simpa using hh

/-- The extension of any genuine natural local decoder to coherent
    records at all actual probes. -/
def liftToRight (j : A ⥤ B) (V : PSh B) (W : PSh A)
    (h : j.op ⋙ V ⟶ W) : V ⟶ RightExt j W where
  app x := fun v =>
    { app := fun a s => h.app a (V.map s.op v)
      naturality := by
        intro a b f
        funext s
        change h.app b (V.map (j.map f.unop ≫ s).op v) =
          W.map f (h.app a (V.map s.op v))
        rw [show V.map (j.map f.unop ≫ s).op v =
          V.map (j.map f.unop).op (V.map s.op v) by
            simp [FunctorToTypes.map_comp_apply]]
        exact FunctorToTypes.naturality _ _ h f _ }
  naturality := by
    intro x y f
    funext v
    change (_ : Probe j (unop y) ⟶ W) = _
    ext a s
    change h.app a (V.map s.op (V.map f v)) =
      h.app a (V.map (s ≫ f.unop).op v)
    simp [FunctorToTypes.map_comp_apply]

/-- The pointwise coherent-family construction has the actual
    right Kan hom universal property, not just local recovery. -/
def rightHomEquiv (j : A ⥤ B) (V : PSh B) (W : PSh A) :
    (V ⟶ RightExt j W) ≃ (j.op ⋙ V ⟶ W) where
  toFun g := Functor.whiskerLeft j.op g ≫ restrictRead j W
  invFun h := liftToRight j V W h
  right_inv h := by
    ext a v
    change h.app a (V.map (𝟙 (j.obj (unop a))).op v) = h.app a v
    simp
  left_inv g := by
    apply NatTrans.ext
    funext x v
    change (_ : Probe j (unop x) ⟶ W) = _
    ext a s
    change (g.app (op (j.obj (unop a))) (V.map s.op v)).app a
      (𝟙 (j.obj (unop a))) = (g.app x v).app a s
    have h := FunctorToTypes.naturality _ _ g s.op v
    change g.app (op (j.obj (unop a))) (V.map s.op v) =
      (RightExt j W).map s.op (g.app x v) at h
    rw [h]
    change (g.app x v).app a (𝟙 (j.obj (unop a)) ≫ s) = _
    simp

/-- Explicit uniqueness for the qualified natural-family extension. -/
theorem right_lift_unique (j : A ⥤ B) (V : PSh B) (W : PSh A)
    (h : j.op ⋙ V ⟶ W) (g : V ⟶ RightExt j W)
    (hg : Functor.whiskerLeft j.op g ≫ restrictRead j W = h) :
    g = liftToRight j V W h := by
  apply (rightHomEquiv j V W).injective
  exact hg.trans ((rightHomEquiv j V W).apply_symm_apply h).symm

end ProofPresheaf

namespace IntermediateExtension

open CategoryTheory CategoryTheory.Limits

universe u v
variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]

/-- Canonical map between two extensions of one restriction functor. -/
noncomputable def canonical {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    (a : L ⊣ U) (b : U ⊣ R) (X : A) [IsIso (b.counit.app X)] :
    L.obj X ⟶ R.obj X :=
  (a.homEquiv X (R.obj X)).symm (inv (b.counit.app X))

theorem canonical_law {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    (a : L ⊣ U) (b : U ⊣ R) (X : A) [IsIso (b.counit.app X)] :
    a.unit.app X ≫ U.map (canonical a b X) ≫ b.counit.app X = 𝟙 X := by
  have hh : a.unit.app X ≫ U.map (canonical a b X) = inv (b.counit.app X) := by
    rw [← a.homEquiv_unit X (R.obj X) (canonical a b X)]
    exact (a.homEquiv X (R.obj X)).apply_symm_apply _
  rw [← Category.assoc, hh]
  simp

theorem canonical_unique {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    (a : L ⊣ U) (b : U ⊣ R) (X : A) [IsIso (b.counit.app X)]
    (t : L.obj X ⟶ R.obj X)
    (ht : a.unit.app X ≫ U.map t ≫ b.counit.app X = 𝟙 X) :
    t = canonical a b X := by
  apply (a.homEquiv X (R.obj X)).injective
  apply (cancel_mono (b.counit.app X)).mp
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simpa [Category.assoc] using ht.trans (canonical_law a b X).symm

/-- The canonical maps are natural in the actually shared old data. -/
theorem canonical_natural {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    (a : L ⊣ U) (b : U ⊣ R) {X Y : A} [IsIso (b.counit.app X)]
    [IsIso (b.counit.app Y)] (f : X ⟶ Y) :
    L.map f ≫ canonical a b Y = canonical a b X ≫ R.map f := by
  apply (a.homEquiv X (R.obj Y)).injective
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right]
  apply (cancel_mono (b.counit.app Y)).mp
  rw [a.homEquiv_unit, a.homEquiv_unit]
  have hc := b.counit.naturality f
  change U.map (R.map f) ≫ b.counit.app Y = b.counit.app X ≫ f at hc
  calc
    _ = f ≫ (a.unit.app Y ≫ U.map (canonical a b Y) ≫ b.counit.app Y) := by
      simp [Category.assoc]
    _ = f := by rw [canonical_law]; simp
    _ = (a.unit.app X ≫ U.map (canonical a b X) ≫ b.counit.app X) ≫ f := by
      rw [canonical_law]; simp
    _ = _ := by simp [Category.assoc, hc]

/-- A genuinely supplied old-scope identification canonically
    factors the two extension adjoints through the given record object. -/
theorem canonical_factorization {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    (a : L ⊣ U) (b : U ⊣ R) (X : A) (V : B)
    (e : U.obj V ≅ X) [IsIso (b.counit.app X)] :
    (a.homEquiv X V).symm e.inv ≫ (b.homEquiv V X) e.hom =
      canonical a b X := by
  apply canonical_unique a b X
  have p : a.unit.app X ≫ U.map ((a.homEquiv X V).symm e.inv) = e.inv := by
    rw [← a.homEquiv_unit X V ((a.homEquiv X V).symm e.inv)]
    exact (a.homEquiv X V).apply_symm_apply _
  have m : U.map ((b.homEquiv V X) e.hom) ≫ b.counit.app X = e.hom := by
    rw [← b.homEquiv_counit V X ((b.homEquiv V X) e.hom)]
    exact (b.homEquiv V X).symm_apply_apply _
  rw [Functor.map_comp]
  calc
    _ = (a.unit.app X ≫ U.map ((a.homEquiv X V).symm e.inv)) ≫
        (U.map ((b.homEquiv V X) e.hom) ≫ b.counit.app X) := by simp [Category.assoc]
    _ = 𝟙 X := by rw [p, m]; simp

/-- Exact uniqueness of the generated and separated extension,
    including its actual comparison into the right extension. -/
theorem generated_separated_unique {L : A ⥤ B} {U : B ⥤ A} {R : A ⥤ B}
    [HasStrongEpiMonoFactorisations B] [StrongEpiCategory B]
    (a : L ⊣ U) (b : U ⊣ R) (X : A) (V : B)
    (e : U.obj V ≅ X) [IsIso (b.counit.app X)]
    [Epi ((a.homEquiv X V).symm e.inv)] [Mono ((b.homEquiv V X) e.hom)] :
    ∃ i : V ≅ image (canonical a b X),
      i.hom ≫ image.ι (canonical a b X) = (b.homEquiv V X) e.hom := by
  let p := (a.homEquiv X V).symm e.inv
  let m := (b.homEquiv V X) e.hom
  have h : p ≫ m = canonical a b X := canonical_factorization a b X V e
  letI : StrongEpi p := strongEpi_of_epi p
  exact ⟨image.isoStrongEpiMono p m h, image.isoStrongEpiMono_hom_comp_ι p m h⟩

variable {L₁ : A ⥤ B} {U₁ : B ⥤ A} {R₁ : A ⥤ B}
variable {L₂ : B ⥤ C} {U₂ : C ⥤ B} {R₂ : B ⥤ C}

/-- Genuine composite adjunction comparison, with an arbitrary
    intermediate factorization of the first comparison. -/
theorem staged_comparison
    (a₁ : L₁ ⊣ U₁) (b₁ : U₁ ⊣ R₁) (a₂ : L₂ ⊣ U₂) (b₂ : U₂ ⊣ R₂)
    (X : A) (Y : B) [IsIso (b₁.counit.app X)] [IsIso (b₂.counit.app Y)]
    [IsIso ((b₂.comp b₁).counit.app X)]
    (p : L₁.obj X ⟶ Y) (m : Y ⟶ R₁.obj X)
    (hp : p ≫ m = canonical a₁ b₁ X) :
    L₂.map p ≫ canonical a₂ b₂ Y ≫ R₂.map m =
      canonical (a₁.comp a₂) (b₂.comp b₁) X := by
  apply canonical_unique (a₁.comp a₂) (b₂.comp b₁) X
  rw [Adjunction.comp_unit_app, Adjunction.comp_counit_app]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  have inner :
      a₂.unit.app (L₁.obj X) ≫ U₂.map (L₂.map p) ≫
        U₂.map (canonical a₂ b₂ Y) ≫ U₂.map (R₂.map m) ≫
        b₂.counit.app (R₁.obj X) = p ≫ m := by
    have hu := a₂.unit.naturality p
    have hc := b₂.counit.naturality m
    change p ≫ a₂.unit.app Y = a₂.unit.app (L₁.obj X) ≫ U₂.map (L₂.map p) at hu
    change U₂.map (R₂.map m) ≫ b₂.counit.app (R₁.obj X) = b₂.counit.app Y ≫ m at hc
    calc
      _ = (a₂.unit.app (L₁.obj X) ≫ U₂.map (L₂.map p)) ≫
          U₂.map (canonical a₂ b₂ Y) ≫
          (U₂.map (R₂.map m) ≫ b₂.counit.app (R₁.obj X)) := by simp [Category.assoc]
      _ = (p ≫ a₂.unit.app Y) ≫ U₂.map (canonical a₂ b₂ Y) ≫
          (b₂.counit.app Y ≫ m) := by rw [← hu, hc]
      _ = p ≫ (a₂.unit.app Y ≫ U₂.map (canonical a₂ b₂ Y) ≫ b₂.counit.app Y) ≫ m := by
        simp [Category.assoc]
      _ = p ≫ m := by rw [canonical_law]; simp
  have h' : U₁.map (a₂.unit.app (L₁.obj X)) ≫
      U₁.map (U₂.map (L₂.map p)) ≫ U₁.map (U₂.map (canonical a₂ b₂ Y)) ≫
      U₁.map (U₂.map (R₂.map m)) ≫ U₁.map (b₂.counit.app (R₁.obj X)) ≫
      b₁.counit.app X = U₁.map (p ≫ m) ≫ b₁.counit.app X := by
    simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun f => U₁.map f ≫ b₁.counit.app X) inner
  rw [h', hp]
  exact canonical_law a₁ b₁ X

/-- Epi--mono image staging with the genuine composite adjunctions.
    This applies to the two Kan adjoints on ordinary presheaves. -/
theorem staged_image
    [HasStrongEpiMonoFactorisations B] [HasStrongEpiMonoFactorisations C]
    [StrongEpiCategory B] [StrongEpiCategory C]
    [L₂.PreservesEpimorphisms] [R₂.PreservesMonomorphisms]
    (a₁ : L₁ ⊣ U₁) (b₁ : U₁ ⊣ R₁) (a₂ : L₂ ⊣ U₂) (b₂ : U₂ ⊣ R₂)
    (X : A) [IsIso (b₁.counit.app X)]
    [IsIso (b₂.counit.app (image (canonical a₁ b₁ X)))]
    [IsIso ((b₂.comp b₁).counit.app X)] :
    ∃ i : image (canonical a₂ b₂ (image (canonical a₁ b₁ X))) ≅
      image (canonical (a₁.comp a₂) (b₂.comp b₁) X),
      i.hom ≫ image.ι (canonical (a₁.comp a₂) (b₂.comp b₁) X) =
      image.ι (canonical a₂ b₂ (image (canonical a₁ b₁ X))) ≫
        R₂.map (image.ι (canonical a₁ b₁ X)) := by
  let f := canonical a₁ b₁ X
  let d := canonical a₂ b₂ (image f)
  let p := L₂.map (factorThruImage f) ≫ factorThruImage d
  let m := image.ι d ≫ R₂.map (image.ι f)
  have hf : p ≫ m = canonical (a₁.comp a₂) (b₂.comp b₁) X := by
    dsimp [p, m, d, f]
    simp only [Category.assoc, image.fac_assoc]
    exact staged_comparison a₁ b₁ a₂ b₂ X _ _ _ (image.fac _)
  haveI : Epi p := by dsimp [p]; infer_instance
  haveI : Mono m := by dsimp [m]; infer_instance
  letI : StrongEpi p := strongEpi_of_epi p
  exact ⟨image.isoStrongEpiMono p m hf, image.isoStrongEpiMono_hom_comp_ι p m hf⟩

end IntermediateExtension

namespace FiniteProbeLocality

open Set Topology Filter
universe u v w
variable {ι : Type u} {A : ι → Type v} {B : Type w}
variable [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
variable [TopologicalSpace B] [DiscreteTopology B]

def cylinder (I : Finset ι) (x : ∀ i, A i) : Set (∀ i, A i) :=
  (↑I : Set ι).pi (fun i => {x i})

theorem cylinder_open (I : Finset ι) (x : ∀ i, A i) :
    IsOpen (cylinder I x) := by
  exact isOpen_set_pi I.finite_toSet (fun i _ => isOpen_discrete _)

/-- Finite observation dependence on the actual compact subspace of
    coherent input families, not on hypothetical independent coordinates. -/
theorem finite_dependence_iff_continuous (D : Set (∀ i, A i))
    (hD : IsCompact D) (f : D → B) :
    Continuous f ↔ ∃ I : Finset ι, ∀ x y : D,
      (∀ i ∈ I, x.val i = y.val i) → f x = f y := by
  classical
  constructor
  · intro hf
    have loc : ∀ x : D, ∃ I : Finset ι, ∀ y : D,
        y.val ∈ cylinder I x.val → f y = f x := by
      intro x
      have ho : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete _).preimage hf
      obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp ho
      have hxU : x.val ∈ U := by
        change x ∈ Subtype.val ⁻¹' U
        rw [hU]
        rfl
      obtain ⟨I, V, hV, hIV⟩ := isOpen_pi_iff.mp hUo _ hxU
      refine ⟨I, ?_⟩
      intro y hy
      have hyU : y.val ∈ U := hIV (Set.mem_pi.mpr (fun i hi => by
        have heq := Set.mem_pi.mp hy i hi
        change y.val i = x.val i at heq
        rw [heq]
        exact (hV i hi).2))
      change y ∈ Subtype.val ⁻¹' U at hyU
      rw [hU] at hyU
      exact hyU
    choose I hI using loc
    let U : D → Set (∀ i, A i) := fun x => cylinder (I x) x.val
    have Uo : ∀ x, IsOpen (U x) := fun x => cylinder_open _ _
    have cover : D ⊆ ⋃ x : D, U x := by
      intro x hx
      apply Set.mem_iUnion.mpr
      refine ⟨⟨x, hx⟩, ?_⟩
      exact Set.mem_pi.mpr (fun _ _ => rfl)
    obtain ⟨K, hK⟩ := hD.elim_finite_subcover U Uo cover
    refine ⟨K.biUnion I, ?_⟩
    intro x y hxy
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hK x.property)
    obtain ⟨hzK, hxz⟩ := Set.mem_iUnion.mp hz
    have hyz : y.val ∈ U z := by
      apply Set.mem_pi.mpr
      intro i hi
      have hh := hxy i (Finset.mem_biUnion.mpr ⟨z, hzK, hi⟩)
      change y.val i = z.val i
      exact hh.symm.trans (Set.mem_pi.mp hxz i hi)
    exact (hI z x hxz).trans (hI z y hyz).symm
  · rintro ⟨I, hI⟩
    apply continuous_def.mpr
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc : IsOpen (Subtype.val ⁻¹' cylinder I x.val : Set D) :=
      (cylinder_open I x.val).preimage continuous_subtype_val
    refine Filter.mem_of_superset (hc.mem_nhds ?_) ?_
    · exact Set.mem_pi.mpr (fun _ _ => rfl)
    · intro y hy
      have hh : f y = f x := hI y x (fun i hi => Set.mem_pi.mp hy i hi)
      change f y ∈ U
      rw [hh]
      exact hx

/-- If a readout is discontinuous on the actual compact domain, every
    finite probe list misses a genuine distinguishing pair in that domain. -/
theorem finite_probe_obstruction (D : Set (∀ i, A i))
    (hD : IsCompact D) (f : D → B) (h : ¬ Continuous f) :
    ∀ I : Finset ι, ∃ x y : D,
      (∀ i ∈ I, x.val i = y.val i) ∧ f x ≠ f y := by
  classical
  intro I
  by_contra hn
  apply h
  apply (finite_dependence_iff_continuous D hD f).mpr
  refine ⟨I, ?_⟩
  intro x y hxy
  by_contra hh
  exact hn ⟨x, y, hxy, hh⟩

end FiniteProbeLocality

namespace ActualKanStaging

open CategoryTheory CategoryTheory.Limits
open IntermediateExtension

universe u
variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
abbrev PSh (D : Type u) [SmallCategory D] := Dᵒᵖ ⥤ Type u

noncomputable abbrev leftKan (j : A ⥤ B) : PSh A ⥤ PSh B := j.op.lan
noncomputable abbrev rightKan (j : A ⥤ B) : PSh A ⥤ PSh B := j.op.ran

abbrev restrict (j : A ⥤ B) : PSh B ⥤ PSh A :=
  (Functor.whiskeringLeft Aᵒᵖ Bᵒᵖ (Type u)).obj j.op

noncomputable def kanMap (j : A ⥤ B) [j.Full] [j.Faithful] (W : PSh A) :
    (leftKan j).obj W ⟶ (rightKan j).obj W :=
  canonical (j.op.lanAdjunction (Type u)) (j.op.ranAdjunction (Type u)) W

noncomputable def inter (j : A ⥤ B) [j.Full] [j.Faithful] (W : PSh A) : PSh B :=
  image (kanMap j W)

noncomputable def compositeKanMap (j : A ⥤ B) (k : B ⥤ C)
    [j.Full] [j.Faithful] [k.Full] [k.Faithful] (W : PSh A) :
    (leftKan j ⋙ leftKan k).obj W ⟶ (rightKan j ⋙ rightKan k).obj W := by
  let b₁ := j.op.ranAdjunction (Type u)
  let b₂ := k.op.ranAdjunction (Type u)
  letI : IsIso ((b₂.comp b₁).counit.app W) := by
    rw [Adjunction.comp_counit_app]
    dsimp [b₁, b₂]
    infer_instance
  exact canonical ((j.op.lanAdjunction (Type u)).comp (k.op.lanAdjunction (Type u)))
      (b₂.comp b₁) W

/-- The installed Mathlib Kan adjoints on actual presheaf categories.
    The direct choice uses the two composed adjunctions, which are Kan
    adjunctions to the same composite restriction. -/
theorem kan_intermediate_staging (j : A ⥤ B) (k : B ⥤ C)
    [j.Full] [j.Faithful] [k.Full] [k.Faithful] (W : PSh A) :
    ∃ i : inter k (inter j W) ≅ image (compositeKanMap j k W),
      i.hom ≫ image.ι (compositeKanMap j k W) =
      image.ι (kanMap k (inter j W)) ≫ (rightKan k).map (image.ι (kanMap j W)) := by
  unfold inter kanMap compositeKanMap
  let b₁ := j.op.ranAdjunction (Type u)
  let b₂ := k.op.ranAdjunction (Type u)
  letI : IsIso ((b₂.comp b₁).counit.app W) := by
    rw [Adjunction.comp_counit_app]
    dsimp [b₁, b₂]
    infer_instance
  letI : (leftKan k).IsLeftAdjoint := (k.op.lanAdjunction (Type u)).isLeftAdjoint
  letI : (rightKan k).IsRightAdjoint := b₂.isRightAdjoint
  exact staged_image (j.op.lanAdjunction (Type u)) b₁
    (k.op.lanAdjunction (Type u)) b₂ W

end ActualKanStaging

namespace CoherentRecords

open CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {A : Type u} [SmallCategory A]
abbrev PSh (A : Type u) [SmallCategory A] := Aᵒᵖ ⥤ Type u

/-- Coherent joint records retain one shared base map, not two
    separately existing completions. This uses the actual pullback. -/
noncomputable def jointEquiv (N P Q B : PSh A) (f : P ⟶ B) (g : Q ⟶ B) :
    (N ⟶ pullback f g) ≃
      {p : (N ⟶ P) × (N ⟶ Q) // p.1 ≫ f = p.2 ≫ g} where
  toFun h := ⟨⟨h ≫ pullback.fst f g, h ≫ pullback.snd f g⟩, by
    rw [Category.assoc, Category.assoc, pullback.condition]⟩
  invFun p := pullback.lift p.val.1 p.val.2 p.property
  left_inv h := by apply pullback.hom_ext <;> simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> simp

/-- The genuine coproduct of tagged representable probes, constructed
    pointwise. Every tag retains its original scope and record. -/
def FreeTags (N : PSh A) : PSh A where
  obj a := Σ b : A, N.obj (op b) × (unop a ⟶ b)
  map f := fun v => ⟨v.1, v.2.1, f.unop ≫ v.2.2⟩
  map_id a := by
    funext v
    rcases v with ⟨b, n, t⟩
    have h : (𝟙 a).unop ≫ t = t := by simp
    exact congrArg (fun r => (⟨b, n, r⟩ : Σ b : A, N.obj (op b) × (unop a ⟶ b))) h
  map_comp f g := by
    funext v
    rcases v with ⟨b, n, t⟩
    have h : (f ≫ g).unop ≫ t = g.unop ≫ f.unop ≫ t := by
      simp [Category.assoc]
    exact congrArg (fun r => (⟨b, n, r⟩ : Σ b : A, N.obj (op b) × (unop _ ⟶ b))) h

def tagCover (N : PSh A) : FreeTags N ⟶ N where
  app a := fun v => N.map v.2.2.op v.2.1
  naturality := by
    intro a b f
    funext v
    change N.map (f.unop ≫ v.2.2).op v.2.1 = N.map f (N.map v.2.2.op v.2.1)
    simp [FunctorToTypes.map_comp_apply]

theorem tag_cover_onto (N : PSh A) (a : Aᵒᵖ) :
    Function.Surjective ((tagCover N).app a) := by
  intro n
  refine ⟨⟨unop a, n, 𝟙 (unop a)⟩, ?_⟩
  change N.map (𝟙 (unop a)).op n = n
  simp

theorem tag_cover_epi (N : PSh A) : Epi (tagCover N) := by
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro a
  exact (epi_iff_surjective _).mpr (tag_cover_onto N a)

/-- Each independent representable tag has its own genuine lifted
    record at its root; restrictions of those records give a
    coherent lift on the entire free tagged presentation. -/
theorem free_tags_lift (N E B : PSh A) (e : E ⟶ B)
    (he : ∀ a, Function.Surjective (e.app a)) (f : FreeTags N ⟶ B) :
    ∃ l : FreeTags N ⟶ E, l ≫ e = f := by
  classical
  have hex : ∀ (b : A) (n : N.obj (op b)),
      ∃ z : E.obj (op b), e.app (op b) z = f.app (op b) ⟨b, n, 𝟙 b⟩ :=
    fun b n => he (op b) (f.app (op b) ⟨b, n, 𝟙 b⟩)
  choose z hz using hex
  let l : FreeTags N ⟶ E :=
    { app := fun a v => E.map v.2.2.op (z v.1 v.2.1)
      naturality := by
        intro a b t
        funext v
        change E.map (t.unop ≫ v.2.2).op (z v.1 v.2.1) =
          E.map t (E.map v.2.2.op (z v.1 v.2.1))
        simp [FunctorToTypes.map_comp_apply] }
  refine ⟨l, ?_⟩
  ext a v
  change e.app a (E.map v.2.2.op (z v.1 v.2.1)) = f.app a v
  have en := FunctorToTypes.naturality _ _ e v.2.2.op (z v.1 v.2.1)
  have fn := FunctorToTypes.naturality _ _ f v.2.2.op
    ⟨v.1, v.2.1, 𝟙 v.1⟩
  rw [en, hz]
  change f.app a ⟨v.1, v.2.1, v.2.2 ≫ 𝟙 v.1⟩ =
    B.map v.2.2.op (f.app (op v.1) ⟨v.1, v.2.1, 𝟙 v.1⟩) at fn
  simp at fn
  exact fn.symm

theorem free_tags_projective (N : PSh A) : Projective (FreeTags N) := by
  constructor
  intro E B f e he
  apply free_tags_lift N E B e ?_ f
  intro a
  exact (epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app e).mp he a)

/-- Exact classification of full-family coherent lifting, by a
    splitting of the canonical, genuinely tagged probe cover. -/
theorem split_tag_cover_iff_projective (N : PSh A) :
    (∃ s : N ⟶ FreeTags N, s ≫ tagCover N = 𝟙 N) ↔ Projective N := by
  constructor
  · rintro ⟨s, hs⟩
    constructor
    intro E B f e he
    haveI : Projective (FreeTags N) := free_tags_projective N
    obtain ⟨t, ht⟩ := Projective.factors (tagCover N ≫ f) e
    exact ⟨s ≫ t, by rw [Category.assoc, ht, ← Category.assoc, hs, Category.id_comp]⟩
  · intro h
    haveI : Projective N := h
    haveI : Epi (tagCover N) := tag_cover_epi N
    exact Projective.factors (𝟙 N) (tagCover N)

/-- Independent local witness availability does not suffice: on a
    nonprojective probe presheaf its canonical tag cover is
    pointwise onto but has no coherent whole-family section. -/
theorem local_onto_not_coherent (N : PSh A) (h : ¬ Projective N) :
    (∀ a, Function.Surjective ((tagCover N).app a)) ∧
      ¬ ∃ s : N ⟶ FreeTags N, s ≫ tagCover N = 𝟙 N := by
  exact ⟨tag_cover_onto N, fun hs => h ((split_tag_cover_iff_projective N).mp hs)⟩

end CoherentRecords

namespace GeneratedProbeAlgebra

open CategoryTheory Opposite
open ProofPresheaf
universe u
variable {A C : Type u} [SmallCategory A] [SmallCategory C]

/-- Fixed actual typed fibers and finitary rule instances. Genuine
    dependent jointly typed premises must be encoded as such fibers. -/
structure Grammar (C : Type u) where
  Rule : Type u
  arity : Rule → ℕ
  input : (r : Rule) → Fin (arity r) → C
  output : Rule → C

variable (j : A ⥤ C) (W : PSh A) (S : Grammar C)

/-- One output probe is evaluated by a finite list of actual premise
    probes, followed by a local record-producing primitive recipe. -/
structure Recipe (r : S.Rule) (a : A) where
  count : ℕ
  which : Fin count → Fin (S.arity r)
  scope : Fin count → A
  probe : (i : Fin count) → j.obj (scope i) ⟶ S.input r (which i)
  decode : ((i : Fin count) → W.obj (op (scope i))) → W.obj (op a)

def Recipe.run {r : S.Rule} {a : A} (t : Recipe j W S r a)
    (v : ∀ i, (RightExt j W).obj (op (S.input r i))) : W.obj (op a) :=
  t.decode fun i => (v (t.which i)).app (op (t.scope i)) (t.probe i)

/-- Genuine local naturality checks, at the qualified typed operations. -/
structure Recipes where
  recipe : (r : S.Rule) → (a : A) → (j.obj a ⟶ S.output r) → Recipe j W S r a
  naturality : ∀ (r : S.Rule) {a b : A} (f : a ⟶ b) (s : j.obj b ⟶ S.output r)
      (v : ∀ i, (RightExt j W).obj (op (S.input r i))),
    (recipe r a (j.map f ≫ s)).run j W S v =
      W.map f.op ((recipe r b s).run j W S v)

/-- The resulting coherent-family operation is derived from the
    primitive probe recipes; its input records must be jointly typed. -/
def interpretRule (R : Recipes j W S) (r : S.Rule)
    (v : ∀ i, (RightExt j W).obj (op (S.input r i))) :
      (RightExt j W).obj (op (S.output r)) where
  app a := fun s => (R.recipe r (unop a) s).run j W S v
  naturality := by
    intro a b f
    funext s
    exact R.naturality r f.unop s v

/-- Actual finite generated terms; no oracle for mixed proof existence.
    This is the free raw term grammar before extra proof equations. -/
inductive Tree : C → Type u
  | given (a : A) (w : W.obj (op a)) : Tree (j.obj a)
  | subst {x y : C} (σ : x ⟶ y) (t : Tree y) : Tree x
  | infer (r : S.Rule) (t : ∀ i, Tree (S.input r i)) : Tree (S.output r)

variable [j.Full] [j.Faithful]

noncomputable def evaluate (R : Recipes j W S) :
    ∀ {x}, Tree j W S x → (RightExt j W).obj (op x)
  | _, .given a w => extendAt j W a w
  | _, .subst σ t => (RightExt j W).map σ.op (evaluate R t)
  | _, .infer r t => interpretRule j W S R r (fun i => evaluate R (t i))

def Generated (R : Recipes j W S) (x : C) :
    Set ((RightExt j W).obj (op x)) := Set.range (evaluate j W S R (x := x))

/-- Even a mixed derivation returning to an original scope yields
    an actual old record, and local embedding retracts there. -/
noncomputable def decodeOld (R : Recipes j W S) (a : A)
    (t : Tree j W S (j.obj a)) : W.obj (op a) :=
  readAt j W a (evaluate j W S R t)

theorem decode_local (R : Recipes j W S) (a : A) (w : W.obj (op a)) :
    decodeOld j W S R a (.given a w) = w := by
  exact read_extend j W a w

theorem old_records_embedded (R : Recipes j W S) (a : A) :
    Function.Injective (fun w : W.obj (op a) => evaluate j W S R (.given a w)) := by
  intro w z h
  have hh := congrArg (readAt j W a) h
  exact (decode_local j W S R a w).symm.trans (hh.trans (decode_local j W S R a z))

theorem generated_old_exact (R : Recipes j W S) (a : A) :
    Generated j W S R (j.obj a) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  exact ⟨.given a (readAt j W a v), extend_read j W a v⟩

/-- Independently chosen representatives can only be combined because
    each actual instance is total on the fixed jointly typed fibers. -/
structure Closed (R : Recipes j W S)
    (K : ∀ x, Set ((RightExt j W).obj (op x))) : Prop where
  given : ∀ a w, extendAt j W a w ∈ K (j.obj a)
  subst : ∀ {x y : C} (σ : x ⟶ y) (v), v ∈ K y → (RightExt j W).map σ.op v ∈ K x
  infer : ∀ (r : S.Rule) (v : ∀ i, (RightExt j W).obj (op (S.input r i))),
    (∀ i, v i ∈ K (S.input r i)) → interpretRule j W S R r v ∈ K (S.output r)

theorem generated_closed (R : Recipes j W S) :
    Closed j W S R (Generated j W S R) := by
  constructor
  · intro a w
    exact ⟨.given a w, rfl⟩
  · intro x y σ v hv
    obtain ⟨t, rfl⟩ := hv
    exact ⟨.subst σ t, rfl⟩
  · intro r v hv
    classical
    choose t ht using hv
    have h : (fun i => evaluate j W S R (t i)) = v := funext ht
    refine ⟨.infer r t, ?_⟩
    change interpretRule j W S R r (fun i => evaluate j W S R (t i)) =
      interpretRule j W S R r v
    rw [h]

theorem generated_least (R : Recipes j W S)
    (K : ∀ x, Set ((RightExt j W).obj (op x))) (hk : Closed j W S R K) :
    ∀ x, Generated j W S R x ⊆ K x := by
  intro x v hv
  rcases hv with ⟨t, rfl⟩
  induction t with
  | given a w => exact hk.given a w
  | subst σ t ih => exact hk.subst σ _ ih
  | infer r t ih => exact hk.infer r _ ih

/-- Uniform readout equality is a congruence of genuine generated
    typed operations. It need not be original proof-term equality. -/
theorem inferred_probe_congruence (R : Recipes j W S) (r : S.Rule)
    (t t' : ∀ i, Tree j W S (S.input r i))
    (he : ∀ i, evaluate j W S R (t i) = evaluate j W S R (t' i)) :
    evaluate j W S R (.infer r t) = evaluate j W S R (.infer r t') := by
  change interpretRule j W S R r (fun i => evaluate j W S R (t i)) =
    interpretRule j W S R r (fun i => evaluate j W S R (t' i))
  rw [show (fun i => evaluate j W S R (t i)) =
    (fun i => evaluate j W S R (t' i)) from funext he]

/-- A later actual readout separating two generated terms in the
    identified probe fiber cannot factor through this quotient. -/
theorem later_distinction_obstruction (R : Recipes j W S) {x : C}
    {B : Type u} (m : Tree j W S x → B) (t t' : Tree j W S x)
    (he : evaluate j W S R t = evaluate j W S R t') (hne : m t ≠ m t') :
    ¬ ∃ f : (RightExt j W).obj (op x) → B, ∀ t, f (evaluate j W S R t) = m t := by
  rintro ⟨f, hf⟩
  exact hne ((hf t).symm.trans ((congrArg f he).trans (hf t')))

end GeneratedProbeAlgebra
