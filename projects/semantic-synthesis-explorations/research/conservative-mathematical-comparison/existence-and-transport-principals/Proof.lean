import Mathlib
open CategoryTheory
namespace PrincipalExistence
universe u v w u' v' w'
structure PS (C : Type u) [Category.{v} C] where
  obj : C → Type w
  act : {x y : C} → (x ⟶ y) → obj y → obj x
  act_id : ∀ (x : C) (p : obj x), act (𝟙 x) p = p
  act_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (p : obj z),
    act (f ≫ g) p = act f (act g p)
section Native
variable {C : Type u} [Category.{v} C]
structure Selector (P : PS C) (x : C) (p : P.obj x) where
  pick : ∀ z : C, P.obj z → (z ⟶ x)
  evaluate : ∀ z q, P.act (pick z q) p = q
  natural : ∀ {z y : C} (f : z ⟶ y) (q : P.obj y),
    pick z (P.act f q) = f ≫ pick y q
def NativeRepresentable (P : PS C) : Prop :=
  ∃ (x : C) (p : P.obj x), ∀ z : C,
    Function.Bijective (fun f : z ⟶ x => P.act f p)
def Cauchy (P : PS C) : Prop :=
  ∃ (x : C) (p : P.obj x), Nonempty (Selector P x p)
def NormalRecord (P : PS C) (x : C) (p : P.obj x) (e : x ⟶ x) : Prop :=
  P.act e p = p ∧
  (∀ (z : C) (q : P.obj z), ∃ f : z ⟶ x, P.act f p = q) ∧
  ∀ {z : C} (f g : z ⟶ x), P.act f p = P.act g p → f ≫ e = g ≫ e
theorem selector_normal (P : PS C) {x : C} {p : P.obj x} (s : Selector P x p) :
    NormalRecord P x p (s.pick x p) := by
  refine ⟨s.evaluate _ _, fun z q => ⟨s.pick z q, s.evaluate _ _⟩, ?_⟩
  intro z f g h
  rw [← s.natural f p, ← s.natural g p,h]
theorem normal_idempotent (P : PS C) {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) : e ≫ e = e := by
  have h₁ := h.2.2 e (𝟙 x) (by rw [h.1,P.act_id])
  simpa using h₁
noncomputable def normalSelector (P : PS C) {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) : Selector P x p where
  pick z q := Classical.choose (h.2.1 z q) ≫ e
  evaluate z q := by
    rw [P.act_comp]
    exact (congrArg (P.act (Classical.choose (h.2.1 z q))) h.1).trans (Classical.choose_spec (h.2.1 z q))
  natural {z y} f q := by
    rw [← Category.assoc]
    apply h.2.2
    rw [Classical.choose_spec (h.2.1 z (P.act f q)),P.act_comp,Classical.choose_spec (h.2.1 y q)]
theorem cauchy_iff_normal (P : PS C) :
    Cauchy P ↔ ∃ (x : C) (p : P.obj x) (e : x ⟶ x), NormalRecord P x p e := by
  constructor
  · rintro ⟨x,p,⟨s⟩⟩
    exact ⟨x,p,s.pick x p,selector_normal P s⟩
  · rintro ⟨x,p,e,h⟩
    exact ⟨x,p,⟨normalSelector P h⟩⟩
def NormalHom (x z : C) (e : x ⟶ x) := {f : z ⟶ x // f ≫ e = f}
theorem normal_hom_bijective (P : PS C) {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) (z : C) :
    Function.Bijective (fun f : NormalHom x z e => P.act f.1 p) := by
  constructor
  · intro f g heq
    apply Subtype.ext
    rw [← f.2,← g.2]
    exact h.2.2 _ _ heq
  · intro q
    obtain ⟨f,hf⟩ := h.2.1 z q
    refine ⟨⟨f ≫ e, by rw [Category.assoc,normal_idempotent P h]⟩,?_⟩
    change P.act (f ≫ e) p = q
    rw [P.act_comp,h.1,hf]
theorem normal_selector_value (P : PS C) {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) :
    (normalSelector P h).pick x p = e := by
  change Classical.choose (h.2.1 x p) ≫ e = e
  have hh := h.2.2 (Classical.choose (h.2.1 x p)) (𝟙 x)
    (by rw [Classical.choose_spec (h.2.1 x p),P.act_id])
  simpa using hh
theorem selector_implies_normalized (P : PS C) {x : C} {p : P.obj x} (s : Selector P x p)
    (y : C) (q : P.obj y) :
    s.pick y q ≫ s.pick x p = s.pick y q := by
  rw [← s.natural (s.pick y q) p,s.evaluate]
theorem split_normal_is_represented (P : PS C) {x z : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) (r : x ⟶ z) (s : z ⟶ x)
    (hrs : r ≫ s = e) (hsr : s ≫ r = 𝟙 z) :
    ∀ y : C, Function.Bijective (fun f : y ⟶ z => P.act f (P.act s p)) := by
  intro y
  constructor
  · intro a b hab
    have he : P.act (a ≫ s) p = P.act (b ≫ s) p := by rw [P.act_comp,P.act_comp]; exact hab
    have hh := h.2.2 (a ≫ s) (b ≫ s) he
    rw [← hrs,Category.assoc,Category.assoc,← Category.assoc s r s,hsr,Category.id_comp] at hh
    have hh' := congrArg (fun k : y ⟶ x => k ≫ r) hh
    simpa [Category.assoc,hsr] using hh'
  · intro q
    obtain ⟨a,ha⟩ := h.2.1 y q
    refine ⟨a ≫ r,?_⟩
    change P.act (a ≫ r) (P.act s p) = q
    rw [← P.act_comp,Category.assoc,hrs,P.act_comp,h.1,ha]
theorem represented_normal_splits (P : PS C) {x z : C} {p : P.obj x} {q : P.obj z}
    {e : x ⟶ x} (h : NormalRecord P x p e)
    (hq : ∀ y : C, Function.Bijective (fun f : y ⟶ z => P.act f q)) :
    ∃ (r : x ⟶ z) (s : z ⟶ x), r ≫ s = e ∧ s ≫ r = 𝟙 z := by
  obtain ⟨r,hr⟩ := (hq x).2 p
  let s := (normalSelector P h).pick z q
  have hs : P.act s p = q := (normalSelector P h).evaluate _ _
  refine ⟨r,s,?_,?_⟩
  · have hh := (normalSelector P h).natural r q
    change P.act r q = p at hr
    rw [hr,normal_selector_value P h] at hh
    exact hh.symm
  · apply (hq z).1
    change P.act (s ≫ r) q = P.act (𝟙 z) q
    change P.act r q = p at hr
    rw [P.act_comp,hr,hs,P.act_id]
theorem native_iff_normal_split (P : PS C) {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : NormalRecord P x p e) :
    NativeRepresentable P ↔ ∃ (z : C) (r : x ⟶ z) (s : z ⟶ x),
      r ≫ s = e ∧ s ≫ r = 𝟙 z := by
  constructor
  · rintro ⟨z,q,hq⟩
    obtain ⟨r,s,h1,h2⟩ := represented_normal_splits P h hq
    exact ⟨z,r,s,h1,h2⟩
  · rintro ⟨z,r,s,h1,h2⟩
    exact ⟨z,P.act s p,split_normal_is_represented P h r s h1 h2⟩
theorem represented_is_cauchy (P : PS C) (h : NativeRepresentable P) : Cauchy P := by
  obtain ⟨x,p,hq⟩ := h
  apply (cauchy_iff_normal P).mpr
  refine ⟨x,p,𝟙 x,P.act_id _ _,fun z q => (hq z).2 q,?_⟩
  intro z f g hg
  have he := (hq z).1 hg
  exact congrArg (fun k : z ⟶ x => k ≫ 𝟙 x) he
theorem mono_normal_is_principal (P : PS C) {x : C} {p : P.obj x}
    {e : x ⟶ x} (h : NormalRecord P x p e) [Mono e] :
    NativeRepresentable P := by
  have he : e = 𝟙 x := by
    apply (cancel_mono e).mp
    rw [normal_idempotent P h,Category.id_comp]
  exact (native_iff_normal_split P h).mpr ⟨x,𝟙 x,𝟙 x,by simp [he],by simp⟩
end Native
section Transport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
abbrev LanRep (U : C ⥤ D) (P : PS C) (y : D) :=
  Σ x : C, (y ⟶ U.obj x) × P.obj x
inductive LanRel (U : C ⥤ D) (P : PS C) (y : D) :
    LanRep U P y → LanRep U P y → Prop
  | step {x z : C} (f : x ⟶ z) (a : y ⟶ U.obj x) (p : P.obj z) :
    LanRel U P y ⟨x,a,P.act f p⟩ ⟨z,a ≫ U.map f,p⟩
def LanObj (U : C ⥤ D) (P : PS C) (y : D) :=
  Quotient (Relation.EqvGen.setoid (LanRel U P y))
def lanMk (U : C ⥤ D) (P : PS C) {y : D} (r : LanRep U P y) :
    LanObj U P y := Quotient.mk _ r
theorem lanMk_eq_iff (U : C ⥤ D) (P : PS C) {y : D} (a b : LanRep U P y) :
    lanMk U P a = lanMk U P b ↔ Relation.EqvGen (LanRel U P y) a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem lanMk_rel (U : C ⥤ D) (P : PS C) {y : D} {a b : LanRep U P y}
    (h : LanRel U P y a b) : lanMk U P a = lanMk U P b :=
  Quotient.sound (Relation.EqvGen.rel _ _ h)
def preLanRep {U : C ⥤ D} {P : PS C} {y z : D} (f : y ⟶ z) :
    LanRep U P z → LanRep U P y
  | ⟨x,a,p⟩ => ⟨x,f ≫ a,p⟩
theorem preLanRep_rel {U : C ⥤ D} {P : PS C} {y z : D}
    (f : y ⟶ z) {a b : LanRep U P z} (h : LanRel U P z a b) :
    LanRel U P y (preLanRep f a) (preLanRep f b) := by
  cases h with
  | step g a p =>
    simp [preLanRep, ← Category.assoc]
    exact LanRel.step g (f ≫ a) p
theorem preLanRep_eqv {U : C ⥤ D} {P : PS C} {y z : D}
    (f : y ⟶ z) {a b : LanRep U P z} (h : Relation.EqvGen (LanRel U P z) a b) :
    Relation.EqvGen (LanRel U P y) (preLanRep f a) (preLanRep f b) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (preLanRep_rel f h)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
def lanAct {U : C ⥤ D} {P : PS C} {y z : D} (f : y ⟶ z) :
    LanObj U P z → LanObj U P y :=
  Quotient.lift (fun r => lanMk U P (preLanRep f r)) (fun _ _ h => Quotient.sound (preLanRep_eqv f h))
theorem lanAct_mk {U : C ⥤ D} {P : PS C} {y z : D} (f : y ⟶ z)
    (a : LanRep U P z) : lanAct f (lanMk U P a) = lanMk U P (preLanRep f a) := rfl
def Lan (U : C ⥤ D) (P : PS C) : PS D where
  obj := LanObj U P
  act := lanAct
  act_id y q := by
    refine Quotient.inductionOn q ?_
    rintro ⟨x,a,p⟩
    change lanMk U P ⟨x,𝟙 y ≫ a,p⟩ = lanMk U P ⟨x,a,p⟩
    rw [Category.id_comp]
  act_comp f g q := by
    refine Quotient.inductionOn q ?_
    rintro ⟨x,a,p⟩
    change lanMk U P ⟨x,(f ≫ g) ≫ a,p⟩ = lanMk U P ⟨x,f ≫ (g ≫ a),p⟩
    rw [Category.assoc]
def lanUnit (U : C ⥤ D) (P : PS C) (x : C) (p : P.obj x) :
    (Lan U P).obj (U.obj x) := lanMk U P ⟨x,𝟙 (U.obj x),p⟩
theorem lanUnit_natural (U : C ⥤ D) (P : PS C) {x z : C} (f : x ⟶ z) (p : P.obj z) :
    lanUnit U P x (P.act f p) = (Lan U P).act (U.map f) (lanUnit U P z p) := by
  change lanMk U P ⟨x,𝟙 (U.obj x),P.act f p⟩ =
    lanMk U P ⟨z,U.map f ≫ 𝟙 (U.obj z),p⟩
  rw [Category.comp_id,← Category.id_comp (U.map f)]
  exact lanMk_rel U P (LanRel.step f (𝟙 _) p)
theorem lanRep_from_unit (U : C ⥤ D) (P : PS C) {y : D} (x : C) (a : y ⟶ U.obj x) (p : P.obj x) :
    (Lan U P).act a (lanUnit U P x p) = lanMk U P ⟨x,a,p⟩ := by
  change lanMk U P ⟨x,a ≫ 𝟙 _,p⟩ = lanMk U P ⟨x,a,p⟩
  rw [Category.comp_id]
section Comparison
variable {U : C ⥤ D} {P : PS C} {K : PS D}
structure PSComparison (U : C ⥤ D) (P : PS C) (K : PS D) where
  τ : ∀ x : C, P.obj x → K.obj (U.obj x)
  natural : ∀ {x z : C} (f : x ⟶ z) (p : P.obj z),
    τ x (P.act f p) = K.act (U.map f) (τ z p)
def repValue (c : PSComparison U P K) {y : D} : LanRep U P y → K.obj y
  | ⟨x,a,p⟩ => K.act a (c.τ x p)
theorem repValue_rel (c : PSComparison U P K) {y : D} {a b : LanRep U P y}
    (h : LanRel U P y a b) : repValue c a = repValue c b := by
  cases h with
  | step f a p => simp [repValue,c.natural,K.act_comp]
theorem repValue_eqv (c : PSComparison U P K) {y : D} {a b : LanRep U P y}
    (h : Relation.EqvGen (LanRel U P y) a b) : repValue c a = repValue c b := by
  induction h with
  | rel _ _ h => exact repValue_rel c h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
def comparison (c : PSComparison U P K) (y : D) : (Lan U P).obj y → K.obj y :=
  Quotient.lift (repValue c) (fun _ _ h => repValue_eqv c h)
theorem compare_unit (c : PSComparison U P K) (x : C) (p : P.obj x) :
    comparison c (U.obj x) (lanUnit U P x p) = c.τ x p := by
  change K.act (𝟙 _) (c.τ x p) = _
  rw [K.act_id]
theorem compare_natural (c : PSComparison U P K) {y z : D} (f : y ⟶ z) (q : (Lan U P).obj z) :
    comparison c y ((Lan U P).act f q) = K.act f (comparison c z q) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨x,a,p⟩
  change K.act (f ≫ a) (c.τ x p) = K.act f (K.act a (c.τ x p))
  exact K.act_comp _ _ _
theorem compare_surj_iff_actual_rep (c : PSComparison U P K) (y : D) :
    Function.Surjective (comparison c y) ↔ ∀ q : K.obj y, ∃ r : LanRep U P y, repValue c r = q := by
  constructor
  · intro h q
    obtain ⟨l,hl⟩ := h q
    revert hl
    refine Quotient.inductionOn l ?_
    intro r hr
    exact ⟨r,hr⟩
  · intro h q
    obtain ⟨r,hr⟩ := h q
    exact ⟨lanMk U P r,hr⟩
theorem compare_inj_iff_native_zigzag (c : PSComparison U P K) (y : D) :
    Function.Injective (comparison c y) ↔ ∀ (a b : LanRep U P y),
      repValue c a = repValue c b → Relation.EqvGen (LanRel U P y) a b := by
  constructor
  · intro h a b hab
    exact Quotient.exact (h hab)
  · intro h a b
    refine Quotient.inductionOn₂ a b ?_
    intro r s hrs
    exact Quotient.sound (h r s hrs)
theorem compare_bij_iff_exact_reps (c : PSComparison U P K) (y : D) :
    Function.Bijective (comparison c y) ↔
    (∀ q : K.obj y, ∃ r : LanRep U P y, repValue c r = q) ∧
    ∀ a b : LanRep U P y, repValue c a = repValue c b →
      Relation.EqvGen (LanRel U P y) a b := by
  constructor
  · intro h
    exact ⟨(compare_surj_iff_actual_rep c y).mp h.2,(compare_inj_iff_native_zigzag c y).mp h.1⟩
  · intro h
    exact ⟨(compare_inj_iff_native_zigzag c y).mpr h.2,(compare_surj_iff_actual_rep c y).mpr h.1⟩
end Comparison
end Transport
section Components
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
abbrev Elem (P : PS C) := Σ x : C, P.obj x
inductive ElemRel (P : PS C) : Elem P → Elem P → Prop
  | step {x z : C} (f : x ⟶ z) (p : P.obj z) :
    ElemRel P ⟨x,P.act f p⟩ ⟨z,p⟩
def Comp (P : PS C) := Quotient (Relation.EqvGen.setoid (ElemRel P))
def compMk (P : PS C) (x : C) (p : P.obj x) : Comp P :=
  Quotient.mk _ ⟨x,p⟩
theorem compMk_action (P : PS C) {x z : C} (f : x ⟶ z) (p : P.obj z) :
    compMk P x (P.act f p) = compMk P z p :=
  Quotient.sound (Relation.EqvGen.rel _ _ (ElemRel.step f p))
theorem compMk_eq_iff (P : PS C) (x z : C) (p : P.obj x) (q : P.obj z) :
    compMk P x p = compMk P z q ↔ Relation.EqvGen (ElemRel P) ⟨x,p⟩ ⟨z,q⟩ :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
variable (U : C ⥤ D) (P : PS C)
def repComp {y : D} (r : LanRep U P y) : Comp P := compMk P r.1 r.2.2
theorem repComp_rel {y : D} {r s : LanRep U P y} (h : LanRel U P y r s) :
    repComp U P r = repComp U P s := by
  cases h with
  | step f a p => exact compMk_action P f p
theorem repComp_eqv {y : D} {r s : LanRep U P y}
    (h : Relation.EqvGen (LanRel U P y) r s) : repComp U P r = repComp U P s := by
  induction h with
  | rel _ _ h => exact repComp_rel U P h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
def lanCompAt (y : D) : (Lan U P).obj y → Comp P :=
  Quotient.lift (repComp U P) (fun _ _ h => repComp_eqv U P h)
theorem lanCompAt_action {y z : D} (f : y ⟶ z) (p : (Lan U P).obj z) :
    lanCompAt U P y ((Lan U P).act f p) = lanCompAt U P z p := by
  refine Quotient.inductionOn p ?_
  rintro ⟨x,a,q⟩
  rfl
def elemBack (r : Elem (Lan U P)) : Comp P := lanCompAt U P r.1 r.2
theorem elemBack_eqv {r s : Elem (Lan U P)}
    (h : Relation.EqvGen (ElemRel (Lan U P)) r s) :
    elemBack U P r = elemBack U P s := by
  induction h with
  | rel _ _ h =>
    cases h with
    | step f p => exact lanCompAt_action U P f p
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
def compBack : Comp (Lan U P) → Comp P :=
  Quotient.lift (elemBack U P) (fun _ _ h => elemBack_eqv U P h)
def elemFwd (r : Elem P) : Comp (Lan U P) :=
  compMk (Lan U P) (U.obj r.1) (lanUnit U P r.1 r.2)
theorem elemFwd_eqv {r s : Elem P} (h : Relation.EqvGen (ElemRel P) r s) :
    elemFwd U P r = elemFwd U P s := by
  induction h with
  | rel _ _ h =>
    cases h with
    | step f p =>
      simp only [elemFwd,lanUnit_natural]
      exact compMk_action (Lan U P) (U.map f) (lanUnit U P _ p)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
def compFwd : Comp P → Comp (Lan U P) :=
  Quotient.lift (elemFwd U P) (fun _ _ h => elemFwd_eqv U P h)
theorem comp_back_fwd (q : Comp P) : compBack U P (compFwd U P q) = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨x,p⟩
  rfl
theorem comp_fwd_back (q : Comp (Lan U P)) :
    compFwd U P (compBack U P q) = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨y,p⟩
  refine Quotient.inductionOn p ?_
  rintro ⟨x,a,s⟩
  change compMk (Lan U P) (U.obj x) (lanUnit U P x s) =
    compMk (Lan U P) y (lanMk U P ⟨x,a,s⟩)
  rw [← lanRep_from_unit U P x a s,compMk_action]
def lanComponentsEquiv : Comp P ≃ Comp (Lan U P) where
  toFun := compFwd U P
  invFun := compBack U P
  left_inv := comp_back_fwd U P
  right_inv := comp_fwd_back U P
theorem any_selector_connected (P : PS C) {x : C} {p : P.obj x}
    (s : Selector P x p) (y : C) (q : P.obj y) :
    compMk P y q = compMk P x p := by
  rw [← s.evaluate y q,compMk_action]
end Components
section SelectorTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable (U : C ⥤ D) (P : PS C) {x : C} {p : P.obj x}
def selectRep (s : Selector P x p) {y : D} (r : LanRep U P y) : y ⟶ U.obj x :=
  r.2.1 ≫ U.map (s.pick r.1 r.2.2)
theorem selectRep_rel (s : Selector P x p) {y : D} {a b : LanRep U P y}
    (h : LanRel U P y a b) : selectRep U P s a = selectRep U P s b := by
  cases h with
  | step f a q => simp [selectRep,s.natural,U.map_comp,Category.assoc]
theorem selectRep_eqv (s : Selector P x p) {y : D} {a b : LanRep U P y}
    (h : Relation.EqvGen (LanRel U P y) a b) : selectRep U P s a = selectRep U P s b := by
  induction h with
  | rel _ _ h => exact selectRep_rel U P s h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
def selectLanAt (s : Selector P x p) (y : D) : (Lan U P).obj y → (y ⟶ U.obj x) :=
  Quotient.lift (selectRep U P s) (fun _ _ h => selectRep_eqv U P s h)
def lanSelector (s : Selector P x p) : Selector (Lan U P) (U.obj x) (lanUnit U P x p) where
  pick := selectLanAt U P s
  evaluate y q := by
    refine Quotient.inductionOn q ?_
    rintro ⟨z,a,t⟩
    change (Lan U P).act (a ≫ U.map (s.pick z t)) (lanUnit U P x p) = lanMk U P ⟨z,a,t⟩
    rw [lanRep_from_unit]
    have he := lanMk_rel U P (LanRel.step (s.pick z t) a p)
    rw [s.evaluate] at he
    exact he.symm
  natural {y z} f q := by
    refine Quotient.inductionOn q ?_
    rintro ⟨s',a,t⟩
    change (f ≫ a) ≫ U.map (s.pick s' t) = f ≫ a ≫ U.map (s.pick s' t)
    exact Category.assoc _ _ _
theorem lan_cauchy_preserved (h : Cauchy P) : Cauchy (Lan U P) := by
  obtain ⟨x,p,⟨s⟩⟩ := h
  exact ⟨U.obj x,lanUnit U P x p,⟨lanSelector U P s⟩⟩

section FullFaithful
variable [U.Full] [U.Faithful]
noncomputable def preimageRep (z : C) (r : LanRep U P (U.obj z)) : P.obj z :=
  P.act (U.preimage r.2.1) r.2.2
theorem preimageRep_rel (z : C) {a b : LanRep U P (U.obj z)}
    (h : LanRel U P (U.obj z) a b) : preimageRep U P z a = preimageRep U P z b := by
  cases h with
  | step f a q =>
    have he : U.preimage (a ≫ U.map f) = U.preimage a ≫ f := by
      apply U.map_injective
      simp
    change P.act (U.preimage a) (P.act f q) = P.act (U.preimage (a ≫ U.map f)) q
    rw [he,P.act_comp]
theorem preimageRep_eqv (z : C) {a b : LanRep U P (U.obj z)}
    (h : Relation.EqvGen (LanRel U P (U.obj z)) a b) :
    preimageRep U P z a = preimageRep U P z b := by
  induction h with
  | rel _ _ h => exact preimageRep_rel U P z h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
noncomputable def unitInv (z : C) : (Lan U P).obj (U.obj z) → P.obj z :=
  Quotient.lift (preimageRep U P z) (fun _ _ h => preimageRep_eqv U P z h)
theorem unitInv_unit (z : C) (q : P.obj z) :
    unitInv U P z (lanUnit U P z q) = q := by
  change P.act (U.preimage (𝟙 (U.obj z))) q = q
  have he : U.preimage (𝟙 (U.obj z)) = 𝟙 z := by
    apply U.map_injective
    simp
  rw [he,P.act_id]
theorem unit_unitInv (z : C) (q : (Lan U P).obj (U.obj z)) :
    lanUnit U P z (unitInv U P z q) = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨x,a,p⟩
  change lanMk U P ⟨z,𝟙 _,P.act (U.preimage a) p⟩ = lanMk U P ⟨x,a,p⟩
  have he := lanMk_rel U P (LanRel.step (U.preimage a) (𝟙 (U.obj z)) p)
  simpa using he
noncomputable def lanUnitEquiv (z : C) : P.obj z ≃ (Lan U P).obj (U.obj z) where
  toFun := lanUnit U P z
  invFun := unitInv U P z
  left_inv := unitInv_unit U P z
  right_inv := unit_unitInv U P z
noncomputable def reflectSelector (s : Selector (Lan U P) (U.obj x) (lanUnit U P x p)) :
    Selector P x p where
  pick z q := U.preimage (s.pick (U.obj z) (lanUnit U P z q))
  evaluate z q := by
    apply (lanUnitEquiv U P z).injective
    change lanUnit U P z (P.act (U.preimage (s.pick (U.obj z) (lanUnit U P z q))) p) =
      lanUnit U P z q
    rw [lanUnit_natural,U.map_preimage,s.evaluate]
  natural {z y} f q := by
    apply U.map_injective
    rw [U.map_comp,U.map_preimage,U.map_preimage,lanUnit_natural,s.natural]
omit [U.Full] [U.Faithful] in
theorem selector_through_record {y : D} {q : (Lan U P).obj y}
    (s : Selector (Lan U P) y q) (a : y ⟶ U.obj x)
    (ha : (Lan U P).act a (lanUnit U P x p) = q) :
    Nonempty (Selector (Lan U P) (U.obj x) (lanUnit U P x p)) := by
  refine ⟨⟨fun z w => s.pick z w ≫ a,?_,?_⟩⟩
  · intro z w
    rw [(Lan U P).act_comp,ha,s.evaluate]
  · intro z t f w
    change s.pick z ((Lan U P).act f w) ≫ a = f ≫ s.pick t w ≫ a
    rw [s.natural,Category.assoc]
theorem lan_cauchy_reflected (h : Cauchy (Lan U P)) : Cauchy P := by
  obtain ⟨y,q,⟨s⟩⟩ := h
  have hex : ∃ r : LanRep U P y, lanMk U P r = q := by
    refine Quotient.inductionOn q ?_
    intro r
    exact ⟨r,rfl⟩
  obtain ⟨⟨x,a,p⟩,ha⟩ := hex
  obtain ⟨t⟩ := selector_through_record U P s a ((lanRep_from_unit U P x a p).trans ha)
  exact ⟨x,p,⟨reflectSelector U P t⟩⟩
theorem lan_cauchy_iff (U : C ⥤ D) [U.Full] [U.Faithful] (P : PS C) :
    Cauchy (Lan U P) ↔ Cauchy P :=
  ⟨lan_cauchy_reflected U P, lan_cauchy_preserved U P⟩
end FullFaithful
end SelectorTransport
section Families
universe i
variable {C : Type u} [Category.{v} C] (P : PS C)
def Component (c : Comp P) : PS C where
  obj x := {p : P.obj x // compMk P x p = c}
  act f p := ⟨P.act f p.1, (compMk_action P f p.1).trans p.2⟩
  act_id x p := Subtype.ext (P.act_id x p.1)
  act_comp f g p := Subtype.ext (P.act_comp f g p.1)
structure PrincipalFamily (P : PS C) (I : Type i) where
  grade : I → C
  label : ∀ i, P.obj (grade i)
  complete : ∀ z : C,
    Function.Bijective (fun t : Σ i : I, (z ⟶ grade i) => P.act t.2 (label t.1))
variable {P}
noncomputable def familyEquiv {I : Type i} (F : PrincipalFamily P I) (z : C) :
    (Σ i : I, z ⟶ F.grade i) ≃ P.obj z := Equiv.ofBijective _ (F.complete z)
noncomputable def familyIndex {I : Type i} (F : PrincipalFamily P I) (z : C) (q : P.obj z) : I :=
  ((familyEquiv F z).symm q).1
theorem familyRep_natural {I : Type i} (F : PrincipalFamily P I) {x z : C}
    (f : x ⟶ z) (q : P.obj z) :
    (familyEquiv F x).symm (P.act f q) =
      ⟨((familyEquiv F z).symm q).1,f ≫ ((familyEquiv F z).symm q).2⟩ := by
  apply (familyEquiv F x).injective
  rw [Equiv.apply_symm_apply]
  change P.act f q = P.act (f ≫ ((familyEquiv F z).symm q).2) (F.label ((familyEquiv F z).symm q).1)
  rw [P.act_comp]
  have hh := (familyEquiv F z).apply_symm_apply q
  change P.act ((familyEquiv F z).symm q).2 (F.label ((familyEquiv F z).symm q).1) = q at hh
  rw [hh]
theorem familyIndex_action {I : Type i} (F : PrincipalFamily P I) {x z : C}
    (f : x ⟶ z) (q : P.obj z) :
    familyIndex F x (P.act f q) = familyIndex F z q := by
  exact congrArg Sigma.fst (familyRep_natural F f q)
theorem familyIndex_label {I : Type i} (F : PrincipalFamily P I) (a : I) :
    familyIndex F (F.grade a) (F.label a) = a := by
  have hh : (familyEquiv F (F.grade a)).symm (F.label a) = ⟨a,𝟙 _⟩ := by
    apply (familyEquiv F (F.grade a)).injective
    rw [Equiv.apply_symm_apply]
    change F.label a = P.act (𝟙 _) (F.label a)
    rw [P.act_id]
  exact congrArg Sigma.fst hh
theorem familyIndex_eqv {I : Type i} (F : PrincipalFamily P I) {a b : Elem P}
    (h : Relation.EqvGen (ElemRel P) a b) :
    familyIndex F a.1 a.2 = familyIndex F b.1 b.2 := by
  induction h with
  | rel _ _ h =>
    cases h with
    | step f p => exact familyIndex_action F f p
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
noncomputable def componentIndex {I : Type i} (F : PrincipalFamily P I) :
    Comp P → I :=
  Quotient.lift (fun a => familyIndex F a.1 a.2) (fun _ _ h => familyIndex_eqv F h)
theorem family_label_component_index {I : Type i} (F : PrincipalFamily P I) (a : I) :
    componentIndex F (compMk P (F.grade a) (F.label a)) = a := familyIndex_label F a
theorem family_component_label {I : Type i} (F : PrincipalFamily P I) (c : Comp P) :
    compMk P (F.grade (componentIndex F c)) (F.label (componentIndex F c)) = c := by
  refine Quotient.inductionOn c ?_
  rintro ⟨x,p⟩
  let v := (familyEquiv F x).symm p
  change compMk P (F.grade v.1) (F.label v.1) = compMk P x p
  have hv := (familyEquiv F x).apply_symm_apply p
  change P.act v.2 (F.label v.1) = p at hv
  rw [← hv,compMk_action]
noncomputable def familyComponentEquiv {I : Type i} (F : PrincipalFamily P I) :
    Comp P ≃ I where
  toFun := componentIndex F
  invFun a := compMk P (F.grade a) (F.label a)
  left_inv := family_component_label F
  right_inv := family_label_component_index F
theorem family_component_represented {I : Type i} (F : PrincipalFamily P I) (c : Comp P) :
    NativeRepresentable (Component P c) := by
  let a := componentIndex F c
  have hc : compMk P (F.grade a) (F.label a) = c := family_component_label F c
  refine ⟨F.grade a,⟨F.label a,hc⟩,?_⟩
  intro z
  constructor
  · intro f g hh
    have he : P.act f (F.label a) = P.act g (F.label a) := congrArg Subtype.val hh
    have hs : (⟨a,f⟩ : Σ i : I, z ⟶ F.grade i) = ⟨a,g⟩ := (F.complete z).1 he
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  · intro q
    let t := (familyEquiv F z).symm q.1
    have ht := (familyEquiv F z).apply_symm_apply q.1
    change P.act t.2 (F.label t.1) = q.1 at ht
    have ht' : compMk P (F.grade t.1) (F.label t.1) = c := by
      rw [← compMk_action P t.2 (F.label t.1),ht]
      exact q.2
    have ha : t.1 = a := (familyComponentEquiv F).symm.injective (ht'.trans hc.symm)
    obtain ⟨j,f⟩ := t
    change j = a at ha
    subst j
    refine ⟨f,?_⟩
    exact Subtype.ext ht
noncomputable def componentsFamily (h : ∀ c : Comp P, NativeRepresentable (Component P c)) :
    PrincipalFamily P (Comp P) where
  grade c := Classical.choose (h c)
  label c := (Classical.choose (Classical.choose_spec (h c))).1
  complete z := by
    let x := fun c : Comp P => Classical.choose (h c)
    let p := fun c : Comp P => Classical.choose (Classical.choose_spec (h c))
    have hb : ∀ c : Comp P, Function.Bijective (fun f : z ⟶ x c => (Component P c).act f (p c)) :=
      fun c => Classical.choose_spec (Classical.choose_spec (h c)) z
    have hc : ∀ c, compMk P (x c) (p c).1 = c := fun c => (p c).2
    constructor
    · rintro ⟨a,f⟩ ⟨b,g⟩ hab
      change P.act f (p a).1 = P.act g (p b).1 at hab
      have he : a = b := by
        rw [← hc a, ← hc b, ← compMk_action P f (p a).1, ← compMk_action P g (p b).1,hab]
      subst b
      have hfg : f = g := (hb a).1 (Subtype.ext hab)
      cases hfg
      rfl
    · intro q
      let c := compMk P z q
      obtain ⟨f,hf⟩ := (hb c).2 ⟨q,rfl⟩
      refine ⟨⟨c,f⟩,?_⟩
      exact congrArg Subtype.val hf
theorem family_iff_components (P : PS C) :
    Nonempty (PrincipalFamily P (Comp P)) ↔
      ∀ c : Comp P, NativeRepresentable (Component P c) := by
  constructor
  · rintro ⟨F⟩
    exact family_component_represented F
  · intro h
    exact ⟨componentsFamily h⟩
end Families
section ExactTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable (U : C ⥤ D) (P : PS C)
theorem lan_native_preserved (h : NativeRepresentable P) : NativeRepresentable (Lan U P) := by
  obtain ⟨x,p,hq⟩ := h
  have norm : NormalRecord P x p (𝟙 x) := by
    refine ⟨P.act_id _ _,fun z q => (hq z).2 q,?_⟩
    intro z f g he
    exact congrArg (fun k : z ⟶ x => k ≫ 𝟙 x) ((hq z).1 he)
  let s := lanSelector U P (normalSelector P norm)
  have hn := selector_normal (Lan U P) s
  have hnid : s.pick (U.obj x) (lanUnit U P x p) = 𝟙 (U.obj x) := by
    change 𝟙 (U.obj x) ≫ U.map ((normalSelector P norm).pick x p) = _
    rw [Category.id_comp,normal_selector_value P norm,U.map_id]
  exact (native_iff_normal_split (Lan U P) hn).mpr
    ⟨U.obj x,𝟙 _,𝟙 _,by rw [hnid,Category.id_comp],by simp⟩
section Isomorphism
variable {U P} {K : PS D} (c : PSComparison U P K)
variable (h : ∀ y : D, Function.Bijective (comparison c y))
noncomputable def exactAt (y : D) : (Lan U P).obj y ≃ K.obj y :=
  Equiv.ofBijective _ (h y)
theorem exactAt_natural {y z : D} (f : y ⟶ z) (q : (Lan U P).obj z) :
    exactAt c h y ((Lan U P).act f q) = K.act f (exactAt c h z q) :=
  compare_natural c f q
theorem exactAt_inv_natural {y z : D} (f : y ⟶ z) (q : K.obj z) :
    (exactAt c h y).symm (K.act f q) = (Lan U P).act f ((exactAt c h z).symm q) := by
  apply (exactAt c h y).injective
  rw [Equiv.apply_symm_apply,exactAt_natural,Equiv.apply_symm_apply]
noncomputable def sendSelector {y : D} {p : (Lan U P).obj y} (s : Selector (Lan U P) y p) :
    Selector K y (exactAt c h y p) where
  pick z q := s.pick z ((exactAt c h z).symm q)
  evaluate z q := by
    rw [← exactAt_natural c h,s.evaluate,Equiv.apply_symm_apply]
  natural {_ _} f q := by
    rw [exactAt_inv_natural c h,s.natural]
noncomputable def receiveSelector {y : D} {p : K.obj y} (s : Selector K y p) :
    Selector (Lan U P) y ((exactAt c h y).symm p) where
  pick z q := s.pick z (exactAt c h z q)
  evaluate z q := by
    rw [← exactAt_inv_natural c h,s.evaluate,Equiv.symm_apply_apply]
  natural {_ _} f q := by
    rw [exactAt_natural c h,s.natural]
include c h in
theorem exact_cauchy_invariant : Cauchy (Lan U P) ↔ Cauchy K := by
  constructor
  · rintro ⟨y,p,⟨s⟩⟩
    exact ⟨y,exactAt c h y p,⟨sendSelector c h s⟩⟩
  · rintro ⟨y,p,⟨s⟩⟩
    exact ⟨y,(exactAt c h y).symm p,⟨receiveSelector c h s⟩⟩
include c h in
theorem exact_native_invariant : NativeRepresentable (Lan U P) ↔ NativeRepresentable K := by
  constructor
  · rintro ⟨x,p,hp⟩
    refine ⟨x,exactAt c h x p,?_⟩
    intro y
    have hh : Function.Bijective (fun f : y ⟶ x => exactAt c h y ((Lan U P).act f p)) :=
      (exactAt c h y).bijective.comp (hp y)
    have he : (fun f : y ⟶ x => exactAt c h y ((Lan U P).act f p)) =
        (fun f : y ⟶ x => K.act f (exactAt c h x p)) := funext (fun f => exactAt_natural c h f p)
    rw [he] at hh
    exact hh
  · rintro ⟨x,p,hp⟩
    refine ⟨x,(exactAt c h x).symm p,?_⟩
    intro y
    have hh : Function.Bijective (fun f : y ⟶ x => (exactAt c h y).symm (K.act f p)) :=
      (exactAt c h y).symm.bijective.comp (hp y)
    have he : (fun f : y ⟶ x => (exactAt c h y).symm (K.act f p)) =
        (fun f : y ⟶ x => (Lan U P).act f ((exactAt c h x).symm p)) := funext (fun f => exactAt_inv_natural c h f p)
    rw [he] at hh
    exact hh
include c h in
theorem exact_native_transport (hp : NativeRepresentable P) : NativeRepresentable K :=
  (exact_native_invariant c h).mp (lan_native_preserved U P hp)
include c h in
theorem exact_full_faithful_reflection [U.Full] [U.Faithful] (hp : NativeRepresentable K) :
    Cauchy P :=
  (lan_cauchy_iff U P).mp ((exact_cauchy_invariant c h).mpr (represented_is_cauchy K hp))
end Isomorphism
end ExactTransport
end PrincipalExistence
