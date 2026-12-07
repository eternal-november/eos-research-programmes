import Mathlib

open CategoryTheory CategoryTheory.Limits
universe u v w z

namespace MarkedConsolidation

section DomainChange
variable {C : Type u} [Category.{v} C]

def restrictRecord {A B Q : C} (h : A ⟶ B) : (B ⟶ Q) → (A ⟶ Q) :=
  fun b => h ≫ b

def jointMap {A B R S : C} (h : A ⟶ B) (e : R ⟶ S) :
    (B ⟶ R) → (A ⟶ S) :=
  fun x => h ≫ x ≫ e

theorem joint_factor_record_first {A B R S : C} (h : A ⟶ B) (e : R ⟶ S) (x : B ⟶ R) :
    jointMap h e x = (restrictRecord h x) ≫ e := by
  simp [jointMap,restrictRecord,Category.assoc]

theorem joint_factor_domain_first {A B R S : C} (h : A ⟶ B) (e : R ⟶ S) (x : B ⟶ R) :
    jointMap h e x = restrictRecord h (x ≫ e) := rfl

theorem all_restrictions_surj_iff_split {A B : C} (h : A ⟶ B) :
    (∀ Q : C, Function.Surjective (restrictRecord (Q := Q) h)) ↔
      ∃ r : B ⟶ A,h ≫ r = 𝟙 A := by
  constructor
  · intro hq
    exact hq A (𝟙 A)
  · rintro ⟨r,hr⟩ Q a
    exact ⟨r ≫ a,by rw [restrictRecord,← Category.assoc,hr,Category.id_comp]⟩

theorem all_restrictions_exact_iff_iso {A B : C} (h : A ⟶ B) :
    (∀ Q : C, Function.Bijective (restrictRecord (Q := Q) h)) ↔ IsIso h := by
  constructor
  · intro ha
    obtain ⟨r,hr⟩ := (all_restrictions_surj_iff_split h).mp (fun Q => (ha Q).2)
    have hl : r ≫ h = 𝟙 B := by
      apply (ha B).1
      simp [restrictRecord,← Category.assoc,hr]
    exact ⟨⟨r,hr,hl⟩⟩
  · intro hi
    letI : IsIso h := hi
    intro Q
    constructor
    · intro x y he
      exact (cancel_epi h).mp he
    · intro x
      exact ⟨inv h ≫ x,by simp [restrictRecord,← Category.assoc]⟩

theorem split_restriction_section {A B Q : C} (h : A ⟶ B) (r : B ⟶ A)
    (hr : h ≫ r = 𝟙 A) (x : A ⟶ Q) :
    restrictRecord h (r ≫ x) = x := by simp [restrictRecord,← Category.assoc,hr]

theorem split_restriction_detects_old_exactness {A B : C} (h : A ⟶ B)
    (r : B ⟶ A) (hr : h ≫ r = 𝟙 A)
    (hi : Function.Injective (restrictRecord (Q := B) h)) : IsIso h := by
  have hl : r ≫ h = 𝟙 B := by
    apply hi
    simp [restrictRecord,← Category.assoc,hr]
  exact ⟨⟨r,hr,hl⟩⟩

variable (Allowed : ∀ {R S : C}, (R ⟶ S) → Prop)

def JointExistence {A B : C} (h : A ⟶ B) : Prop :=
  ∀ {R S : C} (e : R ⟶ S), Allowed e → Function.Surjective (jointMap h e)

def DestinationExistence (A : C) : Prop :=
  ∀ {R S : C} (e : R ⟶ S), Allowed e →
    Function.Surjective (fun x : A ⟶ R => x ≫ e)

def JointExact {A B : C} (h : A ⟶ B) : Prop :=
  ∀ {R S : C} (e : R ⟶ S), Allowed e → Function.Bijective (jointMap h e)

def DestinationExact (A : C) : Prop :=
  ∀ {R S : C} (e : R ⟶ S), Allowed e →
    Function.Bijective (fun x : A ⟶ R => x ≫ e)

theorem joint_existence_iff_domain_split_destination_exists
    (hid : ∀ R : C, Allowed (𝟙 R)) {A B : C} (h : A ⟶ B) :
    JointExistence Allowed h ↔ (∃ r : B ⟶ A,h ≫ r = 𝟙 A) ∧
      DestinationExistence Allowed A := by
  constructor
  · intro H
    refine ⟨(all_restrictions_surj_iff_split h).mp ?_,?_⟩
    · intro Q x
      obtain ⟨y,hy⟩ := H (𝟙 Q) (hid Q) x
      exact ⟨y,by simpa [jointMap,restrictRecord] using hy⟩
    · intro R S e he y
      obtain ⟨x,hx⟩ := H e he y
      exact ⟨restrictRecord h x,(joint_factor_record_first h e x).symm.trans hx⟩
  · rintro ⟨⟨r,hr⟩,Hd⟩ R S e he y
    obtain ⟨x,hx⟩ := Hd e he y
    refine ⟨r ≫ x,?_⟩
    rw [joint_factor_record_first,split_restriction_section h r hr]
    exact hx

theorem joint_exact_iff_domain_iso_destination_exact
    (hid : ∀ R : C, Allowed (𝟙 R)) {A B : C} (h : A ⟶ B) :
    JointExact Allowed h ↔ IsIso h ∧ DestinationExact Allowed A := by
  constructor
  · intro H
    have hr : ∀ Q : C, Function.Bijective (restrictRecord (Q := Q) h) := by
      intro Q
      have e : jointMap h (𝟙 Q) = restrictRecord (Q := Q) h := by
        funext x; simp [jointMap,restrictRecord]
      rw [← e]
      exact H (𝟙 Q) (hid Q)
    refine ⟨(all_restrictions_exact_iff_iso h).mp hr,?_⟩
    intro R S e he
    constructor
    · intro x y hxy
      obtain ⟨x',hx⟩ := (hr R).2 x
      obtain ⟨y',hy⟩ := (hr R).2 y
      have hh : jointMap h e x' = jointMap h e y' := by
        rw [joint_factor_record_first h e x',joint_factor_record_first h e y',hx,hy]
        exact hxy
      exact hx.symm.trans (congrArg (restrictRecord h) ((H e he).1 hh) |>.trans hy)
    · intro y
      obtain ⟨x,hx⟩ := (H e he).2 y
      exact ⟨restrictRecord h x,(joint_factor_record_first h e x).symm.trans hx⟩
  · rintro ⟨hi,Hd⟩ R S e he
    have hr := (all_restrictions_exact_iff_iso h).mpr hi R
    constructor
    · intro x y hh
      apply hr.1
      apply (Hd e he).1
      simpa only [← joint_factor_record_first] using hh
    · intro y
      obtain ⟨a,ha⟩ := (Hd e he).2 y
      obtain ⟨x,hx⟩ := hr.2 a
      exact ⟨x,by rw [joint_factor_record_first,hx]; exact ha⟩

end DomainChange

section AdjointGrades
variable {C : Type u} [Category.{v} C]
variable {D : Type w} [Category.{z} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable {J : Type*} (A B : J → C) (test : ∀ j,A j ⟶ B j)
variable (Allowed : ∀ {X Y : D}, (X ⟶ Y) → Prop)

include adj in
theorem universal_mate_grade_iff :
    (∀ {X Y : D} (e : X ⟶ Y), Allowed e →
      ∀ j,HasLiftingProperty (test j) (R.map e)) ↔
    (∀ {X Y : D} (e : X ⟶ Y), Allowed e →
      ∀ j,HasLiftingProperty (L.map (test j)) e) := by
  constructor
  · intro H X Y e he j
    exact (adj.hasLiftingProperty_iff (test j) e).mpr (H e he j)
  · intro H X Y e he j
    exact (adj.hasLiftingProperty_iff (test j) e).mp (H e he j)

def NativeLift {U : C} {X Y : D} (e : X ⟶ Y) (a : U ⟶ R.obj Y) :=
  {x : L.obj U ⟶ X // x ≫ e = (adj.homEquiv U Y).symm a}
def TargetLift {U : C} {X Y : D} (e : X ⟶ Y) (a : U ⟶ R.obj Y) :=
  {x : U ⟶ R.obj X // x ≫ R.map e = a}

def markedAdjointLift {U : C} {X Y : D} (e : X ⟶ Y) (a : U ⟶ R.obj Y) :
    NativeLift adj e a ≃ TargetLift e a where
  toFun x := ⟨adj.homEquiv U X x.val,by
    rw [← adj.homEquiv_naturality_right,x.property,Equiv.apply_symm_apply]⟩
  invFun x := ⟨(adj.homEquiv U X).symm x.val,by
    apply (adj.homEquiv U Y).injective
    rw [adj.homEquiv_naturality_right,Equiv.apply_symm_apply,x.property,Equiv.apply_symm_apply]⟩
  left_inv x := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (Equiv.apply_symm_apply _ _)

theorem actual_mark_exists_iff_mate {U : C} {X Y : D} (e : X ⟶ Y) (a : U ⟶ R.obj Y) :
    Nonempty (NativeLift adj e a) ↔ Nonempty (TargetLift e a) :=
  ⟨fun ⟨x⟩ => ⟨markedAdjointLift adj e a x⟩,
    fun ⟨x⟩ => ⟨(markedAdjointLift adj e a).symm x⟩⟩

theorem actual_mark_identity_iff_mate {U : C} {X Y : D} (e : X ⟶ Y) (a : U ⟶ R.obj Y)
    (x y : NativeLift adj e a) :
    markedAdjointLift adj e a x = markedAdjointLift adj e a y ↔ x = y :=
  (markedAdjointLift adj e a).injective.eq_iff

end AdjointGrades

section Boundary
variable {C : Type u} [Category.{v} C]

noncomputable def markedMap {X Y B D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q)
    [HasPullback d q] : X ⟶ pullback d q :=
  pullback.lift p e h

theorem marked_preserves_native_boundary {X Y B D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q)
    [HasPullback d q] : markedMap p q d e h ≫ pullback.fst d q = p :=
  pullback.lift_fst p e h

theorem marked_preserves_actual_record {X Y B D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q)
    [HasPullback d q] : markedMap p q d e h ≫ pullback.snd d q = e :=
  pullback.lift_snd p e h

def NativeFibre {X B U : C} (p : X ⟶ B) (a : U ⟶ B) :=
  {x : U ⟶ X // x ≫ p = a}

def transportedFibreMap {X Y B D U : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q) (a : U ⟶ B) :
    NativeFibre p a → NativeFibre q (a ≫ d) :=
  fun x => ⟨x.val ≫ e,by rw [Category.assoc,← h,← Category.assoc,x.property]⟩

theorem marked_cartesian_iff_all_fibres {X Y B D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q) [HasPullback d q] :
    IsIso (markedMap p q d e h) ↔
      ∀ (U : C) (a : U ⟶ B), Function.Bijective (transportedFibreMap p q d e h a) := by
  set m := markedMap p q d e h
  have hfst : m ≫ pullback.fst d q = p := marked_preserves_native_boundary p q d e h
  have hsnd : m ≫ pullback.snd d q = e := marked_preserves_actual_record p q d e h
  constructor
  · intro hm
    letI : IsIso m := hm
    intro U a
    constructor
    · intro x y he
      apply Subtype.ext
      apply (cancel_mono m).mp
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,hfst,x.property,y.property]
      · rw [Category.assoc,Category.assoc,hsnd]
        exact congrArg Subtype.val he
    · intro y
      let k := pullback.lift a y.val y.property.symm
      have kfst : k ≫ pullback.fst d q = a := pullback.lift_fst a y.val y.property.symm
      have ksnd : k ≫ pullback.snd d q = y.val := pullback.lift_snd a y.val y.property.symm
      refine ⟨⟨k ≫ inv m,?_⟩,?_⟩
      · rw [← hfst,← Category.assoc]
        simpa [Category.assoc] using kfst
      · apply Subtype.ext
        change (k ≫ inv m) ≫ e = y.val
        rw [← hsnd,← Category.assoc]
        simpa [Category.assoc] using ksnd
  · intro H
    have hp := pullback.condition (f := d) (g := q)
    obtain ⟨r,hr⟩ := (H (pullback d q) (pullback.fst d q)).2
      ⟨pullback.snd d q,hp.symm⟩
    have hrp : r.val ≫ p = pullback.fst d q := r.property
    have hre : r.val ≫ e = pullback.snd d q := congrArg Subtype.val hr
    have h1 : r.val ≫ m = 𝟙 (pullback d q) := by
      apply pullback.hom_ext
      · rw [Category.assoc,hfst,hrp,Category.id_comp]
      · rw [Category.assoc,hsnd,hre,Category.id_comp]
    have h2 : m ≫ r.val = 𝟙 X := by
      have hf : (m ≫ r.val) ≫ p = p := by rw [Category.assoc,hrp,hfst]
      have hi : (𝟙 X) ≫ p = p := by simp
      have he : transportedFibreMap p q d e h p ⟨m ≫ r.val,hf⟩ =
          transportedFibreMap p q d e h p ⟨𝟙 X,hi⟩ := by
        apply Subtype.ext
        change (m ≫ r.val) ≫ e = (𝟙 X) ≫ e
        rw [Category.assoc,hre,hsnd,Category.id_comp]
      exact congrArg Subtype.val ((H X p).1 he)
    exact ⟨⟨r.val,h2,h1⟩⟩

theorem boundary_mono_forces_repair {X Y B D U : C}
    (p : X ⟶ B) (q : Y ⟶ D) (d : B ⟶ D) [Mono d]
    (e : X ⟶ Y) (h : p ≫ d = e ≫ q) (x : U ⟶ X) (a : U ⟶ B)
    (hx : (x ≫ e) ≫ q = a ≫ d) :
    x ≫ p = a := by
  apply (cancel_mono d).mp
  rw [Category.assoc,h,← Category.assoc,hx]

theorem exact_coverage_and_repair_of_iso {A B D : C}
    (r : A ⟶ B) (s : B ⟶ D) [Mono s]
    (h : IsIso (r ≫ s)) : IsIso r ∧ IsIso s := by
  letI : IsIso (r ≫ s) := h
  haveI : StrongEpi s := strongEpi_of_strongEpi r s
  have hs : IsIso s := isIso_of_mono_of_strongEpi s
  letI : IsIso s := hs
  have hr : r = (r ≫ s) ≫ inv s := by simp
  exact ⟨by rw [hr];infer_instance,hs⟩

end Boundary

section ActualCoverage
variable {C : Type u} [Category.{v} C]

noncomputable def coverage {B I Y D : C} (d : B ⟶ D)
    (m : I ⟶ Y) (q : Y ⟶ D) [HasPullback d (m ≫ q)] [HasPullback d q] :
    pullback d (m ≫ q) ⟶ pullback d q :=
  pullback.lift (pullback.fst d (m ≫ q)) (pullback.snd d (m ≫ q) ≫ m) (by
    rw [Category.assoc,pullback.condition])

theorem coverage_first {B I Y D : C} (d : B ⟶ D)
    (m : I ⟶ Y) (q : Y ⟶ D) [HasPullback d (m ≫ q)] [HasPullback d q] :
    coverage d m q ≫ pullback.fst d q = pullback.fst d (m ≫ q) := by
  simp [coverage]

theorem coverage_second {B I Y D : C} (d : B ⟶ D)
    (m : I ⟶ Y) (q : Y ⟶ D) [HasPullback d (m ≫ q)] [HasPullback d q] :
    coverage d m q ≫ pullback.snd d q = pullback.snd d (m ≫ q) ≫ m := by
  simp [coverage]

theorem coverage_mono {B I Y D : C} (d : B ⟶ D)
    (m : I ⟶ Y) [Mono m] (q : Y ⟶ D) [HasPullback d (m ≫ q)] [HasPullback d q] :
    Mono (coverage d m q) := by
  constructor
  intro Z f g he
  apply pullback.hom_ext
  · have h := congrArg (fun k => k ≫ pullback.fst d q) he
    simpa only [Category.assoc,coverage_first] using h
  · apply (cancel_mono m).mp
    have h := congrArg (fun k => k ≫ pullback.snd d q) he
    simpa only [Category.assoc,coverage_second] using h

noncomputable def repair {X Y B I D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q)
    (e0 : X ⟶ I) (m : I ⟶ Y) (he : e0 ≫ m = e) [HasPullback d (m ≫ q)] :
    X ⟶ pullback d (m ≫ q) :=
  pullback.lift p e0 (by rw [← Category.assoc,he,h])

theorem actual_boundary_image_factor {X Y B I D : C} (p : X ⟶ B) (q : Y ⟶ D)
    (d : B ⟶ D) (e : X ⟶ Y) (h : p ≫ d = e ≫ q)
    (e0 : X ⟶ I) (m : I ⟶ Y) (he : e0 ≫ m = e)
    [HasPullback d q] [HasPullback d (m ≫ q)] :
    repair p q d e h e0 m he ≫ coverage d m q = markedMap p q d e h := by
  apply pullback.hom_ext
  · simp [Category.assoc,coverage_first,repair,markedMap]
  · simp [Category.assoc,coverage_second,repair,markedMap,he]

theorem strong_epi_iff_coverage_iso_repair_strong_epi {A B D : C}
    (r : A ⟶ B) (s : B ⟶ D) [Mono s] :
    StrongEpi (r ≫ s) ↔ IsIso s ∧ StrongEpi r := by
  constructor
  · intro h
    haveI : StrongEpi (r ≫ s) := h
    haveI : StrongEpi s := strongEpi_of_strongEpi r s
    haveI : IsIso s := isIso_of_mono_of_strongEpi s
    refine ⟨inferInstance,?_⟩
    have hr : r = (r ≫ s) ≫ inv s := by simp
    rw [hr]
    infer_instance
  · rintro ⟨hs,hr⟩
    letI : IsIso s := hs
    letI : StrongEpi r := hr
    infer_instance

end ActualCoverage

section ConcreteObstruction
def extendedSwap : Option Bool → Option Bool := Option.map not

theorem underlying_domain_split :
    ∃ r : Option Bool → Bool, ∀ x,r (some x) = x :=
  ⟨fun x => x.getD false,fun _ => rfl⟩

theorem no_equivariant_domain_retract :
    ¬ ∃ r : Option Bool → Bool, (∀ x,r (some x) = x) ∧
        ∀ x,r (extendedSwap x) = !(r x) := by
  rintro ⟨r,_,hr⟩
  have hh := hr none
  change r none = !(r none) at hh
  cases he : r none <;> simp [he] at hh

theorem nonempty_domain_cannot_retain_all_surjections_exactly
    (A : Type*) (h : Nonempty A) :
    ¬ (∀ (X Y : Type) (e : X → Y), Function.Surjective e →
        Function.Bijective (fun a : A → X => e ∘ a)) := by
  intro H
  have hs : Function.Surjective (fun _ : Bool => PUnit.unit) :=
    fun y => ⟨false,Subsingleton.elim _ _⟩
  have hi := (H Bool PUnit (fun _ => PUnit.unit) hs).1
  have he : (fun _ : A => false) = (fun _ : A => true) := hi (by rfl)
  obtain ⟨a⟩ := h
  have hn := congrFun he a
  cases hn

end ConcreteObstruction

end MarkedConsolidation
