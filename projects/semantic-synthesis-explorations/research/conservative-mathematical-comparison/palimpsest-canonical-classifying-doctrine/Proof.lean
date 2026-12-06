import Mathlib

open CategoryTheory
universe u v

namespace InteractionRepresentation

variable {C : Type u} [Category.{v} C]

/-- Precomposition detects equality on actual generic maps. -/
def Epic {A B : C} (r : A ⟶ B) : Prop :=
  ∀ {X : C} (f g : B ⟶ X), r ≫ f = r ≫ g → f = g

/-- A represented observable image, with one local section of its witness map.
    This is data, not a presumed coherent choice of section over a diagram. -/
structure ImageData {H W : C} (d : H ⟶ W) where
  R : C
  q : H ⟶ R
  i : R ⟶ W
  s : W ⟶ R
  factor : q ≫ i = d
  epic : Epic q
  split : i ≫ s = 𝟙 R

def Extends {H W M : C} (d : H ⟶ W) (a : H ⟶ M) : Prop :=
  ∃ z : W ⟶ M, d ≫ z = a

theorem observable_inclusion_factor {H W V : C} (d : H ⟶ W) (e : H ⟶ V) :
    (∀ (M : C) (a : H ⟶ M), Extends d a → Extends e a) ↔
    ∃ z : V ⟶ W, e ≫ z = d := by
  constructor
  · intro h
    exact h W d ⟨𝟙 W, by simp⟩
  · rintro ⟨z,hz⟩ M a ⟨x,hx⟩
    exact ⟨z ≫ x, by rw [← Category.assoc, hz, hx]⟩

theorem image_relation_exact {H W : C} {d : H ⟶ W} (I : ImageData d)
    (M : C) (a : H ⟶ M) :
    Extends d a ↔ Extends I.q a := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨I.i ≫ x, by rw [← Category.assoc, I.factor, hx]⟩
  · rintro ⟨x,hx⟩
    refine ⟨I.s ≫ x, ?_⟩
    calc
      d ≫ (I.s ≫ x) = (I.q ≫ I.i) ≫ (I.s ≫ x) :=
        congrArg (fun z => z ≫ (I.s ≫ x)) I.factor.symm
      _ = a := by simp only [Category.assoc, ← Category.assoc I.i I.s x,
          I.split, Category.id_comp, hx]

structure NaturalRecordMap (A B : C) where
  app : ∀ M : C, (A ⟶ M) → (B ⟶ M)
  natural : ∀ {M N : C} (a : A ⟶ M) (f : M ⟶ N),
    app N (a ≫ f) = app M a ≫ f

theorem generic_recovers_actual_map {A B : C} (N : NaturalRecordMap A B)
    (M : C) (a : A ⟶ M) :
    N.app M a = N.app A (𝟙 A) ≫ a := by
  simpa using N.natural (𝟙 A) a

theorem generic_equal_maps {A B : C} (N P : NaturalRecordMap A B)
    (h : N.app A (𝟙 A) = P.app A (𝟙 A)) :
    ∀ (M : C) (a : A ⟶ M), N.app M a = P.app M a := by
  intro M a
  rw [generic_recovers_actual_map N, generic_recovers_actual_map P, h]

/-- A missing observer comparison is witnessed at one actual generic model. -/
theorem observable_operation_descent {H W H' W' : C}
    {d : H ⟶ W} {d' : H' ⟶ W'} (I : ImageData d) (I' : ImageData d')
    (a : W ⟶ W') :
    (∀ (M : C) (x y : W' ⟶ M), I'.i ≫ x = I'.i ≫ y →
      (I.i ≫ a) ≫ x = (I.i ≫ a) ≫ y) ↔
    ∃! b : I.R ⟶ I'.R, b ≫ I'.i = I.i ≫ a := by
  constructor
  · intro h
    have he : I'.i ≫ 𝟙 W' = I'.i ≫ (I'.s ≫ I'.i) := by
      rw [← Category.assoc, I'.split]
      simp
    have ht := h W' (𝟙 W') (I'.s ≫ I'.i) he
    refine ⟨(I.i ≫ a) ≫ I'.s, ?_, ?_⟩
    · simpa only [Category.comp_id, Category.assoc] using ht.symm
    · intro b hb
      change b ≫ I'.i = I.i ≫ a at hb
      calc
        b = (b ≫ I'.i) ≫ I'.s := by rw [Category.assoc, I'.split]; simp
        _ = (I.i ≫ a) ≫ I'.s := by rw [hb]
  · rintro ⟨b,hb,_⟩ M x y h
    change b ≫ I'.i = I.i ≫ a at hb
    rw [← hb, Category.assoc, Category.assoc, h]

universe uj vj
variable {J : Type uj} [Category.{vj} J]
variable {H W : J ⥤ C} (d : H ⟶ W)
variable (I : ∀ j : J, ImageData (d.app j))

def obsMap {j k : J} (a : j ⟶ k) : (I j).R ⟶ (I k).R :=
  ((I j).i ≫ W.map a) ≫ (I k).s

theorem obs_q_natural {j k : J} (a : j ⟶ k) :
    (I j).q ≫ obsMap d I a = H.map a ≫ (I k).q := by
  calc
    (I j).q ≫ obsMap d I a = (((I j).q ≫ (I j).i) ≫ W.map a) ≫ (I k).s := by
      simp only [obsMap, Category.assoc]
    _ = (d.app j ≫ W.map a) ≫ (I k).s :=
      congrArg (fun z => (z ≫ W.map a) ≫ (I k).s) (I j).factor
    _ = (H.map a ≫ d.app k) ≫ (I k).s :=
      congrArg (fun z => z ≫ (I k).s) (d.naturality a).symm
    _ = (H.map a ≫ ((I k).q ≫ (I k).i)) ≫ (I k).s :=
      congrArg (fun z => (H.map a ≫ z) ≫ (I k).s) (I k).factor.symm
    _ = H.map a ≫ (I k).q := by
      simp only [Category.assoc, (I k).split, Category.comp_id]

theorem obs_i_natural {j k : J} (a : j ⟶ k) :
    obsMap d I a ≫ (I k).i = (I j).i ≫ W.map a := by
  apply (I j).epic
  rw [← Category.assoc, obs_q_natural, Category.assoc, (I k).factor,
      ← Category.assoc, (I j).factor, d.naturality]

theorem obs_map_unique {j k : J} (a : j ⟶ k)
    (b : (I j).R ⟶ (I k).R)
    (h : (I j).q ≫ b = H.map a ≫ (I k).q) :
    b = obsMap d I a := by
  exact (I j).epic _ _ (h.trans (obs_q_natural d I a).symm)

theorem obs_map_id (j : J) :
    obsMap d I (𝟙 j) = 𝟙 (I j).R := by
  apply (I j).epic
  rw [obs_q_natural]
  simp

theorem obs_map_comp {j k l : J} (a : j ⟶ k) (b : k ⟶ l) :
    obsMap d I (a ≫ b) = obsMap d I a ≫ obsMap d I b := by
  apply (I j).epic
  rw [obs_q_natural, ← Category.assoc, obs_q_natural,
      Category.assoc, obs_q_natural, Functor.map_comp, Category.assoc]

def obsDiagram : J ⥤ C where
  obj := fun j => (I j).R
  map := fun a => obsMap d I a
  map_id := obs_map_id d I
  map_comp := obs_map_comp d I

def obsQuotient : H ⟶ obsDiagram d I where
  app := fun j => (I j).q
  naturality := by
    intro j k a
    exact (obs_q_natural d I a).symm

def obsIncl : obsDiagram d I ⟶ W where
  app := fun j => (I j).i
  naturality := by
    intro j k a
    exact obs_i_natural d I a

theorem obs_factor_natural :
    obsQuotient d I ≫ obsIncl d I = d := by
  ext j
  exact (I j).factor

/-- A genuine cocone universal property; it is not assumed for the image diagram. -/
structure ColimData (F : J ⥤ C) where
  obj : C
  leg : ∀ j : J, F.obj j ⟶ obj
  compat : ∀ {j k : J} (a : j ⟶ k), F.map a ≫ leg k = leg j
  desc : ∀ (M : C) (l : ∀ j : J, F.obj j ⟶ M),
    (∀ {j k : J} (a : j ⟶ k), F.map a ≫ l k = l j) → (obj ⟶ M)
  fac : ∀ (M : C) (l : ∀ j : J, F.obj j ⟶ M)
    (h : ∀ {j k : J} (a : j ⟶ k), F.map a ≫ l k = l j) (j : J),
    leg j ≫ desc M l h = l j
  hom_ext : ∀ (M : C) (f g : obj ⟶ M), (∀ j : J, leg j ≫ f = leg j ≫ g) → f = g

variable (CH : ColimData H) (CW : ColimData W) (CR : ColimData (obsDiagram d I))
variable (D : CH.obj ⟶ CW.obj)
variable (hD : ∀ j : J, CH.leg j ≫ D = d.app j ≫ CW.leg j)
variable (S : ImageData D)

def obsLeg (j : J) : (I j).R ⟶ S.R :=
  ((I j).i ≫ CW.leg j) ≫ S.s

include hD in
theorem obs_leg_q (j : J) :
    (I j).q ≫ obsLeg d I CH CW D S j = CH.leg j ≫ S.q := by
  calc
    (I j).q ≫ obsLeg d I CH CW D S j = (((I j).q ≫ (I j).i) ≫ CW.leg j) ≫ S.s := by
      simp only [obsLeg, Category.assoc]
    _ = (d.app j ≫ CW.leg j) ≫ S.s :=
      congrArg (fun z => (z ≫ CW.leg j) ≫ S.s) (I j).factor
    _ = (CH.leg j ≫ D) ≫ S.s :=
      congrArg (fun z => z ≫ S.s) (hD j).symm
    _ = (CH.leg j ≫ (S.q ≫ S.i)) ≫ S.s :=
      congrArg (fun z => (CH.leg j ≫ z) ≫ S.s) S.factor.symm
    _ = CH.leg j ≫ S.q := by
      simp only [Category.assoc, S.split, Category.comp_id]

include hD in
theorem obs_leg_i (j : J) :
    obsLeg d I CH CW D S j ≫ S.i = (I j).i ≫ CW.leg j := by
  apply (I j).epic
  rw [← Category.assoc, obs_leg_q d I CH CW D hD S,
      Category.assoc, S.factor, ← Category.assoc, (I j).factor, hD]

include hD in
theorem obs_leg_compatible {j k : J} (a : j ⟶ k) :
    obsMap d I a ≫ obsLeg d I CH CW D S k = obsLeg d I CH CW D S j := by
  apply (I j).epic
  rw [← Category.assoc, obs_q_natural, Category.assoc,
      obs_leg_q d I CH CW D hD S, ← Category.assoc, CH.compat,
      obs_leg_q d I CH CW D hD S]

def jointComparison : CR.obj ⟶ S.R :=
  CR.desc S.R (obsLeg d I CH CW D S) (by
    intro j k a
    exact obs_leg_compatible d I CH CW D hD S a)

theorem joint_comparison_leg (j : J) :
    CR.leg j ≫ jointComparison d I CH CW CR D hD S =
      obsLeg d I CH CW D S j := by
  unfold jointComparison
  exact CR.fac _ _ _ j

def jointBoundary : CH.obj ⟶ CR.obj :=
  CH.desc CR.obj (fun j => (I j).q ≫ CR.leg j) (by
    intro j k a
    rw [← Category.assoc, ← obs_q_natural d I a, Category.assoc]
    exact congrArg (fun z => (I j).q ≫ z) (CR.compat a))

theorem joint_boundary_leg (j : J) :
    CH.leg j ≫ jointBoundary d I CH CR = (I j).q ≫ CR.leg j := by
  unfold jointBoundary
  exact CH.fac CR.obj (fun j => (I j).q ≫ CR.leg j) (by
    intro j k a
    rw [← Category.assoc, ← obs_q_natural d I a, Category.assoc]
    exact congrArg (fun z => (I j).q ≫ z) (CR.compat a)) j

theorem joint_boundary_factor :
    jointBoundary d I CH CR ≫ jointComparison d I CH CW CR D hD S = S.q := by
  apply CH.hom_ext
  intro j
  rw [← Category.assoc, joint_boundary_leg, Category.assoc,
    joint_comparison_leg, obs_leg_q d I CH CW D hD S]

theorem joint_comparison_epic :
    Epic (jointComparison d I CH CW CR D hD S) := by
  intro M f g h
  apply S.epic
  rw [← joint_boundary_factor d I CH CW CR D hD S,
    Category.assoc, Category.assoc, h]

theorem epic_left_inverse_is_inverse {A B : C} (q : A ⟶ B) (he : Epic q)
    (r : B ⟶ A) (hr : q ≫ r = 𝟙 A) :
    r ≫ q = 𝟙 B := by
  apply he
  rw [← Category.assoc, hr]
  simp

theorem joint_witness_lift_iff_comparison_inverse :
    (∃ z : CW.obj ⟶ CR.obj, ∀ j : J,
      (I j).i ≫ CW.leg j ≫ z = CR.leg j) ↔
    ∃ r : S.R ⟶ CR.obj,
      jointComparison d I CH CW CR D hD S ≫ r = 𝟙 CR.obj ∧
      r ≫ jointComparison d I CH CW CR D hD S = 𝟙 S.R := by
  constructor
  · rintro ⟨z,hz⟩
    have hr : jointComparison d I CH CW CR D hD S ≫ (S.i ≫ z) =
        𝟙 CR.obj := by
      apply CR.hom_ext
      intro j
      rw [← Category.assoc, joint_comparison_leg, ← Category.assoc,
        obs_leg_i d I CH CW D hD S]
      simpa only [Category.comp_id, Category.assoc] using hz j
    exact ⟨S.i ≫ z, hr, epic_left_inverse_is_inverse _
      (joint_comparison_epic d I CH CW CR D hD S) _ hr⟩
  · rintro ⟨r,hr,_⟩
    refine ⟨S.s ≫ r, ?_⟩
    intro j
    calc
      (I j).i ≫ CW.leg j ≫ (S.s ≫ r) =
        obsLeg d I CH CW D S j ≫ r := by
          unfold obsLeg
          simp only [Category.assoc]
      _ = (CR.leg j ≫ jointComparison d I CH CW CR D hD S) ≫ r := by
          rw [joint_comparison_leg]
      _ = CR.leg j := by rw [Category.assoc, hr]; simp

theorem joint_all_witnesses_iff_one_generic :
    (∀ (M : C) (a : CR.obj ⟶ M), ∃ z : CW.obj ⟶ M, ∀ j : J,
      (I j).i ≫ CW.leg j ≫ z = CR.leg j ≫ a) ↔
    (∃ z : CW.obj ⟶ CR.obj, ∀ j : J,
      (I j).i ≫ CW.leg j ≫ z = CR.leg j) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h CR.obj (𝟙 CR.obj)
    exact ⟨z,fun j => by simpa using hz j⟩
  · rintro ⟨z,hz⟩ M a
    refine ⟨z ≫ a,?_⟩
    intro j
    calc
      (I j).i ≫ CW.leg j ≫ (z ≫ a) = ((I j).i ≫ CW.leg j ≫ z) ≫ a := by
        simp only [Category.assoc]
      _ = CR.leg j ≫ a := by rw [hz j]

theorem sections_cohere_if_inclusions_epic
    (he : ∀ j : J, Epic (I j).i) {j k : J} (a : j ⟶ k) :
    W.map a ≫ (I k).s = (I j).s ≫ obsMap d I a := by
  apply he j
  rw [← Category.assoc ((I j).i) ((I j).s), (I j).split, Category.id_comp]
  simp only [obsMap, Category.assoc]

/-- Fiber lifting: the actual chosen context is retained. -/
def Lifts {A B X Y : C} (i : A ⟶ B) (f : X ⟶ Y) : Prop :=
  ∀ (a : A ⟶ X) (b : B ⟶ Y), a ≫ f = i ≫ b →
    ∃ z : B ⟶ X, i ≫ z = a ∧ z ≫ f = b

def RelativeFibre {A B X : C} (i : A ⟶ B) (a : A ⟶ X) :=
  {z : B ⟶ X // i ≫ z = a}

def relativeMap {A B X Y : C} (i : A ⟶ B) (f : X ⟶ Y) (a : A ⟶ X) :
    RelativeFibre i a → RelativeFibre i (a ≫ f) :=
  fun z => ⟨z.1 ≫ f, by rw [← Category.assoc, z.2]⟩

theorem lifts_iff_same_scope_surjective {A B X Y : C} (i : A ⟶ B) (f : X ⟶ Y) :
    Lifts i f ↔ ∀ a : A ⟶ X, Function.Surjective (relativeMap i f a) := by
  constructor
  · intro h a b
    obtain ⟨z,hz,he⟩ := h a b.1 b.2.symm
    exact ⟨⟨z,hz⟩, Subtype.ext he⟩
  · intro h a b hab
    obtain ⟨z,hz⟩ := h a ⟨b,hab.symm⟩
    exact ⟨z.1,z.2,congrArg Subtype.val hz⟩

theorem unique_lift_iff_same_scope_bijective {A B X Y : C} (i : A ⟶ B) (f : X ⟶ Y) :
    (∀ (a : A ⟶ X) (b : B ⟶ Y), a ≫ f = i ≫ b →
      ∃! z : B ⟶ X, i ≫ z = a ∧ z ≫ f = b) ↔
    ∀ a : A ⟶ X, Function.Bijective (relativeMap i f a) := by
  constructor
  · intro h a
    constructor
    · intro x y he
      have hv : x.1 ≫ f = y.1 ≫ f := congrArg Subtype.val he
      obtain ⟨z,_,hu⟩ := h a (x.1 ≫ f) (by rw [← Category.assoc, x.2])
      apply Subtype.ext
      exact (hu x.1 ⟨x.2,rfl⟩).trans (hu y.1 ⟨y.2,hv.symm⟩).symm
    · intro b
      obtain ⟨z,hz,_⟩ := h a b.1 b.2.symm
      exact ⟨⟨z,hz.1⟩, Subtype.ext hz.2⟩
  · intro h a b hab
    obtain ⟨z,hz⟩ := (h a).2 ⟨b,hab.symm⟩
    have he : z.1 ≫ f = b := congrArg Subtype.val hz
    refine ⟨z.1,⟨z.2,he⟩,?_⟩
    intro y hy
    have hy' : i ≫ y = a ∧ y ≫ f = b := hy
    have hh : relativeMap i f a ⟨y,hy'.1⟩ = relativeMap i f a z :=
      Subtype.ext (hy'.2.trans he.symm)
    exact congrArg Subtype.val ((h a).1 hh)

end InteractionRepresentation
