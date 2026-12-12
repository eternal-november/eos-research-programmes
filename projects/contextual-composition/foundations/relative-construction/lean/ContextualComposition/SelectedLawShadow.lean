module
public import ContextualComposition.FairBitCouplingFamily
public import Mathlib.CategoryTheory.Limits.WeakLimits.Basic

@[expose] public section
namespace ContextualComposition.SelectedLaw
open CategoryTheory CategoryTheory.Limits
open FiniteProbabilityLaws CouplingPullbacks AllCouplings CouplingChains ConeWiring
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
universe u v w

/-- The full finite-carrier part of the existing category of raw effects and deterministic law-preserving maps. -/
def FinProb := {P : Effect distribution.{u} // Finite P.carrier}

namespace FinProb
abbrev effect (P : FinProb.{u}) := P.val
abbrev carrier (P : FinProb.{u}) := P.effect.carrier
abbrev law (P : FinProb.{u}) : Law P.carrier := P.effect.law
instance (P : FinProb.{u}) : Finite P.carrier := P.property

@[reducible] def ofLaw (T : Type u) [Finite T] (μ : Law T) : FinProb := ⟨⟨T,μ⟩,inferInstanceAs (Finite T)⟩

instance : Category FinProb.{u} where
  Hom A B := A.effect ⟶ B.effect
  id A := 𝟙 A.effect
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

abbrev run {A B : FinProb.{u}} (f : A ⟶ B) : A.carrier → B.carrier :=
  (show StateMap distribution A.effect B.effect from f).run

theorem preserves {A B : FinProb.{u}} (f : A ⟶ B) : image (run f) A.law = B.law :=
  (show StateMap distribution A.effect B.effect from f).preserves

def hom {A B : FinProb.{u}} (f : A.carrier → B.carrier) (h : image f A.law = B.law) : A ⟶ B := ⟨f,h⟩

@[simp] theorem hom_run {A B : FinProb.{u}} (f : A.carrier → B.carrier) (h : image f A.law = B.law) : run (hom f h) = f := rfl

@[ext] theorem hom_ext {A B : FinProb.{u}} {f g : A ⟶ B} (h : ∀ x, run f x = run g x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      obtain rfl : f = g := funext h
      rfl

/-- Couplings live on the full Cartesian product, retaining addresses of mass zero. -/
abbrev Coupling (A B : FinProb.{u}) := AllCouplings.Hom distribution A.effect B.effect

end FinProb

/-- Every binary cone factors through these two projections, with no uniqueness requirement. -/
def FactorsAll {C : Type w} [Category.{v} C] {A B W : C} (p : W ⟶ A) (q : W ⟶ B) : Prop :=
  ∀ (Z : C) (f : Z ⟶ A) (g : Z ⟶ B), ∃ h : Z ⟶ W, h ≫ p = f ∧ h ≫ q = g

private theorem shadow_leg {C E : Type*} [Category* C] [Category* E] (J : C ⥤ E) (S : E ⥤ C) (e : J ⋙ S ≅ 𝟭 C)
    {W : E} {A Z : C} (h : J.obj Z ⟶ W) (p : W ⟶ J.obj A) (f : Z ⟶ A) (eq : h ≫ p = J.map f) :
    (e.inv.app Z ≫ S.map h) ≫ (S.map p ≫ e.hom.app A) = f := by
  rw [Category.assoc,← S.map_comp_assoc,eq]
  have n := e.hom.naturality f
  change S.map (J.map f) ≫ e.hom.app A = e.hom.app Z ≫ f at n
  rw [n,Iso.inv_hom_id_app_assoc]

/-- A section up to natural isomorphism carries any proposed weak factorization property back to the original category. -/
theorem shadow_factors {C E : Type*} [Category* C] [Category* E] (J : C ⥤ E) (S : E ⥤ C) (e : J ⋙ S ≅ 𝟭 C)
    {A B : C} {W : E} {p : W ⟶ J.obj A} {q : W ⟶ J.obj B} (univ : FactorsAll p q) :
    FactorsAll (S.map p ≫ e.hom.app A) (S.map q ≫ e.hom.app B) := by
  intro Z f g
  obtain ⟨h,ha,hb⟩ := univ (J.obj Z) (J.map f) (J.map g)
  exact ⟨e.inv.app Z ≫ S.map h, shadow_leg J S e h p f ha, shadow_leg J S e h q g hb⟩

/-- All couplings factoring through a fixed native apex have the same pushforward along the two projections. -/
theorem joint_forced {A B W : FinProb.{u}} (p : W ⟶ A) (q : W ⟶ B)
    (univ : FactorsAll p q) (t : FinProb.Coupling A B) :
    image (fun z => (FinProb.run p z,FinProb.run q z)) W.law = t.val := by
  let : Fintype A.carrier := @Fintype.ofFinite _ A.property
  let : Fintype B.carrier := @Fintype.ofFinite _ B.property
  let Z := FinProb.ofLaw (A.carrier × B.carrier) t.val
  let f : Z ⟶ A := FinProb.hom (A := Z) (B := A) Prod.fst t.property.1
  let g : Z ⟶ B := FinProb.hom (A := Z) (B := B) Prod.snd t.property.2
  obtain ⟨h,left,right⟩ := univ Z f g
  let join := fun z => (FinProb.run p z,FinProb.run q z)
  have hj : join ∘ FinProb.run h = id := by
    funext z
    exact Prod.ext (congrFun (congrArg (fun m : Z ⟶ A => FinProb.run m) left) z)
      (congrFun (congrArg (fun m : Z ⟶ B => FinProb.run m) right) z)
  exact (congrArg (push distribution join) (FinProb.preserves h)).symm.trans
    ((push_push distribution (FinProb.run h) join t.val).trans
      ((congrArg (fun m => push distribution m t.val) hj).trans (push_id distribution t.val)))

section Obstruction
variable {E : Type w} [Category.{v} E] (J : FinProb.{u} ⥤ E) (S : E ⥤ FinProb.{u}) (e : J ⋙ S ≅ 𝟭 _)
variable {A B : FinProb.{u}} (t t' : FinProb.Coupling A B) (hne : t ≠ t')
include S e t t' hne

/-- No object of the enlarged category, with any chosen pair of legs, can even weakly represent two distinct joint laws. -/
theorem no_weak_apex (W : E) (p : W ⟶ J.obj A) (q : W ⟶ J.obj B) : ¬ FactorsAll p q := by
  intro h
  have lifts := shadow_factors J S e h
  exact hne (Subtype.ext ((joint_forced _ _ lifts t).symm.trans (joint_forced _ _ lifts t')))

/-- The original embedded pair has no weak product in the entire target category. -/
theorem no_weak_product : ¬ HasWeakLimit (Limits.pair (J.obj A) (J.obj B)) := by
  intro h
  obtain ⟨w⟩ := h.exists_weakLimitCone
  apply no_weak_apex J S e t t' hne w.cone.pt (BinaryFan.fst w.cone) (BinaryFan.snd w.cone)
  intro Z f g
  let c := BinaryFan.mk f g
  exact ⟨w.isWeakLimit.lift c, w.isWeakLimit.fac c ⟨WalkingPair.left⟩, w.isWeakLimit.fac c ⟨WalkingPair.right⟩⟩

theorem no_product : ¬ HasBinaryProduct (J.obj A) (J.obj B) := by
  intro h
  exact no_weak_product J S e t t' hne inferInstance
end Obstruction

/-- The original fair-bit law on the two raw boolean values. -/
def fairBit : FinProb.{0} := FinProb.ofLaw Bool IndependentProbabilityProduct.coin.law

/-- The endpoint-one coupling in the native interval family weights exactly the two equal-bit pairs. -/
def fairDiagonal : FinProb.Coupling fairBit fairBit := FairBitCouplingFamily.coupling ⟨1,by norm_num,by norm_num⟩

/-- The endpoint-zero coupling in the same family weights exactly the two opposite-bit pairs. -/
def fairAntidiagonal : FinProb.Coupling fairBit fairBit := FairBitCouplingFamily.coupling ⟨0,by norm_num,by norm_num⟩

theorem fairDiagonal_mass (b c : Bool) :
    fairDiagonal.val.mass (b,c) = if b = c then (1 : ℝ)/2 else 0 := by
  change (if b = c then (1 : ℝ)/2 else (1-1)/2) = _
  by_cases h : b=c <;> simp [h]

theorem fairAntidiagonal_mass (b c : Bool) :
    fairAntidiagonal.val.mass (b,c) = if b = c then 0 else (1 : ℝ)/2 := by
  change (if b = c then (0 : ℝ)/2 else (1-0)/2) = _
  by_cases h : b=c <;> simp [h]

theorem fair_couplings_distinct : fairDiagonal ≠ fairAntidiagonal := by
  intro h
  have p := congrArg (fun t : FinProb.Coupling fairBit fairBit => t.val.mass (false,false)) h
  rw [fairDiagonal_mass,fairAntidiagonal_mass] at p
  norm_num at p

variable {E : Type w} [Category.{v} E] (J : FinProb.{0} ⥤ E) (S : E ⥤ FinProb.{0}) (e : J ⋙ S ≅ 𝟭 _)
include S e

/-- The embedded fair bits have no weak product in an arbitrary category carrying this selected-law shadow. -/
theorem fairBit_no_weak_product : ¬ HasWeakLimit (Limits.pair (J.obj fairBit) (J.obj fairBit)) :=
  no_weak_product J S e fairDiagonal fairAntidiagonal fair_couplings_distinct

theorem fairBit_no_product : ¬ HasBinaryProduct (J.obj fairBit) (J.obj fairBit) :=
  no_product J S e fairDiagonal fairAntidiagonal fair_couplings_distinct

end
end ContextualComposition.SelectedLaw
