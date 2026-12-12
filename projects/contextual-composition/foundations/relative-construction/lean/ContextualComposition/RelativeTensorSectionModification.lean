module
public import ContextualComposition.RelativeTensorPureLeftSection
public import ContextualComposition.RelativeTensorMixedBundlingInterfaces

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vD uD vS uS vA uA

private theorem testOnSection {A C D : Type*} [Category* A] [Category* C] [Category* D]
    (S : A ⥤ C) [S.IsEquivalence] {F G : C ⥤ D} (l r : F ⟶ G)
    (h : ∀ x, l.app (S.obj x) = r.app (S.obj x)) : l = r :=
  ((Functor.whiskeringLeft A C D).obj S).map_injective (NatTrans.ext (funext h))

section Column
variable {B : Type u} [Category.{v} B] {F G : LocallyDiscrete B ⥤ᵖ Cat.{vS,uS}}
variable (S : LocallyDiscrete B → Cat.{vA,uA}) (sectionAt : ∀ i : LocallyDiscrete B, S i ⥤ F.obj i)
variable [∀ i, (sectionAt i).IsEquivalence] (l r : F ⟶ G)
variable (e : ∀ i, (l.app i).toFunctor ≅ (r.app i).toFunctor)

/-- For an equivalence in each source fibre, test the modification equation on the chosen section objects. -/
def sectionColumnIso
    (compare : ∀ {i j : LocallyDiscrete B} (f : i ⟶ j) (x : S i),
      (e j).hom.app ((F.map f).toFunctor.obj ((sectionAt i).obj x)) ≫ (r.naturality f).hom.toNatTrans.app ((sectionAt i).obj x) =
        (l.naturality f).hom.toNatTrans.app ((sectionAt i).obj x) ≫ (G.map f).toFunctor.map ((e i).hom.app ((sectionAt i).obj x))) :
    l ≅ r :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk (e i)) (by
    intro i j f
    apply Cat.Hom₂.ext
    exact testOnSection (sectionAt i) _ _ (compare f))
end Column

section Curried
variable {B : Type u} {D : Type uD} [Category.{v} B] [Category.{vD} D]
variable {F G : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete B ⥤ᵖ Cat.{vS,uS})}
variable (S : LocallyDiscrete D → LocallyDiscrete B → Cat.{vA,uA})
variable (sectionAt : ∀ d a, S d a ⥤ (F.obj d).obj a)
variable [∀ d a, (sectionAt d a).IsEquivalence] (l r : F ⟶ G)
variable (e : ∀ d a, ((l.app d).app a).toFunctor ≅ ((r.app d).app a).toFunctor)

/-- The two endpoint equations on section objects. No naturality square outside their images is required. -/
structure SectionComparisons : Prop where
  input (d : LocallyDiscrete D) {a b : LocallyDiscrete B} (f : a ⟶ b) (x : S d a) :
    let z := (sectionAt d a).obj x
    (e d b).hom.app (((F.obj d).map f).toFunctor.obj z) ≫ ((r.app d).naturality f).hom.toNatTrans.app z =
      ((l.app d).naturality f).hom.toNatTrans.app z ≫ ((G.obj d).map f).toFunctor.map ((e d a).hom.app z)
  output {d k : LocallyDiscrete D} (g : d ⟶ k) (a : LocallyDiscrete B) (x : S d a) :
    let z := (sectionAt d a).obj x
    (e k a).hom.app (((F.map g).app a).toFunctor.obj z) ≫ ((r.naturality g).hom.as.app a).toNatTrans.app z =
      ((l.naturality g).hom.as.app a).toNatTrans.app z ≫ ((G.map g).app a).toFunctor.map ((e d a).hom.app z)

/-- Section comparisons assemble to an invertible modification in both index directions. -/
def sectionModification (h : SectionComparisons S sectionAt l r e) : l ≅ r :=
  Pseudofunctor.StrongTrans.isoMk (fun d =>
    sectionColumnIso (S d) (sectionAt d) (l.app d) (r.app d) (e d) (fun f x => h.input d f x)) (by
      intro d k g
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro a
      apply Cat.Hom₂.ext
      exact testOnSection (sectionAt d a) _ _ (h.output g a))

theorem sectionModification_app (h : SectionComparisons S sectionAt l r e) (d : LocallyDiscrete D)
    (a : LocallyDiscrete B) :
    ((sectionModification S sectionAt l r e h).hom.as.app d).as.app a = (e d a).hom.toCatHom₂ := rfl

omit [∀ d a, (sectionAt d a).IsEquivalence] in
/-- Recover the tests from a given modification with the specified components. -/
theorem sectionComparisons_of_iso (η : l ≅ r)
    (he : ∀ d a, (η.hom.as.app d).as.app a = (e d a).hom.toCatHom₂) :
    SectionComparisons S sectionAt l r e := by
  constructor
  · intro d a b f x
    have h := (η.hom.as.app d).as.naturality f
    rw [he,he] at h
    exact NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans h) ((sectionAt d a).obj x)
  · intro d k g a x
    have h := congrArg (fun z => z.as.app a) (η.hom.as.naturality g)
    change ((F.map g).app a ◁ (η.hom.as.app k).as.app a) ≫ _ =
      _ ≫ ((η.hom.as.app d).as.app a ▷ (G.map g).app a) at h
    rw [he,he] at h
    exact NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans h) ((sectionAt d a).obj x)

theorem sectionModification_iff : SectionComparisons S sectionAt l r e ↔
    ∃ η : l ≅ r, ∀ d a, (η.hom.as.app d).as.app a = (e d a).hom.toCatHom₂ :=
  ⟨fun h => ⟨sectionModification S sectionAt l r e h, sectionModification_app S sectionAt l r e h⟩,
    fun ⟨η,he⟩ => sectionComparisons_of_iso S sectionAt l r e η he⟩
end Curried
end ContextualComposition.RelativeTensor.Iterated
