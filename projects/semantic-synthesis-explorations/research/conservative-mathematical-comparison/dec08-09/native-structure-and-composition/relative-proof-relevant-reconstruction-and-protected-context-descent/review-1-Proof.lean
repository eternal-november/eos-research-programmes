import Mathlib
open CategoryTheory
namespace FactorAudit
universe v u
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
structure Factor (q : C ⥤ D) {a b : D} (f : a ⟶ b) where
  obj : C
  left : a ⟶ q.obj obj
  right : q.obj obj ⟶ b
  equation : left ≫ right = f
structure Arrow {q : C ⥤ D} {a b : D} {f : a ⟶ b} (x y : Factor q f) where
  hom : x.obj ⟶ y.obj
  left_eq : x.left ≫ q.map hom = y.left
  right_eq : q.map hom ≫ y.right = x.right
@[ext] theorem arrow_ext {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    {x y : Factor q f} (h k : Arrow x y) (heq : h.hom = k.hom) : h = k := by
  cases h
  cases k
  cases heq
  rfl
instance factorCategory {q : C ⥤ D} {a b : D} {f : a ⟶ b} : Category (Factor q f) where
  Hom x y := Arrow x y
  id x := ⟨𝟙 _,by simp,by simp⟩
  comp h k := ⟨h.hom ≫ k.hom,by
    rw [q.map_comp,← Category.assoc,h.left_eq,k.left_eq],by
    rw [q.map_comp,Category.assoc,k.right_eq,h.right_eq]⟩
  id_comp h := by apply arrow_ext; exact Category.id_comp _
  comp_id h := by apply arrow_ext; exact Category.comp_id _
  assoc h k l := by apply arrow_ext; exact Category.assoc _ _ _
def root {q : C ⥤ D} {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) : Factor q f :=
  ⟨c,i,r ≫ f,by rw [← Category.assoc,hir,Category.id_comp]⟩
noncomputable def coneArrow {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a)
    (x : Factor q f) : root f i r hir ⟶ x :=
  ⟨q.preimage (r ≫ x.left),by
    change i ≫ q.map (q.preimage (r ≫ x.left)) = x.left
    rw [q.map_preimage,← Category.assoc,hir,Category.id_comp],by
    change q.map (q.preimage (r ≫ x.left)) ≫ x.right = r ≫ f
    rw [q.map_preimage,Category.assoc,x.equation]⟩
theorem cone_naturality {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) {x y : Factor q f} (h : x ⟶ y) :
    coneArrow f i r hir x ≫ h = coneArrow f i r hir y := by
  apply arrow_ext
  apply q.map_injective
  change q.map (q.preimage (r ≫ x.left) ≫ h.hom) =
    q.map (q.preimage (r ≫ y.left))
  rw [q.map_comp,q.map_preimage,q.map_preimage,Category.assoc,h.left_eq]
noncomputable def contraction {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) :
    (Functor.const (Factor q f)).obj (root f i r hir) ⟶ 𝟭 (Factor q f) where
  app := coneArrow f i r hir
  naturality x y h := by
    change (𝟙 _) ≫ coneArrow f i r hir y = coneArrow f i r hir x ≫ h
    rw [Category.id_comp,cone_naturality]
theorem cone_root_image {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b)
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    q.map (coneArrow f i r hir (root f i r hir)).hom = r ≫ i := by
  exact q.map_preimage _
theorem split_idempotent {q : C ⥤ D} {a : D}
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
  simp only [Category.assoc]
  rw [← Category.assoc i r i,hir,Category.id_comp]
theorem constant_bool_not_identity : (fun _ : Bool => false) ≠ id := by
  intro h
  have := congrFun h true
  simp at this
theorem two_factor_endomorphisms :
    ∃ f g : Bool → Bool, f ≠ g ∧ f false = false ∧ g false = false ∧
      (fun _ : Bool => ()) ∘ f = (fun _ : Bool => ()) ∘ g := by
  exact ⟨(fun _ => false),id,constant_bool_not_identity,rfl,rfl,rfl⟩
end FactorAudit
