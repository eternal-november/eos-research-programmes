module
public import ContextualComposition.SelectedLawDayFibres

/-! Substituting whole-fibre Day maps into the global augmentation, in the
ordinary co-presheaf category before taking its opposite. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.SelectedLawEnvelope
open CategoryTheory
universe u v

/-- Every covariant set-valued functor on the discrete mass category is represented by its fibres. -/
def readCopresheaf (F : Discrete Mass ⥤ Type v) : F ≅ Copresheaf (fun s => F.obj ⟨s⟩) :=
  Discrete.natIsoFunctor

@[ext] theorem Day.ext {X : Type u} [Fintype X] {F : X → Coefficient.{v}} {t : Mass} {p q : Day F t}
    (h : p.entry = q.entry) : p = q := by
  cases p; cases q; cases h; rfl

attribute [local instance] Classical.propDecidable
variable {A B C : Context.{u,u}} {f : A.carrier → B.carrier}

private theorem total_weights {X : Type u} [Fintype X] {F : X → Coefficient.{u}}
    (b : ∀ x, Entry (F x)) :
    (weights b).sum (fun _ r => r) = ∑ x, (b x).1.val :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem FibreMaps.substitute_total (k : FibreMaps A B f) {t : Mass} (p : Day B.coeff t) :
    (∑ x, (k.read x (p.entry (f x))).1.val) = t.val := by
  let a := fun x => k.read x (p.entry (f x))
  have eq := congrArg (fun d : B.carrier →₀ ℝ => d.sum fun _ r => r) (fibre_grades k p.entry)
  have preserve : ((weights a).mapDomain f).sum (fun _ r => r) = (weights a).sum (fun _ r => r) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  exact (total_weights a).symm.trans (preserve.symm.trans (eq.trans ((total_weights p.entry).trans p.total)))

/-- The actual natural transformation between the two global Day products. -/
def FibreMaps.substitution (k : FibreMaps A B f) :
    Copresheaf (Day B.coeff) ⟶ Copresheaf (Day A.coeff) :=
  Discrete.natTrans fun _ => TypeCat.ofHom fun p =>
    ⟨fun x => k.read x (p.entry (f x)),k.substitute_total p⟩

/-- A tuple-wise condition is exactly the global augmentation triangle in the co-presheaf category. -/
theorem FibreMaps.preserves_iff_triangle (k : FibreMaps A B f) :
    k.Preserves ↔ B.augmentation ≫ k.substitution = A.augmentation := by
  constructor
  · intro h
    apply (representAt one (Day A.coeff)).injective
    apply Day.ext
    exact funext h
  · intro h x
    exact congrArg (fun e => ((representAt one (Day A.coeff)) e).entry x) h

/-- Native identity induces the identity of the actual global Day presheaf. -/
theorem substitution_ident (A : Context.{u,u}) :
    (Native.ident A).fibreMaps.substitution = 𝟙 (Copresheaf (Day A.coeff)) := by
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro p
  apply Day.ext
  exact funext fun x => (Native.ident A).fibreMaps_read x _

/-- The direction reverses on the two global Day products as it does on the fibre maps. -/
theorem substitution_comp (h : Native A B) (k : Native B C) :
    (h.comp k).fibreMaps.substitution = k.fibreMaps.substitution ≫ h.fibreMaps.substitution := by
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro p
  apply Day.ext
  funext x
  change (h.comp k).fibreMaps.read x _ = h.fibreMaps.read x (k.fibreMaps.read _ _)
  rw [Native.fibreMaps_read, Native.fibreMaps_read, Native.fibreMaps_read]
  rfl

end ContextualComposition.SelectedLawEnvelope
