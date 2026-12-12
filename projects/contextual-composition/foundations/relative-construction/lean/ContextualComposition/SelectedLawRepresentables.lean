module
public import ContextualComposition.SelectedLawCopresheaf

/-! The original discrete scalar coefficients embed as the mass representables.
All raw positions, including zero-weight positions, survive the section. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.SelectedLawEnvelope
open CategoryTheory FiniteProbabilityLaws
universe u

def massAt {X : Type u} (p : Law X) (x : X) : Mass :=
  ⟨p.mass x,p.nonnegative x⟩

def generator (s : Mass) : Entry (represent.{u} s) := ⟨s,⟨⟨rfl⟩⟩⟩

theorem generator_unique {s : Mass} (x : Entry (represent.{u} s)) : x = generator s := by
  obtain ⟨t,⟨⟨e⟩⟩⟩ := x
  cases e
  rfl

def scalarContext {X : Type u} [Finite X] (p : Law X) : Context.{u,u} :=
  letI := Fintype.ofFinite X
  { carrier := X
    finite := inferInstance
    coeff := fun x => represent (massAt p x)
    augmentation := (representAt _ _).symm
      { entry := fun x => generator (massAt p x)
        total := (Finsupp.sum_fintype p.mass (fun _ r => r) (fun _ => rfl)).symm.trans p.normalized } }

@[simp] theorem scalarContext_chosen {X : Type u} [Finite X] (p : Law X) (x : X) :
    (scalarContext p).chosen.entry x = generator (massAt p x) := rfl

@[simp] theorem scalarContext_law {X : Type u} [Finite X] (p : Law X) : (scalarContext p).law = p :=
  Law.ext fun _ => rfl

/-- A preserving function gives the genuine native arrow between the scalar representables. -/
def scalarMap {X Y : Type u} [Finite X] [Finite Y] {p : Law X} {q : Law Y}
    (f : X → Y) (hf : image f p = q) : scalarContext p ⟶ scalarContext q where
  addr := f
  read x _ := generator (massAt p x)
  grades k := by
    have e : k = (scalarContext q).chosen.entry := funext fun y => generator_unique (k y)
    rw [e]
    have a : @weights X (scalarContext p).finite (fun x => represent.{u} (massAt p x)) (fun x => generator (massAt p x)) = p.mass := DFunLike.ext _ _ fun _ => rfl
    have b : weights (scalarContext q).chosen.entry = q.mass := DFunLike.ext _ _ fun _ => rfl
    exact (congrArg (Finsupp.mapDomain f) a).trans ((congrArg Law.mass hf).trans b.symm)
  augmentation _ := rfl

theorem scalarMap_unique {X Y : Type u} [Finite X] [Finite Y] {p : Law X} {q : Law Y}
    {f g : scalarContext p ⟶ scalarContext q} (h : f.addr = g.addr) : f = g := by
  obtain ⟨f,r,pr,pa⟩ := f
  obtain ⟨g,s,qr,qa⟩ := g
  change f = g at h
  cases h
  have eq : r = s := funext fun x => funext fun v => (generator_unique (r x v)).trans (generator_unique (s x v)).symm
  cases eq
  rfl

end ContextualComposition.SelectedLawEnvelope
