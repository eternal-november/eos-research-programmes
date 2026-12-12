module
public import ContextualComposition.SelectedLawCopresheaf

/-! Native arrows as actual opposite co-presheaf maps into the additive Day
convolution of each entire raw fibre. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.SelectedLawEnvelope
open CategoryTheory
universe u

attribute [local instance] Classical.propDecidable
variable {A B : Context.{u,u}}

/-- Regrouping the finite measure on the entire raw fibre, including its zero entries. -/
theorem mapDomain_fibre {X Y : Type u} [Fintype X] (f : X → Y) (p : X →₀ ℝ) (y : Y) :
    p.mapDomain f y = ∑ x : {i // f i = y}, p x.val := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  calc
    _ = ∑ x : X, if f x = y then p x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = y <;> simp [h]
    _ = ∑ x ∈ Finset.univ.filter (fun i => f i = y), p x := (Finset.sum_filter _ _).symm
    _ = _ := Finset.sum_subtype _ (by simp) _

abbrev FibreMaps (A B : Context.{u,u}) (f : A.carrier → B.carrier) :=
  ∀ y, Copresheaf (B.coeff y) ⟶ Copresheaf (Day (fun i : {x // f x = y} => A.coeff i.val))

def FibreMaps.read {f : A.carrier → B.carrier} (k : FibreMaps A B f)
    (x : A.carrier) (b : Entry (B.coeff (f x))) : Entry (A.coeff x) :=
  ((k (f x)).app ⟨b.1⟩ b.2).entry ⟨x,rfl⟩

/-- The element obtained by substituting the fibre maps into the selected augmentation. -/
def FibreMaps.Preserves {f : A.carrier → B.carrier} (k : FibreMaps A B f) : Prop :=
  ∀ x, k.read x (B.chosen.entry (f x)) = A.chosen.entry x

theorem fibre_grades {f : A.carrier → B.carrier} (k : FibreMaps A B f)
    (b : ∀ y, Entry (B.coeff y)) :
    (weights (fun x => k.read x (b (f x)))).mapDomain f = weights b := by
  ext y
  rw [mapDomain_fibre]
  change (∑ i : {x // f x = y}, (k.read i.val (b (f i.val))).1.val) = (b y).1.val
  refine Eq.trans (Finset.sum_congr rfl ?_) (((k y).app ⟨(b y).1⟩ (b y).2).total)
  rintro ⟨x,hx⟩ _
  cases hx
  rfl

def FibreMaps.native {f : A.carrier → B.carrier} (k : FibreMaps A B f) (h : k.Preserves) : Native A B :=
  ⟨f,k.read,fibre_grades k,h⟩

/-- The augmentation supplies default entries outside a tested fibre. The coefficient
of that fibre is evaluated on the specified arbitrary target element. -/
def Native.fibreMaps (h : Native A B) : FibreMaps A B h.addr :=
  fun y => Discrete.natTrans fun t => TypeCat.ofHom fun v =>
    let q := Function.update B.chosen.entry y (⟨t.as,v⟩ : Entry (B.coeff y))
    { entry := fun i => h.read i.val (q (h.addr i.val))
      total := by
        have e := DFunLike.congr_fun (h.grades q) y
        rw [mapDomain_fibre] at e
        change (∑ i : {x // h.addr x = y}, (h.read i.val (q (h.addr i.val))).1.val) = (q y).1.val at e
        simpa only [q, Function.update_self] using e }

@[simp] theorem Native.fibreMaps_read (h : Native A B) (x : A.carrier) (v : Entry (B.coeff (h.addr x))) :
    h.fibreMaps.read x v = h.read x v := by
  change h.read x (Function.update B.chosen.entry (h.addr x) ⟨v.1,v.2⟩ (h.addr x)) = _
  rw [Function.update_self]

theorem Native.fibreMaps_preserves (h : Native A B) : h.fibreMaps.Preserves :=
  fun x => (h.fibreMaps_read x _).trans (h.augmentation x)

private theorem fibreMaps_ext {f : A.carrier → B.carrier} {k l : FibreMaps A B f}
    (h : ∀ x v, k.read x v = l.read x v) : k = l := by
  funext y
  apply NatTrans.ext
  funext t
  apply ConcreteCategory.hom_ext
  intro v
  have he : ((k y).app t v).entry = ((l y).app t v).entry := by
    funext i
    obtain ⟨x,hx⟩ := i
    cases hx
    exact h x ⟨t.as,v⟩
  have extDay {X : Type u} [Fintype X] {F : X → Coefficient.{u}} {s : Mass} {a b : Day F s} (e : a.entry = b.entry) : a = b := by
    cases a; cases b; cases e; rfl
  exact extDay he

/-- The two presentations carry the same entire native arrow, with its actual raw
function, all coefficient maps at every grade, and the augmentation equation. -/
def nativeFibreEquiv (A B : Context.{u,u}) :
    Native A B ≃ (Σ f : A.carrier → B.carrier, {k : FibreMaps A B f // k.Preserves}) where
  toFun h := ⟨h.addr,h.fibreMaps,h.fibreMaps_preserves⟩
  invFun z := z.2.val.native z.2.property
  left_inv h := Native.ext rfl (heq_of_eq (funext fun x => funext (h.fibreMaps_read x)))
  right_inv := by
    rintro ⟨f,⟨k,h⟩⟩
    have maps : (k.native h).fibreMaps = k := fibreMaps_ext fun x v => (k.native h).fibreMaps_read x v
    exact congrArg (fun z : {l : FibreMaps A B f // l.Preserves} => Sigma.mk (β := fun g => {l : FibreMaps A B g // l.Preserves}) f z) (Subtype.ext maps)

end ContextualComposition.SelectedLawEnvelope
