import Mathlib

namespace PolicyCatalogue

variable {W P A : Type}

def Extends (part full : P → Option A) : Prop :=
  ∀ t a, part t = some a → full t = some a

def Compatible (row : W → P → Option A) : Prop :=
  ∀ u v t a b, row u t = some a → row v t = some b → a = b

/-- Common here means common on jointly reachable complete visible
prefixes, not the same hidden source state and not just the root action. -/
theorem gluing (row : W → P → Option A) :
    Compatible row ↔ ∃ f : P → Option A, ∀ w, Extends (row w) f := by
  classical
  constructor
  · intro compatible
    let f : P → Option A := fun t =>
      if z : ∃ q : W × A, row q.1 t = some q.2 then some z.choose.2 else none
    refine ⟨f, ?_⟩
    intro w t a ha
    have z : ∃ q : W × A, row q.1 t = some q.2 := ⟨(w,a),ha⟩
    have eq := compatible z.choose.1 w t z.choose.2 a z.choose_spec ha
    change (if z' : ∃ q : W × A, row q.1 t = some q.2 then some z'.choose.2 else none) = some a
    rw [dite_eq_left z,eq]
  · rintro ⟨f, ext⟩ u v t a b h k
    exact Option.some.inj ((ext u t a h).symm.trans (ext v t b k))

def Covered (seen : Set P) (f : P → Option A) : Prop :=
  ∀ t ∈ seen, ∃ a, f t = some a

theorem preserve_reachable {seen : W → Set P} {row : W → P → Option A}
    {f : P → Option A} (ext : ∀ w, Extends (row w) f)
    (covers : ∀ w, Covered (seen w) (row w)) :
    Covered (⋃ w, seen w) f := by
  intro t ht
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp ht
  obtain ⟨a,ha⟩ := covers w t hw
  exact ⟨a, ext w t a ha⟩

/-- Pairwise shared candidates are not a consistency check on the
unfixed rows. First choose one row per world, then test compatibility. -/
theorem assemble_catalogue {C : W → (P → Option A) → Prop} :
    (∃ row : W → P → Option A, (∀ w, C w (row w)) ∧ Compatible row) ↔
    (∃ full : P → Option A, ∀ w, ∃ r, C w r ∧ Extends r full) := by
  constructor
  · rintro ⟨row,valid,compat⟩
    obtain ⟨full,extendsRow⟩ := (gluing row).mp compat
    exact ⟨full,fun w => ⟨row w,valid w,extendsRow w⟩⟩
  · rintro ⟨full,witness⟩
    classical
    let row : W → P → Option A := fun w => (witness w).choose
    exact ⟨row,fun w => (witness w).choose_spec.1,
      (gluing row).mpr ⟨full,fun w => (witness w).choose_spec.2⟩⟩

/-- An unchanged checked policy can be transported through a qualified
prefix projection exactly when it prescribes no two commands at one
projected prefix. This does not certify the projection's plant premise. -/
theorem project_iff {Q : Type} (q : P → Q) (f : P → Option A) :
    (∃ g : Q → Option A, ∀ s a, f s = some a → g (q s) = some a) ↔
      (∀ s t a b, q s = q t → f s = some a → f t = some b → a = b) := by
  constructor
  · rintro ⟨g,h⟩ s t a b eq sa tb
    exact Option.some.inj ((h s a sa).symm.trans (eq ▸ h t b tb))
  · intro compat
    classical
    let g : Q → Option A := fun k =>
      if w : ∃ t : P × A, q t.1 = k ∧ f t.1 = some t.2
      then some w.choose.2 else none
    refine ⟨g, ?_⟩
    intro s a sa
    have w : ∃ t : P × A, q t.1 = q s ∧ f t.1 = some t.2 := ⟨(s,a), rfl, sa⟩
    have eq := compat w.choose.1 s w.choose.2 a w.choose_spec.1 w.choose_spec.2 sa
    change (if h : ∃ t : P × A, q t.1 = q s ∧ f t.1 = some t.2
      then some h.choose.2 else none) = some a
    rw [dite_eq_left w, eq]

end PolicyCatalogue

#print axioms PolicyCatalogue.gluing
#print axioms PolicyCatalogue.preserve_reachable
#print axioms PolicyCatalogue.assemble_catalogue
#print axioms PolicyCatalogue.project_iff
