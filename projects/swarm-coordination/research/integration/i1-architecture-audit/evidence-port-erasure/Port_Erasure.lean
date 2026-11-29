namespace Residual
namespace Erasure

variable {P M N C V O : Type}

structure PortRow (M C P V O : Type) where
  code : M
  context : C
  observed : P → V
  answer : O

def Different [DecidableEq P] [DecidableEq V]
    (all : Finset P) (a b : P → V) : Finset P :=
  all.filter fun p => a p ≠ b p

def Needs [DecidableEq P] [DecidableEq V]
    (rows : Set (PortRow M C P V O)) (all : Finset P) (f : M → N)
    (D : Finset P) : Prop :=
  ∃ a ∈ rows, ∃ b ∈ rows,
    a.context = b.context ∧ f a.code = f b.code ∧ a.answer ≠ b.answer ∧
    D = Different all a.observed b.observed

def Safe (rows : Set (PortRow M C P V O)) (keep : Finset P) (f : M → N) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows,
    a.context = b.context → f a.code = f b.code →
    (∀ p ∈ keep, a.observed p = b.observed p) → a.answer = b.answer

def Hits (keep D : Finset P) : Prop := ∃ p, p ∈ keep ∧ p ∈ D

theorem exact_hit [DecidableEq P] [DecidableEq V]
    (rows : Set (PortRow M C P V O)) (all keep : Finset P) (f : M → N)
    (sub : keep ⊆ all) :
    Safe rows keep f ↔ ∀ D, Needs rows all f D → Hits keep D := by
  classical
  constructor
  · intro safe D ⟨a,ha,b,hb,hc,he,ne,eq⟩
    subst D
    by_contra no
    have agreement : ∀ p ∈ keep, a.observed p = b.observed p := by
      intro p hp
      by_contra diff
      exact no ⟨p,hp,Finset.mem_filter.mpr ⟨sub hp,diff⟩⟩
    exact ne (safe a ha b hb hc he agreement)
  · intro covered a ha b hb hc he agreement
    by_contra diff
    obtain ⟨p,hp,hd⟩ := covered _ ⟨a,ha,b,hb,hc,he,diff,rfl⟩
    exact (Finset.mem_filter.mp hd).2 (agreement p hp)

variable [DecidableEq P]

def Minimal (F : Finset P → Prop) (D : Finset P) : Prop :=
  F D ∧ ∀ d, F d → d ⊂ D → False

def Causes (F : Finset P → Prop) (E : Finset P) : Prop :=
  ∃ D, F D ∧ D ⊆ E

theorem minimal_cause_exact (F : Finset P → Prop) (D : Finset P) :
    Minimal (Causes F) D ↔ Minimal F D := by
  constructor
  · rintro ⟨⟨e,he,hsub⟩,minimal⟩
    have same : e = D := by
      by_contra ne
      exact minimal e ⟨e,he,Finset.Subset.refl _⟩ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,ne⟩)
    subst e
    exact ⟨he, fun d hd s => minimal d ⟨d,hd,Finset.Subset.refl _⟩ s⟩
  · rintro ⟨hd,minimal⟩
    refine ⟨⟨D,hd,Finset.Subset.refl _⟩,?_⟩
    rintro e ⟨d,hd',hde⟩ s
    exact minimal d hd' (Finset.ssubset_of_subset_of_ssubset hde s)

theorem minimal_below (F : Finset P → Prop) (E : Finset P) (h : Causes F E) :
    ∃ D, Minimal F D ∧ D ⊆ E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases below : ∃ e, Causes F e ∧ e ⊂ E
    · obtain ⟨e,he,strict⟩ := below
      obtain ⟨D,hD,sub⟩ := ih e strict he
      exact ⟨D,hD,sub.trans strict.subset⟩
    · have exactness : Minimal (Causes F) E :=
        ⟨h, fun e he s => below ⟨e,he,s⟩⟩
      exact ⟨E,(minimal_cause_exact F E).mp exactness,Finset.Subset.refl _⟩

theorem canonical_minima (F G : Finset P → Prop)
    (same : ∀ E, Causes F E ↔ Causes G E) :
    ∀ D, Minimal F D ↔ Minimal G D := by
  intro D
  have eq : Causes F = Causes G := funext fun E => propext (same E)
  rw [←minimal_cause_exact F D,←minimal_cause_exact G D,eq]

theorem minimal_hits_enough (F : Finset P → Prop) (keep : Finset P) :
    (∀ D, F D → Hits keep D) ↔ (∀ D, Minimal F D → Hits keep D) := by
  constructor
  · intro h D d
    exact h D d.1
  · intro h E he
    obtain ⟨D,hd,s⟩ := minimal_below F E ⟨E,he,Finset.Subset.refl _⟩
    obtain ⟨p,k,m⟩ := h D hd
    exact ⟨p,k,s m⟩

end Erasure
end Residual

namespace Residual
namespace Erasure

variable {P : Type} [DecidableEq P]

def rowFor (D : Finset P) (b : Bool) : PortRow Unit (Finset P) P Bool Bool :=
  ⟨(),D,fun p => b && decide (p ∈ D),b⟩

def hittingRows (F : Finset P → Prop) : Set (PortRow Unit (Finset P) P Bool Bool) :=
  {r | ∃ D, F D ∧ ∃ b, r = rowFor D b}

/-- Reduces finite Hitting Set directly to evidence-port retention,
even with a fixed single storage code and binary replies. -/
theorem hitting_reduction (F : Finset P → Prop) (keep : Finset P) :
    Safe (hittingRows F) keep id ↔ ∀ D, F D → Hits keep D := by
  classical
  constructor
  · intro safe D hd
    by_contra none
    have ev : ∀ p ∈ keep, (rowFor D false).observed p = (rowFor D true).observed p := by
      intro p hp
      have notMem : p ∉ D := fun h => none ⟨p,hp,h⟩
      simp [rowFor,notMem]
    have eq := safe (rowFor D false) ⟨D,hd,false,rfl⟩
      (rowFor D true) ⟨D,hd,true,rfl⟩ rfl rfl ev
    cases eq
  · intro covers a ha b hb eq _ obs
    obtain ⟨d,hd,v,rfl⟩ := ha
    obtain ⟨e,he,w,rfl⟩ := hb
    change d = e at eq
    subst e
    obtain ⟨p,hp,hdp⟩ := covers d hd
    have output := obs p hp
    simpa [rowFor,hdp] using output

theorem hits_of_port_sequence (F : Finset P → Prop) (first second : Finset P) :
    (∀ D, F D → Hits (first ∩ second) D) ↔
      ∀ D, Minimal F D → Hits second (first ∩ D) := by
  rw [minimal_hits_enough F (first ∩ second)]
  constructor
  · rintro h D hd
    obtain ⟨p,hk,hD⟩ := h D hd
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hk
    exact ⟨p,h2,Finset.mem_inter.mpr ⟨h1,hD⟩⟩
  · rintro h D hd
    obtain ⟨p,hp,hk⟩ := h D hd
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hk
    exact ⟨p,Finset.mem_inter.mpr ⟨h1,hp⟩,h2⟩

end Erasure
end Residual
