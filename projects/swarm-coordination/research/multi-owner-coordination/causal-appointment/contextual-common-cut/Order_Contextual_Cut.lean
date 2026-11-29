import Mathlib
namespace CutEnvelope
variable {E H : Type*}
abbrev Edges (E : Type*) := E → E → Prop
def closed (R : Edges E) (C : Set E) : Prop :=
  ∀ a b, a ∈ C → R a b → b ∈ C
def unionPred (W : Set H) (source : H → Edges E) : Edges E :=
  fun a b => ∃ w ∈ W, source w a b
theorem closed_union (W : Set H) (source : H → Edges E) (C : Set E) :
    closed (unionPred W source) C ↔ ∀ w ∈ W, closed (source w) C := by
  constructor
  · intro h w hw a b ha hab
    exact h a b ha ⟨w,hw,hab⟩
  · rintro h a b ha ⟨w,hw,hab⟩
    exact h w hw a b ha hab

def lower (R : Edges E) (L : Set E) : Set E :=
  {b | ∃ a ∈ L, Relation.ReflTransGen R a b}
def upper (R : Edges E) (U : Set E) : Set E :=
  {a | ∀ b, Relation.ReflTransGen R a b → b ∈ U}

theorem closed_allpaths (R : Edges E) (C : Set E) (h : closed R C)
    {a b : E} (ha : a ∈ C) (p : Relation.ReflTransGen R a b) : b ∈ C := by
  induction p with
  | refl => exact ha
  | tail _ st ih => exact h _ _ ih st

theorem lower_closed (R : Edges E) (L : Set E) : closed R (lower R L) := by
  rintro a b ⟨z,hz,hza⟩ hab
  exact ⟨z,hz,hza.tail hab⟩

theorem upper_closed (R : Edges E) (U : Set E) : closed R (upper R U) := by
  intro a b h hab z p
  exact h z ((Relation.ReflTransGen.single hab).trans p)

theorem lower_least (R : Edges E) (L C : Set E) (h : closed R C) :
    L ⊆ C ↔ lower R L ⊆ C := by
  constructor
  · rintro f a ⟨z,hz,hza⟩
    exact closed_allpaths R C h (f hz) hza
  · intro f a ha
    exact f ⟨a,ha,Relation.ReflTransGen.refl⟩

theorem upper_greatest (R : Edges E) (U C : Set E) (h : closed R C) :
    C ⊆ U ↔ C ⊆ upper R U := by
  constructor
  · intro f a ha b p
    exact f (closed_allpaths R C h ha p)
  · intro f a ha
    exact f ha a Relation.ReflTransGen.refl

theorem exact_empty (R : Edges E) (L U : Set E) :
    (∃ C : Set E, closed R C ∧ L ⊆ C ∧ C ⊆ U) ↔
    ∀ a ∈ L, ∀ b, Relation.ReflTransGen R a b → b ∈ U := by
  constructor
  · rintro ⟨C,h,l,u⟩ a ha b hab
    exact u (closed_allpaths R C h (l ha) hab)
  · intro p
    refine ⟨lower R L,lower_closed R L,?_,?_⟩
    · intro a ha
      exact ⟨a,ha,Relation.ReflTransGen.refl⟩
    · rintro b ⟨a,ha,hab⟩
      exact p a ha b hab


def canAvoid (R : Edges E) (a b : E) : Prop :=
  ∃ C : Set E, closed R C ∧ a ∈ C ∧ b ∉ C

theorem canAvoid_iff (R : Edges E) (a b : E) :
    canAvoid R a b ↔ ¬ Relation.ReflTransGen R a b := by
  constructor
  · rintro ⟨C,h,ha,hb⟩ p
    exact hb (closed_allpaths R C h ha p)
  · intro hn
    refine ⟨lower R {a},lower_closed R {a},?_,?_⟩
    · exact ⟨a,rfl,Relation.ReflTransGen.refl⟩
    · rintro ⟨x,hx,hxb⟩
      rw [Set.mem_singleton_iff.mp hx] at hxb
      exact hn hxb

theorem complete_for_negative_probes (R S : Edges E)
    (test : ∀ a b, canAvoid R a b ↔ canAvoid S a b) :
    ∀ a b, Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S a b := by
  classical
  intro a b
  have h := test a b
  rw [canAvoid_iff,canAvoid_iff] at h
  exact not_iff_not.mp h
end CutEnvelope


