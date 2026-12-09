import Mathlib

namespace LawInference

universe u
variable {α : Type u}

/-- Closure already includes the certified universal background laws. -/
structure Problem (α : Type u) where
  cl : Set α → Set α
  extensive : ∀ S, S ⊆ cl S
  monotone : ∀ {S T}, S ⊆ T → cl S ⊆ cl T
  idempotent : ∀ S, cl (cl S) = cl S
  bad : Set α → Prop
  bad_mono : ∀ {S T}, S ⊆ T → bad S → bad T
  bad_cl : ∀ S, bad (cl S) ↔ bad S

namespace Problem
variable (P : Problem α)

def Admissible (T : Set α) : Prop := P.cl T = T ∧ ¬ P.bad T
def Base : Set α := P.cl ∅
def Possible : Set α := {e | ¬ P.bad ({e} : Set α)}
def Greatest (T : Set α) : Prop :=
  P.Admissible T ∧ ∀ U, P.Admissible U → U ⊆ T
def Unique : Prop := P.Admissible P.Base ∧ ∀ T, P.Admissible T → T = P.Base
def FiniteCharacter : Prop :=
  ∀ S, P.bad S → ∃ F : Finset α, (↑F : Set α) ⊆ S ∧ P.bad (↑F : Set α)

theorem base_closed : P.cl P.Base = P.Base := P.idempotent ∅

theorem base_le {T : Set α} (hT : P.Admissible T) : P.Base ⊆ T := by
  intro x hx
  have h := P.monotone (Set.empty_subset T) hx
  simpa [hT.1] using h

theorem base_admissible_iff : P.Admissible P.Base ↔ ¬ P.bad ∅ := by
  constructor
  · intro h hb
    exact h.2 ((P.bad_cl ∅).2 hb)
  · intro h
    exact ⟨P.base_closed, fun hb => h ((P.bad_cl ∅).1 hb)⟩

theorem closure_admissible_iff (S : Set α) :
    P.Admissible (P.cl S) ↔ ¬ P.bad S := by
  constructor
  · intro h hb
    exact h.2 ((P.bad_cl S).2 hb)
  · intro h
    exact ⟨P.idempotent S, fun hb => h ((P.bad_cl S).1 hb)⟩

theorem admissible_subset_possible {T : Set α} (hT : P.Admissible T) :
    T ⊆ P.Possible := by
  intro e he hb
  exact hT.2 (P.bad_mono (Set.singleton_subset_iff.mpr he) hb)

theorem possible_iff_exists (e : α) :
    e ∈ P.Possible ↔ ∃ T, P.Admissible T ∧ e ∈ T := by
  constructor
  · intro he
    exact ⟨P.cl {e}, (P.closure_admissible_iff {e}).2 he,
      P.extensive {e} (Set.mem_singleton e)⟩
  · rintro ⟨T, hT, he⟩
    exact P.admissible_subset_possible hT he

theorem existence_iff : (∃ T, P.Admissible T) ↔ ¬ P.bad ∅ := by
  constructor
  · rintro ⟨T, hT⟩ hb
    exact hT.2 (P.bad_mono (Set.empty_subset T) hb)
  · intro h
    exact ⟨P.Base, P.base_admissible_iff.mpr h⟩

theorem unique_iff :
    P.Unique ↔ ¬ P.bad ∅ ∧ P.Possible = P.Base := by
  constructor
  · rintro ⟨hb, hu⟩
    refine ⟨P.base_admissible_iff.mp hb, Set.Subset.antisymm ?_ ?_⟩
    · intro e he
      obtain ⟨T, hT, heT⟩ := (P.possible_iff_exists e).mp he
      simpa [hu T hT] using heT
    · exact P.admissible_subset_possible hb
  · rintro ⟨hb, hp⟩
    refine ⟨P.base_admissible_iff.mpr hb, ?_⟩
    intro T hT
    apply Set.Subset.antisymm
    · simpa [hp] using P.admissible_subset_possible hT
    · exact P.base_le hT

theorem greatest_eq_possible {G : Set α} (hG : P.Greatest G) :
    G = P.Possible := by
  apply Set.Subset.antisymm (P.admissible_subset_possible hG.1)
  intro e he
  obtain ⟨T, hT, heT⟩ := (P.possible_iff_exists e).mp he
  exact hG.2 T hT heT

theorem greatest_iff :
    (∃ G, P.Greatest G) ↔ ¬ P.bad P.Possible := by
  constructor
  · rintro ⟨G, hG⟩
    simpa [P.greatest_eq_possible hG] using hG.1.2
  · intro hb
    have ha : P.Admissible (P.cl P.Possible) :=
      (P.closure_admissible_iff _).2 hb
    have heq : P.cl P.Possible = P.Possible :=
      Set.Subset.antisymm (P.admissible_subset_possible ha)
        (P.extensive P.Possible)
    exact ⟨P.Possible, ⟨heq, hb⟩, fun _ h => P.admissible_subset_possible h⟩

theorem nongreatest_finite_obstruction (hf : P.FiniteCharacter)
    (hn : ¬ ∃ G, P.Greatest G) :
    ∃ F : Finset α, (↑F : Set α) ⊆ P.Possible ∧ P.bad (↑F : Set α) := by
  classical
  have hb : P.bad P.Possible := by
    by_contra h
    exact hn (P.greatest_iff.mpr h)
  exact hf _ hb

theorem obstruction_members_individually_realizable {F : Finset α}
    (hF : (↑F : Set α) ⊆ P.Possible) :
    ∀ e ∈ F, ∃ T, P.Admissible T ∧ e ∈ T := by
  intro e he
  exact (P.possible_iff_exists e).mp (hF he)

theorem finite_bad_iff (hf : P.FiniteCharacter) (S : Set α) :
    P.bad S ↔ ∃ F : Finset α, (↑F : Set α) ⊆ S ∧ P.bad (↑F : Set α) := by
  exact ⟨hf S, fun ⟨_, hsub, hbad⟩ => P.bad_mono hsub hbad⟩

/-- One extra candidate law gives an actual competing closed law theory
unless a finite observation inconsistency rules it out. -/
theorem one_law_extension {T : Set α} (e : α)
    (hgood : ¬ P.bad (T ∪ {e})) :
    P.Admissible (P.cl (T ∪ {e})) ∧ T ⊆ P.cl (T ∪ {e}) ∧
      e ∈ P.cl (T ∪ {e}) := by
  exact ⟨(P.closure_admissible_iff _).2 hgood,
    fun _ hx => P.extensive _ (Or.inl hx),
    P.extensive _ (Or.inr (Set.mem_singleton e))⟩

def Agrees (_P : Problem α) (O T U : Set α) : Prop := ∀ e ∈ O, e ∈ T ↔ e ∈ U
def Identified (O T : Set α) : Prop :=
  ∀ U, P.Admissible U → P.Agrees O T U → U = T
def PositiveBase (O T : Set α) : Set α := P.cl (O ∩ T)
def ExtensionDetected (O T : Set α) : Prop :=
  ∀ e, e ∉ T → P.bad (T ∪ {e}) ∨
    ∃ n, n ∈ O ∧ n ∉ T ∧ n ∈ P.cl (T ∪ {e})

theorem positive_base_le {O T : Set α} (hT : P.Admissible T) :
    P.PositiveBase O T ⊆ T := by
  intro e he
  have h := P.monotone (Set.inter_subset_right : O ∩ T ⊆ T) he
  simpa [hT.1] using h

theorem positive_base_admissible {O T : Set α} (hT : P.Admissible T) :
    P.Admissible (P.PositiveBase O T) := by
  refine ⟨P.idempotent _, ?_⟩
  intro hb
  exact hT.2 (P.bad_mono (P.positive_base_le hT) hb)

theorem positive_base_agrees {O T : Set α} (hT : P.Admissible T) :
    P.Agrees O T (P.PositiveBase O T) := by
  intro e heO
  constructor
  · intro heT
    exact P.extensive _ ⟨heO, heT⟩
  · exact fun he => P.positive_base_le hT he

theorem identification_implies_generation {O T : Set α}
    (hT : P.Admissible T) (hi : P.Identified O T) :
    P.PositiveBase O T = T := by
  exact hi _ (P.positive_base_admissible hT) (P.positive_base_agrees hT)

theorem identification_implies_detection {O T : Set α}
    (hi : P.Identified O T) :
    P.ExtensionDetected O T := by
  classical
  intro e he
  by_cases hb : P.bad (T ∪ {e})
  · exact Or.inl hb
  · right
    by_contra hn
    have hd : ∀ n, n ∈ O → n ∈ P.cl (T ∪ {e}) → n ∈ T := by
      intro n hnO hnc
      by_contra hnT
      exact hn ⟨n, hnO, hnT, hnc⟩
    have hnew := P.one_law_extension e hb
    have hag : P.Agrees O T (P.cl (T ∪ {e})) := by
      intro n hnO
      exact ⟨fun hnT => hnew.2.1 hnT, hd n hnO⟩
    have hEq := hi _ hnew.1 hag
    exact he (hEq ▸ hnew.2.2)

theorem coverage_iff {O T : Set α} (hT : P.Admissible T) :
    P.Identified O T ↔
      P.PositiveBase O T = T ∧ P.ExtensionDetected O T := by
  constructor
  · intro hi
    exact ⟨P.identification_implies_generation hT hi,
      P.identification_implies_detection hi⟩
  · rintro ⟨hgen, hdet⟩ U hU hag
    have hTU : T ⊆ U := by
      have hx : O ∩ T ⊆ U := fun e he => (hag e he.1).mp he.2
      have hc := P.monotone hx
      change P.PositiveBase O T ⊆ P.cl U at hc
      rw [hgen, hU.1] at hc
      exact hc
    apply Set.Subset.antisymm _ hTU
    intro e heU
    by_contra heT
    have hsub : T ∪ {e} ⊆ U := by
      intro x hx
      rcases hx with hx | hx
      · exact hTU hx
      · have hx' : x = e := hx
        subst x
        exact heU
    rcases hdet e heT with hb | ⟨n, hnO, hnT, hnc⟩
    · exact hU.2 (P.bad_mono hsub hb)
    · have hnU : n ∈ U := by
        have h := P.monotone hsub hnc
        simpa [hU.1] using h
      exact hnT ((hag n hnO).mpr hnU)

end Problem
end LawInference
