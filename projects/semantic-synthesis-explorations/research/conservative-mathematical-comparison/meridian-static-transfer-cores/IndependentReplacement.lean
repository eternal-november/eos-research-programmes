import Mathlib

namespace MeridianOverride
open scoped BigOperators
variable {V W : Type*} [AddCommGroup W] [Module ℝ W]

def Selector (R : V → Set W) (g : V → W) : Prop := ∀ v, g v ∈ R v

noncomputable def replaceAt (f : V → W) (v : V) (w : W) : V → W := by
  classical
  exact Function.update f v w

def Amb (R : V → Set W) (f : V → W) : Set V :=
  {v | ∃ w ∈ R v, w ≠ f v}

variable (R : V → Set W) (f : V → W) (M : Submodule ℝ (V → W))

def Tests : Prop :=
  f ∈ M ∧ ∀ v w, w ∈ R v → replaceAt f v w ∈ M

def Full : Prop := ∀ g, Selector R g → g ∈ M

omit [AddCommGroup W] [Module ℝ W] in
theorem at_self (v : V) (w : W) : replaceAt f v w v = w := by
  classical
  exact Function.update_self _ _ _

omit [AddCommGroup W] [Module ℝ W] in
theorem at_other {v y : V} (w : W) (h : y ≠ v) : replaceAt f v w y = f y := by
  classical
  exact Function.update_of_ne h _ _

omit [AddCommGroup W] [Module ℝ W] in
theorem lawful (hf : Selector R f) {v : V} {w : W} (hw : w ∈ R v) :
    Selector R (replaceAt f v w) := by
  intro y
  by_cases h : y = v
  · subst y
    rw [at_self]
    exact hw
  · rw [at_other f w h]
    exact hf y

theorem tests_of_full (hf : Selector R f) (h : Full R M) : Tests R f M :=
  ⟨h f hf, fun _ _ hw => h _ (lawful R f hf hw)⟩

omit [Module ℝ W] in
theorem finite_expansion (g : V → W) (J : Finset V)
    (h : ∀ v, v ∉ J → g v = f v) :
    g = f + ∑ v ∈ J, (replaceAt f v (g v) - f) := by
  classical
  funext y
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  rw [Finset.sum_eq_single y]
  · rw [at_self]
    abel
  · intro v _ ne
    rw [at_other f _ ne.symm, sub_self]
  · intro off
    rw [at_self, h y off, sub_self]

theorem finite_difference (h : Tests R f M) (g : V → W) (hg : Selector R g)
    (finite : {v | g v ≠ f v}.Finite) : g ∈ M := by
  classical
  have eq : ∀ v, v ∉ finite.toFinset → g v = f v := by
    intro v hv
    simpa using hv
  rw [finite_expansion f g finite.toFinset eq]
  exact M.add_mem h.1 (M.sum_mem (fun v _ => M.sub_mem (h.2 v _ (hg v)) h.1))

theorem finite_amb (h : Tests R f M) (finite : (Amb R f).Finite) : Full R M := by
  intro g hg
  apply finite_difference R f M h g hg
  exact finite.subset (fun v ne => ⟨g v, hg v, ne⟩)

theorem independent {J : Type*} (d : J → M) (site : J → V)
    (on : ∀ j, (d j).val (site j) ≠ 0)
    (off : ∀ k j, k ≠ j → (d k).val (site j) = 0) :
    LinearIndependent ℝ d := by
  classical
  rw [linearIndependent_iff']
  intro S c zero j hj
  have eq := congrArg (fun p : M => p.val (site j)) zero
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
    Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at eq
  rw [Finset.sum_eq_single j] at eq
  · exact (smul_eq_zero.mp eq).resolve_right (on j)
  · intro k _ ne
    rw [off k j ne, smul_zero]
  · exact fun h => (h hj).elim

theorem ambiguous_independent (h : Tests R f M) :
    ∃ d : Amb R f → M, LinearIndependent ℝ d := by
  classical
  have exists_w : ∀ a : Amb R f, ∃ w ∈ R a.val, w ≠ f a.val :=
    fun a => a.property
  choose w legal ne using exists_w
  let d : Amb R f → M := fun a =>
    ⟨replaceAt f a.val (w a) - f, M.sub_mem (h.2 _ _ (legal a)) h.1⟩
  refine ⟨d, independent M d (fun a => a.val) ?_ ?_⟩
  · intro a
    change replaceAt f a.val (w a) a.val - f a.val ≠ 0
    rw [at_self]
    exact sub_ne_zero.mpr (ne a)
  · intro k j hne
    change replaceAt f k.val (w k) j.val - f j.val = 0
    have nv : j.val ≠ k.val := fun q => hne (Subtype.ext q.symm)
    rw [at_other f _ nv, sub_self]

theorem rank_bound [FiniteDimensional ℝ M] (h : Tests R f M) :
    (Amb R f).Finite ∧ (Amb R f).ncard ≤ Module.finrank ℝ M := by
  obtain ⟨d, hd⟩ := ambiguous_independent R f M h
  haveI := hd.finite
  letI := Fintype.ofFinite (Amb R f)
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hd.fintype_card_le_finrank

theorem criterion [FiniteDimensional ℝ M] (hf : Selector R f) :
    Full R M ↔ Tests R f M := by
  constructor
  · exact tests_of_full R f M hf
  · intro h
    exact finite_amb R f M h (rank_bound R f M h).1

end MeridianOverride
