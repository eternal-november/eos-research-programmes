import Mathlib
namespace O7ApproxValue
open scoped ENNReal

section Distances
variable {Z : Type*} [EMetricSpace Z]

noncomputable def DistTo (x : Z) (M : Set Z) : ℝ≥0∞ := ⨅ m : M, edist x m.1
noncomputable def Val (F : Z → ℝ≥0∞) (S : Set Z) : ℝ≥0∞ := ⨅ x : S,F x.1
noncomputable def Excess (S M : Set Z) : ℝ≥0∞ := ⨆ x : S, DistTo x.1 M

theorem dist_to_le {x m : Z} {M : Set Z} (h : m ∈ M) : DistTo x M ≤ edist x m :=
  iInf_le (fun m : M => edist x m.1) ⟨m,h⟩

theorem dist_to_member {x : Z} {M : Set Z} (hx : x ∈ M) : DistTo x M = 0 := by
  apply le_antisymm
  · simpa using dist_to_le (x := x) hx
  · exact bot_le

omit [EMetricSpace Z] in
theorem value_mono {M S : Set Z} (h : M ⊆ S) (F : Z → ℝ≥0∞) :
    Val F S ≤ Val F M := by
  apply le_iInf
  intro m
  exact iInf_le (fun x : S => F x.1) ⟨m.1,h m.2⟩

theorem value_distance_at {p : Z} {S : Set Z} (hp : p ∈ S) :
    Val (fun x => edist x p) S = 0 := by
  apply le_antisymm
  · simpa using (iInf_le (fun x : S => edist x.1 p) ⟨p,hp⟩)
  · exact bot_le

theorem value_distance_eq (p : Z) (M : Set Z) :
    Val (fun x => edist x p) M = DistTo p M := by
  unfold Val DistTo
  congr 1
  funext m
  exact edist_comm _ _

omit [EMetricSpace Z] in
theorem value_at_le (F : Z → ℝ≥0∞) {S : Set Z} {s : Z} (hs : s ∈ S) :
    Val F S ≤ F s := iInf_le (fun x : S => F x.1) ⟨s,hs⟩

def OneSidedLip (F : Z → ℝ≥0∞) : Prop := ∀ x y,F x ≤ F y+edist y x

theorem distance_lipschitz (p : Z) : OneSidedLip (fun x => edist x p) := by
  intro x y
  calc edist x p ≤ edist x y + edist y p := edist_triangle _ _ _
    _ = edist y p + edist y x := by rw [edist_comm x y,add_comm]

theorem dist_grade_bound (F : Z → ℝ≥0∞) (hF : OneSidedLip F) (x : Z) (M : Set Z) :
    Val F M ≤ F x + DistTo x M := by
  unfold DistTo
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro m
  exact (value_at_le F m.2).trans (hF m.1 x)

theorem excess_bound_for_point {S M : Set Z} {x : Z} (hx : x ∈ S) :
    DistTo x M ≤ Excess S M := le_iSup (fun s : S => DistTo s.1 M) ⟨x,hx⟩

theorem value_excess_bound (S M : Set Z) (F : Z → ℝ≥0∞) (hF : OneSidedLip F) :
    Val F M ≤ Val F S + Excess S M := by
  unfold Val
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro s
  exact (dist_grade_bound F hF s.1 M).trans (add_le_add_right (excess_bound_for_point s.2) _)

theorem uniform_bound_necessity (S M : Set Z) (δ : ℝ≥0∞)
    (h : ∀ F : Z → ℝ≥0∞, OneSidedLip F → Val F M ≤ Val F S + δ) :
    Excess S M ≤ δ := by
  apply iSup_le
  intro s
  have hh := h (fun x => edist x s.1) (distance_lipschitz s.1)
  rw [value_distance_eq, value_distance_at s.2,zero_add] at hh
  exact hh

theorem uniform_value_bound_iff (S M : Set Z) (δ : ℝ≥0∞) :
    (∀ F : Z → ℝ≥0∞, OneSidedLip F → Val F M ≤ Val F S + δ) ↔ Excess S M ≤ δ := by
  constructor
  · exact uniform_bound_necessity S M δ
  · intro h F hF
    exact (value_excess_bound S M F hF).trans (add_le_add_right h _)

theorem distance_witness_exact {S M : Set Z} {s : Z} (hs : s ∈ S) :
    Val (fun x => edist x s) M = DistTo s M ∧ Val (fun x => edist x s) S = 0 :=
  ⟨value_distance_eq _ _,value_distance_at hs⟩

theorem zero_gap_iff_excess_zero (S M : Set Z) (hsub : M ⊆ S) :
    (∀ F : Z → ℝ≥0∞, OneSidedLip F → Val F M = Val F S) ↔ Excess S M = 0 := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    apply uniform_bound_necessity S M 0
    intro F hF
    rw [h F hF,add_zero]
  · intro h F hF
    apply le_antisymm _ (value_mono hsub F)
    simpa [h] using value_excess_bound S M F hF

theorem uniform_zero_distance_attained (S M : Set Z) :
    (∀ p ∈ S,∃ m ∈ M,edist m p = 0) ↔ S ⊆ M := by
  constructor
  · intro h p hp
    obtain ⟨m,hm,he⟩ := h p hp
    have e : m = p := edist_eq_zero.mp he
    simpa [e] using hm
  · intro h p hp
    exact ⟨p,h hp,edist_self _⟩

theorem same_actual_set_iff (S M : Set Z) (hsub : M ⊆ S) :
    (∀ p ∈ S,∃ m ∈ M,edist m p = 0) ↔ M = S := by
  rw [uniform_zero_distance_attained]
  exact ⟨fun h => Set.Subset.antisymm hsub h,fun h => h ▸ Set.Subset.rfl⟩

end Distances

section NearOptimal
variable {X : Type*} [TopologicalSpace X]
variable (M : Set X) (F : X → ℝ) (v : ℝ)
def NearOpt (ε : ℝ) : Set X := {m | m ∈ M ∧ F m ≤ v+ε}

omit [TopologicalSpace X] in
theorem nearopt_subset {e t : ℝ} (h : e ≤ t) : NearOpt M F v e ⊆ NearOpt M F v t :=
  fun _ hx => ⟨hx.1,hx.2.trans (add_le_add_right h _)⟩

theorem nearopt_closure_inside {e : ℝ} : closure (NearOpt M F v e) ⊆ closure M :=
  closure_mono (fun _ hx => hx.1)

theorem nearopt_closure_bound (hF : Continuous F) (e : ℝ) :
    closure (NearOpt M F v e) ⊆ {x | F x ≤ v+e} :=
  closure_minimal (fun _ hx => hx.2) (isClosed_le hF continuous_const)

theorem actual_inf_lower_closure (hF : Continuous F) (h : ∀ m ∈ M,v ≤ F m) :
    closure M ⊆ {x | v ≤ F x} :=
  closure_minimal (fun _ hx => h _ hx) (isClosed_le continuous_const hF)

theorem min_record_approx {p : X} (hF : Continuous F) (hp : p ∈ closure M)
    (hv : F p = v) (e : ℝ) (he : 0 < e) : p ∈ closure (NearOpt M F v e) := by
  apply mem_closure_iff.mpr
  intro U hU hpU
  let V : Set X := U ∩ {x | F x < v+e}
  have hV : IsOpen V := hU.inter (isOpen_lt hF continuous_const)
  have hpV : p ∈ V := ⟨hpU,by change F p < v+e; rw [hv]; linarith⟩
  obtain ⟨m,hm⟩ := mem_closure_iff.mp hp V hV hpV
  exact ⟨m,hm.1.1,hm.2,hm.1.2.le⟩

theorem min_record_exact (hF : Continuous F) (h : ∀ m ∈ M,v ≤ F m) :
    {p | ∀ e > (0:ℝ), p ∈ closure (NearOpt M F v e)} =
      {p | p ∈ closure M ∧ F p = v} := by
  ext p
  constructor
  · intro hp
    have hM := nearopt_closure_inside M F v (e := 1) (hp 1 (by norm_num))
    refine ⟨hM,le_antisymm ?_ (actual_inf_lower_closure M F v hF h hM)⟩
    by_contra hne
    have hh : v < F p := lt_of_not_ge hne
    have ht : 0 < (F p-v)/2 := by linarith
    have hbd := nearopt_closure_bound M F v hF _ (hp _ ht)
    change F p ≤ v+(F p-v)/2 at hbd
    linarith
  · rintro ⟨hp,hv⟩ e he
    exact min_record_approx M F v hF hp hv e he

end NearOptimal
end O7ApproxValue
