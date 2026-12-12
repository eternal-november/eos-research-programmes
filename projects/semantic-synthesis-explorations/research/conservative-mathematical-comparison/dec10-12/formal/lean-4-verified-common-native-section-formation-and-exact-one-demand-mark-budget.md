# Lean 4 verified common native section formation and exact one-demand mark budget

**Verified mathematical Lean 4 extension — 41 new theorem declarations and 10 definitions.** Fresh combined AXLE check of the previous 246-theorem mathematical library plus this extension passed all 287 theorem declarations, with no failed declarations, compiler or proof-checking errors, permitted sorries, candidate placeholders, custom axioms or `bv_decide` permission. Only 14 linter warnings. This is a mathematical formalization of the ordinary-field part of [Native common linear section formation and exact shared mark budgets](../native-mathematics/native-common-linear-section-formation-and-exact-shared-mark-budgets.tex), chiefly Theorem `t:section`, together with an exact one-demand resource frontier.

## Mathematical statements proved

**Actual value carrier from linked native maps.** `CommonValues` consists of literal target vectors whose F-value is fixed by every actual invertible gauge. For any finite-dimensional native target space over a field with more than two elements, `mem_commonValues_classification` derives the full-or-anchor dichotomy: every target vector is admitted iff F kills the unread kernel K, or the chosen vector is in the anchor A. The proof constructs an actual nonzero rank-one shear from a separating covector and an unread vector not killed by F; its determinant condition is proved feasible by the explicit hypothesis ∃a≠0,1. This includes all characteristic-zero fields and all fields of cardinality >2, but no exceptional F₂ claim. The actual source declaration carrier and value map are obtained by transporting through a supplied admitted reference and proved independent of that reference. Source carrier becomes the whole space or exactly the declared anchor image. `neutralized_factorization` proves the uniquely descended source readout law, given surjectivity of the stated readout, and `anchoredValue_comp_reading` gives the literal anchor inverse law given injectivity of its source map.

**Common section compared to whole-graph preservation.** `CommonLift` requires one actual source linear map satisfying the prescribed output on every admitted reading. `commonLift_iff_unique_typed_lift` identifies every such map with exactly one typed lift into the formed common carrier. `exists_commonLift_iff_native` proves exact existence by native image containment: (F kills K and J.range≤F.range) or J.range≤F(A). The prescribed J is an arbitrary actual linear map, so the demanded target inclusion is a special case without changed output identity. `combinedMap` is the actual pair (T, quotient testing membership) so independently declared candidate membership is retained exactly, not suppressed. `exists_commonPreimage_iff_image` handles a single literal common preimage. `source_graph_agreement_iff` derives the stronger whole-graph requirement while `commonLift_without_graph` proves the strict distinction under the natural nonneutralized, proper-anchor, demand-contained hypotheses.

**Actual protected prior section and retained family.** `extend_commonLift_iff_image` proves that an actual earlier valid common section on a supplied subspace extends iff the whole native demanded image is contained in the formed common carrier's image; no arbitrary replacement of its actual values is allowed. `lift_affine_parameterization` proves the entire family of linear lifts, with unique kernel-valued translation relative to a chosen valid lift. `retained_lift_affine_parameterization` proves the exact relative family under quotient by the earlier input subspace, rather than relying on dimensional analogy. Applied to the typed common-carrier map via its proven equivalence, these give the manuscript's affine Hom families.

**Exact minimum one-demand marks.** `neutralKernel_minimum` proves the largest allowed neutral unread kernel K∩ker F, its exact minimum deletion dimension rank(F|K), and the universal lower bound. `anchor_cost_minimum` proves the exact least additional anchor dimension: rank of the demanded image J.range under the actual quotient by F(A), with an attaining native subspace and lower bound for all extensions, provided J.range≤F.range. `one_demand_budget` combines these, with actual matched source anchor and quotient readout declarations transported along a supplied consistent reading: feasibility with at-most anchor cost u and unread dimension cost v iff the anchor minimum≤u or neutralization minimum≤v. `old_common_lift_retained_under_refinement` verifies actual retained witnesses under a consistent refinement narrowing the readings. These are not mere truth-only budget claims.

**Precise limits.** Reference existence from the two independent source/target declarations is not established here; the admitted reference is explicit. No exceptional two-element-field classification, full multi-demand dual subspace arrangement geometry, general collective anchor minimization, finite-field Crapo–Rota counts, or projective-line packing spectrum is claimed formalized. The new source uses the previously checked `DemandGauge` lemmas without copying their declarations, and relies on Mathlib linear algebra and ordinary standard axioms. Theorem count is 41 new in this namespace; the combined count 287 includes the existing 246, not additional new results.

## Exact CommonSection candidate extension (no import, no placeholders)

Append this block's contents, without fences, to the exact reconstructed candidate of the 246-theorem library, inserting two LF newlines between existing candidate and this extension and preserving the extension's own whitespace, including the leading newline. No duplicate import or existing definition is needed. This is the candidate actually verified in the combined request.

```lean

namespace CommonSection

noncomputable section
open Module

variable {k X Z Y : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y]

/-- The actual gauge-invariant value carrier, not a global graph claim. -/
def CommonValues (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X where
  carrier := {x | ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy g hg
    simp [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a x hx g hg
    simp [map_smul, hx g hg]

theorem mem_commonValues_iff (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔
      ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x := Iff.rfl

theorem exists_shear_scalar (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1) (c : k) :
    ∃ t : k, t ≠ 0 ∧ 1 + t * c ≠ 0 := by
  by_cases hc : 1 + c = 0
  · obtain ⟨a, ha0, ha1⟩ := hfield
    have hcc : c = -1 := by linear_combination hc
    refine ⟨a, ha0, ?_⟩
    intro h
    rw [hcc] at h
    exact ha1 (by linear_combination -h)
  · exact ⟨1, one_ne_zero, by simpa using hc⟩

theorem charZero_three [CharZero k] : ∃ a : k, a ≠ 0 ∧ a ≠ 1 := by
  exact ⟨2, by norm_num, by norm_num⟩

theorem exists_separating_covector [FiniteDimensional k X]
    (A : Submodule k X) (x : X) (hx : x ∉ A) :
    ∃ l : Dual k X, l ∈ A.dualAnnihilator ∧ l x ≠ 0 := by
  classical
  by_contra! h
  apply hx
  rw [← (show A.dualAnnihilator.dualCoannihilator = A from
    Subspace.dualAnnihilator_dualCoannihilator_eq)]
  exact (Submodule.mem_dualCoannihilator x).2 h

theorem mem_commonValues_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔ K ≤ F.ker ∨ x ∈ A := by
  constructor
  · intro hx
    by_cases hk : K ≤ F.ker
    · exact Or.inl hk
    · right
      by_contra ha
      have hex : ∃ v : X, v ∈ K ∧ v ∉ F.ker := by
        by_contra! h
        exact hk h
      obtain ⟨v, hv, hv'⟩ := hex
      obtain ⟨l, hl, hlx⟩ := exists_separating_covector A x ha
      obtain ⟨t, ht, hdet⟩ := exists_shear_scalar hfield (l v)
      have he := (mem_commonValues_iff F A K x).1 hx
        (DemandGauge.shear t v l hdet)
        (DemandGauge.shear_gauge A K t v hv l hl hdet)
      rw [DemandGauge.shear_apply, map_add, map_smul] at he
      have hz : (t * l x) • F v = 0 := by
        exact add_left_cancel (by simpa using he : F x + (t * l x) • F v = F x + 0)
      have hFv := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero ht hlx)
      exact hv' (LinearMap.mem_ker.mpr hFv)
  · rintro (hk | ha)
    · apply (mem_commonValues_iff F A K x).2
      intro g hg
      have hh := LinearMap.mem_ker.mp (hk (hg.2 x))
      rw [map_sub, sub_eq_zero] at hh
      exact hh
    · exact (mem_commonValues_iff F A K x).2 (fun g hg => by rw [hg.1 x ha])

def ExpectedCarrier (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X := by
  classical
  exact if K ≤ F.ker then ⊤ else A

theorem commonValues_eq [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    CommonValues F A K = ExpectedCarrier F A K := by
  classical
  ext x
  rw [mem_commonValues_classification hfield]
  by_cases h : K ≤ F.ker <;> simp [ExpectedCarrier, h]

theorem graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    (∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F.comp g.toLinearMap = F) ↔
      K ≤ F.ker ∨ A = ⊤ := by
  constructor
  · intro h
    by_cases hk : K ≤ F.ker
    · exact Or.inl hk
    · right
      apply Submodule.eq_top_iff'.2
      intro x
      have hx : x ∈ CommonValues F A K := (mem_commonValues_iff F A K x).2
        (fun g hg => LinearMap.congr_fun (h g hg) x)
      exact ((mem_commonValues_classification hfield F A K x).1 hx).resolve_left hk
  · intro h g hg
    ext x
    refine (mem_commonValues_iff F A K x).1 ?_ g hg
    apply (mem_commonValues_classification hfield F A K x).2
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; trivial)

section LinearLift

/-- An actual linear lift of a prescribed linear output exists exactly by range containment. -/
theorem lift_iff_range_le (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] X, F.comp s = J) ↔ J.range ≤ F.range := by
  constructor
  · rintro ⟨s, hs⟩ y ⟨u, rfl⟩
    exact ⟨s u, LinearMap.congr_fun hs u⟩
  · intro h
    obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective F.rangeRestrict
      (LinearMap.range_eq_top.mpr (by
        intro z
        obtain ⟨x, hx⟩ := z.property
        exact ⟨x, Subtype.ext hx⟩))
    let J' : Y →ₗ[k] F.range := J.codRestrict F.range (fun y => h (LinearMap.mem_range_self J y))
    refine ⟨r.comp J', ?_⟩
    ext y
    have ht := LinearMap.congr_fun hr (J' y)
    exact congrArg Subtype.val ht

/-- Retain a supplied previous lift on an actual subspace, not just a previous existence status. -/
theorem lift_extend_iff (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] X) (h₀ : F.comp s₀ = J.comp Y₀.subtype) :
    (∃ s : Y →ₗ[k] X, F.comp s = J ∧ s.comp Y₀.subtype = s₀) ↔ J.range ≤ F.range := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact (lift_iff_range_le F J).1 ⟨s, hs⟩
  · intro h
    obtain ⟨s₁, hs₁⟩ := (lift_iff_range_le F J).2 h
    let d : Y₀ →ₗ[k] X := s₀ - s₁.comp Y₀.subtype
    have hd : F.comp d = 0 := by
      ext y
      have hy₀ := LinearMap.congr_fun h₀ y
      have hy₁ := LinearMap.congr_fun hs₁ (y : Y)
      simp only [LinearMap.comp_apply, d, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      exact sub_eq_zero.mpr (hy₀.trans hy₁.symm)
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective Y₀.subtype
      (LinearMap.ker_eq_bot.mpr Y₀.subtype_injective)
    refine ⟨s₁ + d.comp p, ?_, ?_⟩
    · ext y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      have he := LinearMap.congr_fun hs₁ y
      change F (s₁ y) = J y at he
      have hz := LinearMap.congr_fun hd (p y)
      change F (d (p y)) = 0 at hz
      rw [he, hz, add_zero]
    · ext y
      have hp' := LinearMap.congr_fun hp y
      change p (y : Y) = y at hp'
      change s₁ (y : Y) + d (p (y : Y)) = s₀ y
      rw [hp']
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      abel

end LinearLift


section ActualReadings

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

def sourceCarrier (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) : Submodule k U :=
  (CommonValues F iX.range pX.ker).comap φ₀.toLinearMap

def sourceValue (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) :
    sourceCarrier F iX pX φ₀ →ₗ[k] Z :=
  F.comp (φ₀.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype)

def CommonLift (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) : Prop :=
  ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
    F.comp (φ.toLinearMap.comp s) = J

theorem sourceCarrier_mem_iff
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔
    ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = F (φ₀ u) := by
  change φ₀ u ∈ CommonValues F iX.range pX.ker ↔ _
  rw [mem_commonValues_iff]
  constructor
  · intro h φ hφ
    have hg := (DemandGauge.admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).1 hφ
    have hh := h (φ₀.symm.trans φ) hg
    simpa [LinearEquiv.trans_apply] using hh
  · intro h g hg
    let φ := φ₀.trans g
    have hcomp : φ₀.symm.trans φ = g := by
      ext x
      simp [φ, LinearEquiv.trans_apply]
    have hφ : DemandGauge.Admitted iU iX pU pX φ :=
      (DemandGauge.admitted_iff_relative_gauge iU iX pU pX φ₀ φ h₀).2 (hcomp ▸ hg)
    simpa [φ, LinearEquiv.trans_apply] using h φ hφ

theorem anchor_mem_iff
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    φ₀ u ∈ iX.range ↔ u ∈ iU.range := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, φ₀.injective ((h₀.1 c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (h₀.1 c).symm⟩

theorem sourceCarrier_mem_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔ pX.ker ≤ F.ker ∨ u ∈ iU.range := by
  change φ₀ u ∈ CommonValues F iX.range pX.ker ↔ _
  rw [mem_commonValues_classification hfield, anchor_mem_iff iU iX pU pX φ₀ h₀]

theorem sourceCarrier_neutralized [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = ⊤ := by
  ext u
  rw [sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀]
  simp [hK]

theorem sourceCarrier_anchored [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : ¬ pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = iU.range := by
  ext u
  rw [sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀]
  simp [hK]

theorem sourceValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype) =
      sourceValue F iX pX φ₀ := by
  ext u
  exact (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).1 u.property φ hφ

theorem sourceCarrier_independent
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ₁ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (h₁ : DemandGauge.Admitted iU iX pU pX φ₁) :
    sourceCarrier F iX pX φ₀ = sourceCarrier F iX pX φ₁ := by
  ext u
  rw [sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀,
      sourceCarrier_mem_iff F iU iX pU pX φ₁ h₁]
  constructor
  · intro h φ hp
    exact (h φ hp).trans (h φ₁ h₁).symm
  · intro h φ hp
    exact (h φ hp).trans (h φ₀ h₀).symm

theorem sourceValue_range
    (F : X →ₗ[k] Z) (iX : C →ₗ[k] X) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) :
    (sourceValue F iX pX φ₀).range = (CommonValues F iX.range pX.ker).map F := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact Submodule.mem_map.mpr ⟨φ₀ u, u.property, rfl⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    have hh : φ₀.symm x ∈ sourceCarrier F iX pX φ₀ := by
      change φ₀ (φ₀.symm x) ∈ CommonValues F iX.range pX.ker
      rw [φ₀.apply_symm_apply]
      exact hx
    refine ⟨⟨φ₀.symm x, hh⟩, ?_⟩
    change F (φ₀ (φ₀.symm x)) = F x
    rw [φ₀.apply_symm_apply]

theorem commonLift_iff_reference_and_carrier
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
     F.comp (φ₀.toLinearMap.comp s) = J ∧ s.range ≤ sourceCarrier F iX pX φ₀ := by
  constructor
  · intro h
    refine ⟨h φ₀ h₀, ?_⟩
    rintro u ⟨y, rfl⟩
    apply (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ (s y)).2
    intro φ hφ
    exact (LinearMap.congr_fun (h φ hφ) y).trans
      (LinearMap.congr_fun (h φ₀ h₀) y).symm
  · rintro ⟨href, hrange⟩ φ hφ
    ext y
    exact ((sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ (s y)).1
      (hrange (LinearMap.mem_range_self s y)) φ hφ).trans
      (LinearMap.congr_fun href y)

theorem commonLift_iff_unique_typed_lift
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
      ∃! t : Y →ₗ[k] sourceCarrier F iX pX φ₀,
        (sourceCarrier F iX pX φ₀).subtype.comp t = s ∧
        (sourceValue F iX pX φ₀).comp t = J := by
  rw [commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀]
  constructor
  · rintro ⟨hs, hr⟩
    let t := s.codRestrict (sourceCarrier F iX pX φ₀) (fun y => hr (LinearMap.mem_range_self s y))
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · ext y
      rfl
    · ext y
      exact LinearMap.congr_fun hs y
    · intro t' hh
      ext y
      exact LinearMap.congr_fun hh.1 y
  · rintro ⟨t, ⟨hst, ht⟩, _⟩
    rw [← hst]
    constructor
    · ext y
      exact LinearMap.congr_fun ht y
    · rintro u ⟨y, rfl⟩
      exact (t y).property

theorem exists_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by
  rw [← sourceValue_range F iX pX φ₀, ← lift_iff_range_le]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := (commonLift_iff_unique_typed_lift F iU iX pU pX φ₀ h₀ J s).1 hs
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    refine ⟨(sourceCarrier F iX pX φ₀).subtype.comp t, ?_⟩
    apply (commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀ J _).2
    constructor
    · ext y
      exact LinearMap.congr_fun ht y
    · rintro u ⟨y, rfl⟩
      exact (t y).property

theorem exists_commonLift_iff_native [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
     (pX.ker ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ iX.range.map F := by
  rw [exists_commonLift_iff_image F iU iX pU pX φ₀ h₀, commonValues_eq hfield F]
  classical
  by_cases hK : pX.ker ≤ F.ker
  · have hE : ExpectedCarrier F iX.range pX.ker = ⊤ := by simp [ExpectedCarrier, hK]
    rw [hE, Submodule.map_top]
    simp only [hK, true_and]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · apply h.trans
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
        exact LinearMap.mem_range_self F x
  · simp [ExpectedCarrier, hK]

theorem extend_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] U)
    (hs₀ : CommonLift F iU iX pU pX (J.comp Y₀.subtype) s₀) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s ∧
         s.comp Y₀.subtype = s₀) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact (exists_commonLift_iff_image F iU iX pU pX φ₀ h₀ J).1 ⟨s, hs⟩
  · intro h
    obtain ⟨t₀, ht₀, _⟩ :=
      (commonLift_iff_unique_typed_lift F iU iX pU pX φ₀ h₀ (J.comp Y₀.subtype) s₀).1 hs₀
    rw [← sourceValue_range F iX pX φ₀] at h
    obtain ⟨t, ht, hret⟩ := (lift_extend_iff (sourceValue F iX pX φ₀) J Y₀ t₀ ht₀.2).2 h
    refine ⟨(sourceCarrier F iX pX φ₀).subtype.comp t, ?_, ?_⟩
    · apply (commonLift_iff_reference_and_carrier F iU iX pU pX φ₀ h₀ J _).2
      constructor
      · ext y
        exact LinearMap.congr_fun ht y
      · rintro u ⟨y, rfl⟩
        exact (t y).property
    · ext y
      exact (congrArg Subtype.val (LinearMap.congr_fun hret y)).trans
        (LinearMap.congr_fun ht₀.1 y)

end ActualReadings


section ActualValuesAndCandidates

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

theorem neutralized_factorization
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W) (hpX : Function.Surjective pX)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    ∃! fbar : W →ₗ[k] Z, fbar.comp pX = F ∧
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        fbar.comp pU = F.comp φ.toLinearMap := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective pX
    (LinearMap.range_eq_top.mpr hpX)
  let fbar := F.comp r
  have he : fbar.comp pX = F := by
    ext x
    have hp := LinearMap.congr_fun hr (pX x)
    change pX (r (pX x)) = pX x at hp
    have hsub : r (pX x) - x ∈ pX.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hp, sub_self]
    have hf := LinearMap.mem_ker.mp (hK hsub)
    rw [map_sub, sub_eq_zero] at hf
    exact hf
  refine ⟨fbar, ⟨he, ?_⟩, ?_⟩
  · intro φ hφ
    ext u
    change fbar (pU u) = F (φ u)
    rw [← hφ.2 u]
    exact LinearMap.congr_fun he (φ u)
  · intro a ha
    ext w
    obtain ⟨x, rfl⟩ := hpX w
    exact (LinearMap.congr_fun ha.1 x).trans (LinearMap.congr_fun he x).symm

theorem anchored_source_value
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) (c : C) :
    F (φ (iU c)) = F (iX c) := by rw [hφ.1 c]

def anchoredValue (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU) :
    iU.range →ₗ[k] Z :=
  (F.comp iX).comp (LinearEquiv.ofInjective iU hi).symm.toLinearMap

theorem anchoredValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp iU.range.subtype) = anchoredValue F iU iX hi := by
  ext u
  let c := (LinearEquiv.ofInjective iU hi).symm u
  have he : iU c = (u : U) := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective iU hi).apply_symm_apply u)
  change F (φ (u : U)) = F (iX c)
  rw [← he, hφ.1 c]

/-- Pair the given target map with the actual quotient testing candidate membership. -/
def combinedMap (T : X →ₗ[k] Z) (S : Submodule k X) :
    X →ₗ[k] (Z × (X ⧸ S)) := T.prod S.mkQ

theorem combinedMap_equality_iff (T : X →ₗ[k] Z) (S : Submodule k X)
    (x : X) (z : Z) : combinedMap T S x = (z, 0) ↔ T x = z ∧ x ∈ S := by
  change (T x, S.mkQ x) = (z, 0) ↔ _
  rw [Prod.mk.injEq]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem combined_commonLift_iff
    (T : X →ₗ[k] Z) (S : Submodule k X)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift (combinedMap T S) iU iX pU pX
      (J.prod (0 : Y →ₗ[k] X ⧸ S)) s ↔
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        ∀ y, T (φ (s y)) = J y ∧ φ (s y) ∈ S := by
  constructor
  · intro h φ hφ y
    exact (combinedMap_equality_iff T S (φ (s y)) (J y)).1
      (LinearMap.congr_fun (h φ hφ) y)
  · intro h φ hφ
    apply LinearMap.ext
    intro y
    exact (combinedMap_equality_iff T S (φ (s y)) (J y)).2 (h φ hφ y)

theorem exists_commonPreimage_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (z : Z) :
    (∃ u : U, ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = z) ↔
      z ∈ (CommonValues F iX.range pX.ker).map F := by
  constructor
  · rintro ⟨u, hu⟩
    have hv := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).2
      (fun φ hφ => (hu φ hφ).trans (hu φ₀ h₀).symm)
    exact Submodule.mem_map.2 ⟨φ₀ u, hv, hu φ₀ h₀⟩
  · intro hz
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.1 hz
    refine ⟨φ₀.symm v, ?_⟩
    have hs : φ₀.symm v ∈ sourceCarrier F iX pX φ₀ := by
      change φ₀ (φ₀.symm v) ∈ CommonValues F iX.range pX.ker
      simpa using hv
    intro φ hφ
    have ht := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ _).1 hs φ hφ
    simpa using ht.trans (by simpa using he : F (φ₀ (φ₀.symm v)) = z)

theorem source_graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) :
    (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) ↔
       pX.ker ≤ F.ker ∨ iU.range = ⊤ := by
  constructor
  · intro h
    by_cases hK : pX.ker ≤ F.ker
    · exact Or.inl hK
    · right
      apply Submodule.eq_top_iff'.2
      intro u
      have hu := (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).2
        (fun φ hφ => LinearMap.congr_fun (h φ hφ) u)
      exact ((sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀ u).1 hu).resolve_left hK
  · intro h φ hφ
    ext u
    apply (sourceCarrier_mem_iff F iU iX pU pX φ₀ h₀ u).1 _ φ hφ
    apply (sourceCarrier_mem_classification hfield F iU iX pU pX φ₀ h₀ u).2
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; trivial)

theorem commonLift_without_graph [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z)
    (hK : ¬ pX.ker ≤ F.ker) (hA : iU.range ≠ ⊤)
    (hJ : J.range ≤ iX.range.map F) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ∧
    ¬ (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) := by
  rw [exists_commonLift_iff_native hfield F iU iX pU pX φ₀ h₀,
      source_graph_agreement_iff hfield F iU iX pU pX φ₀ h₀]
  exact ⟨Or.inr hJ, by rintro (h | h); exact hK h; exact hA h⟩

end ActualValuesAndCandidates


section AffineFamilies

theorem lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    F.comp s = J ↔ ∃! t : Y →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp t := by
  constructor
  · intro hs
    let d := s - s₀
    have hd : ∀ y, d y ∈ F.ker := by
      intro y
      apply LinearMap.mem_ker.mpr
      change F (s y - s₀ y) = 0
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs y).trans (LinearMap.congr_fun h₀ y).symm
    let t := d.codRestrict F.ker hd
    refine ⟨t, ?_, ?_⟩
    · ext y
      change s y = s₀ y + (s y - s₀ y)
      abel
    · intro t' h'
      ext y
      have h := LinearMap.congr_fun h' y
      change s y = s₀ y + (t' y : X) at h
      change (t' y : X) = s y - s₀ y
      rw [h]
      abel
  · rintro ⟨t, ht, _⟩
    rw [ht]
    ext y
    change F (s₀ y + (t y : X)) = J y
    rw [map_add, LinearMap.mem_ker.mp (t y).property, add_zero]
    exact LinearMap.congr_fun h₀ y

theorem retained_lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    (F.comp s = J ∧ s.comp Y₀.subtype = s₀.comp Y₀.subtype) ↔
    ∃! t : (Y ⧸ Y₀) →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp (t.comp Y₀.mkQ) := by
  constructor
  · rintro ⟨hs, hret⟩
    obtain ⟨u, hu, huuniq⟩ := (lift_affine_parameterization F J s₀ s h₀).1 hs
    have hc : Y₀ ≤ u.ker := by
      intro y hy
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      have h := LinearMap.congr_fun hu y
      change s y = s₀ y + (u y : X) at h
      have hsame := LinearMap.congr_fun hret (⟨y, hy⟩ : Y₀)
      change s y = s₀ y at hsame
      have hz : (u y : X) = 0 := by
        rw [hsame] at h
        exact add_left_cancel (by simpa using h.symm : s₀ y + (u y : X) = s₀ y + 0)
      exact hz
    let t := Y₀.liftQ u hc
    have ht : t.comp Y₀.mkQ = u := Submodule.liftQ_mkQ Y₀ u hc
    refine ⟨t, ?_, ?_⟩
    · change s = s₀ + F.ker.subtype.comp (t.comp Y₀.mkQ)
      rw [ht]
      exact hu
    · intro t' h'
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := Y₀.mkQ_surjective z
      have hh := huuniq (t'.comp Y₀.mkQ) h'
      rw [← ht] at hh
      exact LinearMap.congr_fun hh y
  · rintro ⟨t, ht, _⟩
    constructor
    · apply (lift_affine_parameterization F J s₀ s h₀).2
      let u := t.comp Y₀.mkQ
      refine ⟨u, ht, ?_⟩
      intro u' hu'
      ext y
      have h1 := LinearMap.congr_fun ht y
      have h2 := LinearMap.congr_fun hu' y
      change s y = s₀ y + (u y : X) at h1
      change s y = s₀ y + (u' y : X) at h2
      exact add_left_cancel (h2.symm.trans h1)
    · ext y
      rw [ht]
      change s₀ (y : Y) + (t (Y₀.mkQ (y : Y)) : X) = s₀ (y : Y)
      have hz : Y₀.mkQ (y : Y) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact y.property
      simp [hz]

end AffineFamilies


section NativeBudgets

def neutralKernel (F : X →ₗ[k] Z) (K : Submodule k X) : Submodule k X :=
  K ⊓ F.ker

theorem neutralKernel_characterization (F : X →ₗ[k] Z) (K L : Submodule k X) :
    L ≤ neutralKernel F K ↔ L ≤ K ∧ L ≤ F.ker := le_inf_iff

theorem neutralKernel_image (F : X →ₗ[k] Z) (K : Submodule k X) :
    (F.comp K.subtype).ker.map K.subtype = neutralKernel F K := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hx
    rw [← he]
    exact ⟨v.property, hv⟩
  · intro hx
    exact Submodule.mem_map.mpr ⟨⟨x, hx.1⟩, hx.2, rfl⟩

theorem neutralKernel_rank_cost [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    finrank k K - finrank k (neutralKernel F K) = finrank k (F.comp K.subtype).range := by
  have hdim := (Submodule.equivMapOfInjective K.subtype K.subtype_injective
    (F.comp K.subtype).ker).finrank_eq
  rw [neutralKernel_image F K] at hdim
  have hr := (F.comp K.subtype).finrank_range_add_finrank_ker
  omega

theorem neutralKernel_minimum [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    ∃ L : Submodule k X, L ≤ K ∧ L ≤ F.ker ∧
      finrank k K - finrank k L = finrank k (F.comp K.subtype).range ∧
      ∀ L' : Submodule k X, L' ≤ K → L' ≤ F.ker →
        finrank k (F.comp K.subtype).range ≤ finrank k K - finrank k L' := by
  refine ⟨neutralKernel F K, inf_le_left, inf_le_right, neutralKernel_rank_cost F K, ?_⟩
  intro L' hK hF
  have h := Submodule.finrank_mono ((neutralKernel_characterization F K L').2 ⟨hK, hF⟩)
  rw [← neutralKernel_rank_cost F K]
  omega

/-- The dimension of the actual demanded image remaining after projecting out
    the already anchored target image. -/
def unanchoredDemand (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X) :
    Submodule k (Z ⧸ A.map F) := J.range.map (A.map F).mkQ

theorem anchor_cost_lower [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A A' : Submodule k X)
    (hA : A ≤ A') (hJ : J.range ≤ A'.map F) :
    finrank k (unanchoredDemand F J A) ≤ finrank k A' - finrank k A := by
  let g : A' →ₗ[k] Z ⧸ A.map F := (A.map F).mkQ.comp (F.comp A'.subtype)
  have hd : unanchoredDemand F J A ≤ g.range := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hx, hxw⟩ := Submodule.mem_map.mp (hJ hw)
    refine ⟨⟨x,hx⟩, ?_⟩
    change (A.map F).mkQ (F x) = z
    rw [hxw, hwz]
  let i : A →ₗ[k] g.ker := (Submodule.inclusion hA).codRestrict g.ker (by
    intro x
    apply LinearMap.mem_ker.mpr
    change (A.map F).mkQ (F x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩)
  have hi : Function.Injective i := by
    intro x y h
    apply Submodule.inclusion_injective hA
    exact congrArg Subtype.val h
  have hdimA := LinearMap.finrank_le_finrank_of_injective hi
  have hdimD := Submodule.finrank_mono hd
  have hdimG := g.finrank_range_add_finrank_ker
  omega

theorem anchor_cost_minimum [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X)
    (hJ : J.range ≤ F.range) :
    ∃ A' : Submodule k X, A ≤ A' ∧ J.range ≤ A'.map F ∧
      finrank k A' - finrank k A = finrank k (unanchoredDemand F J A) ∧
      ∀ A'' : Submodule k X, A ≤ A'' → J.range ≤ A''.map F →
        finrank k (unanchoredDemand F J A) ≤ finrank k A'' - finrank k A := by
  let D := unanchoredDemand F J A
  let g : X →ₗ[k] Z ⧸ A.map F := (A.map F).mkQ.comp F
  have hd : D.subtype.range ≤ g.range := by
    rw [Submodule.range_subtype]
    intro z hz
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hxw⟩ := hJ hw
    refine ⟨x, ?_⟩
    change (A.map F).mkQ (F x) = z
    rw [hxw, hwz]
  obtain ⟨s, hs⟩ := (lift_iff_range_le g D.subtype).2 hd
  let A' := A ⊔ s.range
  have hA : A ≤ A' := le_sup_left
  have hJ' : J.range ≤ A'.map F := by
    intro z hz
    let d : D := ⟨(A.map F).mkQ z, Submodule.mem_map.mpr ⟨z, hz, rfl⟩⟩
    have he := LinearMap.congr_fun hs d
    change (A.map F).mkQ (F (s d)) = (A.map F).mkQ z at he
    have hdiff : z - F (s d) ∈ A.map F := by
      have hh : (A.map F).mkQ (z - F (s d)) = 0 := by rw [map_sub, he, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
      exact hh
    obtain ⟨a, ha, hFa⟩ := Submodule.mem_map.mp hdiff
    refine Submodule.mem_map.mpr ⟨a + s d, ?_, ?_⟩
    · exact Submodule.mem_sup.mpr ⟨a, ha, s d, LinearMap.mem_range_self s d, rfl⟩
    · rw [map_add, hFa]
      abel
  have hlow := anchor_cost_lower F J A A' hA hJ'
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A s.range
  have hsRank := LinearMap.finrank_range_le s
  have hup : finrank k A' - finrank k A ≤ finrank k D := by
    change finrank k ↥(A ⊔ s.range) - finrank k A ≤ finrank k D
    omega
  refine ⟨A', hA, hJ', le_antisymm hup hlow, ?_⟩
  intro A'' ha hj
  exact anchor_cost_lower F J A A'' ha hj

end NativeBudgets


section ActualRefinementBudget

variable {U : Type*} [AddCommGroup U] [Module k U]

/-- The canonical actual refinement is a matching declaration along a supplied
    reference reading; these are still actual source linear maps. -/
def RefinedCommonExists (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) : Prop :=
  ∃ s : Y →ₗ[k] U, CommonLift F
    (DemandGauge.refinementSourceAnchor φ₀ A) A.subtype
    (DemandGauge.refinementSourceReadout φ₀ K) K.mkQ J s

theorem refinedCommonExists_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) :
    RefinedCommonExists F J φ₀ A K ↔
      (K ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ A.map F := by
  rw [RefinedCommonExists,
    exists_commonLift_iff_native hfield F
      (DemandGauge.refinementSourceAnchor φ₀ A) A.subtype
      (DemandGauge.refinementSourceReadout φ₀ K) K.mkQ φ₀
      (DemandGauge.canonical_refinement_consistent φ₀ A K),
    Submodule.range_subtype, Submodule.ker_mkQ]

/-- Sharp at-most anchor/readout dimension budgets for one actual section demand.
    All proposed refinements are realized by the canonical matched declarations,
    not merely arbitrary dimension numbers. The reference is supplied. -/
theorem one_demand_budget [FiniteDimensional k X] [FiniteDimensional k Z]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X)
    (hJ : J.range ≤ F.range) (u v : ℕ) :
    (∃ A' K' : Submodule k X, A ≤ A' ∧ K' ≤ K ∧
      finrank k A' - finrank k A ≤ u ∧ finrank k K - finrank k K' ≤ v ∧
      RefinedCommonExists F J φ₀ A' K') ↔
    finrank k (unanchoredDemand F J A) ≤ u ∨
      finrank k (F.comp K.subtype).range ≤ v := by
  constructor
  · rintro ⟨A', K', hA, hK, hu, hv, hs⟩
    rcases (refinedCommonExists_iff hfield F J φ₀ A' K').1 hs with hn | ha
    · right
      obtain ⟨L, hLK, hLF, hL, hmin⟩ := neutralKernel_minimum F K
      exact (hmin K' hK hn.1).trans hv
    · left
      exact (anchor_cost_lower F J A A' hA ha).trans hu
  · rintro (ha | hn)
    · obtain ⟨A', hA, hAJ, hdim, _⟩ := anchor_cost_minimum F J A hJ
      refine ⟨A', K, hA, le_rfl, hdim.le.trans ha, by simp, ?_⟩
      exact (refinedCommonExists_iff hfield F J φ₀ A' K).2 (Or.inr hAJ)
    · obtain ⟨L, hLK, hLF, hdim, _⟩ := neutralKernel_minimum F K
      refine ⟨A, L, le_rfl, hLK, by simp, hdim.le.trans hn, ?_⟩
      exact (refinedCommonExists_iff hfield F J φ₀ A L).2 (Or.inl ⟨hLF, hJ⟩)

theorem old_common_lift_retained_under_refinement
    {C W : Type*} [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (A' K' : Submodule k X) (ha : iX.range ≤ A') (hk : K' ≤ pX.ker)
    (s : Y →ₗ[k] U) (hs : CommonLift F iU iX pU pX J s) :
    CommonLift F (DemandGauge.refinementSourceAnchor φ₀ A') A'.subtype
      (DemandGauge.refinementSourceReadout φ₀ K') K'.mkQ J s := by
  intro φ hφ
  exact hs φ (DemandGauge.chosen_refinement_implies_old_reading
    iU iX pU pX φ₀ φ h₀ A' K' ha hk hφ)

end ActualRefinementBudget

end
end CommonSection

```


Append this block to the earlier library's exact signature contract in the same manner. Only the contract has theorem placeholders. The original library contract retains its separately documented one definition-body placeholder; this extension's ten definitions are fully specified.

```lean

namespace CommonSection

noncomputable section
open Module

variable {k X Z Y : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup Y] [Module k Y]

/-- The actual gauge-invariant value carrier, not a global graph claim. -/
def CommonValues (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X where
  carrier := {x | ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy g hg
    simp [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a x hx g hg
    simp [map_smul, hx g hg]

theorem mem_commonValues_iff (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔
      ∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F (g x) = F x := by sorry

theorem exists_shear_scalar (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1) (c : k) :
    ∃ t : k, t ≠ 0 ∧ 1 + t * c ≠ 0 := by sorry

theorem charZero_three [CharZero k] : ∃ a : k, a ≠ 0 ∧ a ≠ 1 := by sorry

theorem exists_separating_covector [FiniteDimensional k X]
    (A : Submodule k X) (x : X) (hx : x ∉ A) :
    ∃ l : Dual k X, l ∈ A.dualAnnihilator ∧ l x ≠ 0 := by sorry

theorem mem_commonValues_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) (x : X) :
    x ∈ CommonValues F A K ↔ K ≤ F.ker ∨ x ∈ A := by sorry

def ExpectedCarrier (F : X →ₗ[k] Z) (A K : Submodule k X) : Submodule k X := by
  classical
  exact if K ≤ F.ker then ⊤ else A

theorem commonValues_eq [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    CommonValues F A K = ExpectedCarrier F A K := by sorry

theorem graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (A K : Submodule k X) :
    (∀ g : X ≃ₗ[k] X, DemandGauge.Gauge A K g → F.comp g.toLinearMap = F) ↔
      K ≤ F.ker ∨ A = ⊤ := by sorry

section LinearLift

/-- An actual linear lift of a prescribed linear output exists exactly by range containment. -/
theorem lift_iff_range_le (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] X, F.comp s = J) ↔ J.range ≤ F.range := by sorry

/-- Retain a supplied previous lift on an actual subspace, not just a previous existence status. -/
theorem lift_extend_iff (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] X) (h₀ : F.comp s₀ = J.comp Y₀.subtype) :
    (∃ s : Y →ₗ[k] X, F.comp s = J ∧ s.comp Y₀.subtype = s₀) ↔ J.range ≤ F.range := by sorry

end LinearLift


section ActualReadings

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

def sourceCarrier (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) : Submodule k U :=
  (CommonValues F iX.range pX.ker).comap φ₀.toLinearMap

def sourceValue (F : X →ₗ[k] Z) (iX : C →ₗ[k] X)
    (pX : X →ₗ[k] W) (φ₀ : U ≃ₗ[k] X) :
    sourceCarrier F iX pX φ₀ →ₗ[k] Z :=
  F.comp (φ₀.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype)

def CommonLift (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) : Prop :=
  ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
    F.comp (φ.toLinearMap.comp s) = J

theorem sourceCarrier_mem_iff
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔
    ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = F (φ₀ u) := by sorry

theorem anchor_mem_iff
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    φ₀ u ∈ iX.range ↔ u ∈ iU.range := by sorry

theorem sourceCarrier_mem_classification [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) (u : U) :
    u ∈ sourceCarrier F iX pX φ₀ ↔ pX.ker ≤ F.ker ∨ u ∈ iU.range := by sorry

theorem sourceCarrier_neutralized [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = ⊤ := by sorry

theorem sourceCarrier_anchored [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : ¬ pX.ker ≤ F.ker) :
    sourceCarrier F iX pX φ₀ = iU.range := by sorry

theorem sourceValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp (sourceCarrier F iX pX φ₀).subtype) =
      sourceValue F iX pX φ₀ := by sorry

theorem sourceCarrier_independent
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ φ₁ : U ≃ₗ[k] X)
    (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (h₁ : DemandGauge.Admitted iU iX pU pX φ₁) :
    sourceCarrier F iX pX φ₀ = sourceCarrier F iX pX φ₁ := by sorry

theorem sourceValue_range
    (F : X →ₗ[k] Z) (iX : C →ₗ[k] X) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) :
    (sourceValue F iX pX φ₀).range = (CommonValues F iX.range pX.ker).map F := by sorry

theorem commonLift_iff_reference_and_carrier
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
     F.comp (φ₀.toLinearMap.comp s) = J ∧ s.range ≤ sourceCarrier F iX pX φ₀ := by sorry

theorem commonLift_iff_unique_typed_lift
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift F iU iX pU pX J s ↔
      ∃! t : Y →ₗ[k] sourceCarrier F iX pX φ₀,
        (sourceCarrier F iX pX φ₀).subtype.comp t = s ∧
        (sourceValue F iX pX φ₀).comp t = J := by sorry

theorem exists_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by sorry

theorem exists_commonLift_iff_native [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ↔
     (pX.ker ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ iX.range.map F := by sorry

theorem extend_commonLift_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z) (Y₀ : Submodule k Y) (s₀ : Y₀ →ₗ[k] U)
    (hs₀ : CommonLift F iU iX pU pX (J.comp Y₀.subtype) s₀) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s ∧
         s.comp Y₀.subtype = s₀) ↔
       J.range ≤ (CommonValues F iX.range pX.ker).map F := by sorry

end ActualReadings


section ActualValuesAndCandidates

variable {U C W : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]

theorem neutralized_factorization
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W) (hpX : Function.Surjective pX)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (hK : pX.ker ≤ F.ker) :
    ∃! fbar : W →ₗ[k] Z, fbar.comp pX = F ∧
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        fbar.comp pU = F.comp φ.toLinearMap := by sorry

theorem anchored_source_value
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) (c : C) :
    F (φ (iU c)) = F (iX c) := by sorry

def anchoredValue (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU) :
    iU.range →ₗ[k] Z :=
  (F.comp iX).comp (LinearEquiv.ofInjective iU hi).symm.toLinearMap

theorem anchoredValue_comp_reading
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X) (hi : Function.Injective iU)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ : U ≃ₗ[k] X) (hφ : DemandGauge.Admitted iU iX pU pX φ) :
    F.comp (φ.toLinearMap.comp iU.range.subtype) = anchoredValue F iU iX hi := by sorry

/-- Pair the given target map with the actual quotient testing candidate membership. -/
def combinedMap (T : X →ₗ[k] Z) (S : Submodule k X) :
    X →ₗ[k] (Z × (X ⧸ S)) := T.prod S.mkQ

theorem combinedMap_equality_iff (T : X →ₗ[k] Z) (S : Submodule k X)
    (x : X) (z : Z) : combinedMap T S x = (z, 0) ↔ T x = z ∧ x ∈ S := by sorry

theorem combined_commonLift_iff
    (T : X →ₗ[k] Z) (S : Submodule k X)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (J : Y →ₗ[k] Z) (s : Y →ₗ[k] U) :
    CommonLift (combinedMap T S) iU iX pU pX
      (J.prod (0 : Y →ₗ[k] X ⧸ S)) s ↔
      ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
        ∀ y, T (φ (s y)) = J y ∧ φ (s y) ∈ S := by sorry

theorem exists_commonPreimage_iff_image
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (z : Z) :
    (∃ u : U, ∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ → F (φ u) = z) ↔
      z ∈ (CommonValues F iX.range pX.ker).map F := by sorry

theorem source_graph_agreement_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀) :
    (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) ↔
       pX.ker ≤ F.ker ∨ iU.range = ⊤ := by sorry

theorem commonLift_without_graph [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (J : Y →ₗ[k] Z)
    (hK : ¬ pX.ker ≤ F.ker) (hA : iU.range ≠ ⊤)
    (hJ : J.range ≤ iX.range.map F) :
    (∃ s : Y →ₗ[k] U, CommonLift F iU iX pU pX J s) ∧
    ¬ (∀ φ : U ≃ₗ[k] X, DemandGauge.Admitted iU iX pU pX φ →
       F.comp φ.toLinearMap = F.comp φ₀.toLinearMap) := by sorry

end ActualValuesAndCandidates


section AffineFamilies

theorem lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    F.comp s = J ↔ ∃! t : Y →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp t := by sorry

theorem retained_lift_affine_parameterization (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (Y₀ : Submodule k Y) (s₀ s : Y →ₗ[k] X) (h₀ : F.comp s₀ = J) :
    (F.comp s = J ∧ s.comp Y₀.subtype = s₀.comp Y₀.subtype) ↔
    ∃! t : (Y ⧸ Y₀) →ₗ[k] F.ker, s = s₀ + F.ker.subtype.comp (t.comp Y₀.mkQ) := by sorry

end AffineFamilies


section NativeBudgets

def neutralKernel (F : X →ₗ[k] Z) (K : Submodule k X) : Submodule k X :=
  K ⊓ F.ker

theorem neutralKernel_characterization (F : X →ₗ[k] Z) (K L : Submodule k X) :
    L ≤ neutralKernel F K ↔ L ≤ K ∧ L ≤ F.ker := by sorry

theorem neutralKernel_image (F : X →ₗ[k] Z) (K : Submodule k X) :
    (F.comp K.subtype).ker.map K.subtype = neutralKernel F K := by sorry

theorem neutralKernel_rank_cost [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    finrank k K - finrank k (neutralKernel F K) = finrank k (F.comp K.subtype).range := by sorry

theorem neutralKernel_minimum [FiniteDimensional k X]
    (F : X →ₗ[k] Z) (K : Submodule k X) :
    ∃ L : Submodule k X, L ≤ K ∧ L ≤ F.ker ∧
      finrank k K - finrank k L = finrank k (F.comp K.subtype).range ∧
      ∀ L' : Submodule k X, L' ≤ K → L' ≤ F.ker →
        finrank k (F.comp K.subtype).range ≤ finrank k K - finrank k L' := by sorry

/-- The dimension of the actual demanded image remaining after projecting out
    the already anchored target image. -/
def unanchoredDemand (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X) :
    Submodule k (Z ⧸ A.map F) := J.range.map (A.map F).mkQ

theorem anchor_cost_lower [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A A' : Submodule k X)
    (hA : A ≤ A') (hJ : J.range ≤ A'.map F) :
    finrank k (unanchoredDemand F J A) ≤ finrank k A' - finrank k A := by sorry

theorem anchor_cost_minimum [FiniteDimensional k X] [FiniteDimensional k Z]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z) (A : Submodule k X)
    (hJ : J.range ≤ F.range) :
    ∃ A' : Submodule k X, A ≤ A' ∧ J.range ≤ A'.map F ∧
      finrank k A' - finrank k A = finrank k (unanchoredDemand F J A) ∧
      ∀ A'' : Submodule k X, A ≤ A'' → J.range ≤ A''.map F →
        finrank k (unanchoredDemand F J A) ≤ finrank k A'' - finrank k A := by sorry

end NativeBudgets


section ActualRefinementBudget

variable {U : Type*} [AddCommGroup U] [Module k U]

/-- The canonical actual refinement is a matching declaration along a supplied
    reference reading; these are still actual source linear maps. -/
def RefinedCommonExists (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) : Prop :=
  ∃ s : Y →ₗ[k] U, CommonLift F
    (DemandGauge.refinementSourceAnchor φ₀ A) A.subtype
    (DemandGauge.refinementSourceReadout φ₀ K) K.mkQ J s

theorem refinedCommonExists_iff [FiniteDimensional k X]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X) :
    RefinedCommonExists F J φ₀ A K ↔
      (K ≤ F.ker ∧ J.range ≤ F.range) ∨ J.range ≤ A.map F := by sorry

/-- Sharp at-most anchor/readout dimension budgets for one actual section demand.
    All proposed refinements are realized by the canonical matched declarations,
    not merely arbitrary dimension numbers. The reference is supplied. -/
theorem one_demand_budget [FiniteDimensional k X] [FiniteDimensional k Z]
    (hfield : ∃ a : k, a ≠ 0 ∧ a ≠ 1)
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (φ₀ : U ≃ₗ[k] X) (A K : Submodule k X)
    (hJ : J.range ≤ F.range) (u v : ℕ) :
    (∃ A' K' : Submodule k X, A ≤ A' ∧ K' ≤ K ∧
      finrank k A' - finrank k A ≤ u ∧ finrank k K - finrank k K' ≤ v ∧
      RefinedCommonExists F J φ₀ A' K') ↔
    finrank k (unanchoredDemand F J A) ≤ u ∨
      finrank k (F.comp K.subtype).range ≤ v := by sorry

theorem old_common_lift_retained_under_refinement
    {C W : Type*} [AddCommGroup C] [Module k C] [AddCommGroup W] [Module k W]
    (F : X →ₗ[k] Z) (J : Y →ₗ[k] Z)
    (iU : C →ₗ[k] U) (iX : C →ₗ[k] X)
    (pU : U →ₗ[k] W) (pX : X →ₗ[k] W)
    (φ₀ : U ≃ₗ[k] X) (h₀ : DemandGauge.Admitted iU iX pU pX φ₀)
    (A' K' : Submodule k X) (ha : iX.range ≤ A') (hk : K' ≤ pX.ker)
    (s : Y →ₗ[k] U) (hs : CommonLift F iU iX pU pX J s) :
    CommonLift F (DemandGauge.refinementSourceAnchor φ₀ A') A'.subtype
      (DemandGauge.refinementSourceReadout φ₀ K') K'.mkQ J s := by sorry

end ActualRefinementBudget

end
end CommonSection

```


The final source is in [Integrated.lean](Integrated.lean) and its separate [signature verification target](Statement.lean.txt). This page records historical component scope only; no new kernel replay is claimed.
