import Mathlib
set_option linter.unusedSectionVars false

namespace SemanticDecompositionWarrant
open Set
open scoped BigOperators Classical

section Support
variable {I : Type*} {X : I → Type*}
abbrev Assignment (X : I → Type*) := (i : I) → X i

def Agrees (S : Set I) (x y : Assignment X) : Prop :=
  ∀ i ∈ S, x i = y i

def Detects (R : Set (Assignment X)) (S : Set I) (x : Assignment X) : Prop :=
  ¬ ∃ y ∈ R, Agrees S x y

def ProjectedJoin (R : Set (Assignment X)) (C : Set (Set I)) :
    Set (Assignment X) :=
  {x | ∀ S ∈ C, ∃ y ∈ R, Agrees S x y}

theorem agrees_refl (S : Set I) (x : Assignment X) : Agrees S x x := by
  intro i hi
  rfl

theorem agrees_symm {S : Set I} {x y : Assignment X} (h : Agrees S x y) :
    Agrees S y x := by
  intro i hi
  exact (h i hi).symm

theorem agrees_trans {S : Set I} {x y z : Assignment X}
    (h : Agrees S x y) (h' : Agrees S y z) : Agrees S x z := by
  intro i hi
  exact (h i hi).trans (h' i hi)

theorem agrees_mono {S T : Set I} (h : S ⊆ T) {x y : Assignment X}
    (a : Agrees T x y) : Agrees S x y :=
  fun i hi => a i (h hi)

theorem agrees_union (S T : Set I) (x y : Assignment X) :
    Agrees (S ∪ T) x y ↔ Agrees S x y ∧ Agrees T x y := by
  constructor
  · intro h
    exact ⟨agrees_mono subset_union_left h, agrees_mono subset_union_right h⟩
  · rintro ⟨h, k⟩ i (hi | hi)
    · exact h i hi
    · exact k i hi

theorem agrees_univ (x y : Assignment X) : Agrees univ x y ↔ x = y := by
  constructor
  · intro h
    funext i
    exact h i (mem_univ i)
  · rintro rfl
    exact agrees_refl _ _

theorem detects_iff_disagreement (R : Set (Assignment X)) (S : Set I)
    (x : Assignment X) :
    Detects R S x ↔ ∀ y ∈ R, ∃ i ∈ S, x i ≠ y i := by
  classical
  unfold Detects Agrees
  push_neg
  rfl

theorem detects_mono {R : Set (Assignment X)} {S T : Set I}
    {x : Assignment X} (h : S ⊆ T) (d : Detects R S x) :
    Detects R T x := by
  rintro ⟨y, hy, a⟩
  exact d ⟨y, hy, agrees_mono h a⟩

theorem detects_sound {R : Set (Assignment X)} {S : Set I}
    {x : Assignment X} (h : Detects R S x) : x ∉ R := by
  intro hx
  exact h ⟨x, hx, agrees_refl S x⟩

theorem detects_full_iff (R : Set (Assignment X)) (x : Assignment X) :
    Detects R univ x ↔ x ∉ R := by
  constructor
  · exact detects_sound
  · intro hx
    rintro ⟨y, hy, a⟩
    exact hx ((agrees_univ x y).mp a ▸ hy)

theorem projectedJoin_extensive (R : Set (Assignment X)) (C : Set (Set I)) :
    R ⊆ ProjectedJoin R C := by
  intro x hx S hS
  exact ⟨x, hx, agrees_refl S x⟩

theorem projectedJoin_rel_mono {R R' : Set (Assignment X)} (h : R ⊆ R')
    (C : Set (Set I)) : ProjectedJoin R C ⊆ ProjectedJoin R' C := by
  intro x hx S hS
  obtain ⟨y, hy, a⟩ := hx S hS
  exact ⟨y, h hy, a⟩

theorem projectedJoin_scope_antitone (R : Set (Assignment X)) {C D : Set (Set I)}
    (h : C ⊆ D) : ProjectedJoin R D ⊆ ProjectedJoin R C := by
  intro x hx S hS
  exact hx S (h hS)

theorem projectedJoin_idem (R : Set (Assignment X)) (C : Set (Set I)) :
    ProjectedJoin (ProjectedJoin R C) C = ProjectedJoin R C := by
  apply Subset.antisymm
  · intro x hx S hS
    obtain ⟨y, hy, a⟩ := hx S hS
    obtain ⟨z, hz, b⟩ := hy S hS
    exact ⟨z, hz, agrees_trans a b⟩
  · exact projectedJoin_extensive _ _

theorem projectedJoin_exact_iff (R : Set (Assignment X)) (C : Set (Set I)) :
    ProjectedJoin R C = R ↔ ∀ x ∉ R, ∃ S ∈ C, Detects R S x := by
  classical
  constructor
  · intro h x hx
    have hn : x ∉ ProjectedJoin R C := by simpa [h] using hx
    by_contra hc
    apply hn
    intro S hs
    by_contra hd
    exact hc ⟨S, hs, hd⟩
  · intro h
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      obtain ⟨S, hS, hd⟩ := h x hn
      exact hd (hx S hS)
    · exact projectedJoin_extensive _ _

theorem exact_iff_disagreement_cover (R : Set (Assignment X)) (C : Set (Set I)) :
    ProjectedJoin R C = R ↔
    ∀ x ∉ R, ∃ S ∈ C, ∀ y ∈ R, ∃ i ∈ S, x i ≠ y i := by
  simp only [projectedJoin_exact_iff, detects_iff_disagreement]

theorem projectedJoin_univ (R : Set (Assignment X)) :
    ProjectedJoin R ({univ} : Set (Set I)) = R := by
  apply (projectedJoin_exact_iff _ _).2
  intro x hx
  exact ⟨univ, mem_singleton _, (detects_full_iff _ _).2 hx⟩

def LocalOn (S : Set I) (P : Set (Assignment X)) : Prop :=
  ∀ x y, Agrees S x y → (x ∈ P ↔ y ∈ P)

theorem projection_is_local (R : Set (Assignment X)) (S : Set I) :
    LocalOn S {x | ∃ y ∈ R, Agrees S x y} := by
  intro x y a
  constructor
  · rintro ⟨z, hz, az⟩
    exact ⟨z, hz, agrees_trans (agrees_symm a) az⟩
  · rintro ⟨z, hz, az⟩
    exact ⟨z, hz, agrees_trans a az⟩

theorem projected_support_strongest {R P : Set (Assignment X)} {S : Set I}
    (hl : LocalOn S P) (h : R ⊆ P) :
    {x | ∃ y ∈ R, Agrees S x y} ⊆ P := by
  rintro x ⟨y, hy, a⟩
  exact (hl x y a).2 (h hy)

theorem any_local_join_contains_projectedJoin {K : Type*}
    (R : Set (Assignment X)) (S : K → Set I) (P : K → Set (Assignment X))
    (hp : ∀ k, LocalOn (S k) (P k)) (hs : ∀ k, R ⊆ P k) :
    ProjectedJoin R (range S) ⊆ {x | ∀ k, x ∈ P k} := by
  intro x hx k
  exact projected_support_strongest (hp k) (hs k) (hx (S k) ⟨k, rfl⟩)

theorem local_join_exists_iff {K : Type*}
    (R : Set (Assignment X)) (S : K → Set I) :
    (∃ P : K → Set (Assignment X), (∀ k, LocalOn (S k) (P k)) ∧
      {x | ∀ k, x ∈ P k} = R) ↔ ProjectedJoin R (range S) = R := by
  constructor
  · rintro ⟨P, hp, he⟩
    apply Subset.antisymm
    · have H := any_local_join_contains_projectedJoin R S P hp (by
        intro k x hx
        have hh : x ∈ ({x | ∀ k, x ∈ P k} : Set (Assignment X)) := he ▸ hx
        exact hh k)
      exact H.trans (le_of_eq he)
    · exact projectedJoin_extensive _ _
  · intro he
    refine ⟨fun k => {x | ∃ y ∈ R, Agrees (S k) x y}, ?_, ?_⟩
    · intro k
      exact projection_is_local R (S k)
    · trans ProjectedJoin R (range S)
      · ext x
        constructor
        · intro hx T hT
          obtain ⟨k, rfl⟩ := hT
          exact hx k
        · intro hx k
          exact hx _ ⟨k, rfl⟩
      · exact he


def MinimalDetecting (R : Set (Assignment X)) (x : Assignment X) (S : Set I) : Prop :=
  Detects R S x ∧ ∀ T ⊆ S, Detects R T x → T = S

theorem exists_minimal_detecting [Finite I] {R : Set (Assignment X)}
    {x : Assignment X} {S : Set I} (h : Detects R S x) :
    ∃ T ⊆ S, MinimalDetecting R x T := by
  let F : Set (Set I) := {T | T ⊆ S ∧ Detects R T x}
  have hF : F.Finite := Set.toFinite _
  have hFn : F.Nonempty := ⟨S,subset_rfl,h⟩
  obtain ⟨T,hT⟩ := hF.exists_minimal hFn
  have hm : T ⊆ S ∧ Detects R T x := hT.prop
  refine ⟨T,hm.1,hm.2,?_⟩
  intro U hUT hU
  have hUF : U ∈ F := ⟨hUT.trans hm.1,hU⟩
  exact Subset.antisymm hUT (hT.le_of_le hUF hUT)

theorem exact_join_iff_minimal_transversal_cover [Finite I]
    (R : Set (Assignment X)) (C : Set (Set I)) :
    ProjectedJoin R C = R ↔ ∀ x ∉ R, ∃ S ∈ C, ∃ T ⊆ S, MinimalDetecting R x T := by
  rw [projectedJoin_exact_iff]
  constructor
  · intro h x hx
    obtain ⟨S,hS,hs⟩ := h x hx
    obtain ⟨T,hT,ht⟩ := exists_minimal_detecting hs
    exact ⟨S,hS,T,hT,ht⟩
  · intro h x hx
    obtain ⟨S,hS,T,hT,ht⟩ := h x hx
    exact ⟨S,hS,detects_mono hT ht.1⟩

theorem exact_all_partial_single_scope_tests_iff [Finite I]
    (R : Set (Assignment X)) (C : Set (Set I)) :
    (∀ x S, Detects R S x → ∃ T ∈ C, Detects R (S ∩ T) x) ↔
    (∀ x S, MinimalDetecting R x S → ∃ T ∈ C, S ⊆ T) := by
  constructor
  · intro h x S hs
    obtain ⟨T,hT,hd⟩ := h x S hs.1
    have he : S ∩ T = S := hs.2 _ inter_subset_left hd
    exact ⟨T,hT,by rw [← he]; exact inter_subset_right⟩
  · intro h x S hs
    obtain ⟨D,hDS,hd⟩ := exists_minimal_detecting hs
    obtain ⟨T,hT,hDT⟩ := h x D hd
    exact ⟨T,hT,detects_mono (subset_inter hDS hDT) hd.1⟩

end Support

section NativeHull
variable {A : Type*}

def NativeHull (P : Set (Set A)) (R : Set A) : Set A :=
  {x | ∀ Q ∈ P, R ⊆ Q → x ∈ Q}

theorem nativeHull_extensive (P : Set (Set A)) (R : Set A) :
    R ⊆ NativeHull P R := by
  intro x hx Q hQ h
  exact h hx

theorem nativeHull_rel_mono (P : Set (Set A)) {R T : Set A} (h : R ⊆ T) :
    NativeHull P R ⊆ NativeHull P T := by
  intro x hx Q hQ hT
  exact hx Q hQ (h.trans hT)

theorem nativeHull_type_antitone {P Q : Set (Set A)} (h : P ⊆ Q) (R : Set A) :
    NativeHull Q R ⊆ NativeHull P R := by
  intro x hx T ht hR
  exact hx T (h ht) hR

theorem nativeHull_idem (P : Set (Set A)) (R : Set A) :
    NativeHull P (NativeHull P R) = NativeHull P R := by
  apply Subset.antisymm
  · intro x hx Q hQ h
    exact hx Q hQ (by intro y hy; exact hy Q hQ h)
  · exact nativeHull_extensive _ _

theorem nativeHull_eq_iff_separates (P : Set (Set A)) (R : Set A) :
    NativeHull P R = R ↔ ∀ x ∉ R, ∃ Q ∈ P, R ⊆ Q ∧ x ∉ Q := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    apply hx
    rw [← h]
    intro Q hQ hR
    by_contra hq
    exact hn ⟨Q, hQ, hR, hq⟩
  · intro h
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      obtain ⟨Q, hQ, hR, hq⟩ := h x hn
      exact hq (hx Q hQ hR)
    · exact nativeHull_extensive _ _

theorem nativeHull_union (P Q : Set (Set A)) (R : Set A) :
    NativeHull (P ∪ Q) R = NativeHull P R ∩ NativeHull Q R := by
  ext x
  constructor
  · intro hx
    exact ⟨nativeHull_type_antitone subset_union_left R hx,
      nativeHull_type_antitone subset_union_right R hx⟩
  · rintro ⟨hp, hq⟩ T (hT | hT) hR
    · exact hp T hT hR
    · exact hq T hT hR

theorem finite_native_representation {P : Set (Set A)} {R : Set A}
    (hfinite : Rᶜ.Finite) (h : NativeHull P R = R) :
    ∃ F : Finset (Set A), (∀ Q ∈ F, Q ∈ P ∧ R ⊆ Q) ∧
      {x | ∀ Q ∈ F, x ∈ Q} = R := by
  classical
  obtain ⟨t, ht⟩ := hfinite.exists_finset_coe
  have sep : ∀ x : A, ∃ Q : Set A,
      x ∈ t → Q ∈ P ∧ R ⊆ Q ∧ x ∉ Q := by
    intro x
    by_cases hx : x ∈ t
    · have hn : x ∉ R := by
        have hm : x ∈ Rᶜ := by rw [← ht]; exact hx
        exact hm
      obtain ⟨Q,hQ,hR,hxQ⟩ := (nativeHull_eq_iff_separates P R).1 h x hn
      exact ⟨Q, fun _ => ⟨hQ,hR,hxQ⟩⟩
    · exact ⟨univ, fun H => (hx H).elim⟩
  choose q hq using sep
  refine ⟨t.image q, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨(hq x hx).1,(hq x hx).2.1⟩
  · apply Subset.antisymm
    · intro x hx
      by_contra hn
      have hxt : x ∈ t := by
        have hxc : x ∈ Rᶜ := hn
        rw [← ht] at hxc
        exact hxc
      exact (hq x hxt).2.2 (hx (q x) (Finset.mem_image.mpr ⟨x,hxt,rfl⟩))
    · intro x hx Q hQ
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hQ
      exact (hq z hz).2.1 hx
end NativeHull

section ScalarGrade
variable {k V U : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U]

theorem factor_linear_iff (A : V →ₗ[k] U) (J : V →ₗ[k] k) :
    (∃ f : U →ₗ[k] k, f.comp A = J) ↔ A.ker ≤ J.ker := by
  constructor
  · rintro ⟨f, rfl⟩
    exact A.ker_le_ker_comp f
  · intro h
    classical
    let g : A.range →ₗ[k] k :=
      (A.ker.liftQ J h).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨f,hf⟩ := g.exists_extend
    refine ⟨f, ?_⟩
    ext x
    let z : A.range := A.quotKerEquivRange (Submodule.Quotient.mk x)
    have hz : (z : U) = A x := A.quotKerEquivRange_apply_mk x
    change f (A x) = J x
    rw [← hz]
    change (f.comp A.range.subtype) z = J x
    rw [hf]
    change (A.ker.liftQ J h) (A.quotKerEquivRange.symm z) = J x
    rw [show A.quotKerEquivRange.symm z = Submodule.Quotient.mk x from
      A.quotKerEquivRange.symm_apply_apply _]
    exact A.ker.liftQ_apply J x

theorem factor_linear_obstruction (A : V →ₗ[k] U) (J : V →ₗ[k] k) :
    (¬ ∃ f : U →ₗ[k] k, f.comp A = J) ↔ ∃ v, A v = 0 ∧ J v ≠ 0 := by
  classical
  rw [factor_linear_iff]
  change ¬ (∀ ⦃v : V⦄, v ∈ A.ker → v ∈ J.ker) ↔ _
  simp only [LinearMap.mem_ker]
  push_neg
  rfl

theorem factor_linear_unique_on_range (A : V →ₗ[k] U) (J : V →ₗ[k] k)
    (f g : U →ₗ[k] k) (hf : f.comp A = J) (hg : g.comp A = J)
    (y : U) (hy : y ∈ A.range) : f y = g y := by
  obtain ⟨v,rfl⟩ := hy
  exact (LinearMap.congr_fun hf v).trans (LinearMap.congr_fun hg v).symm

end ScalarGrade

section Marginal
variable {k W K : Type*} [Field k] [Fintype K] {Y : K → Type*}

noncomputable def marginalMap (p : (i : K) → W → Y i) :
    (W →₀ k) →ₗ[k] ((Σ i, Y i) →₀ k) :=
  Finsupp.linearCombination k (fun w =>
    ∑ i, Finsupp.single ⟨i,p i w⟩ (1 : k))

noncomputable def costMap (J : W → k) : (W →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k J

theorem marginal_single (p : (i : K) → W → Y i) (w : W) :
    marginalMap (k:=k) p (Finsupp.single w 1) =
      ∑ i, Finsupp.single ⟨i,p i w⟩ (1:k) := by
  simp [marginalMap, Finsupp.linearCombination_single]

theorem cost_single (J : W → k) (w : W) :
    costMap J (Finsupp.single w 1) = J w := by
  simp [costMap,Finsupp.linearCombination_single]

theorem costMap_eval (J : W → k) (a : W →₀ k) :
    costMap J a = a.sum (fun w c => c * J w) := by
  simp [costMap,Finsupp.linearCombination_apply,smul_eq_mul]

theorem linear_factor_gives_potentials (p : (i : K) → W → Y i) (J : W → k)
    (f : ((Σ i,Y i) →₀ k) →ₗ[k] k) (hf : f.comp (marginalMap p) = costMap J) :
    ∃ u : (i : K) → Y i → k, ∀ w, J w = ∑ i, u i (p i w) := by
  refine ⟨fun i y => f (Finsupp.single ⟨i,y⟩ 1), ?_⟩
  intro w
  have H := LinearMap.congr_fun hf (Finsupp.single w (1:k))
  change f (marginalMap p (Finsupp.single w 1)) = costMap J (Finsupp.single w 1) at H
  rw [marginal_single, cost_single, map_sum] at H
  exact H.symm

theorem potentials_give_linear_factor (p : (i : K) → W → Y i) (J : W → k)
    (u : (i : K) → Y i → k) (hu : ∀ w, J w = ∑ i, u i (p i w)) :
    ∃ f : ((Σ i,Y i) →₀ k) →ₗ[k] k, f.comp (marginalMap p) = costMap J := by
  let f : ((Σ i,Y i) →₀ k) →ₗ[k] k :=
    Finsupp.linearCombination k (fun z => u z.1 z.2)
  refine ⟨f, ?_⟩
  apply LinearMap.ext
  intro a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
  | single w c =>
    change f (marginalMap p (Finsupp.single w c)) = costMap J (Finsupp.single w c)
    simp only [marginalMap,costMap,Finsupp.linearCombination_single,map_smul,map_sum,
      f,one_smul]
    rw [← hu w]

theorem exact_additive_iff (p : (i : K) → W → Y i) (J : W → k) :
    (∃ u : (i : K) → Y i → k, ∀ w, J w = ∑ i, u i (p i w)) ↔
    ∀ a : W →₀ k, marginalMap p a = 0 → costMap J a = 0 := by
  constructor
  · rintro ⟨u,hu⟩ a ha
    obtain ⟨f,hf⟩ := potentials_give_linear_factor p J u hu
    have h := LinearMap.congr_fun hf a
    change f (marginalMap p a) = costMap J a at h
    rw [ha,map_zero] at h
    exact h.symm
  · intro h
    have hker : (marginalMap p).ker ≤ (costMap J).ker := by
      intro a ha
      exact h a ha
    obtain ⟨f,hf⟩ := (factor_linear_iff (marginalMap p) (costMap J)).2 hker
    exact linear_factor_gives_potentials p J f hf

theorem additive_obstruction_iff (p : (i : K) → W → Y i) (J : W → k) :
    (¬ ∃ u : (i : K) → Y i → k, ∀ w, J w = ∑ i, u i (p i w)) ↔
    ∃ a : W →₀ k, marginalMap p a = 0 ∧ costMap J a ≠ 0 := by
  classical
  rw [exact_additive_iff]
  push_neg
  rfl

theorem potential_difference (p : (i : K) → W → Y i) (J : W → k)
    (u v : (i : K) → Y i → k)
    (hu : ∀ w, J w = ∑ i, u i (p i w))
    (hv : ∀ w, J w = ∑ i, v i (p i w)) :
    ∀ w, ∑ i, (u i (p i w) - v i (p i w)) = 0 := by
  intro w
  rw [Finset.sum_sub_distrib, ← hu, ← hv, sub_self]


theorem marginalMap_coordinate (p : (i : K) → W → Y i) (a : W →₀ k)
    (i : K) (y : Y i) :
    marginalMap p a ⟨i,y⟩ = a.sum (fun w c => if p i w = y then c else 0) := by
  classical
  have col (w : W) : (∑ j, Finsupp.single (⟨j,p j w⟩ : Σ i,Y i) (1:k)) ⟨i,y⟩ =
      if p i w = y then 1 else 0 := by
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro j hj hji
      simp [hji]
    · simp
  rw [marginalMap, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  congr 1
  funext w c
  rw [Finsupp.smul_apply, col w]
  by_cases h : p i w = y <;> simp [h,smul_eq_mul]

theorem marginal_zero_iff (p : (i : K) → W → Y i) (a : W →₀ k) :
    marginalMap p a = 0 ↔
      ∀ i y, a.sum (fun w c => if p i w = y then c else 0) = 0 := by
  constructor
  · intro h i y
    rw [← marginalMap_coordinate p a i y, h]
    rfl
  · intro h
    ext ⟨i,y⟩
    rw [marginalMap_coordinate]
    exact h i y

theorem local_marginal_cycle_iff (p : (i : K) → W → Y i) (J : W → k) :
    (∃ u : (i : K) → Y i → k, ∀ w, J w = ∑ i, u i (p i w)) ↔
    ∀ a : W →₀ k,
      (∀ i y, a.sum (fun w c => if p i w = y then c else 0) = 0) →
      a.sum (fun w c => c * J w) = 0 := by
  simp only [exact_additive_iff, marginal_zero_iff, costMap_eval]

end Marginal

section Intrinsic
variable {W G : Type*}

def ObjectiveInvariant (J : W → G) (E : W → W → Prop) : Prop :=
  ∀ e : Equiv.Perm W, (∀ w, J (e w) = J w) →
    ∀ x y, E x y ↔ E (e x) (e y)

theorem swap_preserves_grade (J : W → G) (x y : W) (h : J x = J y) :
    ∀ w, J (Equiv.swap x y w) = J w := by
  classical
  intro w
  rw [Equiv.swap_apply_def]
  split <;> rename_i H
  · simpa [H] using h.symm
  · split
    · rename_i H'
      simpa [H'] using h
    · rfl

theorem objectiveInvariant_same_fibre_pair (J : W → G) (E : W → W → Prop)
    (hinv : ObjectiveInvariant J E) {x y u v : W}
    (hxy : x ≠ y) (huv : u ≠ v)
    (hJxy : J x = J y) (hJxu : J x = J u) (hJxv : J x = J v) :
    E x y ↔ E u v := by
  classical
  let e : Equiv.Perm W := Equiv.swap x u
  have heX : e x = u := Equiv.swap_apply_left x u
  have heJ : ∀ w, J (e w) = J w := swap_preserves_grade J x u hJxu
  have hey : e y ≠ u := by
    intro h
    exact hxy (e.injective (heX.trans h.symm))
  let f : Equiv.Perm W := Equiv.swap (e y) v
  have hfJ : ∀ w, J (f w) = J w := swap_preserves_grade J (e y) v
    ((heJ y).trans (hJxy.symm.trans hJxv))
  have hfu : f u = u := Equiv.swap_apply_of_ne_of_ne hey.symm huv
  have hfy : f (e y) = v := Equiv.swap_apply_left (e y) v
  have h := hinv (e.trans f) (fun w => (hfJ (e w)).trans (heJ w)) x y
  simpa [Equiv.trans_apply, heX, hfu, hfy] using h

theorem objectiveInvariant_cross_fibre_pair (J : W → G) (E : W → W → Prop)
    (hinv : ObjectiveInvariant J E) {x y u v : W}
    (hxy : J x ≠ J y) (hxu : J x = J u) (hyv : J y = J v) :
    E x y ↔ E u v := by
  classical
  let e : Equiv.Perm W := Equiv.swap x u
  let f : Equiv.Perm W := Equiv.swap y v
  have ey : e y = y := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hxy (congrArg J h.symm)
    · intro h
      exact hxy (hxu.trans (congrArg J h.symm))
  have eu : e x = u := Equiv.swap_apply_left x u
  have fu : f u = u := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hxy (hxu.trans (congrArg J h))
    · intro h
      exact hxy (hxu.trans ((congrArg J h).trans hyv.symm))
  have fv : f y = v := Equiv.swap_apply_left y v
  have h := hinv (e.trans f)
    (fun w => (swap_preserves_grade J y v hyv (e w)).trans
      (swap_preserves_grade J x u hxu w)) x y
  simpa [Equiv.trans_apply, ey, eu, fu, fv] using h

theorem invariant_relation_fibre_dichotomy (J : W → G) (E : W → W → Prop)
    (hinv : ObjectiveInvariant J E) (hE : Reflexive E) (g : G) :
    (∀ x y, J x = g → J y = g → E x y) ∨
    (∀ x y, J x = g → J y = g → (E x y ↔ x = y)) := by
  classical
  by_cases hex : ∃ x y, J x = g ∧ J y = g ∧ x ≠ y ∧ E x y
  · left
    obtain ⟨x,y,hx,hy,hxy,hExy⟩ := hex
    intro u v hu hv
    by_cases huv : u = v
    · subst v
      exact hE u
    · exact (objectiveInvariant_same_fibre_pair J E hinv hxy huv
        (hx.trans hy.symm) (hx.trans hu.symm) (hx.trans hv.symm)).1 hExy
  · right
    intro x y hx hy
    constructor
    · intro he
      by_contra hne
      exact hex ⟨x,y,hx,hy,hne,he⟩
    · rintro rfl
      exact hE x

theorem invariant_equiv_cross_forces_entire_fibres (J : W → G) (E : W → W → Prop)
    (hinv : ObjectiveInvariant J E) (hE : Equivalence E) {x y : W}
    (hxy : J x ≠ J y) (hExy : E x y) :
    (∀ u v, J u = J x → J v = J y → E u v) ∧
    (∀ u v, J u = J x → J v = J x → E u v) ∧
    (∀ u v, J u = J y → J v = J y → E u v) := by
  have hcross : ∀ u v, J u = J x → J v = J y → E u v := by
    intro u v hu hv
    exact (objectiveInvariant_cross_fibre_pair J E hinv hxy hu.symm hv.symm).1 hExy
  refine ⟨hcross, ?_, ?_⟩
  · intro u v hu hv
    exact hE.trans (hcross u y hu rfl) (hE.symm (hcross v y hv rfl))
  · intro u v hu hv
    exact hE.trans (hE.symm (hcross x u rfl hu)) (hcross x v rfl hv)

theorem product_adjacency_not_permutation_invariant {A B : Type*}
    (a a' : A) (b b' : B) (ha : a ≠ a') (hb : b ≠ b') :
    ¬ ObjectiveInvariant (fun _ : A × B => ())
      (fun x y : A × B => x.1 = y.1 ∨ x.2 = y.2) := by
  classical
  intro hinv
  let x : A × B := (a,b)
  let y : A × B := (a,b')
  let z : A × B := (a',b')
  let e : Equiv.Perm (A × B) := Equiv.swap y z
  have hx : e x = x := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hb (congrArg Prod.snd h)
    · intro h
      exact ha (congrArg Prod.fst h)
  have hy : e y = z := Equiv.swap_apply_left _ _
  have h := (hinv e (fun _ => rfl) x y).1 (Or.inl rfl)
  rw [hx,hy] at h
  exact h.elim ha hb

theorem objective_factors_only_through_kernel {Y : Type*}
    (p : W → Y) (J : W → G) :
    (∃ f : range p → G, ∀ w, f ⟨p w, ⟨w,rfl⟩⟩ = J w) ↔
      ∀ x y, p x = p y → J x = J y := by
  classical
  constructor
  · rintro ⟨f,hf⟩ x y h
    have H : (⟨p x,⟨x,rfl⟩⟩ : range p) = ⟨p y,⟨y,rfl⟩⟩ :=
      Subtype.ext h
    exact (hf x).symm.trans ((congrArg f H).trans (hf y))
  · intro h
    let f : range p → G := fun z => J (Classical.choose z.property)
    refine ⟨f, ?_⟩
    intro w
    exact h _ w (Classical.choose_spec (show p w ∈ range p from ⟨w,rfl⟩))

end Intrinsic

section Joint
variable {I : Type*} {X : I → Type*} {k K L : Type*}
  [Field k] [Fintype L] {Y : L → Type*}

theorem joint_support_additive_classification (R : Set (Assignment X))
    (S : K → Set I) (p : (i : L) → R → Y i) (J : R → k) :
    ((∃ P : K → Set (Assignment X), (∀ i, LocalOn (S i) (P i)) ∧
      {x | ∀ i, x ∈ P i} = R) ∧
    (∃ u : (i : L) → Y i → k, ∀ w, J w = ∑ i, u i (p i w))) ↔
    (∀ x ∉ R, ∃ T ∈ range S, ∀ y ∈ R, ∃ i ∈ T, x i ≠ y i) ∧
    (∀ a : R →₀ k,
      (∀ i y, a.sum (fun w c => if p i w = y then c else 0) = 0) →
      a.sum (fun w c => c * J w) = 0) := by
  rw [local_join_exists_iff, exact_iff_disagreement_cover, local_marginal_cycle_iff]

end Joint
end SemanticDecompositionWarrant
