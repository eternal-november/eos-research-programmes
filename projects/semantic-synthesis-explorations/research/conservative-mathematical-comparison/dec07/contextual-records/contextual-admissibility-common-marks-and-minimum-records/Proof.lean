import Mathlib

namespace SharedGrade

open Set

variable {X Y A B W Z : Type*}

def common (menu : X → Set W) (S : Set X) : Set W :=
  {w | ∀ x ∈ S, w ∈ menu x}

def support (menu : X → Set W) (w : W) : Set X :=
  {x | w ∈ menu x}

def possible (menu : X → Set W) (S : Set X) : Prop :=
  (common menu S).Nonempty

theorem common_iff_support (menu : X → Set W) (S : Set X) (w : W) :
    w ∈ common menu S ↔ S ⊆ support menu w := Iff.rfl

theorem possible_iff_support (menu : X → Set W) (S : Set X) :
    possible menu S ↔ ∃ w, S ⊆ support menu w := Iff.rfl

theorem common_anti (menu : X → Set W) {S T : Set X} (h : S ⊆ T) :
    common menu T ⊆ common menu S := by
  intro w hw x hx
  exact hw x (h hx)

theorem common_union (menu : X → Set W) (S T : Set X) :
    common menu (S ∪ T) = common menu S ∩ common menu T := by
  ext w
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨hS,hT⟩ x (hx|hx)
    · exact hS x hx
    · exact hT x hx

theorem common_iUnion {ι : Type*} (menu : X → Set W) (S : ι → Set X) :
    common menu (⋃ i, S i) = ⋂ i, common menu (S i) := by
  ext w
  simp only [mem_iInter]
  constructor
  · intro h i x hx
    exact h x (mem_iUnion.mpr ⟨i,hx⟩)
  · intro h x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact h i x hi

theorem possible_down (menu : X → Set W) {S T : Set X} (h : S ⊆ T)
    (hT : possible menu T) : possible menu S := by
  obtain ⟨w,hw⟩ := hT
  exact ⟨w,common_anti menu h hw⟩

def hull (F : Set (Set X)) (S : Set X) : Set X :=
  {x | ∀ U ∈ F, S ⊆ U → x ∈ U}

def same (F : Set (Set X)) (S T : Set X) : Prop :=
  ∀ U ∈ F, S ⊆ U ↔ T ⊆ U

theorem subset_hull (F : Set (Set X)) (S : Set X) : S ⊆ hull F S := by
  intro x hx U _ hU
  exact hU hx

theorem hull_mono (F : Set (Set X)) {S T : Set X} (h : S ⊆ T) :
    hull F S ⊆ hull F T := by
  intro x hx U hU hTU
  exact hx U hU (h.trans hTU)

theorem hull_subset_generator (F : Set (Set X)) (S : Set X)
    {U : Set X} (hU : U ∈ F) (h : S ⊆ U) : hull F S ⊆ U := by
  intro x hx
  exact hx U hU h

theorem containment_hull_iff (F : Set (Set X)) (S : Set X)
    {U : Set X} (hU : U ∈ F) : hull F S ⊆ U ↔ S ⊆ U := by
  constructor
  · exact fun h => (subset_hull F S).trans h
  · exact hull_subset_generator F S hU

theorem hull_idem (F : Set (Set X)) (S : Set X) :
    hull F (hull F S) = hull F S := by
  apply Subset.antisymm
  · intro x hx U hU hSU
    exact hx U hU (hull_subset_generator F S hU hSU)
  · exact subset_hull F (hull F S)

theorem same_iff_hull (F : Set (Set X)) (S T : Set X) :
    same F S T ↔ hull F S = hull F T := by
  constructor
  · intro h
    ext x
    exact ⟨fun hx U hU ht => hx U hU ((h U hU).mpr ht),
           fun hx U hU hs => hx U hU ((h U hU).mp hs)⟩
  · intro h U hU
    rw [← containment_hull_iff F S hU, ← containment_hull_iff F T hU, h]

theorem same_hull (F : Set (Set X)) (S : Set X) : same F S (hull F S) := by
  intro U hU
  exact (containment_hull_iff F S hU).symm

theorem same_largest (F : Set (Set X)) (S T : Set X) (h : same F S T) :
    T ⊆ hull F S := by
  rw [(same_iff_hull F S T).mp h]
  exact subset_hull F T

theorem same_iUnion {ι : Type*} (F : Set (Set X)) (S T : ι → Set X)
    (h : ∀ i, same F (S i) (T i)) :
    same F (⋃ i, S i) (⋃ i, T i) := by
  intro U hU
  simp only [iUnion_subset_iff]
  exact ⟨fun hs i => (h i U hU).mp (hs i),
         fun ht i => (h i U hU).mpr (ht i)⟩

theorem hull_closed_generator (F : Set (Set X)) {U : Set X} (hU : U ∈ F) :
    hull F U = U :=
  Subset.antisymm (hull_subset_generator F U hU (Subset.refl U)) (subset_hull F U)

def imageRel (R : X → Set Y) (S : Set X) : Set Y :=
  {y | ∃ x ∈ S, y ∈ R x}

def allPre (R : X → Set Y) (U : Set Y) : Set X :=
  {x | R x ⊆ U}

theorem image_subset_iff (R : X → Set Y) (S : Set X) (U : Set Y) :
    imageRel R S ⊆ U ↔ S ⊆ allPre R U := by
  constructor
  · intro h x hx y hy
    exact h ⟨x,hx,hy⟩
  · rintro h y ⟨x,hx,hy⟩
    exact h hx hy

theorem pinned_conservation (R : X → Set Y) (F : Set (Set X)) (G : Set (Set Y))
    (hpre : ∀ U ∈ G, allPre R U ∈ F) (S T : Set X) (h : same F S T) :
    same G (imageRel R S) (imageRel R T) := by
  intro U hU
  rw [image_subset_iff, image_subset_iff]
  exact h _ (hpre U hU)

theorem pinned_hull_image (R : X → Set Y) (F : Set (Set X)) (G : Set (Set Y))
    (hpre : ∀ U ∈ G, allPre R U ∈ F) (S : Set X) :
    hull G (imageRel R (hull F S)) = hull G (imageRel R S) := by
  exact ((same_iff_hull G _ _).mp (pinned_conservation R F G hpre S _ (same_hull F S))).symm

def maximal (ok : Set X → Prop) (U : Set X) : Prop :=
  ok U ∧ ∀ T, U ⊆ T → ok T → T ⊆ U

theorem maximal_pad (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    {U : Set X} (hU : maximal ok U) (S : Set X) :
    ok (S ∪ U) ↔ S ⊆ U := by
  constructor
  · intro h x hx
    exact hU.2 (S ∪ U) (subset_union_right) h (Or.inl hx)
  · intro h
    exact down (union_subset h (Subset.refl U)) hU.1

theorem maximal_basis (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    (cover : ∀ S, ok S → ∃ U, maximal ok U ∧ S ⊆ U) (S : Set X) :
    ok S ↔ ∃ U, maximal ok U ∧ S ⊆ U := by
  constructor
  · exact cover S
  · rintro ⟨U,hU,h⟩
    exact down h hU.1

theorem finite_pad_separation (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    (finiteBad : ∀ S, ¬ ok S → ∃ U : Set X, U.Finite ∧ U ⊆ S ∧ ¬ ok U)
    {M S T : Set X} (hM : maximal ok M) (hs : S ⊆ M) (ht : ¬ T ⊆ M) :
    ∃ U : Set X, U.Finite ∧ U ⊆ M ∧ ok (S ∪ U) ∧ ¬ ok (T ∪ U) := by
  classical
  have hn : ¬ ok (T ∪ M) := fun h => ht ((maximal_pad ok down hM T).mp h)
  obtain ⟨V,hv,hsub,hbad⟩ := finiteBad _ hn
  refine ⟨V ∩ M,hv.subset inter_subset_left,inter_subset_right,
          down (union_subset hs inter_subset_right) hM.1,?_⟩
  intro h
  apply hbad
  apply down _ h
  intro x hx
  rcases hsub hx with ht' | hm
  · exact Or.inl ht'
  · exact Or.inr ⟨hx,hm⟩

theorem maximal_forced_closed (F : Set (Set X)) (ok : Set X → Prop)
    (pres : ∀ S, ok S → ok (hull F S))
    {M : Set X} (hm : maximal ok M) : hull F M = M :=
  Subset.antisymm (hm.2 _ (subset_hull F M) (pres M hm.1)) (subset_hull F M)

theorem cofinal_fixed_iff (F : Set (Set X)) (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S) :
    (∀ S, ok S → ok (hull F S)) ↔
    (∀ S, ok S → ∃ U, S ⊆ U ∧ ok U ∧ hull F U = U) := by
  constructor
  · intro h S hs
    exact ⟨hull F S,subset_hull F S,h S hs,hull_idem F S⟩
  · intro h S hs
    obtain ⟨U,hSU,hU,hfix⟩ := h S hs
    apply down _ hU
    rw [← hfix]
    exact hull_mono F hSU

theorem generator_cover_preserves (F : Set (Set X)) (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    (cover : ∀ S, ok S → ∃ U ∈ F, S ⊆ U ∧ ok U) :
    ∀ S, ok S ↔ ok (hull F S) := by
  intro S
  constructor
  · intro hs
    obtain ⟨U,hU,hSU,hOK⟩ := cover S hs
    exact down (hull_subset_generator F S hU hSU) hOK
  · exact down (subset_hull F S)

theorem mark_recovery_iff (F : Set (Set X)) (menu : X → Set W) :
    (∀ S, common menu S = common menu (hull F S)) ↔
    (∀ w, hull F (support menu w) = support menu w) := by
  constructor
  · intro h w
    apply Subset.antisymm _ (subset_hull F _)
    have hw : w ∈ common menu (support menu w) := fun _ hx => hx
    rw [h (support menu w)] at hw
    exact hw
  · intro h S
    apply Subset.antisymm _ (common_anti menu (subset_hull F S))
    intro w hw
    have hh := hull_mono F ((common_iff_support menu S w).mp hw)
    rwa [h w] at hh

theorem mark_loss_witness (F : Set (Set X)) (menu : X → Set W) (w : W)
    (h : hull F (support menu w) ≠ support menu w) :
    ∃ S T : Set X, same F S T ∧ w ∈ common menu S ∧ w ∉ common menu T := by
  refine ⟨support menu w,hull F (support menu w),same_hull F _,fun _ hx => hx,?_⟩
  intro hw
  exact h (Subset.antisymm hw (subset_hull F _))

theorem common_choice_over_profile (F : Set (Set X)) (menu : X → Set W)
    (pres : ∀ S, possible menu S → possible menu (hull F S))
    (S : Set X) (hS : possible menu S) :
    ∃ w, ∀ T, same F S T → w ∈ common menu T := by
  obtain ⟨w,hw⟩ := pres S hS
  exact ⟨w,fun T hT => common_anti menu (same_largest F S T hT) hw⟩

theorem image_summary_iff (F : Set (Set X)) (q : X → Z) :
    (∀ S T : Set X, q '' S = q '' T → same F S T) ↔
    (∀ x y, q x = q y → same F ({x} : Set X) {y}) := by
  constructor
  · intro h x y hxy
    apply h
    simp [hxy]
  · intro h S T heq U hU
    constructor
    · intro hs y hy
      have hqy : q y ∈ q '' S := by rw [heq]; exact ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hxy⟩ := hqy
      have hsing : ({x}:Set X) ⊆ U := singleton_subset_iff.mpr (hs hx)
      exact singleton_subset_iff.mp ((h x y hxy U hU).mp hsing)
    · intro ht x hx
      have hqx : q x ∈ q '' T := by rw [← heq]; exact ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := hqx
      have hsing : ({y}:Set X) ⊆ U := singleton_subset_iff.mpr (ht hy)
      exact singleton_subset_iff.mp ((h y x hyx U hU).mp hsing)

def classHull (e : Set X → Set X → Prop) (S : Set X) : Set X :=
  {x | ∃ T, e S T ∧ x ∈ T}

theorem classHull_ext (e : Set X → Set X → Prop)
    (refl : ∀ S, e S S) (S : Set X) : S ⊆ classHull e S := by
  intro x hx
  exact ⟨S,refl S,hx⟩

theorem classHull_mono (e : Set X → Set X → Prop)
    (join : ∀ {S T}, e S T → ∀ V, e (S ∪ V) (T ∪ V))
    {S T : Set X} (h : S ⊆ T) : classHull e S ⊆ classHull e T := by
  intro x hx
  obtain ⟨U,hu,hx⟩ := hx
  have hh := join hu T
  rw [union_eq_right.mpr h] at hh
  exact ⟨U ∪ T,hh,Or.inl hx⟩

theorem largest_classes_complete_union {ι : Type*} (e : Set X → Set X → Prop)
    (symm : ∀ {S T}, e S T → e T S)
    (trans : ∀ {S T U}, e S T → e T U → e S U)
    (join : ∀ {S T}, e S T → ∀ V, e (S ∪ V) (T ∪ V))
    (largest : ∀ S, e S (classHull e S))
    (S T : ι → Set X) (h : ∀ i, e (S i) (T i)) :
    e (⋃ i, S i) (⋃ i, T i) := by
  let U := ⋃ i, S i
  let V := ⋃ i, T i
  have hv : V ⊆ classHull e U := by
    intro x hx
    obtain ⟨i,hix⟩ := mem_iUnion.mp hx
    exact classHull_mono e join (subset_iUnion S i) ⟨T i,h i,hix⟩
  have hu : U ⊆ classHull e V := by
    intro x hx
    obtain ⟨i,hix⟩ := mem_iUnion.mp hx
    exact classHull_mono e join (subset_iUnion T i) ⟨S i,symm (h i),hix⟩
  have he : ∀ {P Q}, e P Q → classHull e P = classHull e Q := by
    intro P Q hpq
    ext x
    exact ⟨fun ⟨K,hk,hx⟩ => ⟨K,trans (symm hpq) hk,hx⟩,
           fun ⟨K,hk,hx⟩ => ⟨K,trans hpq hk,hx⟩⟩
  have h1 : classHull e V ⊆ classHull e U := by
    have hh := classHull_mono e join hv
    rwa [← he (largest U)] at hh
  have h2 : classHull e U ⊆ classHull e V := by
    have hh := classHull_mono e join hu
    rwa [← he (largest V)] at hh
  have hEq := Subset.antisymm h2 h1
  have hU := largest U
  rw [hEq] at hU
  exact trans hU (symm (largest V))

theorem class_uniform_iff (e : Set X → Set X → Prop) (menu : X → Set W)
    (S : Set X) :
    (∃ w, ∀ T, e S T → w ∈ common menu T) ↔ possible menu (classHull e S) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    rintro x ⟨T,hT,hx⟩
    exact hw T hT x hx
  · rintro ⟨w,hw⟩
    refine ⟨w,fun T hT x hx => hw x ⟨T,hT,hx⟩⟩

def eraseKey (x : X) (S : Set X) : Set X := S \ {x}

theorem erase_preserves_finite (x : X) (S : Set X) :
    (eraseKey x S).Finite ↔ S.Finite := by
  constructor
  · intro h
    apply (h.union (finite_singleton x)).subset
    intro y hy
    by_cases he : y = x
    · exact Or.inr he
    · exact Or.inl ⟨hy,he⟩
  · exact fun h => h.subset diff_subset

theorem erase_iUnion {ι : Type*} (x : X) (S : ι → Set X) :
    eraseKey x (⋃ i, S i) = ⋃ i, eraseKey x (S i) := by
  ext y
  simp only [eraseKey, mem_diff, mem_iUnion]
  aesop

theorem no_finite_complete_merge
    (e : Set ℕ → Set ℕ → Prop)
    (hfin : ∀ S T, e S T → (S.Finite ↔ T.Finite))
    (hjoin : ∀ S T : ℕ → Set ℕ, (∀ i, e (S i) (T i)) →
      e (⋃ i, S i) (⋃ i, T i))
    (hall : ∀ i : ℕ, e ∅ {i}) : False := by
  have h := hjoin (fun _ => ∅) (fun i => {i}) hall
  have h1 : (⋃ _ : ℕ, (∅ : Set ℕ)) = ∅ := by simp
  have h2 : (⋃ i : ℕ, ({i}:Set ℕ)) = univ := by
    ext x
    simp
  rw [h1,h2] at h
  exact infinite_univ ((hfin _ _ h).mp finite_empty)


theorem predecessor_forced_closed (R : X → Set Y)
    (F : Set (Set X)) (G : Set (Set Y))
    (cong : ∀ S T, same F S T → same G (imageRel R S) (imageRel R T))
    {U : Set Y} (hU : hull G U = U) :
    hull F (allPre R U) = allPre R U := by
  apply Subset.antisymm _ (subset_hull F _)
  apply (image_subset_iff R _ U).mp
  have hR : imageRel R (allPre R U) ⊆ U :=
    (image_subset_iff R _ U).mpr (Subset.refl _)
  have hH := (same_iff_hull G _ _).mp
    (cong (allPre R U) (hull F (allPre R U)) (same_hull F _))
  have hh := hull_mono G hR
  rw [hU,hH] at hh
  exact (subset_hull G _).trans hh

inductive Derived (base : Set (Set X)) (ops : Set (X → Set X)) : Set X → Prop
  | start {U} : U ∈ base → Derived base ops U
  | step {R U} : R ∈ ops → Derived base ops U → Derived base ops (allPre R U)

def tests (base : Set (Set X)) (ops : Set (X → Set X)) : Set (Set X) :=
  {U | Derived base ops U}

theorem derived_conservation (base : Set (Set X)) (ops : Set (X → Set X))
    {R : X → Set X} (hR : R ∈ ops) {S T : Set X}
    (h : same (tests base ops) S T) :
    same (tests base ops) (imageRel R S) (imageRel R T) := by
  exact pinned_conservation R _ _ (fun U hU => Derived.step hR hU) S T h

theorem derived_necessity (base : Set (Set X)) (ops : Set (X → Set X))
    (e : Set X → Set X → Prop)
    (obs : ∀ U ∈ base, ∀ S T, e S T → (S ⊆ U ↔ T ⊆ U))
    (ctx : ∀ R ∈ ops, ∀ S T, e S T → e (imageRel R S) (imageRel R T))
    (S T : Set X) (h : e S T) : same (tests base ops) S T := by
  intro U hU
  have hgeneral : ∀ P, Derived base ops P → ∀ S T, e S T → (S ⊆ P ↔ T ⊆ P) := by
    intro P hP
    induction hP with
    | start hbase => exact obs _ hbase
    | step hR _ ih =>
        intro S' T' hST
        rw [← image_subset_iff, ← image_subset_iff]
        exact ih _ _ (ctx _ hR S' T' hST)
  exact hgeneral U hU S T h

theorem forced_from_padding (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    (e : Set X → Set X → Prop)
    (pad : ∀ S T, e S T → ∀ U, e (S ∪ U) (T ∪ U))
    (pres : ∀ S T, e S T → (ok S ↔ ok T))
    {M S T : Set X} (hM : maximal ok M) (hST : e S T) :
    S ⊆ M ↔ T ⊆ M := by
  rw [← maximal_pad ok down hM S, ← maximal_pad ok down hM T]
  exact pres _ _ (pad S T hST M)

theorem forced_from_finite_padding (ok : Set X → Prop)
    (down : ∀ {S T}, S ⊆ T → ok T → ok S)
    (finiteBad : ∀ S, ¬ ok S → ∃ U : Set X, U.Finite ∧ U ⊆ S ∧ ¬ ok U)
    (e : Set X → Set X → Prop)
    (pad : ∀ S T, e S T → ∀ U, U.Finite → e (S ∪ U) (T ∪ U))
    (pres : ∀ S T, e S T → (ok S ↔ ok T))
    {M S T : Set X} (hM : maximal ok M) (hST : e S T) :
    S ⊆ M ↔ T ⊆ M := by
  classical
  constructor
  · intro hs
    by_contra ht
    obtain ⟨U,hUf,_,hUS,hUT⟩ := finite_pad_separation ok down finiteBad hM hs ht
    exact hUT ((pres _ _ (pad S T hST U hUf)).mp hUS)
  · intro ht
    by_contra hs
    obtain ⟨U,hUf,_,hUT,hUS⟩ := finite_pad_separation ok down finiteBad hM ht hs
    exact hUS ((pres _ _ (pad S T hST U hUf)).mpr hUT)

theorem exact_rank_obstruction_abstract (q : X → Z) (menu : X → Set W) :
    (∀ z, (q ⁻¹' {z}).Nonempty → possible menu (q ⁻¹' {z})) ↔
      ∀ S : Set X, S.Nonempty → ¬ possible menu S → ¬ ∃ z, S ⊆ q ⁻¹' {z} := by
  constructor
  · intro h S hne hbad
    rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := hne
    exact hbad (possible_down menu hz (h z ⟨x,hz hx⟩))
  · intro h z hz
    by_contra hn
    exact h _ hz hn ⟨z,Subset.refl _⟩


noncomputable def mergeRule (S T U : Set X) : Set X := by
  classical
  exact if S ⊆ U ∨ T ⊆ U then U ∪ S ∪ T else U

theorem mergeRule_ext (S T U : Set X) : U ⊆ mergeRule S T U := by
  classical
  unfold mergeRule
  split
  · exact subset_union_left.trans subset_union_left
  · exact Subset.refl _

theorem mergeRule_mono (S T : Set X) {U V : Set X} (h : U ⊆ V) :
    mergeRule S T U ⊆ mergeRule S T V := by
  classical
  by_cases hu : S ⊆ U ∨ T ⊆ U
  · have hv : S ⊆ V ∨ T ⊆ V := hu.elim (fun a => Or.inl (a.trans h)) (fun a => Or.inr (a.trans h))
    simp only [mergeRule,if_pos hu,if_pos hv]
    exact union_subset_union (union_subset_union h (Subset.refl S)) (Subset.refl T)
  · rw [mergeRule,if_neg hu]
    exact h.trans (mergeRule_ext S T V)

theorem mergeRule_idem (S T U : Set X) :
    mergeRule S T (mergeRule S T U) = mergeRule S T U := by
  classical
  by_cases h : S ⊆ U ∨ T ⊆ U
  · simp only [mergeRule,if_pos h]
    have hs : S ⊆ U ∪ S ∪ T := subset_union_right.trans subset_union_left
    have ht : T ⊆ U ∪ S ∪ T := subset_union_right
    rw [if_pos (Or.inl hs : S ⊆ U ∪ S ∪ T ∨ T ⊆ U ∪ S ∪ T),
        union_eq_left.mpr hs,union_eq_left.mpr ht]
  · simp only [mergeRule,if_neg h]

theorem mergeRule_merges (S T : Set X) : mergeRule S T S = mergeRule S T T := by
  classical
  rw [mergeRule,if_pos (Or.inl (Subset.refl S) : S ⊆ S ∨ T ⊆ S),
      mergeRule,if_pos (Or.inr (Subset.refl T) : S ⊆ T ∨ T ⊆ T)]
  ext x
  simp only [mem_union]
  tauto

theorem mergeRule_ordinary_safe (e : Set X → Set X → Prop)
    (refl : ∀ U, e U U) (symm : ∀ {S T}, e S T → e T S)
    (join : ∀ {S T}, e S T → ∀ U, e (S ∪ U) (T ∪ U))
    {S T : Set X} (h : e S T) (U : Set X) : e U (mergeRule S T U) := by
  classical
  unfold mergeRule
  split
  · rename_i hsub
    rcases hsub with hS | hT
    · have h' := join h U
      rw [union_eq_right.mpr hS] at h'
      rw [union_eq_left.mpr hS,union_comm U T]
      exact h'
    · have h' := join (symm h) U
      rw [union_eq_right.mpr hT] at h'
      rw [union_eq_left.mpr (hT.trans subset_union_left), union_comm U S]
      exact h'
  · exact refl U

section Product

variable {ι : Type*} {V : ι → Type*}

def tupleImage (R : ((i : ι) → V i) → Set Y) (S : (i : ι) → Set (V i)) : Set Y :=
  {y | ∃ v : (i : ι) → V i, (∀ i, v i ∈ S i) ∧ y ∈ R v}

theorem tuple_all_iff (R : ((i : ι) → V i) → Set Y)
    (S : (i : ι) → Set (V i)) (U : Set Y) :
    tupleImage R S ⊆ U ↔ ∀ v, (∀ i, v i ∈ S i) → R v ⊆ U := by
  constructor
  · intro h v hv y hy
    exact h ⟨v,hv,hy⟩
  · rintro h y ⟨v,hv,hy⟩
    exact h v hv hy

theorem joint_common_iff (R : ((i : ι) → V i) → Set Y)
    (S : (i : ι) → Set (V i)) (menu : Y → Set W) :
    possible menu (tupleImage R S) ↔
      ∃ w, ∀ v, (∀ i, v i ∈ S i) → R v ⊆ support menu w := by
  rw [possible_iff_support]
  exact exists_congr (fun w => tuple_all_iff R S (support menu w))

variable {L : ι → Type*}

def avoidProduct (tag : (i : ι) → V i → Option (L i))
    (v : (i : ι) → V i) : Set ((i : ι) → L i) :=
  {w | ∃ i, tag i (v i) ≠ some (w i)}

def productSet (S : (i : ι) → Set (V i)) : Set ((i : ι) → V i) :=
  {v | ∀ i, v i ∈ S i}

theorem product_common_mark (tag : (i : ι) → V i → Option (L i))
    (S : (i : ι) → Set (V i)) (w : (i : ι) → L i) :
    w ∈ common (avoidProduct tag) (productSet S) ↔
      ∃ i, ∀ x ∈ S i, tag i x ≠ some (w i) := by
  classical
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    choose v hv ht using hn
    obtain ⟨i,hi⟩ := h v hv
    exact hi (ht i)
  · rintro ⟨i,hi⟩ v hv
    exact ⟨i,hi (v i) (hv i)⟩

theorem product_choice_exact [∀ i, Nonempty (L i)]
    (tag : (i : ι) → V i → Option (L i)) (S : (i : ι) → Set (V i)) :
    possible (avoidProduct tag) (productSet S) ↔
      ∃ (i : ι) (l : L i), ∀ x ∈ S i, tag i x ≠ some l := by
  classical
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨i,hi⟩ := (product_common_mark tag S w).mp hw
    exact ⟨i,w i,hi⟩
  · rintro ⟨i,l,hi⟩
    let w0 : (i : ι) → L i := fun j => Classical.choice (inferInstance : Nonempty (L j))
    let w := Function.update w0 i l
    refine ⟨w,(product_common_mark tag S w).mpr ⟨i,?_⟩⟩
    intro x hx
    simpa [w] using hi x hx

end Product

end SharedGrade
