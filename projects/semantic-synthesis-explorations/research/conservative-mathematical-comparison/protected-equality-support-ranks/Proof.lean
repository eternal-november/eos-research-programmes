import Mathlib
set_option autoImplicit false

namespace ProtectedSupport
universe u

structure Closure (A : Type u) where
  run : Set A → Set A
  ext : ∀ S, S ⊆ run S
  mono : ∀ {S T}, S ⊆ T → run S ⊆ run T
  idem : ∀ S, run (run S) = run S

variable {A : Type u} (C : Closure A)

def Closed (S : Set A) : Prop := C.run S = S

def Bounded (small : Set A → Prop) : Prop :=
  ∀ S : Set A, ∀ a ∈ C.run S, ∃ T : Set A,
    T ⊆ S ∧ small T ∧ a ∈ C.run T

theorem run_closed (S : Set A) : Closed C (C.run S) := by
  exact C.idem S

theorem least_closed {S T : Set A} (h : S ⊆ T) (ht : Closed C T) :
    C.run S ⊆ T := by
  rw [← ht]
  exact C.mono h

theorem closed_intersection (M : Set (Set A))
    (hM : ∀ S ∈ M, Closed C S) : Closed C (⋂₀ M) := by
  apply Set.Subset.antisymm _ (C.ext _)
  intro a ha
  apply Set.mem_sInter.mpr
  intro S hs
  exact least_closed C (Set.sInter_subset_of_mem hs) (hM S hs) ha

theorem bounded_iff_small_union (small : Set A → Prop) :
    Bounded C small ↔ ∀ S,
      C.run S = ⋃₀ {U | ∃ T : Set A, T ⊆ S ∧ small T ∧ U = C.run T} := by
  constructor
  · intro h S
    apply Set.Subset.antisymm
    · intro a ha
      obtain ⟨T,hT,hs,haT⟩ := h S a ha
      exact Set.mem_sUnion.mpr ⟨C.run T,⟨T,hT,hs,rfl⟩,haT⟩
    · intro a ha
      obtain ⟨U,⟨T,hT,_,rfl⟩,haT⟩ := Set.mem_sUnion.mp ha
      exact C.mono hT haT
  · intro h S a ha
    rw [h S] at ha
    obtain ⟨U,⟨T,hT,hs,rfl⟩,haT⟩ := Set.mem_sUnion.mp ha
    exact ⟨T,hT,hs,haT⟩

def Feasible (K S : Set A) : Prop :=
  ∃ L, Closed C L ∧ S ⊆ L ∧ L ⊆ K

theorem feasible_iff_closure (K S : Set A) :
    Feasible C K S ↔ C.run S ⊆ K := by
  constructor
  · rintro ⟨L,hL,hs,hk⟩
    exact (least_closed C hs hL).trans hk
  · intro h
    exact ⟨C.run S,run_closed C S,C.ext S,h⟩

theorem feasible_down {K S T : Set A} (h : T ⊆ S)
    (hs : Feasible C K S) : Feasible C K T := by
  rw [feasible_iff_closure] at hs ⊢
  exact (C.mono h).trans hs

theorem feasible_small_iff (small : Set A → Prop)
    (hb : Bounded C small) (K S : Set A) :
    Feasible C K S ↔ ∀ T ⊆ S, small T → Feasible C K T := by
  constructor
  · intro h T ht _
    exact feasible_down C ht h
  · intro h
    apply (feasible_iff_closure C K S).mpr
    intro a ha
    obtain ⟨T,hT,hs,haT⟩ := hb S a ha
    exact (feasible_iff_closure C K T).mp (h T hT hs) haT

theorem exact_protected_obstruction (small : Set A → Prop)
    (hb : Bounded C small) (K S : Set A) :
    ¬ Feasible C K S ↔ ∃ T ⊆ S, small T ∧
      ∃ a ∈ C.run T, a ∉ K := by
  classical
  constructor
  · intro h
    have hn : ¬ C.run S ⊆ K := fun he => h ((feasible_iff_closure C K S).mpr he)
    obtain ⟨a,ha,hnK⟩ := Set.not_subset.mp hn
    obtain ⟨T,hT,hs,hTa⟩ := hb S a ha
    exact ⟨T,hT,hs,a,hTa,hnK⟩
  · rintro ⟨T,hT,_,a,ha,hK⟩ hf
    exact hK ((feasible_iff_closure C K S).mp hf (C.mono hT ha))

def SignedFeasible (S N : Set A) : Prop :=
  ∃ L, Closed C L ∧ S ⊆ L ∧ Disjoint L N

theorem signed_iff (S N : Set A) :
    SignedFeasible C S N ↔ Disjoint (C.run S) N := by
  constructor
  · rintro ⟨L,hL,hs,hd⟩
    exact Disjoint.mono_left (least_closed C hs hL) hd
  · intro h
    exact ⟨C.run S,run_closed C S,C.ext S,h⟩

theorem signed_obstruction_small (small : Set A → Prop)
    (hb : Bounded C small) (S N : Set A) :
    ¬ SignedFeasible C S N ↔
    ∃ T ⊆ S, small T ∧ ∃ a ∈ N, a ∈ C.run T := by
  classical
  rw [signed_iff]
  constructor
  · intro h
    rw [Set.disjoint_left] at h
    push_neg at h
    obtain ⟨a,ha,hn⟩ := h
    obtain ⟨T,hT,hs,hTa⟩ := hb S a ha
    exact ⟨T,hT,hs,a,hn,hTa⟩
  · rintro ⟨T,hT,_,a,hn,ha⟩ h
    exact Set.disjoint_left.mp h (C.mono hT ha) hn

def Absorbs (small : Set A → Prop) (M : Set (Set A)) : Prop :=
  ∀ T : Set A, small T → T ⊆ ⋃₀ M → ∃ U ∈ M, T ⊆ U

theorem bounded_closed_union (small : Set A → Prop)
    (hb : Bounded C small) (M : Set (Set A))
    (hm : ∀ U ∈ M, Closed C U) (ha : Absorbs small M) :
    Closed C (⋃₀ M) := by
  apply Set.Subset.antisymm _ (C.ext _)
  intro a h
  obtain ⟨T,hT,hs,hTa⟩ := hb (⋃₀ M) a h
  obtain ⟨U,hU,hTU⟩ := ha T hs hT
  exact Set.mem_sUnion.mpr ⟨U,hU,least_closed C hTU (hm U hU) hTa⟩

theorem bounded_from_small_family_union (small : Set A → Prop)
    (hpoint : ∀ a, small ({a} : Set A))
    (hun : ∀ M : Set (Set A), (∀ U ∈ M, Closed C U) →
      Absorbs small M → Closed C (⋃₀ M))
    (habs : ∀ S : Set A, Absorbs small
      {U | ∃ T : Set A, T ⊆ S ∧ small T ∧ U = C.run T}) :
    Bounded C small := by
  intro S a ha
  let M : Set (Set A) := {U | ∃ T : Set A, T ⊆ S ∧ small T ∧ U = C.run T}
  have hm : ∀ U ∈ M, Closed C U := by
    rintro U ⟨T,_,_,rfl⟩
    exact run_closed C T
  have hclosed := hun M hm (habs S)
  have hSub : S ⊆ ⋃₀ M := by
    intro x hx
    exact Set.mem_sUnion.mpr ⟨C.run {x},
      ⟨{x},Set.singleton_subset_iff.mpr hx,hpoint x,rfl⟩,
      C.ext {x} (by simp)⟩
  have hmem := least_closed C hSub hclosed ha
  obtain ⟨U,⟨T,hT,hs,rfl⟩,haT⟩ := Set.mem_sUnion.mp hmem
  exact ⟨T,hT,hs,haT⟩

def Legal (K seed L : Set A) : Prop :=
  Closed C L ∧ seed ⊆ L ∧ L ⊆ K

def Possible (K seed : Set A) : Set A :=
  {a | ∃ L, Legal C K seed L ∧ a ∈ L}

theorem legal_possible (K seed : Set A) {L : Set A}
    (hL : Legal C K seed L) : L ⊆ Possible C K seed := by
  exact fun _ ha => ⟨L,hL,ha⟩

theorem possible_allowed (K seed : Set A) :
    Possible C K seed ⊆ K := by
  rintro a ⟨L,hL,ha⟩
  exact hL.2.2 ha

theorem possible_contains_seed (K seed : Set A)
    (h : ∃ L, Legal C K seed L) :
    seed ⊆ Possible C K seed := by
  obtain ⟨L,hL⟩ := h
  exact hL.2.1.trans (legal_possible C K seed hL)

theorem legal_union (small : Set A → Prop)
    (hb : Bounded C small) (K seed : Set A) (M : Set (Set A))
    (hn : M.Nonempty) (hm : ∀ L ∈ M, Legal C K seed L)
    (ha : Absorbs small M) : Legal C K seed (⋃₀ M) := by
  refine ⟨bounded_closed_union C small hb M (fun U hu => (hm U hu).1) ha,?_,?_⟩
  · obtain ⟨L,hL⟩ := hn
    intro a hs
    exact Set.mem_sUnion.mpr ⟨L,hL,(hm L hL).2.1 hs⟩
  · intro a ha
    obtain ⟨L,hL,haL⟩ := Set.mem_sUnion.mp ha
    exact (hm L hL).2.2 haL

theorem greatest_iff_possible_closure (K seed : Set A)
    (hne : ∃ L, Legal C K seed L) :
    (∃ L, Legal C K seed L ∧ ∀ M, Legal C K seed M → M ⊆ L) ↔
      C.run (Possible C K seed) ⊆ K := by
  constructor
  · rintro ⟨L,hL,hg⟩
    have h : Possible C K seed ⊆ L := by
      rintro a ⟨M,hM,ha⟩
      exact hg M hM ha
    exact (least_closed C h hL.1).trans hL.2.2
  · intro h
    refine ⟨C.run (Possible C K seed),⟨run_closed C _,?_,h⟩,?_⟩
    · exact (possible_contains_seed C K seed hne).trans (C.ext _)
    · intro M hM
      exact (legal_possible C K seed hM).trans (C.ext _)

theorem no_greatest_small_obstruction (small : Set A → Prop)
    (hb : Bounded C small) (K seed : Set A)
    (hne : ∃ L, Legal C K seed L)
    (h : ¬ ∃ L, Legal C K seed L ∧ ∀ M, Legal C K seed M → M ⊆ L) :
    ∃ T : Set A, small T ∧ (∀ a ∈ T, ∃ L, Legal C K seed L ∧ a ∈ L) ∧
      ∀ L, Legal C K seed L → ¬ T ⊆ L := by
  have hd : ¬ Feasible C K (Possible C K seed) := by
    rw [feasible_iff_closure]
    exact fun h' => h ((greatest_iff_possible_closure C K seed hne).mpr h')
  obtain ⟨T,hT,hs,a,ha,hn⟩ := (exact_protected_obstruction C small hb K _).mp hd
  refine ⟨T,hs,fun b hb => hT hb,?_⟩
  intro L hL hsub
  exact hn (hL.2.2 (least_closed C hsub hL.1 ha))

theorem greatest_iff_small_compatibility (small : Set A → Prop)
    (hb : Bounded C small) (K seed : Set A)
    (hne : ∃ L, Legal C K seed L) :
    (∃ L, Legal C K seed L ∧ ∀ M, Legal C K seed M → M ⊆ L) ↔
      ∀ T ⊆ Possible C K seed, small T →
       ∃ L, Legal C K seed L ∧ T ⊆ L := by
  constructor
  · rintro ⟨L,hL,hg⟩ T hT _
    refine ⟨L,hL,?_⟩
    intro a ha
    obtain ⟨M,hM,haM⟩ := hT ha
    exact hg M hM haM
  · intro h
    apply (greatest_iff_possible_closure C K seed hne).mpr
    intro a ha
    obtain ⟨T,hT,hs,haT⟩ := hb _ a ha
    obtain ⟨L,hL,hTL⟩ := h T hT hs
    exact hL.2.2 (least_closed C hTL hL.1 haT)

section OneGuard

variable (G : Set A) (b : A)

noncomputable def guardRun (S : Set A) : Set A :=
  S ∪ {x | G ⊆ S ∧ x = b}

noncomputable def guardClosure : Closure A where
  run := guardRun G b
  ext := by intro S; exact Set.subset_union_left
  mono := by
    intro S T h a ha
    rcases ha with hs | ⟨hg,e⟩
    · exact Or.inl (h hs)
    · exact Or.inr ⟨hg.trans h,e⟩
  idem := by
    intro S
    apply Set.Subset.antisymm _ Set.subset_union_left
    intro a ha
    rcases ha with hs | ⟨hg,e⟩
    · exact hs
    · subst a
      classical
      by_cases h : G ⊆ S
      · exact Or.inr ⟨h,rfl⟩
      · exact False.elim (h (by
          intro x hx
          rcases hg hx with hs | ⟨hg',_⟩
          · exact hs
          · exact False.elim (h hg')))

theorem guard_b_forced_iff (S : Set A) (hb : b ∉ S) :
    b ∈ (guardClosure G b).run S ↔ G ⊆ S := by
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact False.elim (hb h)
    · exact h
  · intro h
    exact Or.inr ⟨h,rfl⟩

theorem guard_exact_bound (small : Set A → Prop)
    (hpoint : ∀ a, small ({a} : Set A))
    (hdown : ∀ S T, T ⊆ S → small S → small T)
    (hb : b ∉ G) :
    Bounded (guardClosure G b) small ↔ small G := by
  constructor
  · intro h
    obtain ⟨T,hT,hs,ht⟩ := h G b ((guard_b_forced_iff G b G hb).mpr Set.Subset.rfl)
    have hbT : b ∉ T := fun hbt => hb (hT hbt)
    have hGT := (guard_b_forced_iff G b T hbT).mp ht
    exact hdown T G hGT hs
  · intro h S a ha
    rcases ha with hS | ⟨hG,e⟩
    · exact ⟨{a},Set.singleton_subset_iff.mpr hS,hpoint a,Or.inl (by simp)⟩
    · subst a
      exact ⟨G,hG,h,Or.inr ⟨Set.Subset.rfl,rfl⟩⟩

end OneGuard

section TestArity

variable (X : Type u)

noncomputable def twoCopies (S : Set X) (x : X) (tag : Bool) : X × Bool :=
  open Classical in (x, if x ∈ S then false else tag)

theorem twoCopies_equal_iff (S : Set X) (x : X) :
    twoCopies X S x false = twoCopies X S x true ↔ x ∈ S := by
  classical
  unfold twoCopies
  by_cases hx : x ∈ S <;> simp [hx]

theorem full_pair_equality_iff (S : Set X) :
    (fun x => twoCopies X S x false) =
      (fun x => twoCopies X S x true) ↔ S = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    exact (twoCopies_equal_iff X S x).mp (congrFun h x)
  · intro h
    funext x
    exact (twoCopies_equal_iff X S x).mpr (by simp [h])

theorem protected_domain_exact_rank (small : Set X → Prop) :
    (∃ S, small S ∧ (fun x => twoCopies X S x false) =
      (fun x => twoCopies X S x true)) ↔ small Set.univ := by
  constructor
  · rintro ⟨S,hs,h⟩
    rwa [(full_pair_equality_iff X S).mp h] at hs
  · intro h
    exact ⟨Set.univ,h,(full_pair_equality_iff X Set.univ).mpr rfl⟩

end TestArity

section NoMaximal

def infiniteRun (S : Set (Option ℕ)) : Set (Option ℕ) :=
  S ∪ {x | S.Infinite ∧ x = none}

theorem infiniteRun_finite {S : Set (Option ℕ)} (h : S.Finite) :
    infiniteRun S = S := by
  apply Set.Subset.antisymm _ Set.subset_union_left
  rintro x (hx | ⟨hi,_⟩)
  · exact hx
  · exact False.elim (h.not_infinite hi)

theorem infiniteRun_infinite {S : Set (Option ℕ)} (h : S.Infinite) :
    infiniteRun S = insert none S := by
  ext x
  change x ∈ S ∨ (S.Infinite ∧ x = none) ↔ x ∈ insert none S
  simp only [h,true_and,Set.mem_insert_iff]
  exact or_comm

def infiniteClosure : Closure (Option ℕ) where
  run := infiniteRun
  ext := by intro S; exact Set.subset_union_left
  mono := by
    intro S T h x hx
    rcases hx with hx | ⟨hi,e⟩
    · exact Or.inl (h hx)
    · exact Or.inr ⟨hi.mono h,e⟩
  idem := by
    intro S
    by_cases h : S.Infinite
    · have h' : (insert none S).Infinite := h.mono (Set.subset_insert none S)
      rw [infiniteRun_infinite h,infiniteRun_infinite h']
      simp
    · have hf : S.Finite := by simpa using h
      rw [infiniteRun_finite hf,infiniteRun_finite hf]

def keepNone : Set (Option ℕ) := {none}ᶜ

theorem legal_infinite_guard_characterization (L : Set (Option ℕ)) :
    Legal infiniteClosure keepNone ∅ L ↔ L.Finite ∧ none ∉ L := by
  constructor
  · rintro ⟨hclosed,_,hK⟩
    have hn : none ∉ L := fun hm => (hK hm) (by simp)
    refine ⟨?_,hn⟩
    by_contra hf
    have hi : L.Infinite := hf
    exact hn (hclosed ▸ (show none ∈ infiniteRun L from Or.inr ⟨hi,rfl⟩))
  · rintro ⟨hf,hn⟩
    refine ⟨infiniteRun_finite hf,by simp,?_⟩
    intro x hx hxe
    exact hn ((Set.mem_singleton_iff.mp hxe) ▸ hx)

theorem no_maximal_legal_infinite_guard (L : Set (Option ℕ))
    (h : Legal infiniteClosure keepNone ∅ L) :
    ∃ M, Legal infiniteClosure keepNone ∅ M ∧ L ⊂ M := by
  obtain ⟨hL,hn⟩ := (legal_infinite_guard_characterization L).mp h
  have hi : (Set.range (some : ℕ → Option ℕ)).Infinite :=
    Set.infinite_range_of_injective (Option.some_injective ℕ)
  have hno : ¬ Set.range (some : ℕ → Option ℕ) ⊆ L := fun hh => hL.not_infinite (hi.mono hh)
  obtain ⟨a,⟨n,rfl⟩,ha⟩ := Set.not_subset.mp hno
  refine ⟨insert (some n) L,?_,?_⟩
  · apply (legal_infinite_guard_characterization _).mpr
    exact ⟨hL.insert _,by simpa using hn⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_insert _ _,?_⟩
    intro e
    apply ha
    rw [e]
    exact Set.mem_insert _ _

theorem finite_requests_keep_none (S : Set (Option ℕ)) (hf : S.Finite)
    (hs : S ⊆ keepNone) : Feasible infiniteClosure keepNone S := by
  apply (feasible_iff_closure _ _ _).mpr
  change infiniteRun S ⊆ keepNone
  rwa [infiniteRun_finite hf]

theorem all_requests_conflict :
    ¬ Feasible infiniteClosure keepNone keepNone := by
  rw [feasible_iff_closure]
  intro h
  have hi : keepNone.Infinite :=
    (Set.infinite_range_of_injective (Option.some_injective ℕ)).mono (by
      rintro x ⟨n,rfl⟩
      simp [keepNone])
  have hx : none ∈ infiniteRun keepNone := Or.inr ⟨hi,rfl⟩
  exact (h hx) (by simp)

theorem finite_bound_fails_for_infinite_guard :
    ¬ Bounded infiniteClosure (fun S : Set (Option ℕ) => S.Finite) := by
  intro h
  apply all_requests_conflict
  apply (feasible_small_iff infiniteClosure _ h keepNone keepNone).mpr
  intro T hT hf
  exact finite_requests_keep_none T hf hT

end NoMaximal

section QueryRank

def QuerySupported (small : Set A → Prop) (R : Set A) : Prop :=
  ∀ S : Set A, R ⊆ C.run S →
    ∃ T ⊆ S, small T ∧ R ⊆ C.run T

theorem query_rank_necessity (small : Set A → Prop) (R : Set A)
    (h : QuerySupported C small R) :
    ∃ T ⊆ R, small T ∧ C.run T = C.run R := by
  obtain ⟨T,hT,hs,hRT⟩ := h R (C.ext R)
  refine ⟨T,hT,hs,Set.Subset.antisymm (C.mono hT) ?_⟩
  exact least_closed C hRT (run_closed C T)

theorem query_rank_sufficiency (small : Set A → Prop) (R : Set A)
    (hb : Bounded C small)
    (hUnion : ∀ (U : Set A) (F : ∀ x : A, x ∈ U → Set A),
      small U → (∀ x hx, small (F x hx)) →
      small (⋃ x : A, ⋃ hx : x ∈ U, F x hx))
    (h : ∃ T ⊆ R, small T ∧ C.run T = C.run R) :
    QuerySupported C small R := by
  classical
  obtain ⟨U,hUR,hUs,heq⟩ := h
  intro S hRS
  have hChoice : ∀ x ∈ U, ∃ T : Set A,
       T ⊆ S ∧ small T ∧ x ∈ C.run T := by
    intro x hx
    exact hb S x (hRS (hUR hx))
  choose F hFS hFs hFx using hChoice
  let T : Set A := ⋃ x : A, ⋃ hx : x ∈ U, F x hx
  have hTs : small T := hUnion U F hUs hFs
  have hTS : T ⊆ S := by
    intro a ha
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp ha
    obtain ⟨hxU,haF⟩ := Set.mem_iUnion.mp hx
    exact hFS x hxU haF
  refine ⟨T,hTS,hTs,?_⟩
  have hUC : U ⊆ C.run T := by
    intro x hx
    apply C.mono _ (hFx x hx)
    intro a ha
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,ha⟩⟩
  calc
    R ⊆ C.run R := C.ext R
    _ = C.run U := heq.symm
    _ ⊆ C.run T := least_closed C hUC (run_closed C T)

theorem query_rank_iff (small : Set A → Prop) (R : Set A)
    (hb : Bounded C small)
    (hUnion : ∀ (U : Set A) (F : ∀ x : A, x ∈ U → Set A),
      small U → (∀ x hx, small (F x hx)) →
      small (⋃ x : A, ⋃ hx : x ∈ U, F x hx)) :
    QuerySupported C small R ↔
      ∃ T ⊆ R, small T ∧ C.run T = C.run R := by
  exact ⟨query_rank_necessity C small R,query_rank_sufficiency C small R hb hUnion⟩

end QueryRank

end ProtectedSupport
