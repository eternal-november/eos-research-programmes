import Mathlib
namespace O8Principality
set_option linter.unusedSectionVars false

section Selection
variable {L : Type*} [DecidableEq L]

def Cylinder (W : Finset L) : Set (L → Bool) :=
  {p | ∀ a ∈ W, p a = true}

theorem cylinder_subset {W V : Finset L} (h : W ⊆ V) :
    Cylinder V ⊆ Cylinder W := fun _ hp _ ha => hp _ (h ha)

theorem cylinder_empty : Cylinder (∅ : Finset L) = Set.univ := by
  ext p
  simp [Cylinder]

theorem cylinder_union (W V : Finset L) :
    Cylinder (W ∪ V) = Cylinder W ∩ Cylinder V := by
  ext p
  simp only [Cylinder, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hW,hV⟩ a (ha|ha)
    · exact hW a ha
    · exact hV a ha

theorem cylinder_clopen (W : Finset L) : IsClopen (Cylinder W) := by
  have he : Cylinder W = ⋂ a : {a // a ∈ W}, {p : L → Bool | p a = true} := by
    ext p
    simp [Cylinder]
  rw [he]
  exact isClopen_iInter_of_finite
    (fun a => (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a.val))

def WitnessRegion (W : Set (Finset L)) : Set (L → Bool) :=
  ⋃ f ∈ W, Cylinder f

theorem witness_mem (W : Set (Finset L)) (p : L → Bool) :
    p ∈ WitnessRegion W ↔ ∃ f ∈ W, p ∈ Cylinder f := by simp [WitnessRegion]

theorem witness_monotone (W V : Set (Finset L)) (h : W ⊆ V) :
    WitnessRegion W ⊆ WitnessRegion V := by
  intro p hp
  obtain ⟨f,hf,hp⟩ := (witness_mem W p).mp hp
  exact (witness_mem V p).mpr ⟨f,h hf,hp⟩

theorem witness_open (W : Set (Finset L)) : IsOpen (WitnessRegion W) :=
  isOpen_biUnion (fun f _ => (cylinder_clopen f).isOpen)

theorem witness_closed_finite (W : Set (Finset L)) (h : W.Finite) :
    IsClosed (WitnessRegion W) :=
  h.isClosed_biUnion (fun f _ => (cylinder_clopen f).isClosed)

theorem witness_finite_relative_cover
    (C : Set (L → Bool)) (W : Set (Finset L)) (hC : IsCompact C)
    (hE : IsClosed (C ∩ WitnessRegion W)) :
    ∃ V ⊆ W, V.Finite ∧ C ∩ WitnessRegion W = C ∩ WitnessRegion V := by
  have hc : IsCompact (C ∩ WitnessRegion W) :=
    hC.of_isClosed_subset hE Set.inter_subset_left
  have hs : C ∩ WitnessRegion W ⊆ ⋃ i ∈ W, Cylinder i := Set.inter_subset_right
  obtain ⟨V,hV,hf,hcov⟩ :=
    hc.elim_finite_subcover_image (fun i _ => (cylinder_clopen i).isOpen) hs
  refine ⟨V,hV,hf,Set.Subset.antisymm ?_ ?_⟩
  · exact fun p hp => ⟨hp.1,hcov hp⟩
  · exact fun p hp => ⟨hp.1,witness_monotone V W hV hp.2⟩

def Avoid (H : Set (Finset L)) : Set (L → Bool) :=
  (WitnessRegion H)ᶜ

theorem avoid_closed (H : Set (Finset L)) : IsClosed (Avoid H) :=
  (witness_open H).isClosed_compl

theorem avoid_compact (H : Set (Finset L)) : IsCompact (Avoid H) :=
  (avoid_closed H).isCompact

theorem avoid_mem (H : Set (Finset L)) (p : L → Bool) :
    p ∈ Avoid H ↔ ∀ f ∈ H, p ∉ Cylinder f := by simp [Avoid,witness_mem]

def Quota (w : L → ℕ) (b : ℕ) : Set (L → Bool) :=
    {p | ∀ f : Finset L, p ∈ Cylinder f → (∑ a ∈ f, w a) ≤ b}

theorem quota_eq_avoid (w : L → ℕ) (b : ℕ) :
    Quota w b = Avoid {f | b < ∑ a ∈ f, w a} := by
  ext p
  rw [avoid_mem]
  simp only [Quota, Set.mem_setOf_eq]
  constructor
  · intro h f hf hp
    exact (not_lt_of_ge (h f hp)) hf
  · intro h f hf
    by_contra hn
    exact h f (Nat.lt_of_not_ge hn) hf

theorem quota_closed (w : L → ℕ) (b : ℕ) : IsClosed (Quota w b) := by
  rw [quota_eq_avoid]
  exact avoid_closed _

theorem quota_compact (w : L → ℕ) (b : ℕ) : IsCompact (Quota w b) :=
  (quota_closed w b).isCompact

variable {Q : Type*}

def ExactSpace (C : Set (L → Bool)) (W : Q → Set (Finset L)) : Set (L → Bool) :=
    C ∩ ⋂ q, WitnessRegion (W q)

theorem exact_space_closed (C : Set (L → Bool)) (W : Q → Set (Finset L))
    (hC : IsClosed C) (hW : ∀ q, (W q).Finite) : IsClosed (ExactSpace C W) :=
  hC.inter (isClosed_iInter (fun q => witness_closed_finite _ (hW q)))

theorem exact_space_compact (C : Set (L → Bool)) (W : Q → Set (Finset L))
    (hC : IsClosed C) (hW : ∀ q, (W q).Finite) : IsCompact (ExactSpace C W) :=
  (exact_space_closed C W hC hW).isCompact

end Selection

section Joint
variable {Y T : Type*}
variable (A : Set Y) (E : T → Set Y)

def Profile (p : Y) : Set T := {t | p ∈ E t}

def Real (S : Set T) : Prop :=
    ∃ p ∈ A, S ⊆ Profile E p

def Available : Set T := {t | (A ∩ E t).Nonempty}

def Principal (p : Y) : Prop :=
    p ∈ A ∧ ∀ q ∈ A, Profile E q ⊆ Profile E p

def Independent (S : Set T) : Prop :=
    ∀ F : Finset T, (↑F : Set T) ⊆ S → Real A E F

theorem real_mono {S U : Set T} (h : S ⊆ U) (hU : Real A E U) :
    Real A E S := by
  obtain ⟨p,hp,h⟩ := hU
  exact ⟨p,hp,Set.Subset.trans ‹S ⊆ U› h⟩

theorem real_empty (h : A.Nonempty) : Real A E ∅ := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp,Set.empty_subset _⟩

theorem profile_real {p : Y} (hp : p ∈ A) : Real A E (Profile E p) :=
  ⟨p,hp,fun _ h => h⟩

theorem real_available {S : Set T} (h : Real A E S) : S ⊆ Available A E := by
  obtain ⟨p,hp,hs⟩ := h
  exact fun t ht => ⟨p,hp,hs ht⟩

theorem available_single (t : T) :
    t ∈ Available A E ↔ Real A E {t} := by
  constructor
  · rintro ⟨p,hp,ht⟩
    exact ⟨p,hp,by simpa [Profile,Set.singleton_subset_iff] using ht⟩
  · rintro ⟨p,hp,ht⟩
    exact ⟨p,hp,ht (Set.mem_singleton t)⟩

theorem available_union_profiles :
    Available A E = {t | ∃ p ∈ A, t ∈ Profile E p} := by
  ext t
  rfl

theorem principal_iff_available (p : Y) :
    Principal A E p ↔ p ∈ A ∧ Available A E ⊆ Profile E p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    rintro t ⟨q,hq,ht⟩
    exact h q hq ht
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun q hq t ht => h ⟨q,hq,ht⟩⟩

theorem principal_profile_eq (p : Y) (h : Principal A E p) :
    Profile E p = Available A E :=
  Set.Subset.antisymm (real_available A E (profile_real A E h.1))
    ((principal_iff_available A E p).mp h).2

theorem principal_exists_iff :
    (∃ p, Principal A E p) ↔ Real A E (Available A E) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,(principal_iff_available A E p).mp hp⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,(principal_iff_available A E p).mpr ⟨hp,h⟩⟩

theorem real_independent {S : Set T} (h : Real A E S) : Independent A E S :=
  fun _ hF => real_mono A E hF h

theorem independent_mono {S U : Set T} (h : S ⊆ U) (hu : Independent A E U) :
    Independent A E S := fun F hF => hu F (Set.Subset.trans hF h)

def DirectedProfiles : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∃ r ∈ A, Profile E p ∪ Profile E q ⊆ Profile E r

theorem principal_directed (p : Y) (hp : Principal A E p) : DirectedProfiles A E := by
  intro q hq r hr
  exact ⟨p,hp.1,Set.union_subset (hp.2 q hq) (hp.2 r hr)⟩

theorem directed_finite (hA : A.Nonempty) (hD : DirectedProfiles A E)
    (F : Finset T) (hf : (↑F : Set T) ⊆ Available A E) : Real A E F := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using real_empty A E hA
  | insert t F ht ih =>
    have hf' : (↑F : Set T) ⊆ Available A E := fun x hx => hf (Finset.mem_insert_of_mem hx)
    obtain ⟨p,hp,hF⟩ := ih hf'
    obtain ⟨q,hq,hqt⟩ := hf (Finset.mem_insert_self t F)
    obtain ⟨r,hr,hrp⟩ := hD p hp q hq
    refine ⟨r,hr,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact hrp (Or.inr hqt)
    · exact hrp (Or.inl (hF h))

variable [TopologicalSpace Y]

theorem compact_independent_real (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    {S : Set T} (h : Independent A E S) : Real A E S := by
  classical
  have hF : ∀ F : Finset S, (A ∩ ⋂ i ∈ F, E i.val).Nonempty := by
    intro F
    let G : Finset T := F.image Subtype.val
    have hG : (↑G : Set T) ⊆ S := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact x.property
    obtain ⟨p,hp,ht⟩ := h G hG
    refine ⟨p,hp,?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi => ht (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  obtain ⟨p,hp,ht⟩ := hA.inter_iInter_nonempty (fun i : S => E i.val) (fun i => hE i.val) hF
  exact ⟨p,hp,fun t ht' => Set.mem_iInter.mp ht ⟨t,ht'⟩⟩

theorem compact_real_iff (hA : IsCompact A) (hE : ∀ t, IsClosed (E t)) (S : Set T) :
    Real A E S ↔ Independent A E S :=
  ⟨real_independent A E,compact_independent_real A E hA hE⟩

theorem principal_finite_criterion (hA : IsCompact A) (hE : ∀ t, IsClosed (E t)) :
    (∃ p, Principal A E p) ↔ Independent A E (Available A E) := by
  rw [principal_exists_iff,compact_real_iff A E hA hE]

theorem principal_directed_criterion (hA : IsCompact A) (hAn : A.Nonempty)
    (hE : ∀ t, IsClosed (E t)) :
    (∃ p, Principal A E p) ↔ DirectedProfiles A E := by
  constructor
  · rintro ⟨p,hp⟩
    exact principal_directed A E p hp
  · intro hD
    apply (principal_finite_criterion A E hA hE).mpr
    exact fun F hf => directed_finite A E hAn hD F hf

theorem finite_obstruction (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    {S : Set T} (h : ¬ Real A E S) :
    ∃ F : Finset T, (↑F : Set T) ⊆ S ∧ ¬ Real A E F := by
  classical
  by_contra hn
  apply h
  apply compact_independent_real A E hA hE
  intro F hF
  by_contra hbad
  exact hn ⟨F,hF,hbad⟩

theorem finite_in_chain (C : Set (Set T)) (hc : C.Nonempty)
    (hchain : IsChain (fun x y => x ⊆ y) C)
    (F : Finset T) (hF : (↑F : Set T) ⊆ ⋃₀ C) :
    ∃ S ∈ C, (↑F : Set T) ⊆ S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨S,hS⟩ := hc
    exact ⟨S,hS,by simp⟩
  | insert t F ht ih =>
    have hf' : (↑F : Set T) ⊆ ⋃₀ C := fun x hx => hF (Finset.mem_insert_of_mem hx)
    obtain ⟨S,hS,hs⟩ := ih hf'
    obtain ⟨U,hU,hu⟩ := Set.mem_sUnion.mp (hF (Finset.mem_insert_self t F))
    rcases hchain.total hS hU with h | h
    · refine ⟨U,hU,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hx|hx
      · simpa [hx] using hu
      · exact h (hs hx)
    · refine ⟨S,hS,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hx|hx
      · simpa [hx] using h hu
      · exact hs hx

theorem chain_union_real (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    (C : Set (Set T)) (hc : C.Nonempty)
    (hchain : IsChain (fun x y => x ⊆ y) C)
    (hC : ∀ S ∈ C, Real A E S) :
    Real A E (⋃₀ C) := by
  apply compact_independent_real A E hA hE
  intro F hF
  obtain ⟨S,hS,hs⟩ := finite_in_chain C hc hchain F hF
  exact real_mono A E hs (hC S hS)

def MaxProfile (S : Set T) : Prop :=
  Real A E S ∧ ∀ U : Set T, Real A E U → S ⊆ U → U ⊆ S

theorem maximal_real_extends (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    (S : Set T) (hS : Real A E S) :
    ∃ U, S ⊆ U ∧ MaxProfile A E U := by
  obtain ⟨U,hSU,hU⟩ := zorn_subset_nonempty {S | Real A E S}
    (fun C hc hchain hn => ⟨⋃₀ C,
      chain_union_real A E hA hE C hn hchain (fun S hS => hc hS),
      fun S hs t ht => Set.mem_sUnion.mpr ⟨S,hs,ht⟩⟩) S hS
  exact ⟨U,hSU,hU⟩

theorem max_profile_realized (S : Set T) (h : MaxProfile A E S) :
    ∃ p ∈ A, Profile E p = S := by
  obtain ⟨p,hp,hs⟩ := h.1
  exact ⟨p,hp,Set.Subset.antisymm (h.2 _ (profile_real A E hp) hs) hs⟩

theorem maximal_profiles_incomparable (S U : Set T)
    (hS : MaxProfile A E S) (hU : MaxProfile A E U) (h : S ⊆ U) : S = U :=
  Set.Subset.antisymm h (hS.2 U hU.1 h)

theorem max_dominates_if_principal (S : Set T) (hS : MaxProfile A E S)
    (p : Y) (hp : Principal A E p) : S = Profile E p := by
  obtain ⟨q,hq,hs⟩ := hS.1
  have h := hs.trans (hp.2 q hq)
  exact Set.Subset.antisymm h (hS.2 _ (profile_real A E hp.1) h)

def Cofinal (P : Set Y) : Prop :=
  P ⊆ A ∧ ∀ q ∈ A, ∃ p ∈ P, Profile E q ⊆ Profile E p

theorem cofinal_contains_max (P : Set Y) (hP : Cofinal A E P)
    (S : Set T) (hS : MaxProfile A E S) : ∃ p ∈ P, Profile E p = S := by
  obtain ⟨q,hq,rfl⟩ := max_profile_realized A E S hS
  obtain ⟨p,hp,hs⟩ := hP.2 q hq
  exact ⟨p,hp,Set.Subset.antisymm (hS.2 _ (profile_real A E (hP.1 hp)) hs) hs⟩

theorem maximal_representatives_cofinal (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    (P : Set Y) (hP : P ⊆ A)
    (hmax : ∀ S, MaxProfile A E S → ∃ p ∈ P, Profile E p = S) :
    Cofinal A E P := by
  refine ⟨hP,?_⟩
  intro q hq
  obtain ⟨S,hqS,hS⟩ := maximal_real_extends A E hA hE _ (profile_real A E hq)
  obtain ⟨p,hp,hps⟩ := hmax S hS
  exact ⟨p,hp,hps ▸ hqS⟩

variable {I : Type*}

def SelectiveCover (p : I → Y) : Prop :=
  (∀ i, p i ∈ A) ∧ ∀ t ∈ Available A E, ∃ i, t ∈ Profile E (p i)

def ColorValid (c : Available A E → I) : Prop :=
  ∀ i, Independent A E {t | ∃ ht : t ∈ Available A E, c ⟨t,ht⟩ = i}

theorem cover_colors (p : I → Y) (h : SelectiveCover A E p) :
    ∃ c : Available A E → I, ColorValid A E c := by
  classical
  have hc : ∀ t : Available A E, ∃ i, t.val ∈ Profile E (p i) :=
    fun t => h.2 t.val t.property
  choose c hc using hc
  refine ⟨c,fun i => real_independent A E ?_⟩
  refine ⟨p i,h.1 i,?_⟩
  rintro t ⟨ht,he⟩
  exact he ▸ hc ⟨t,ht⟩

theorem colors_cover (hA : IsCompact A) (hE : ∀ t, IsClosed (E t))
    (c : Available A E → I) (hc : ColorValid A E c) :
    ∃ p : I → Y, SelectiveCover A E p := by
  classical
  have h : ∀ i, ∃ p ∈ A, {t | ∃ ht : t ∈ Available A E, c ⟨t,ht⟩ = i} ⊆ Profile E p :=
    fun i => compact_independent_real A E hA hE (hc i)
  choose p hp hs using h
  exact ⟨p,hp,fun t ht => ⟨c ⟨t,ht⟩,hs _ ⟨ht,rfl⟩⟩⟩

theorem cover_of_cofinal (p : I → Y) (h : Cofinal A E (Set.range p)) :
    SelectiveCover A E p := by
  refine ⟨fun i => h.1 ⟨i,rfl⟩,?_⟩
  rintro t ⟨q,hq,ht⟩
  obtain ⟨r,⟨i,rfl⟩,hr⟩ := h.2 q hq
  exact ⟨i,hr ht⟩

end Joint

section SingleLaw
variable {R : Type*} [DecidableEq R]

def Supports (S U : Finset R) : Prop := ∃ r ∈ S, r ∈ U

theorem supports_singleton (S : Finset R) (r : R) :
    Supports S {r} ↔ r ∈ S := by simp [Supports]

theorem supports_mono {S V : Finset R} (h : S ⊆ V) (U : Finset R) :
    Supports S U → Supports V U := by
  rintro ⟨r,hr,hu⟩
  exact ⟨r,h hr,hu⟩

theorem supports_refines_iff (S V : Finset R) :
    (∀ U, Supports S U → Supports V U) ↔ S ⊆ V := by
  constructor
  · intro h r hr
    exact (supports_singleton V r).mp (h {r} ((supports_singleton S r).mpr hr))
  · intro h U
    exact supports_mono h U

theorem equal_card_refinement (S V : Finset R) (hc : S.card = V.card)
    (h : ∀ U, Supports S U → Supports V U) : S = V :=
  Finset.eq_of_subset_of_card_le ((supports_refines_iff S V).mp h) (le_of_eq hc.symm)

theorem union_supports (S V U : Finset R) :
    Supports (S ∪ V) U ↔ Supports S U ∨ Supports V U := by
  constructor
  · rintro ⟨r,hr,hu⟩
    rcases Finset.mem_union.mp hr with h | h
    · exact Or.inl ⟨r,h,hu⟩
    · exact Or.inr ⟨r,h,hu⟩
  · rintro (⟨r,hr,hu⟩|⟨r,hr,hu⟩)
    · exact ⟨r,Finset.mem_union_left _ hr,hu⟩
    · exact ⟨r,Finset.mem_union_right _ hr,hu⟩

theorem selective_two (S V Q : Finset R) (h : Q ⊆ S ∪ V) (U : Finset R) :
    Supports Q U → Supports S U ∨ Supports V U :=
  fun hp => (union_supports S V U).mp (supports_mono h U hp)

theorem exact_size_antichain (W : Finset R) (k : ℕ)
    {S V : Finset R} (hs : S ∈ W.powersetCard k) (hv : V ∈ W.powersetCard k)
    (h : ∀ U, Supports S U → Supports V U) : S = V := by
  apply equal_card_refinement S V _ h
  rw [(Finset.mem_powersetCard.mp hs).2,(Finset.mem_powersetCard.mp hv).2]

theorem exact_size_count (W : Finset R) (k : ℕ) :
    (W.powersetCard k).card = W.card.choose k := Finset.card_powersetCard k W

end SingleLaw

section InfiniteFailure

def Growing (n t : ℕ) : Prop := t ≤ n

theorem growing_dominates (n : ℕ) : ∀ t, Growing n t → Growing (n+1) t := by
  intro t h
  unfold Growing at *
  omega

theorem growing_strict (n : ℕ) : Growing (n+1) (n+1) ∧ ¬ Growing n (n+1) := by
  simp [Growing]

theorem growing_finite (F : Finset ℕ) :
    ∃ n, ∀ t ∈ F, Growing n t := by
  refine ⟨∑ t ∈ F, t,?_⟩
  intro t ht
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i) ht

theorem growing_no_principal : ¬ ∃ n, ∀ t, Growing n t := by
  rintro ⟨n,h⟩
  exact (growing_strict n).2 (h (n+1))

end InfiniteFailure
section Derivations
variable {L X : Type*} [DecidableEq L]

structure LawMenu (L X : Type*) where
  prem : L → Finset X
  head : L → X

inductive NativeProof (M : LawMenu L X) (P : Set L) (A : Set X) : X → Prop
  | seed {x} : x ∈ A → NativeProof M P A x
  | use (l : L) : l ∈ P → (∀ x ∈ M.prem l, NativeProof M P A x) →
      NativeProof M P A (M.head l)

theorem proof_selection_mono (M : LawMenu L X) {P Q : Set L} {A : Set X}
    {x : X} (hPQ : P ⊆ Q) (hx : NativeProof M P A x) : NativeProof M Q A x := by
  induction hx with
  | seed h => exact NativeProof.seed h
  | use l hl h ih => exact NativeProof.use l (hPQ hl) ih

theorem proof_finite_footprint (M : LawMenu L X) {P : Set L} {A : Set X}
    {x : X} (hx : NativeProof M P A x) :
    ∃ F : Finset L, (↑F : Set L) ⊆ P ∧ NativeProof M F A x := by
  classical
  induction hx with
  | seed h => exact ⟨∅,by simp,NativeProof.seed h⟩
  | use l hl h ih =>
    choose F hF hproof using ih
    let U : Finset L := (M.prem l).attach.biUnion (fun y => F y.val y.property)
    have huP : (↑U : Set L) ⊆ P := by
      intro a ha
      obtain ⟨y,hy,hay⟩ := Finset.mem_biUnion.mp ha
      exact hF y.val y.property hay
    refine ⟨insert l U,?_ ,NativeProof.use l (Finset.mem_insert_self _ _) ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · simpa [h] using hl
      · exact huP h
    · intro y hy
      apply proof_selection_mono M _ (hproof y hy)
      intro a ha
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,ha⟩)

def Selected (p : L → Bool) : Set L := {l | p l = true}

def ProofFootprints (M : LawMenu L X) (A : Set X) (x : X) : Set (Finset L) :=
  {F | NativeProof M F A x}

theorem finite_footprint_characterization (M : LawMenu L X) (A : Set X) (x : X)
    (p : L → Bool) :
    NativeProof M (Selected p) A x ↔ p ∈ WitnessRegion (ProofFootprints M A x) := by
  rw [witness_mem]
  constructor
  · intro h
    obtain ⟨F,hF,hp⟩ := proof_finite_footprint M h
    exact ⟨F,hp,fun l hl => hF hl⟩
  · rintro ⟨F,hF,hP⟩
    exact proof_selection_mono M (fun l hl => hP l hl) hF

theorem derivability_open (M : LawMenu L X) (A : Set X) (x : X) :
    IsOpen {p : L → Bool | NativeProof M (Selected p) A x} := by
  have he : {p : L → Bool | NativeProof M (Selected p) A x} =
      WitnessRegion (ProofFootprints M A x) := by
    ext p
    exact finite_footprint_characterization M A x p
  rw [he]
  exact witness_open _

variable {T : Type*} [DecidableEq T]

theorem simultaneous_finite_footprint (M : LawMenu L X) (P : Set L)
    (A : T → Set X) (x : T → X) (F : Finset T)
    (h : ∀ t ∈ F, NativeProof M P (A t) (x t)) :
    ∃ W : Finset L, (↑W : Set L) ⊆ P ∧
      ∀ t ∈ F, NativeProof M W (A t) (x t) := by
  classical
  have he : ∀ t ∈ F, ∃ W : Finset L, (↑W : Set L) ⊆ P ∧
      NativeProof M W (A t) (x t) :=
    fun t ht => proof_finite_footprint M (h t ht)
  choose W hW hp using he
  refine ⟨F.attach.biUnion (fun t => W t.val t.property),?_,?_⟩
  · intro l hl
    obtain ⟨t,ht,hl⟩ := Finset.mem_biUnion.mp hl
    exact hW t.val t.property hl
  · intro t ht
    apply proof_selection_mono M _ (hp t ht)
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨⟨t,ht⟩,Finset.mem_attach _ _,hl⟩

end Derivations

section UnionCriterion
variable {L T : Type*}

theorem union_of_all_principal (A : Set (Set L)) (E : T → Set (Set L))
    (hE : ∀ t, ∀ {P Q : Set L}, P ⊆ Q → P ∈ E t → Q ∈ E t)
    (hU : ⋃₀ A ∈ A) : Principal A E (⋃₀ A) := by
  refine ⟨hU,?_⟩
  intro p hp t ht
  exact hE t (fun l hl => Set.mem_sUnion.mpr ⟨p,hp,hl⟩) ht

theorem selected_union_necessary (A : Set (Set L)) (E : T → Set (Set L))
    (observable : ∀ l : L, ∃ t : T, ∀ p ∈ A, p ∈ E t ↔ l ∈ p)
    (p : Set L) (hp : Principal A E p) : p = ⋃₀ A := by
  apply Set.Subset.antisymm
  · exact fun l hl => Set.mem_sUnion.mpr ⟨p,hp.1,hl⟩
  · intro l hl
    obtain ⟨q,hq,hlq⟩ := Set.mem_sUnion.mp hl
    obtain ⟨t,ht⟩ := observable l
    exact (ht p hp.1).mp (hp.2 q hq ((ht q hq).mpr hlq))

end UnionCriterion

section SetupCharge
variable {R : Type*} [DecidableEq R]

def Charge (w : R → ℕ) (S : Finset R) : ℕ := ∑ r ∈ S, w r

theorem charge_monotone (w : R → ℕ) {S U : Finset R} (h : S ⊆ U) :
    Charge w S ≤ Charge w U := Finset.sum_le_sum_of_subset h

theorem no_positive_extra (w : R → ℕ) {S U : Finset R} (h : S ⊆ U)
    (hc : Charge w U ≤ Charge w S) :
    ∀ r ∈ U, 0 < w r → r ∈ S := by
  intro r hr hw
  by_contra hn
  have hlt : Charge w S < Charge w U :=
    Finset.sum_lt_sum_of_subset h hr hn hw (fun _ _ _ => Nat.zero_le _)
  exact (not_lt_of_ge hc) hlt

theorem positive_charge_equal_selection (w : R → ℕ) (hw : ∀ r, 0 < w r)
    {S U : Finset R} (h : S ⊆ U) (hc : Charge w U ≤ Charge w S) :
    S = U :=
  Finset.Subset.antisymm h (fun r hr => no_positive_extra w h hc r hr (hw r))

theorem joint_principal_charged_names (A : Set (Finset R)) (w : R → ℕ)
    (P : Finset R) (_hp : P ∈ A)
    (hProof : ∀ Q ∈ A, ∀ U, Supports Q U → Supports P U)
    (hCost : ∀ Q ∈ A, Charge w P ≤ Charge w Q) :
    ∀ Q ∈ A, ∀ r ∈ P, 0 < w r → r ∈ Q := by
  intro Q hQ
  exact no_positive_extra w ((supports_refines_iff Q P).mp (hProof Q hQ)) (hCost Q hQ)

theorem joint_principal_all_equal (A : Set (Finset R)) (w : R → ℕ)
    (hw : ∀ r, 0 < w r) (P : Finset R)
    (hProof : ∀ Q ∈ A, ∀ U, Supports Q U → Supports P U)
    (hCost : ∀ Q ∈ A, Charge w P ≤ Charge w Q) :
    ∀ Q ∈ A, Q = P := by
  intro Q hQ
  exact positive_charge_equal_selection w hw ((supports_refines_iff Q P).mp (hProof Q hQ)) (hCost Q hQ)

end SetupCharge

end O8Principality
