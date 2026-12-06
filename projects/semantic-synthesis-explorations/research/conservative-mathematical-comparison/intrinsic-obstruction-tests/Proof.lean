import Mathlib

namespace IntrinsicDemands

open Set
universe u v w
variable {A : Type u} {X : Type v} {Y : Type w}

def Real (p : X → Set A) (S : Set A) : Prop := ∃ x, S ⊆ p x
def FReal (p : X → Set A) (S : Set A) : Prop :=
  ∀ F : Finset A, (↑F : Set A) ⊆ S → Real p (↑F : Set A)
def Glues (p : X → Set A) : Prop := ∀ S, FReal p S → Real p S

theorem real_mono {p : X → Set A} {S U : Set A}
    (h : Real p U) (hs : S ⊆ U) : Real p S := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hs.trans hx⟩

theorem real_implies_freal {p : X → Set A} {S : Set A} (h : Real p S) :
    FReal p S := fun _ hF => real_mono h hF

theorem freal_mono {p : X → Set A} {S U : Set A} (h : FReal p U) (hs : S ⊆ U) :
    FReal p S := fun F hf => h F (hf.trans hs)

theorem freal_profile (p : X → Set A) (x : X) : FReal p (p x) :=
  real_implies_freal ⟨x, Subset.rfl⟩

theorem freal_directed_union {p : X → Set A} (c : Set (Set A)) (hn : c.Nonempty)
    (hc : DirectedOn (fun s t : Set A => s ⊆ t) c)
    (h : ∀ s ∈ c, FReal p s) : FReal p (⋃ s ∈ c, s) := by
  intro F hF
  obtain ⟨s, hs, hsub⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun s : Set A => s) hn hc hF
  exact h s hs F hsub

theorem extend_max_type {p : X → Set A} {S : Set A} (h : FReal p S) :
    ∃ M, S ⊆ M ∧ Maximal (FReal p) M := by
  apply zorn_subset_nonempty {s | FReal p s} _ S h
  intro c hc hchain hn
  exact ⟨⋃ s ∈ c, s, freal_directed_union c hn hchain.directedOn (fun s hs => hc hs),
    fun s hs => subset_iUnion_of_subset s (subset_iUnion_of_subset hs Subset.rfl)⟩

theorem maximal_real_iff_literal {p : X → Set A} {M : Set A}
    (hm : Maximal (FReal p) M) :
    Real p M ↔ ∃ x, M = p x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hm.eq_of_le (freal_profile p x) hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, Subset.rfl⟩

theorem glues_iff_max_types {p : X → Set A} :
    Glues p ↔ ∀ M, Maximal (FReal p) M → ∃ x, M = p x := by
  constructor
  · intro h M hm
    exact (maximal_real_iff_literal hm).mp (h M hm.prop)
  · intro h S hs
    obtain ⟨M, hsM, hM⟩ := extend_max_type hs
    exact real_mono ((maximal_real_iff_literal hM).mpr (h M hM)) hsM

theorem nonreal_iff_hits {p : X → Set A} {S M : Set A} (h : S ⊆ M) :
    ¬ Real p S ↔ ∀ x, ∃ a ∈ S, a ∈ M \ p x := by
  classical
  constructor
  · intro hn x
    by_contra! hm
    apply hn
    refine ⟨x, ?_⟩
    intro a ha
    by_contra hh
    exact hm a ha ⟨h ha, hh⟩
  · rintro hhit ⟨x, hx⟩
    obtain ⟨a, ha, hbad⟩ := hhit x
    exact hbad.2 (hx ha)

theorem bad_demand_iff_max_hitting {p : X → Set A} {S : Set A} :
    FReal p S ∧ ¬ Real p S ↔
      ∃ M, Maximal (FReal p) M ∧ S ⊆ M ∧ (∀ x, ∃ a ∈ S, a ∈ M \ p x) := by
  constructor
  · rintro ⟨hf, hn⟩
    obtain ⟨M, hsM, hm⟩ := extend_max_type hf
    exact ⟨M, hm, hsM, (nonreal_iff_hits hsM).mp hn⟩
  · rintro ⟨M, hm, hsM, hi⟩
    exact ⟨freal_mono hm.prop hsM, (nonreal_iff_hits hsM).mpr hi⟩

theorem semantic_domination_iff {p : X → Set A} {q : Y → Set A} :
    (∀ S, Real p S → Real q S) ↔ ∀ x, ∃ y, p x ⊆ q y := by
  constructor
  · intro h x
    exact h (p x) ⟨x, Subset.rfl⟩
  · rintro h S ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hx.trans hy⟩

theorem semantic_domination_finite {p : X → Set A} {q : Y → Set A}
    (h : ∀ x, ∃ y, p x ⊆ q y) {S : Set A} (hs : FReal p S) : FReal q S :=
    fun F hF => semantic_domination_iff.mpr h _ (hs F hF)

theorem literal_pullback_real_iff {p : X → Set A} {f : Y → X} (hf : Function.Surjective f)
    (S : Set A) : Real (p ∘ f) S ↔ Real p S := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨f y, hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨y, hx⟩

theorem literal_pullback_freal_iff {p : X → Set A} {f : Y → X} (hf : Function.Surjective f)
    (S : Set A) : FReal (p ∘ f) S ↔ FReal p S := by
  constructor <;> intro h F hF
  · exact (literal_pullback_real_iff hf _).mp (h F hF)
  · exact (literal_pullback_real_iff hf _).mpr (h F hF)

theorem literal_pullback_glues_iff {p : X → Set A} {f : Y → X} (hf : Function.Surjective f) :
    Glues (p ∘ f) ↔ Glues p := by
  constructor <;> intro h S hS
  · exact (literal_pullback_real_iff hf _).mp (h S ((literal_pullback_freal_iff hf _).mpr hS))
  · exact (literal_pullback_real_iff hf _).mpr (h S ((literal_pullback_freal_iff hf _).mp hS))

def PairCover (C : A → Set X) (x y : X) : Prop :=
  ∃ F : Finset A, (∀ w, ∃ a ∈ F, w ∈ C a) ∧ ∀ a ∈ F, ¬ (x ∈ C a ∧ y ∈ C a)

def Avoid (C : A → Set X) (F : Finset A) : Set X := {w | ∀ a ∈ F, w ∉ C a}

theorem pairCover_iff_finite_disjoint (C : A → Set X) (x y : X) :
    PairCover C x y ↔ ∃ F H : Finset A,
      x ∈ Avoid C F ∧ y ∈ Avoid C H ∧ Disjoint (Avoid C F) (Avoid C H) := by
  classical
  constructor
  · rintro ⟨K, hcover, hxy⟩
    refine ⟨K.filter (fun a => x ∉ C a), K.filter (fun a => x ∈ C a), ?_, ?_, ?_⟩
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a ha hya
      exact hxy a (Finset.mem_filter.mp ha).1 ⟨(Finset.mem_filter.mp ha).2,hya⟩
    · apply Set.disjoint_left.mpr
      intro w hF hH
      obtain ⟨a, ha, hw⟩ := hcover w
      by_cases hx : x ∈ C a
      · exact hH a (Finset.mem_filter.mpr ⟨ha,hx⟩) hw
      · exact hF a (Finset.mem_filter.mpr ⟨ha,hx⟩) hw
  · rintro ⟨F, H, hx, hy, hd⟩
    refine ⟨F ∪ H, ?_, ?_⟩
    · intro w
      by_contra! h
      have hnot : w ∈ Avoid C F → w ∈ Avoid C H → False := fun hf hh => Set.disjoint_left.mp hd hf hh
      apply hnot
      · intro a ha; exact h a (Finset.mem_union_left _ ha)
      · intro a ha; exact h a (Finset.mem_union_right _ ha)
    · intro a ha hxy
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hx a ha hxy.1
      · exact hy a ha hxy.2


theorem pairCover_iff_hausdorff_on_basis [TopologicalSpace X] (C : A → Set X)
    (hb : TopologicalSpace.IsTopologicalBasis (Set.range (Avoid C))) :
    (∀ x y, x ≠ y → PairCover C x y) ↔ T2Space X := by
  constructor
  · intro hp
    apply t2Space_iff_nhds.mpr
    intro x y hxy
    obtain ⟨F,H,hx,hy,hd⟩ := (pairCover_iff_finite_disjoint C x y).mp (hp x y hxy)
    exact ⟨_, (hb.isOpen ⟨F,rfl⟩).mem_nhds hx, _, (hb.isOpen ⟨H,rfl⟩).mem_nhds hy, hd⟩
  · intro ht x y hxy
    obtain ⟨U,hU,V,hV,hd⟩ := t2Space_iff_nhds.mp ht hxy
    obtain ⟨_,⟨F,rfl⟩,hx,hF⟩ := hb.mem_nhds_iff.mp hU
    obtain ⟨_,⟨H,rfl⟩,hy,hH⟩ := hb.mem_nhds_iff.mp hV
    exact (pairCover_iff_finite_disjoint C x y).mpr ⟨F,H,hx,hy,hd.mono hF hH⟩

def CurveRecord (U : ℕ → Set X) : Set (X × OnePoint ℕ) :=
  (⋃ n, U n ×ˢ ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)))ᶜ

theorem open_natural_mark (n : ℕ) : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  simpa only [image_singleton] using
    (OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _))

theorem closed_curve_record [TopologicalSpace X] (U : ℕ → Set X) (h : ∀ n, IsOpen (U n)) :
    IsClosed (CurveRecord U) :=
  (isOpen_iUnion (fun n => (h n).prod (open_natural_mark n))).isClosed_compl

theorem curve_base_always (U : ℕ → Set X) (x : X) :
    (x, (OnePoint.infty : OnePoint ℕ)) ∈ CurveRecord U := by
  simp [CurveRecord]

theorem curve_mark_iff (U : ℕ → Set X) (x : X) (n : ℕ) :
    (x, (n : OnePoint ℕ)) ∈ CurveRecord U ↔ x ∉ U n := by
  simp [CurveRecord]
  aesop

theorem only_base_iff (U : ℕ → Set X) (x : X) :
    (∀ m, (x,m) ∈ CurveRecord U → m = OnePoint.infty) ↔ x ∈ ⋂ n, U n := by
  constructor
  · intro h; apply Set.mem_iInter.mpr; intro n
    by_contra hn
    exact OnePoint.coe_ne_infty n (h n ((curve_mark_iff U x n).mpr hn))
  · intro h m hm
    by_contra hne
    obtain ⟨n, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne
    exact (curve_mark_iff U x n).mp hm (Set.mem_iInter.mp h n)

theorem every_gdelta_as_exact_eligibility [TopologicalSpace X] {E : Set X} (hE : IsGδ E) :
    ∃ R : Set (X × OnePoint ℕ), IsClosed R ∧
      (∀ x : X, (x, OnePoint.infty) ∈ R) ∧
      (∀ x, x ∈ E ↔ ∀ m, (x,m) ∈ R → m = OnePoint.infty) := by
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hE
  exact ⟨CurveRecord U,closed_curve_record U hU,curve_base_always U,
    fun x => (only_base_iff U x).symm⟩


section FiniteGauge

variable {W M I : Type*} [MetricSpace W] [CompactSpace W]
  [MetricSpace M] [CompactSpace M] [Fintype I] [Nonempty I]

def FarTriple (R : Set (W × M)) (act : I → M → M) (n : ℕ) : Set (W × (M × M)) :=
  {t | (t.1,t.2.1) ∈ R} ∩ {t | (t.1,t.2.2) ∈ R} ∩
    ⋂ i, {t | 1 / ((n : ℝ) + 1) ≤ dist (act i t.2.1) t.2.2}

omit [CompactSpace W] [CompactSpace M] [Fintype I] [Nonempty I] in
theorem closed_far_triple {R : Set (W × M)} (hr : IsClosed R)
    {act : I → M → M} (hc : ∀ i, Continuous (act i)) (n : ℕ) :
    IsClosed (FarTriple R act n) := by
  apply IsClosed.inter
  · apply IsClosed.inter
    · exact hr.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact hr.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const
      (((hc i).comp (continuous_fst.comp continuous_snd)).dist (continuous_snd.comp continuous_snd))

def OrbitLinked (R : Set (W × M)) (act : I → M → M) : Set W :=
  {w | ∀ a b, (w,a) ∈ R → (w,b) ∈ R → ∃ i, act i a = b}

omit [MetricSpace W] [CompactSpace W] [CompactSpace M] in
theorem orbit_linked_formula (R : Set (W × M)) (act : I → M → M) :
    OrbitLinked R act = ⋂ n, (Prod.fst '' FarTriple R act n)ᶜ := by
  classical
  ext w
  constructor
  · intro h; apply Set.mem_iInter.mpr; intro n
    rintro ⟨⟨w',a,b⟩,ht,rfl⟩
    obtain ⟨⟨ha,hb⟩,hd⟩ := ht
    obtain ⟨i,hi⟩ := h a b ha hb
    have hi' : 1 / ((n : ℝ)+1) ≤ dist (act i a) b := Set.mem_iInter.mp hd i
    rw [hi,dist_self] at hi'
    exact (not_le_of_gt (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))) hi'
  · intro h a b ha hb
    by_contra! hn
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset I)
      (fun i => dist (act i a) b) Finset.univ_nonempty
    obtain ⟨n,hnn⟩ := exists_nat_one_div_lt (dist_pos.mpr (hn j))
    apply Set.mem_iInter.mp h n
    refine ⟨(w,a,b),⟨⟨ha,hb⟩,?_⟩,rfl⟩
    exact Set.mem_iInter.mpr (fun i => hnn.le.trans (hj i (Finset.mem_univ _)))

theorem orbit_linked_gdelta {R : Set (W × M)} (hr : IsClosed R)
    {act : I → M → M} (hc : ∀ i, Continuous (act i)) : IsGδ (OrbitLinked R act) := by
  rw [orbit_linked_formula]
  apply IsGδ.iInter; intro n
  exact (((closed_far_triple hr hc n).isCompact.image continuous_fst).isClosed.isOpen_compl).isGδ

def FreeRecords (e : I) (R : Set (W × M)) (act : I → M → M) : Set W :=
  (⋃ i : {g : I // g ≠ e}, (Prod.fst '' (R ∩ {t | act i.1 t.2 = t.2})))ᶜ

omit [Nonempty I] in
theorem free_records_open (e : I) {R : Set (W × M)} (hr : IsClosed R)
    {act : I → M → M} (hc : ∀ i, Continuous (act i)) : IsOpen (FreeRecords e R act) := by
  unfold FreeRecords
  apply isOpen_compl_iff.mpr
  apply isClosed_iUnion_of_finite; intro i
  exact ((hr.inter (isClosed_eq ((hc i.1).comp continuous_snd) continuous_snd)).isCompact.image
    continuous_fst).isClosed

omit [MetricSpace W] [CompactSpace W] [MetricSpace M] [CompactSpace M] [Fintype I] [Nonempty I] in
theorem free_records_iff (e : I) (R : Set (W × M)) (act : I → M → M) (w : W) :
    w ∈ FreeRecords e R act ↔ ∀ i, i ≠ e → ∀ m, (w,m) ∈ R → act i m ≠ m := by
  constructor
  · intro h i hi m hm he
    apply h
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,⟨(w,m),⟨hm,he⟩,rfl⟩⟩
  · intro h bad
    obtain ⟨i,⟨⟨v,m⟩,⟨hR,hfix⟩,rfl⟩⟩ := Set.mem_iUnion.mp bad
    exact h i.1 i.2 m hR hfix

theorem exact_record_grade_gdelta (e : I) {R : Set (W × M)} (hr : IsClosed R)
    {act : I → M → M} (hc : ∀ i, Continuous (act i)) :
    IsGδ ((Prod.fst '' R) ∩ FreeRecords e R act ∩ OrbitLinked R act) :=
  ((hr.isCompact.image continuous_fst).isClosed.isGδ.inter (free_records_open e hr hc).isGδ).inter
    (orbit_linked_gdelta hr hc)

end FiniteGauge

section CompletenessTest

open Filter
variable {W Z : Type*} [MetricSpace W] [CompactSpace W] [TopologicalSpace Z]
  [FirstCountableTopology Z] [T1Space Z]

theorem nonhausdorff_double_limit {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (h : ¬ T2Space Z) :
    ∃ x y : Z, x ≠ y ∧ ∃ s : ℕ → Z, Tendsto s atTop (nhds x) ∧ Tendsto s atTop (nhds y) := by
  classical
  rw [t2Space_iff_disjoint_nhds] at h
  unfold Pairwise at h
  push_neg at h
  obtain ⟨x,y,hne,hf⟩ := h
  haveI : (nhds x ⊓ nhds y).NeBot := ⟨fun hz => hf (disjoint_iff.mpr hz)⟩
  obtain ⟨s,hs⟩ := Filter.exists_seq_tendsto (nhds x ⊓ nhds y)
  exact ⟨x,y,hne,s,(tendsto_inf.mp hs).1,(tendsto_inf.mp hs).2⟩

theorem hidden_punctured_obstruction (f : W ≃ Z) (hn : ¬ T2Space Z) :
    ∃ E : Set W, (∃ w : W, w ∉ E ∧ IsClosed (insert w E)) ∧
      IsGδ E ∧ ¬ IsClosed E ∧ IsCompact (f '' E) := by
  classical
  obtain ⟨a,b,hab,s,ha,hb⟩ := nonhausdorff_double_limit hn
  obtain ⟨w,φ,hφ,hw⟩ := CompactSpace.tendsto_subseq (f.symm ∘ s)
  let t : ℕ → W := (f.symm ∘ s) ∘ φ
  have ht : Tendsto t atTop (nhds w) := hw
  have hcomp : f ∘ t = s ∘ φ := by funext n; simp [t,Function.comp_def]
  have hex : ∃ z : Z, z ≠ f w ∧ Tendsto (f ∘ t) atTop (nhds z) := by
    rw [hcomp]
    by_cases h : a = f w
    · exact ⟨b,fun hb' => hab (h.trans hb'.symm),hb.comp hφ.tendsto_atTop⟩
    · exact ⟨a,h,ha.comp hφ.tendsto_atTop⟩
  obtain ⟨z,hz,htz⟩ := hex
  have hev : ∀ᶠ n in atTop, (f ∘ t) n ∈ ({f w} : Set Z)ᶜ :=
    htz.eventually (isOpen_compl_singleton.mem_nhds hz)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let u : ℕ → W := fun n => t (n+N)
  have hu : Tendsto u atTop (nhds w) := (tendsto_add_atTop_iff_nat N).mpr ht
  have huz : Tendsto (f ∘ u) atTop (nhds z) := (tendsto_add_atTop_iff_nat N).mpr htz
  let E : Set W := insert (f.symm z) (Set.range u)
  have hnot : w ∉ E := by
    rintro (he | ⟨n,he⟩)
    · exact hz (by rw [he]; simp)
    · have hv := hN (n+N) (Nat.le_add_left _ _)
      exact hv (show (f ∘ t) (n+N) = f w from congrArg f he)
  have hclosed : IsClosed (insert w E) := by
    have h1 : IsClosed (insert w (Set.range u)) := hu.isCompact_insert_range.isClosed
    simpa [E, Set.insert_comm] using (isClosed_singleton.union h1 :
      IsClosed (({f.symm z} : Set W) ∪ insert w (Set.range u)))
  have heq : E = (insert w E) ∩ ({w} : Set W)ᶜ := by
    ext x
    by_cases h : x = w
    · subst x; simp [hnot]
    · simp [h]
  have hg : IsGδ E := by rw [heq]; exact hclosed.isGδ.inter isOpen_compl_singleton.isGδ
  refine ⟨E,⟨w,hnot,hclosed⟩,hg,?_,?_⟩
  · intro hcl
    apply hnot
    exact hcl.mem_of_tendsto hu (Eventually.of_forall (fun n => Or.inr ⟨n,rfl⟩))
  · have hem : f '' E = insert z (Set.range (f ∘ u)) := by
      ext y; simp [E, Function.comp_def, f.eq_symm_apply]
    rw [hem]
    exact huz.isCompact_insert_range

theorem gdelta_compact_detection_iff_t2 (f : W ≃ Z) (hc : Continuous f) :
    (∀ E : Set W, IsGδ E → IsCompact (f '' E) → IsClosed E) ↔ T2Space Z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨E,_,hg,hnot,him⟩ := hidden_punctured_obstruction f hn
    exact hnot (h E hg him)
  · intro ht E _ him
    letI : T2Space Z := ht
    exact ((hc.isClosedEmbedding f.injective).isEmbedding.isCompact_iff.mpr him).isClosed


def OneGrade (R : Set (W × OnePoint ℕ)) : Set W :=
  {w | ∀ m, (w,m) ∈ R → m = OnePoint.infty}

theorem all_proof_families_detect_iff_t2 (f : W ≃ Z) (hc : Continuous f) :
    (∀ R : Set (W × OnePoint ℕ), IsClosed R →
      (∀ w, (w,OnePoint.infty) ∈ R) → IsCompact (f '' OneGrade R) → IsClosed (OneGrade R))
      ↔ T2Space Z := by
  constructor
  · intro h; apply (gdelta_compact_detection_iff_t2 f hc).mp
    intro E hE hi
    obtain ⟨R,hR,hbase,he⟩ := every_gdelta_as_exact_eligibility hE
    have heq : E = OneGrade R := Set.ext he
    rw [heq] at hi ⊢
    exact h R hR hbase hi
  · intro ht R _ _ hi
    letI : T2Space Z := ht
    exact ((hc.isClosedEmbedding f.injective).isEmbedding.isCompact_iff.mpr hi).isClosed

def SubtestCompact {Z : Type*} (S : Set (Set Z)) (E : Set Z) : Prop :=
  ∀ P ⊆ S, E ⊆ ⋃₀ P → ∃ Q ⊆ P, Q.Finite ∧ E ⊆ ⋃₀ Q

theorem subtest_compact_iff {Z : Type*} [t : TopologicalSpace Z]
    (S : Set (Set Z)) (hg : t = TopologicalSpace.generateFrom S) (E : Set Z) :
    SubtestCompact S E ↔ IsCompact E := by
  constructor
  · exact isCompact_generateFrom hg
  · intro hc P hp hcov
    have ho : ∀ u ∈ P, IsOpen u := by
      intro u hu
      rw [hg]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (hp hu)
    obtain ⟨Q,hQ,hfin,he⟩ := hc.elim_finite_subcover_image (b := P) (c := id) ho
      (by simpa only [sUnion_eq_biUnion,id_eq] using hcov)
    exact ⟨Q,hQ,hfin,by simpa only [sUnion_eq_biUnion,id_eq] using he⟩

theorem avoid_subbasis_criterion {Z A : Type*} [t : TopologicalSpace Z] (C : A → Set Z)
    (hg : t = TopologicalSpace.generateFrom (Set.range (fun a => (C a)ᶜ))) :
    TopologicalSpace.IsTopologicalBasis (Set.range (Avoid C)) := by
  classical
  have hr : Set.range (Avoid C) =
      (fun s : Set (Set Z) => ⋂₀ s) '' {s | s.Finite ∧ s ⊆ Set.range (fun a => (C a)ᶜ)} := by
    ext B
    constructor
    · rintro ⟨F,rfl⟩
      refine ⟨(fun a => (C a)ᶜ) '' (↑F : Set A),⟨F.finite_toSet.image _, ?_⟩,?_⟩
      · exact fun _ ⟨a,_,ha⟩ => ⟨a,ha⟩
      · ext z; simp [Set.sInter_image,Avoid]
    · rintro ⟨s,⟨hs,hc⟩,rfl⟩
      letI := hs.fintype
      let sel : s → A := fun U => (hc U.2).choose
      have hsel (U : s) : (C (sel U))ᶜ = U.1 := (hc U.2).choose_spec
      refine ⟨Finset.univ.image sel,?_⟩
      ext z
      constructor
      · intro h; apply Set.mem_sInter.mpr
        intro U hU
        have hh : (C (sel ⟨U,hU⟩))ᶜ = U := hsel ⟨U,hU⟩
        rw [← hh]
        exact h _ (Finset.mem_image.mpr ⟨⟨U,hU⟩,Finset.mem_univ _,rfl⟩)
      · intro h a ha
        obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp ha
        have hU : z ∈ U.1 := Set.mem_sInter.mp h _ U.2
        rw [← hsel U] at hU
        exact hU
  rw [hr]
  exact TopologicalSpace.isTopologicalBasis_of_subbasis hg

theorem positive_test_proof_completeness (f : W ≃ Z) (hc : Continuous f)
    (C : A → Set Z)
    (hg : ‹TopologicalSpace Z› = TopologicalSpace.generateFrom (Set.range (fun a => (C a)ᶜ))) :
    (∀ x y, x ≠ y → PairCover C x y) ↔
    (∀ R : Set (W × OnePoint ℕ), IsClosed R →
      (∀ w, (w,OnePoint.infty) ∈ R) →
      SubtestCompact (Set.range (fun a => (C a)ᶜ)) (f '' OneGrade R) →
      IsClosed (OneGrade R)) := by
  rw [pairCover_iff_hausdorff_on_basis C (avoid_subbasis_criterion C hg),
    ← all_proof_families_detect_iff_t2 f hc]
  simp only [subtest_compact_iff _ hg]


def TwoRecords (x : W) (K : Set W) : Set (W × ℝ) :=
  (Set.range (fun z : W => (z,(0:ℝ))) ∪ Set.range (fun z : W => (z,Metric.infDist z K)))
  ∪ {(x,1)}

theorem two_compact (x : W) (K : Set W) : IsCompact (TwoRecords x K) :=
  ((isCompact_range (continuous_id.prodMk continuous_const)).union
    (isCompact_range (continuous_id.prodMk (Metric.continuous_infDist_pt K)))).union
    isCompact_singleton

omit [CompactSpace W] in
theorem two_mem (x : W) (K : Set W) (z : W) (r : ℝ) :
    (z,r) ∈ TwoRecords x K ↔ r = 0 ∨ r = Metric.infDist z K ∨ (z = x ∧ r = 1) := by
  simp [TwoRecords,Set.mem_range,Prod.ext_iff,eq_comm]
  tauto

omit [CompactSpace W] in
theorem two_fiber_bound (x : W) (K : Set W) (hx : x ∈ K) (z : W) :
    ∃ b : ℝ, ∀ r, (z,r) ∈ TwoRecords x K → r = 0 ∨ r = b := by
  by_cases h : z = x
  · subst z; refine ⟨1,?_⟩
    intro r hr; simpa [Metric.infDist_zero_of_mem hx] using (two_mem x K x r).mp hr
  · refine ⟨Metric.infDist z K,?_⟩
    intro r hr; simpa [h] using (two_mem x K z r).mp hr

omit [CompactSpace W] in
theorem two_grade_exact (x : W) (K : Set W) (hx : x ∈ K) (hk : IsClosed K) (z : W) :
    (∀ r, (z,r) ∈ TwoRecords x K → r = 0) ↔ z ∈ K ∧ z ≠ x := by
  constructor
  · intro h
    refine ⟨(hk.mem_iff_infDist_zero ⟨x,hx⟩).mpr
      (h _ ((two_mem x K z _).mpr (Or.inr (Or.inl rfl)))),?_⟩
    rintro rfl
    exact one_ne_zero (h 1 ((two_mem z K z 1).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
  · rintro ⟨hz,hne⟩ r hr
    simpa [hne,Metric.infDist_zero_of_mem hz] using (two_mem x K z r).mp hr

def RealGrade (R : Set (W × ℝ)) : Set W := {w | ∀ r, (w,r) ∈ R → r = 0}

theorem two_record_obstruction (f : W ≃ Z) (hn : ¬ T2Space Z) :
    ∃ R : Set (W × ℝ), IsCompact R ∧ (∀ z, (z,0) ∈ R) ∧
      (∀ z, ∃ b, ∀ r, (z,r) ∈ R → r = 0 ∨ r = b) ∧
      ¬ IsClosed (RealGrade R) ∧ IsCompact (f '' RealGrade R) := by
  obtain ⟨E,⟨x,hnot,hcl⟩,_,hfail,hi⟩ := hidden_punctured_obstruction f hn
  let K := insert x E
  have hx : x ∈ K := Or.inl rfl
  have he : RealGrade (TwoRecords x K) = E := by
    ext z
    change (∀ r, (z,r) ∈ TwoRecords x K → r = 0) ↔ _
    rw [two_grade_exact x K hx hcl]
    by_cases h : z = x
    · subst z; simp [hnot]
    · simp [K,h]
  exact ⟨_,two_compact x K,fun z => (two_mem x K z 0).mpr (Or.inl rfl),
    two_fiber_bound x K hx,he.symm ▸ hfail,he.symm ▸ hi⟩

theorem sharp_test_proof_completeness (f : W ≃ Z) (hc : Continuous f)
    (C : A → Set Z)
    (hg : ‹TopologicalSpace Z› = TopologicalSpace.generateFrom (Set.range (fun a => (C a)ᶜ))) :
    (∀ x y, x ≠ y → PairCover C x y) ↔
    (∀ R : Set (W × ℝ), IsCompact R → (∀ z, (z,0) ∈ R) →
      (∀ z, ∃ b, ∀ r, (z,r) ∈ R → r = 0 ∨ r = b) →
      SubtestCompact (Set.range (fun a => (C a)ᶜ)) (f '' RealGrade R) →
      IsClosed (RealGrade R)) := by
  rw [pairCover_iff_hausdorff_on_basis C (avoid_subbasis_criterion C hg)]
  constructor
  · intro ht R _ _ _ h
    letI : T2Space Z := ht
    exact ((hc.isClosedEmbedding f.injective).isEmbedding.isCompact_iff.mpr
      ((subtest_compact_iff _ hg _).mp h)).isClosed
  · intro h; by_contra hn
    obtain ⟨R,hc',hb,hwidth,hnot,hi⟩ := two_record_obstruction f hn
    exact hnot (h R hc' hb hwidth ((subtest_compact_iff _ hg _).mpr hi))

end CompletenessTest
end IntrinsicDemands
