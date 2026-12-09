import Mathlib
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
namespace AccordMeasured

section Choice
variable {Ω V : Type*} [MeasurableSpace V]

def Legal (K : Ω → Set V) (m : MeasurableSpace Ω) (f : Ω → V) : Prop :=
  @Measurable Ω V m inferInstance f ∧ ∀ ω, f ω ∈ K ω

def Diff (f b : Ω → V) : Set Ω := {ω | f ω ≠ b ω}

noncomputable def Splice (B : Set Ω) (f b : Ω → V) : Ω → V :=
  by classical exact fun ω => if ω ∈ B then f ω else b ω

theorem diff_splice (B : Set Ω) (f b : Ω → V) :
    Diff (Splice B f b) b = B ∩ Diff f b := by
  classical
  ext ω
  by_cases h : ω ∈ B <;> simp [Diff, Splice, h]

theorem splice_legal {K : Ω → Set V} {m : MeasurableSpace Ω} {f b : Ω → V}
    {B : Set Ω} (hB : @MeasurableSet Ω m B) (hf : Legal K m f)
    (hb : Legal K m b) : Legal K m (Splice B f b) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa only [Splice] using (Measurable.ite hB hf.1 hb.1)
  · intro ω
    by_cases h : ω ∈ B
    · simpa [Splice, h] using hf.2 ω
    · simpa [Splice, h] using hb.2 ω

theorem diff_countable_probes (P : ℕ → Set V) (sep : ∀ x y : V, x ≠ y →
    ∃ n, (x ∈ P n ∧ y ∉ P n) ∨ (y ∈ P n ∧ x ∉ P n))
    (f b : Ω → V) :
    Diff f b = ⋃ n, ((f ⁻¹' P n) \ (b ⁻¹' P n)) ∪ ((b ⁻¹' P n) \ (f ⁻¹' P n)) := by
  ext ω
  simp only [Diff, mem_setOf_eq, mem_iUnion, mem_union, mem_diff, mem_preimage]
  constructor
  · exact sep (f ω) (b ω)
  · rintro ⟨n, h | h⟩ he
    · exact h.2 (he ▸ h.1)
    · exact h.2 (he.symm ▸ h.1)

theorem measurable_diff {m : MeasurableSpace Ω} (P : ℕ → Set V)
    (hP : ∀ n, MeasurableSet (P n))
    (sep : ∀ x y : V, x ≠ y →
      ∃ n, (x ∈ P n ∧ y ∉ P n) ∨ (y ∈ P n ∧ x ∉ P n))
    {f b : Ω → V} (hf : @Measurable Ω V m inferInstance f)
    (hb : @Measurable Ω V m inferInstance b) : @MeasurableSet Ω m (Diff f b) := by
  rw [diff_countable_probes P sep]
  exact MeasurableSet.iUnion (fun n => ((hP n).preimage hf |>.diff ((hP n).preimage hb)).union
    ((hP n).preimage hb |>.diff ((hP n).preimage hf)))

theorem preimage_trace_decomp (f b : Ω → V) (S : Set V) :
    f ⁻¹' S = ((f ⁻¹' S) ∩ Diff f b) ∪ ((b ⁻¹' S) \ Diff f b) := by
  classical
  ext ω
  by_cases h : f ω = b ω <;> simp [Diff, h]

theorem legal_trace_iff (K : Ω → Set V) (G H : MeasurableSpace Ω)
    (P : ℕ → Set V) (hP : ∀ n, MeasurableSet (P n))
    (sep : ∀ x y : V, x ≠ y →
      ∃ n, (x ∈ P n ∧ y ∉ P n) ∨ (y ∈ P n ∧ x ∉ P n))
    (b : Ω → V) (hb : Legal K G b) :
    (∀ f, Legal K G f → Legal K H f) ↔
      (@Measurable Ω V H inferInstance b ∧
        ∀ B, @MeasurableSet Ω G B → ∀ f, Legal K G f →
          @MeasurableSet Ω H (B ∩ Diff f b)) := by
  constructor
  · intro h
    refine ⟨(h b hb).1, ?_⟩
    intro B hB f hf
    rw [← diff_splice]
    exact measurable_diff P hP sep (h _ (splice_legal hB hf hb)).1 (h b hb).1
  · rintro ⟨hbH, h⟩ f hf
    have hD : @MeasurableSet Ω H (Diff f b) := by
      simpa using h Set.univ MeasurableSet.univ f hf
    refine ⟨?_, hf.2⟩
    intro S hS
    rw [preimage_trace_decomp]
    exact (h (f ⁻¹' S) (hS.preimage hf.1) f hf).union ((hS.preimage hbH).diff hD)

theorem diff_subset_union (f g b : Ω → V) :
    Diff f g ⊆ Diff f b ∪ Diff g b := by
  intro ω h
  by_contra hn
  simp only [Diff, mem_union, mem_setOf_eq, not_or, not_not] at hn
  exact h (hn.1.trans hn.2.symm)

theorem flexibility_baseline_independent (K : Ω → Set V) (G : MeasurableSpace Ω)
    (b c : Ω → V) (hb : Legal K G b) (hc : Legal K G c) :
    (⋃ (f : {f : Ω → V // Legal K G f}), Diff f.1 b) =
      ⋃ (f : {f : Ω → V // Legal K G f}), Diff f.1 c := by
  ext ω
  simp only [mem_iUnion]
  constructor
  · rintro ⟨f, hf⟩
    rcases diff_subset_union f.1 b c hf with h | h
    · exact ⟨f, h⟩
    · exact ⟨⟨b, hb⟩, h⟩
  · rintro ⟨f, hf⟩
    rcases diff_subset_union f.1 c b hf with h | h
    · exact ⟨f, h⟩
    · exact ⟨⟨c, hc⟩, h⟩

theorem trace_countable_iff (K : Ω → Set V) (G H : MeasurableSpace Ω)
    (b : Ω → V) (f : ℕ → Ω → V) (hf : ∀ n, Legal K G (f n))
    (F : Set Ω) (hF : F = ⋃ n, Diff (f n) b)
    (hc : ∀ g, Legal K G g → Diff g b ⊆ F)
    (hD : ∀ g, Legal K G g → @MeasurableSet Ω G (Diff g b)) :
    (∀ B, @MeasurableSet Ω G B → ∀ g, Legal K G g →
      @MeasurableSet Ω H (B ∩ Diff g b)) ↔
    (∀ B, @MeasurableSet Ω G B → @MeasurableSet Ω H (B ∩ F)) := by
  constructor
  · intro h B hB
    rw [hF, Set.inter_iUnion]
    exact MeasurableSet.iUnion fun n => h B hB _ (hf n)
  · intro h B hB g hg
    have he : B ∩ Diff g b = (B ∩ F) ∩ Diff g b := by
      ext ω
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h1, hc g hg h2⟩,h2⟩
      · rintro ⟨⟨h1,_⟩,h2⟩
        exact ⟨h1,h2⟩
    rw [he]
    have hDF : Diff g b ∩ F = Diff g b := Set.inter_eq_left.mpr (hc g hg)
    have hgH : @MeasurableSet Ω H (Diff g b) := by
      rw [← hDF]
      exact h _ (hD g hg)
    exact (h B hB).inter hgH

theorem min_trace_field (K : Ω → Set V) (G : MeasurableSpace Ω)
    (b : Ω → V) (hb : Legal K G b)
    (P : ℕ → Set V) (hP : ∀ n, MeasurableSet (P n))
    (sep : ∀ x y : V, x ≠ y →
      ∃ n, (x ∈ P n ∧ y ∉ P n) ∨ (y ∈ P n ∧ x ∉ P n))
    (H : MeasurableSpace Ω) :
    (∀ f, Legal K G f → Legal K H f) ↔
    MeasurableSpace.generateFrom
      ({S | ∃ T : Set V, MeasurableSet T ∧ S = b ⁻¹' T} ∪
        {S | ∃ B, @MeasurableSet Ω G B ∧ ∃ f, Legal K G f ∧ S = B ∩ Diff f b})
      ≤ H := by
  rw [legal_trace_iff K G H P hP sep b hb]
  constructor
  · rintro ⟨hm,ht⟩
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (⟨T,hT,rfl⟩ | ⟨B,hB,f,hf,rfl⟩)
    · exact hT.preimage hm
    · exact ht B hB f hf
  · intro h
    refine ⟨?_, ?_⟩
    · intro T hT
      exact h _ (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨T,hT,rfl⟩))
    · intro B hB f hf
      exact h _ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B,hB,f,hf,rfl⟩))

theorem all_legal_same_if_baseline (K : Ω → Set V) (G : MeasurableSpace Ω)
    (b : Ω → V) (hb : Legal K G b)
    (h : ∀ f, Legal K G f → Diff f b = ∅) :
    {f | Legal K G f} = {b} := by
  ext f
  simp only [mem_setOf_eq, mem_singleton_iff]
  constructor
  · intro hf
    funext ω
    by_contra hn
    have hc : ω ∈ Diff f b := hn
    simp [h f hf] at hc
  · rintro rfl
    exact hb

end Choice
end AccordMeasured



namespace AccordMeasured

section NullGrade
variable {Ω V : Type*} [MeasurableSpace V]

structure NullIdeal (Ω : Type*) where
  bad : Set Ω → Prop
  empty : bad ∅
  mono : ∀ {A B}, A ⊆ B → bad B → bad A
  union : ∀ A B, bad A → bad B → bad (A ∪ B)
  countableUnion : ∀ S : Set (Set Ω), S.Countable →
    (∀ A ∈ S, bad A) → bad (⋃₀ S)

def QLegal (N : NullIdeal Ω) (K : Ω → Set V) (m : MeasurableSpace Ω)
    (f : Ω → V) : Prop :=
  @Measurable Ω V m inferInstance f ∧ N.bad {ω | f ω ∉ K ω}

theorem qsplice_legal (N : NullIdeal Ω) {K : Ω → Set V}
    {m : MeasurableSpace Ω} {f b : Ω → V} {B : Set Ω}
    (hB : @MeasurableSet Ω m B) (hf : QLegal N K m f)
    (hb : QLegal N K m b) : QLegal N K m (Splice B f b) := by
  classical
  refine ⟨?_, N.mono ?_ (N.union _ _ hf.2 hb.2)⟩
  · simpa only [Splice] using (Measurable.ite hB hf.1 hb.1)
  · intro ω h
    by_cases hB' : ω ∈ B
    · exact Or.inl (by simpa [Splice,hB'] using h)
    · exact Or.inr (by simpa [Splice,hB'] using h)

theorem qlegal_trace_iff (N : NullIdeal Ω) (K : Ω → Set V)
    (G H : MeasurableSpace Ω) (P : ℕ → Set V)
    (hP : ∀ n, MeasurableSet (P n))
    (sep : ∀ x y : V, x ≠ y →
      ∃ n, (x ∈ P n ∧ y ∉ P n) ∨ (y ∈ P n ∧ x ∉ P n))
    (b : Ω → V) (hb : QLegal N K G b) :
    (∀ f, QLegal N K G f → QLegal N K H f) ↔
      (@Measurable Ω V H inferInstance b ∧
        ∀ B, @MeasurableSet Ω G B → ∀ f, QLegal N K G f →
          @MeasurableSet Ω H (B ∩ Diff f b)) := by
  constructor
  · intro h
    refine ⟨(h b hb).1, ?_⟩
    intro B hB f hf
    rw [← diff_splice]
    exact measurable_diff P hP sep (h _ (qsplice_legal N hB hf hb)).1 (h b hb).1
  · rintro ⟨hbH,h⟩ f hf
    have hD : @MeasurableSet Ω H (Diff f b) := by
      simpa using h Set.univ MeasurableSet.univ f hf
    refine ⟨?_,hf.2⟩
    intro S hS
    rw [preimage_trace_decomp]
    exact (h (f ⁻¹' S) (hS.preimage hf.1) f hf).union ((hS.preimage hbH).diff hD)

theorem qtrace_countable_iff (N : NullIdeal Ω) (K : Ω → Set V)
    (G H : MeasurableSpace Ω) (b : Ω → V)
    (f : ℕ → Ω → V) (hf : ∀ n, QLegal N K G (f n))
    (F : Set Ω) (hF : F = ⋃ n, Diff (f n) b)
    (hc : ∀ g, QLegal N K G g → N.bad (Diff g b \ F))
    (hD : ∀ g, QLegal N K G g → @MeasurableSet Ω G (Diff g b))
    (completeH : ∀ A, N.bad A → @MeasurableSet Ω H A) :
    (∀ B, @MeasurableSet Ω G B → ∀ g, QLegal N K G g →
      @MeasurableSet Ω H (B ∩ Diff g b)) ↔
    (∀ B, @MeasurableSet Ω G B → @MeasurableSet Ω H (B ∩ F)) := by
  constructor
  · intro h B hB
    rw [hF, Set.inter_iUnion]
    exact MeasurableSet.iUnion fun n => h B hB _ (hf n)
  · intro h B hB g hg
    have he : B ∩ Diff g b = ((B ∩ F) ∩ (Diff g b ∩ F)) ∪
        (B ∩ (Diff g b \ F)) := by
      ext ω
      by_cases hω : ω ∈ F <;> simp [hω]
    rw [he]
    exact ((h B hB).inter (h _ (hD g hg))).union
      (completeH _ (N.mono Set.inter_subset_right (hc g hg)))

theorem all_qlegal_same_ae (N : NullIdeal Ω) (K : Ω → Set V)
    (G : MeasurableSpace Ω) (b : Ω → V)
    (h : ∀ f, QLegal N K G f → N.bad (Diff f b)) :
    ∀ f g, QLegal N K G f → QLegal N K G g → N.bad (Diff f g) :=
  fun f g hf hg => N.mono (diff_subset_union f g b) (N.union _ _ (h f hf) (h g hg))

def Ccc (N : NullIdeal Ω) (G : MeasurableSpace Ω) : Prop :=
  ∀ S : Set (Set Ω), (∀ A ∈ S, @MeasurableSet Ω G A ∧ ¬ N.bad A) →
    S.Pairwise (fun A B => N.bad (A ∩ B)) → S.Countable

def CountEnvelope (N : NullIdeal Ω) (G : MeasurableSpace Ω) : Prop :=
  ∀ S : Set (Set Ω), (∀ A ∈ S, @MeasurableSet Ω G A) →
    ∃ T ⊆ S, T.Countable ∧ ∀ A ∈ S, N.bad (A \ ⋃₀ T)

theorem envelope_implies_ccc (N : NullIdeal Ω) (G : MeasurableSpace Ω)
    (h : CountEnvelope N G) : Ccc N G := by
  intro S hS hp
  obtain ⟨T,ht,hcount,hcover⟩ := h S (fun A hA => (hS A hA).1)
  apply hcount.mono
  intro A hA
  by_contra hn
  have hi : N.bad (A ∩ ⋃₀ T) := by
    have he : A ∩ ⋃₀ T = ⋃₀ ((fun B => A ∩ B) '' T) := by
      ext ω
      simp only [mem_inter_iff,mem_sUnion,mem_image]
      constructor
      · rintro ⟨hω, B, hB, hωB⟩
        exact ⟨A∩B, ⟨B,hB,rfl⟩, hω,hωB⟩
      · rintro ⟨_,⟨B,hB,rfl⟩,hω,hωB⟩
        exact ⟨hω,B,hB,hωB⟩
    rw [he]
    apply N.countableUnion _ (hcount.image _)
    rintro _ ⟨B,hB,rfl⟩
    exact hp hA (ht hB) (fun heq => hn (heq.symm ▸ hB))
  have he : A ⊆ (A \ ⋃₀ T) ∪ (A ∩ ⋃₀ T) := by
    intro ω hω
    by_cases hωT : ω ∈ ⋃₀ T
    · exact Or.inr ⟨hω,hωT⟩
    · exact Or.inl ⟨hω,hωT⟩
  exact (hS A hA).2 (N.mono he (N.union _ _ (hcover A hA) hi))

theorem ccc_implies_envelope (N : NullIdeal Ω) (G : MeasurableSpace Ω)
    (h : Ccc N G) : CountEnvelope N G := by
  classical
  intro S hS
  let F : Set (Set (Set Ω)) := {T |
    (∀ A ∈ T, @MeasurableSet Ω G A ∧ ¬ N.bad A ∧ ∃ B ∈ S, A ⊆ B) ∧
      T.Pairwise (fun A B => N.bad (A ∩ B))}
  have hz : ∀ c ⊆ F, IsChain (fun x y => x ⊆ y) c →
      ∃ ub ∈ F, ∀ t ∈ c, t ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun t ht => subset_sUnion_of_mem ht⟩
    refine ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨t,ht,hAt⟩ := mem_sUnion.mp hA
      exact (hc ht).1 A hAt
    · intro A hA B hB hne
      obtain ⟨t,ht,hAt⟩ := mem_sUnion.mp hA
      obtain ⟨u,hu,hBu⟩ := mem_sUnion.mp hB
      rcases hchain.total ht hu with htu | hut
      · exact (hc hu).2 (htu hAt) hBu hne
      · exact (hc ht).2 hAt (hut hBu) hne
  obtain ⟨T,hT⟩ := zorn_subset F hz
  have htcount : T.Countable := h T (fun A hA => ⟨(hT.prop.1 A hA).1,
    (hT.prop.1 A hA).2.1⟩) hT.prop.2
  have htmeas : @MeasurableSet Ω G (⋃₀ T) := MeasurableSet.sUnion htcount
    (fun A hA => (hT.prop.1 A hA).1)
  have hcover : ∀ A ∈ S, N.bad (A \ ⋃₀ T) := by
    intro A hA
    by_contra hn
    let R := A \ ⋃₀ T
    have hR : R ∈ insert R T := mem_insert _ _
    have hm : insert R T ∈ F := by
      refine ⟨?_, ?_⟩
      · intro B hB
        rcases mem_insert_iff.mp hB with rfl | hBT
        · exact ⟨(hS A hA).diff htmeas,hn,A,hA,Set.diff_subset⟩
        · exact hT.prop.1 B hBT
      · rw [Set.pairwise_insert]
        refine ⟨hT.prop.2, ?_⟩
        intro B hB _
        have he : R ∩ B = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro ω hω
          exact hω.1.2 (subset_sUnion_of_mem hB hω.2)
        rw [he, Set.inter_comm B R, he]
        exact ⟨N.empty,N.empty⟩
    have hRT : R ∈ T := hT.le_of_ge hm (Set.subset_insert _ _) hR
    have hempty : R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact hω.2 (subset_sUnion_of_mem hRT hω)
    apply hn
    change N.bad R
    rw [hempty]
    exact N.empty
  choose base hbase hsubset using fun (A : T) => (hT.prop.1 A.1 A.2).2.2
  let T' : Set (Set Ω) := Set.range base
  have hTc : T'.Countable := by
    letI : Countable T := htcount.to_subtype
    exact Set.countable_range _
  refine ⟨T', ?_, hTc, ?_⟩
  · rintro B ⟨A,rfl⟩
    exact hbase A
  · intro A hA
    apply N.mono _ (hcover A hA)
    intro ω hω
    refine ⟨hω.1, ?_⟩
    intro hωT
    obtain ⟨B,hB,hωB⟩ := mem_sUnion.mp hωT
    exact hω.2 (mem_sUnion.mpr ⟨base ⟨B,hB⟩, ⟨⟨B,hB⟩,rfl⟩,
      hsubset ⟨B,hB⟩ hωB⟩)

theorem ccc_iff_countEnvelope (N : NullIdeal Ω) (G : MeasurableSpace Ω) :
    Ccc N G ↔ CountEnvelope N G :=
  ⟨ccc_implies_envelope N G,envelope_implies_ccc N G⟩

end NullGrade
end AccordMeasured



namespace AccordMeasured

section CompactInverse
variable {V Y : Type*} [MetricSpace V] [MetricSpace Y]

def ActualHit (K C : Set V) (T : V → Y) (y : Y) : Prop :=
  ∃ x ∈ K, x ∈ C ∧ T x = y

def DenseIn (s : ℕ → V) (K : Set V) : Prop :=
  (∀ n, s n ∈ K) ∧ ∀ x ∈ K, ∀ ε > 0, ∃ n, dist (s n) x < ε

theorem compact_inverse_hit_iff (K C : Set V) (T : V → Y) (y : Y)
    (s : ℕ → V) (hK : IsCompact K) (hC : IsClosed C) (hc : C.Nonempty)
    (hT : Continuous T) (hs : DenseIn s K) :
    ActualHit K C T y ↔
      ∀ k : ℕ, ∃ n, Metric.infDist (s n) C < 1 / ((k:ℝ)+1) ∧
        dist (T (s n)) y < 1 / ((k:ℝ)+1) := by
  constructor
  · rintro ⟨x,hx,hxC,hxy⟩ k
    have hp : 0 < (1:ℝ) / ((k:ℝ)+1) := by positivity
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hT.continuousAt (x := x)) _ hp
    obtain ⟨n,hn⟩ := hs.2 x hx (min δ (1/((k:ℝ)+1))) (lt_min hδ hp)
    have hnδ := lt_of_lt_of_le hn (min_le_left _ _)
    have hnr := lt_of_lt_of_le hn (min_le_right _ _)
    refine ⟨n,lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hxC) hnr,?_⟩
    rw [← hxy]
    exact hnear hnδ
  · intro h
    choose n hn using h
    have hseq : ∀ k, s (n k) ∈ K := fun k => hs.1 (n k)
    obtain ⟨x,hx,φ,hφ,hconv⟩ := hK.tendsto_subseq hseq
    let u : ℕ → V := fun k => s (n (φ k))
    have hu : Tendsto u atTop (𝓝 x) := hconv
    have hz : Tendsto (fun k : ℕ => (1:ℝ) / ((φ k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hd1 : Tendsto (fun k => Metric.infDist (u k) C) atTop (𝓝 (Metric.infDist x C)) :=
      (Metric.continuous_infDist_pt C).continuousAt.tendsto.comp hu
    have hd10 : Tendsto (fun k => Metric.infDist (u k) C) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg) ?_ hz
      exact Eventually.of_forall fun k => le_of_lt ((hn (φ k)).1)
    have hxC : x ∈ C := by
      have he := tendsto_nhds_unique hd1 hd10
      have hcl := (Metric.mem_closure_iff_infDist_zero hc).mpr he
      rw [hC.closure_eq] at hcl
      exact hcl
    have htu : Tendsto (fun k => T (u k)) atTop (𝓝 (T x)) :=
      hT.continuousAt.tendsto.comp hu
    have hd2 : Tendsto (fun k => dist (T (u k)) y) atTop (𝓝 (dist (T x) y)) :=
      htu.dist tendsto_const_nhds
    have hd20 : Tendsto (fun k => dist (T (u k)) y) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
      exact Eventually.of_forall fun k => le_of_lt ((hn (φ k)).2)
    exact ⟨x,hx,hxC,dist_eq_zero.mp (tendsto_nhds_unique hd2 hd20)⟩

theorem compact_range_iff (K : Set V) (T : V → Y) (y : Y)
    (s : ℕ → V) (hK : IsCompact K) (hT : Continuous T)
    (hs : DenseIn s K) :
    y ∈ T '' K ↔ ∀ k : ℕ, ∃ n, dist (T (s n)) y < 1 / ((k:ℝ)+1) := by
  haveI : Nonempty V := ⟨s 0⟩
  have h := compact_inverse_hit_iff K Set.univ T y s hK isClosed_univ Set.univ_nonempty hT hs
  have h0 : ∀ n, Metric.infDist (s n) (Set.univ : Set V) = 0 := fun n =>
    Metric.infDist_zero_of_mem (Set.mem_univ (s n))
  constructor
  · rintro ⟨x,hx,rfl⟩ k
    rcases h.mp ⟨x,hx,Set.mem_univ _,rfl⟩ k with ⟨n,_,hn⟩
    exact ⟨n,hn⟩
  · intro hnear
    have hboth : ∀ k : ℕ, ∃ n, Metric.infDist (s n) (Set.univ : Set V) < 1 / ((k:ℝ)+1) ∧
        dist (T (s n)) y < 1 / ((k:ℝ)+1) := by
      intro k
      obtain ⟨n,hn⟩ := hnear k
      refine ⟨n,?_,hn⟩
      rw [h0]
      positivity
    rcases h.mpr hboth with ⟨x,hx,_,hxy⟩
    exact ⟨x,hx,hxy⟩

theorem compact_intersection_actual (K : ℕ → Set V)
    (hK : ∀ n, IsCompact (K n)) (hn : ∀ n, (K n).Nonempty)
    (hmono : Antitone K) : (⋂ n, K n).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K ?_ hn hK
    (fun n => (hK n).isClosed)
  intro n m
  exact ⟨max n m, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩

theorem nested_closed_ball_hit_iff (K : ℕ → Set V) (C : Set V)
    (hK : ∀ n, IsCompact (K n)) (hmono : Antitone K) (hC : IsClosed C) :
    ((⋂ n, K n) ∩ C).Nonempty ↔ ∀ n, (K n ∩ C).Nonempty := by
  constructor
  · rintro ⟨x,hx,hxC⟩ n
    exact ⟨x,mem_iInter.mp hx n,hxC⟩
  · intro h
    obtain ⟨x,hx⟩ := compact_intersection_actual (fun n => K n ∩ C)
      (fun n => (hK n).inter_right hC) h
      (fun n m hnm => Set.inter_subset_inter_left C (hmono hnm))
    exact ⟨x,mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1),(mem_iInter.mp hx 0).2⟩

end CompactInverse

section MeasuredInverse
variable {Ω V Y : Type*} [MeasurableSpace Ω] [MetricSpace V] [MetricSpace Y]
  [MeasurableSpace V] [MeasurableSpace Y] [OpensMeasurableSpace V]
  [OpensMeasurableSpace Y] [SecondCountableTopology Y]

theorem measurable_actual_fibre_hit (K : Ω → Set V) (T : Ω → V → Y)
    (s : ℕ → Ω → V) (y : Ω → Y) (C : Set V)
    (hK : ∀ ω, IsCompact (K ω)) (hC : IsClosed C) (hc : C.Nonempty)
    (hT : ∀ ω, Continuous (T ω)) (hs : ∀ ω, DenseIn (fun n => s n ω) (K ω))
    (h1 : ∀ n, Measurable (s n)) (h2 : ∀ n, Measurable (fun ω => T ω (s n ω)))
    (hy : Measurable y) :
    MeasurableSet {ω | ActualHit (K ω) C (T ω) (y ω)} := by
  have he : {ω | ActualHit (K ω) C (T ω) (y ω)} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | Metric.infDist (s n ω) C < 1/((k:ℝ)+1) ∧
        dist (T ω (s n ω)) (y ω) < 1/((k:ℝ)+1)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    exact compact_inverse_hit_iff _ _ _ _ _ (hK ω) hC hc (hT ω) (hs ω)
  rw [he]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_lt ((h1 n).infDist) measurable_const).inter
    (measurableSet_lt ((h2 n).dist hy) measurable_const)

theorem measurable_actual_range (K : Ω → Set V) (T : Ω → V → Y)
    (s : ℕ → Ω → V) (y : Ω → Y)
    (hK : ∀ ω, IsCompact (K ω)) (hT : ∀ ω, Continuous (T ω))
    (hs : ∀ ω, DenseIn (fun n => s n ω) (K ω))
    (h2 : ∀ n, Measurable (fun ω => T ω (s n ω))) (hy : Measurable y) :
    MeasurableSet {ω | y ω ∈ T ω '' K ω} := by
  have he : {ω | y ω ∈ T ω '' K ω} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | dist (T ω (s n ω)) (y ω) < 1/((k:ℝ)+1)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    exact compact_range_iff _ _ _ _ (hK ω) (hT ω) (hs ω)
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    measurableSet_lt ((h2 n).dist hy) measurable_const

theorem measurable_open_fibre_hit (K : Ω → Set V) (T : Ω → V → Y)
    (s : ℕ → Ω → V) (y : Ω → Y)
    (U : Set V) (C : ℕ → Set V) (hU : U = ⋃ l, C l)
    (hC : ∀ l, IsClosed (C l)) (hc : ∀ l, (C l).Nonempty)
    (hK : ∀ ω, IsCompact (K ω)) (hT : ∀ ω, Continuous (T ω))
    (hs : ∀ ω, DenseIn (fun n => s n ω) (K ω))
    (h1 : ∀ n, Measurable (s n)) (h2 : ∀ n, Measurable (fun ω => T ω (s n ω)))
    (hy : Measurable y) :
    MeasurableSet {ω | ActualHit (K ω) U (T ω) (y ω)} := by
  have he : {ω | ActualHit (K ω) U (T ω) (y ω)} =
      ⋃ l, {ω | ActualHit (K ω) (C l) (T ω) (y ω)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,ActualHit,hU]
    constructor
    · rintro ⟨x,hx,hc',ht⟩
      obtain ⟨l,hl⟩ := hc'
      exact ⟨l,x,hx,hl,ht⟩
    · rintro ⟨l,x,hx,hc',ht⟩
      exact ⟨x,hx,⟨l,hc'⟩,ht⟩
  rw [he]
  exact MeasurableSet.iUnion fun l => measurable_actual_fibre_hit K T s y
    (C l) hK (hC l) (hc l) hT hs h1 h2 hy

end MeasuredInverse
end AccordMeasured



namespace AccordMeasured

section HilbertDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

noncomputable def support (D : Set E) (z : E) : ℝ := sSup ((fun d => inner ℝ z d) '' D)

theorem support_bdd (D : Set E) (z : E) {M : ℝ} (hM : ∀ d ∈ D, ‖d‖ ≤ M) :
    BddAbove ((fun d => inner ℝ z d) '' D) := by
  refine ⟨‖z‖ * M,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact (real_inner_le_norm z d).trans (mul_le_mul_of_nonneg_left (hM d hd) (norm_nonneg _))

theorem support_lower (D : Set E) (z d : E) (hd : d ∈ D) {M : ℝ}
    (hM : ∀ d ∈ D, ‖d‖ ≤ M) : inner ℝ z d ≤ support D z :=
  le_csSup (support_bdd D z hM) ⟨d,hd,rfl⟩

theorem support_upper (D : Set E) (z : E) (hn : D.Nonempty) {r : ℝ}
    (hr : ∀ d ∈ D, inner ℝ z d ≤ r) : support D z ≤ r := by
  apply csSup_le (hn.image _)
  rintro _ ⟨d,hd,rfl⟩
  exact hr d hd

theorem support_zero (D : Set E) (hn : D.Nonempty) {M : ℝ}
    (hM : ∀ d ∈ D, ‖d‖ ≤ M) : support D 0 = 0 := by
  apply le_antisymm
  · exact support_upper D 0 hn (fun d _ => by simp)
  · obtain ⟨d,hd⟩ := hn
    simpa using support_lower D 0 d hd hM

theorem convex_nearest_projection (D : Set E) (hn : D.Nonempty)
    (hc : IsComplete D) (hconv : Convex ℝ D) :
    ∃ d0 ∈ D, (∀ d ∈ D, ‖d0‖ ≤ ‖d‖) ∧ (∀ d ∈ D, inner ℝ d0 d ≥ ‖d0‖^2) := by
  obtain ⟨d0,hd0,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hc hconv (0:E)
  refine ⟨d0,hd0,?_,?_⟩
  · intro d hd
    have hbelow : BddBelow (Set.range (fun w : D => ‖(0:E) - (w:E)‖)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨w,rfl⟩
      exact norm_nonneg _
    have hLe : (⨅ w : D, ‖(0:E) - (w:E)‖) ≤ ‖(0:E) - d‖ :=
      ciInf_le hbelow (⟨d,hd⟩ : D)
    rw [← hmin] at hLe
    simpa using hLe
  · intro d hd
    have hi := (norm_eq_iInf_iff_real_inner_le_zero hconv hd0).mp hmin d hd
    simp only [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hi
    linarith

theorem support_lower_distance (D : Set E) (d0 : E) (hd0 : d0 ∈ D)
    {M : ℝ} (hM : ∀ d ∈ D, ‖d‖ ≤ M) (z : E) (hz : ‖z‖ ≤ 1) :
    -‖d0‖ ≤ support D z := by
  have hb := real_inner_le_norm (-z) d0
  rw [inner_neg_left,norm_neg] at hb
  have hm : ‖z‖ * ‖d0‖ ≤ ‖d0‖ := by
    simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg d0)
  have hl := support_lower D z d0 hd0 hM
  linarith

theorem normalized_negative_witness (D : Set E) (d0 : E) (hd0 : d0 ∈ D)
    (h0 : d0 ≠ 0) (hsep : ∀ d ∈ D, inner ℝ d0 d ≥ ‖d0‖^2) {M : ℝ}
    (hM : ∀ d ∈ D, ‖d‖ ≤ M) :
    ∃ z : E, ‖z‖ = 1 ∧ support D z = -‖d0‖ := by
  let r := ‖d0‖
  have hr : 0 < r := norm_pos_iff.mpr h0
  let z : E := -(r⁻¹) • d0
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_smul, Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hr]
    exact inv_mul_cancel₀ (ne_of_gt hr)
  refine ⟨z,hz,le_antisymm ?_ (support_lower_distance D d0 hd0 hM z (le_of_eq hz))⟩
  apply support_upper D z ⟨d0,hd0⟩
  intro d hd
  change inner ℝ (-(r⁻¹) • d0) d ≤ -r
  rw [real_inner_smul_left]
  have hm := mul_le_mul_of_nonpos_left (hsep d hd) (neg_nonpos.mpr (inv_nonneg.mpr hr.le))
  have hId : -(r⁻¹) * ‖d0‖^2 = -r := by
    change -(r⁻¹) * r^2 = -r
    field_simp
  exact hm.trans_eq hId

theorem hilbert_support_exact (D : Set E) (hn : D.Nonempty)
    (hc : IsComplete D) (hconv : Convex ℝ D) {M : ℝ}
    (hM : ∀ d ∈ D, ‖d‖ ≤ M) :
    ∃ d0 ∈ D, (∀ d ∈ D, ‖d0‖ ≤ ‖d‖) ∧
    IsGreatest {t : ℝ | ∃ z : E, ‖z‖ ≤ 1 ∧ t = - support D z} ‖d0‖ := by
  obtain ⟨d0,hd0,hmin,hsep⟩ := convex_nearest_projection D hn hc hconv
  refine ⟨d0,hd0,hmin,?_,?_⟩
  · by_cases h0 : d0 = 0
    · refine ⟨0,by simp,?_⟩
      rw [support_zero D hn hM,h0]
      simp
    · obtain ⟨z,hz,hzv⟩ := normalized_negative_witness D d0 hd0 h0 hsep hM
      exact ⟨z,le_of_eq hz,by rw [hzv,neg_neg]⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hh := support_lower_distance D d0 hd0 hM z hz
    linarith

theorem hilbert_feasible_iff (D : Set E) (hn : D.Nonempty)
    (hc : IsComplete D) (hconv : Convex ℝ D) {M : ℝ}
    (hM : ∀ d ∈ D, ‖d‖ ≤ M) :
    (0:E) ∈ D ↔ ∀ z : E, 0 ≤ support D z := by
  constructor
  · intro h0 z
    simpa using support_lower D z 0 h0 hM
  · intro h
    obtain ⟨d0,hd0,_,hsep⟩ := convex_nearest_projection D hn hc hconv
    by_cases h0 : d0 = 0
    · exact h0 ▸ hd0
    · obtain ⟨z,_,hzv⟩ := normalized_negative_witness D d0 hd0 h0 hsep hM
      have hh := h z
      rw [hzv] at hh
      have hp := norm_pos_iff.mpr h0
      linarith

theorem support_of_image_eq (K : Set E) (p : E → E) (z : E)
    (h : ∀ x ∈ K, inner ℝ z (p x) = inner ℝ z x) :
    support (p '' K) z = support K z := by
  unfold support
  congr 1
  ext r
  constructor
  · rintro ⟨d,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(h x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨p x,⟨x,hx,rfl⟩,h x hx⟩

theorem image_zero_iff_actual (K H : Set E) (p : E → E)
    (hp : ∀ x, p x = 0 ↔ x ∈ H) :
    (0:E) ∈ p '' K ↔ (K ∩ H).Nonempty := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,(hp x).mp h⟩
  · rintro ⟨x,hx,hh⟩
    exact ⟨x,hx,(hp x).mpr hh⟩

end HilbertDual
end AccordMeasured



namespace AccordMeasured

section OrthogonalDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
open scoped RealInnerProductSpace

theorem orthogonal_projection_kernel (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (x : E) : Hᗮ.starProjection x = 0 ↔ x ∈ H := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

theorem orthogonal_projection_grade (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (x z : E) (hz : z ∈ Hᗮ) :
    inner ℝ z (Hᗮ.starProjection x) = inner ℝ z x := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := Hᗮ) x
  have hi := Submodule.inner_right_of_mem_orthogonal hz h
  rw [inner_sub_right] at hi
  exact (sub_eq_zero.mp hi).symm

theorem orthogonal_distance_exact (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (x : E) :
    (∀ y ∈ H, ‖Hᗮ.starProjection x‖ ≤ ‖x-y‖) ∧
      ∃ y ∈ H, ‖Hᗮ.starProjection x‖ = ‖x-y‖ := by
  constructor
  · intro y hy
    have hz : Hᗮ.starProjection y = 0 := (orthogonal_projection_kernel H y).mpr hy
    have h := Submodule.norm_starProjection_apply_le Hᗮ (x-y)
    rw [map_sub,hz,sub_zero] at h
    exact h
  · refine ⟨x-Hᗮ.starProjection x,?_,?_⟩
    · have h := Submodule.sub_starProjection_mem_orthogonal (K := Hᗮ) x
      rw [Submodule.orthogonal_orthogonal] at h
      exact h
    · rw [sub_sub_cancel]

theorem support_projection_eq (K : Set E) (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (z : E) (hz : z ∈ Hᗮ) : support (Hᗮ.starProjection '' K) z = support K z :=
  support_of_image_eq K _ z (fun x _ => orthogonal_projection_grade H x z hz)

theorem separate_info_dual_exact (K : Set E) (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (hn : K.Nonempty) (hconv : Convex ℝ K)
    (hc : IsComplete (Hᗮ.starProjection '' K)) {M : ℝ}
    (hM : ∀ x ∈ K, ‖x‖ ≤ M) :
    ∃ x0 ∈ K, ∃ y0 ∈ H,
      (∀ x ∈ K, ∀ y ∈ H, ‖x0-y0‖ ≤ ‖x-y‖) ∧
      IsGreatest {t : ℝ | ∃ z ∈ Hᗮ, ‖z‖ ≤ 1 ∧ t = - support K z} ‖x0-y0‖ := by
  let P := Hᗮ.starProjection
  let D := P '' K
  have hDn : D.Nonempty := hn.image P
  have hDc : Convex ℝ D := hconv.linear_image P.toLinearMap
  have hDb : ∀ d ∈ D, ‖d‖ ≤ M := by
    rintro d ⟨x,hx,rfl⟩
    exact (Submodule.norm_starProjection_apply_le Hᗮ x).trans (hM x hx)
  obtain ⟨d0,hd0,hmin,hsep⟩ := convex_nearest_projection D hDn hc hDc
  have hdH : d0 ∈ Hᗮ := by
    rcases hd0 with ⟨x,hx,rfl⟩
    exact Submodule.starProjection_apply_mem Hᗮ x
  rcases hd0 with ⟨x0,hx0,hpx⟩
  have hd0 : d0 ∈ D := ⟨x0,hx0,hpx⟩
  obtain ⟨y0,hy0,hy⟩ := (orthogonal_distance_exact H x0).2
  have heq : ‖x0-y0‖ = ‖d0‖ := by rw [← hy,← hpx]
  refine ⟨x0,hx0,y0,hy0,?_,?_⟩
  · intro x hx y hy'
    rw [heq]
    exact (hmin (P x) ⟨x,hx,rfl⟩).trans ((orthogonal_distance_exact H x).1 y hy')
  · rw [heq]
    constructor
    · by_cases h0 : d0 = 0
      · refine ⟨0,Hᗮ.zero_mem,by simp,?_⟩
        rw [h0,support_zero K hn hM]
        simp
      · let r := ‖d0‖
        have hr : 0 < r := norm_pos_iff.mpr h0
        let z : E := -(r⁻¹) • d0
        have hzH : z ∈ Hᗮ := Hᗮ.smul_mem _ hdH
        have hz : ‖z‖ = 1 := by
          dsimp [z]
          rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos hr]
          exact inv_mul_cancel₀ (ne_of_gt hr)
        have hs : support D z = -r := by
          apply le_antisymm _ (support_lower_distance D d0 hd0 hDb z hz.le)
          apply support_upper D z hDn
          intro d hd
          change inner ℝ (-(r⁻¹) • d0) d ≤ -r
          rw [real_inner_smul_left]
          have hm := mul_le_mul_of_nonpos_left (hsep d hd) (neg_nonpos.mpr (inv_nonneg.mpr hr.le))
          have hi : -(r⁻¹)*‖d0‖^2 = -r := by
            change -(r⁻¹)*r^2 = -r
            field_simp
          exact hm.trans_eq hi
        refine ⟨z,hzH,hz.le,?_⟩
        rw [← support_projection_eq K H z hzH]
        change ‖d0‖ = - support D z
        rw [hs,neg_neg]
    · rintro t ⟨z,hzH,hz,rfl⟩
      rw [← support_projection_eq K H z hzH]
      have hs := support_lower_distance D d0 hd0 hDb z hz
      change - support D z ≤ ‖d0‖
      linarith

theorem separate_info_feasible_iff (K : Set E) (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (hn : K.Nonempty) (hconv : Convex ℝ K)
    (hc : IsComplete (Hᗮ.starProjection '' K)) {M : ℝ}
    (hM : ∀ x ∈ K, ‖x‖ ≤ M) :
    (K ∩ (H : Set E)).Nonempty ↔ ∀ z ∈ Hᗮ, 0 ≤ support K z := by
  constructor
  · rintro ⟨x,hx,hxH⟩ z hz
    have hi := Submodule.inner_right_of_mem_orthogonal hxH hz
    rw [real_inner_comm] at hi
    have hl := support_lower K z x hx hM
    rwa [hi] at hl
  · intro h
    obtain ⟨x,hx,y,hy,_,hg⟩ := separate_info_dual_exact K H hn hconv hc hM
    rcases hg.1 with ⟨z,hz,_,he⟩
    have hs := h z hz
    have hnorm := norm_nonneg (x-y)
    have h0 : ‖x-y‖ = 0 := by linarith
    have hxy := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact ⟨x,hx,hxy.symm ▸ hy⟩

end OrthogonalDual
end AccordMeasured



namespace AccordMeasured

section AffineTrace

def affineReward (m M p s : ℝ) : ℝ := p*(s-m)+(1-p)*(M-s)

theorem affine_expected_upper {m M p s : ℝ}
    (hmin : m ≤ s) (hmax : s ≤ M) :
    affineReward m M p s ≤ (M-m)*max p (1-p) := by
  rcases le_total p (1-p) with h | h
  · rw [max_eq_right h]
    unfold affineReward
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hmin)]
  · rw [max_eq_left h]
    unfold affineReward
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hmax)]

theorem affine_expected_attained (m M p : ℝ) :
    ∃ s ∈ ({m,M} : Set ℝ), affineReward m M p s = (M-m)*max p (1-p) := by
  rcases le_total p (1-p) with h | h
  · refine ⟨m,by simp,?_⟩
    rw [max_eq_right h]
    unfold affineReward
    ring
  · refine ⟨M,by simp,?_⟩
    rw [max_eq_left h]
    unfold affineReward
    ring

theorem affine_expected_gap (m M p : ℝ) :
    (M-m) - (M-m)*max p (1-p) = (M-m)*min p (1-p) := by
  rcases le_total p (1-p) with h | h
  · rw [max_eq_right h,min_eq_left h]; ring
  · rw [max_eq_left h,min_eq_right h]; ring

theorem affine_gap_nonneg {m M p : ℝ} (hm : m ≤ M) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ (M-m)*min p (1-p) :=
  mul_nonneg (sub_nonneg.mpr hm) (le_min hp (sub_nonneg.mpr hp'))

theorem affine_gap_zero_iff {m M p : ℝ} :
    (M-m)*min p (1-p) = 0 ↔ M = m ∨ p = 0 ∨ p = 1 := by
  rw [mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · rcases le_total p (1-p) with hP | hP
      · rw [min_eq_left hP] at h
        exact Or.inr (Or.inl h)
      · rw [min_eq_right hP] at h
        exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

theorem affine_gap_integral_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m M p : Ω → ℝ)
    (hm : ∀ᵐ ω ∂μ, m ω ≤ M ω)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ p ω) (hp' : ∀ᵐ ω ∂μ, p ω ≤ 1)
    (hi : Integrable (fun ω => (M ω-m ω)*min (p ω) (1-p ω)) μ) :
    (∫ ω, (M ω-m ω)*min (p ω) (1-p ω) ∂μ) = 0 ↔
      ∀ᵐ ω ∂μ, M ω = m ω ∨ p ω = 0 ∨ p ω = 1 := by
  have hn : 0 ≤ᶠ[ae μ] fun ω => (M ω-m ω)*min (p ω) (1-p ω) := by
    filter_upwards [hm,hp,hp'] with ω h1 h2 h3
    exact affine_gap_nonneg h1 h2 h3
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro h
    filter_upwards [h] with ω h'
    exact affine_gap_zero_iff.mp h'
  · intro h
    filter_upwards [h] with ω h'
    exact affine_gap_zero_iff.mpr h'

theorem affine_actual_extremum {V : Type*} (K : Set V) (ℓ : V → ℝ)
    (u v : V) (hu : u ∈ K) (hv : v ∈ K)
    (hmin : ∀ x ∈ K, ℓ u ≤ ℓ x) (hmax : ∀ x ∈ K, ℓ x ≤ ℓ v)
    (p : ℝ) :
    IsGreatest ((fun x => affineReward (ℓ u) (ℓ v) p (ℓ x)) '' K)
      ((ℓ v-ℓ u)*max p (1-p)) := by
  constructor
  · obtain ⟨r,hr,he⟩ := affine_expected_attained (ℓ u) (ℓ v) p
    rcases mem_insert_iff.mp hr with h | h
    · exact ⟨u,hu,by simpa only [h] using he⟩
    · have hr' := mem_singleton_iff.mp h
      exact ⟨v,hv,by simpa only [hr'] using he⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact affine_expected_upper (hmin x hx) (hmax x hx)

theorem three_slot_no_constant (x y z : ℝ)
    (h₀ : x+y+z ≤ 1) (h₁ : 2 ≤ x+y+z) : False := by linarith

theorem three_slot_squared_lower
    (x₀ y₀ z₀ x₁ y₁ z₁ a b c : ℝ)
    (h₀ : x₀+y₀+z₀ ≤ 1) (h₁ : 2 ≤ x₁+y₁+z₁) :
    (1:ℝ)/12 ≤ ((x₀-a)^2+(y₀-b)^2+(z₀-c)^2+
      (x₁-a)^2+(y₁-b)^2+(z₁-c)^2)/2 := by
  let u := x₁-x₀
  let v := y₁-y₀
  let w := z₁-z₀
  have hsum : 1 ≤ u+v+w := by dsimp [u,v,w]; linarith
  have hsq : 1 ≤ (u+v+w)^2 := by nlinarith
  have hcs : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  have hcenter : u^2+v^2+w^2 ≤ 2*((x₀-a)^2+(y₀-b)^2+(z₀-c)^2+
      (x₁-a)^2+(y₁-b)^2+(z₁-c)^2) := by
    dsimp [u,v,w]
    nlinarith [sq_nonneg (x₀+x₁-2*a),sq_nonneg (y₀+y₁-2*b),sq_nonneg (z₀+z₁-2*c)]
  linarith

theorem three_slot_squared_attained :
    ((1:ℝ)/3+(1:ℝ)/3+(1:ℝ)/3 ≤ 1) ∧
    (2 ≤ (2:ℝ)/3+(2:ℝ)/3+(2:ℝ)/3) ∧
    (3*((1:ℝ)/3-1/2)^2+3*((2:ℝ)/3-1/2)^2)/2 = 1/12 := by
  norm_num

def joint0 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ Set.Icc 0 1 ∧
    p.1+p.2.1+p.2.2 ≤ 1}

def joint1 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ Set.Icc 0 1 ∧
    2 ≤ p.1+p.2.1+p.2.2}

theorem joint_no_common : joint0 ∩ joint1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact three_slot_no_constant p.1 p.2.1 p.2.2 hp.1.2.2.2 hp.2.2.2.2

theorem joint_same_marginal1 : (fun p : ℝ × ℝ × ℝ => p.1) '' joint0 =
    Set.Icc 0 1 ∧ (fun p : ℝ × ℝ × ℝ => p.1) '' joint1 = Set.Icc 0 1 := by
  constructor
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
    · intro ht
      refine ⟨(t,0,0),?_,rfl⟩
      simp only [joint0,mem_setOf_eq,mem_Icc]
      exact ⟨ht,by norm_num,by norm_num,by linarith [ht.2]⟩
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
    · intro ht
      refine ⟨(t,1,1),?_,rfl⟩
      simp only [joint1,mem_setOf_eq,mem_Icc]
      exact ⟨ht,by norm_num,by norm_num,by linarith [ht.1]⟩

theorem joint_same_marginal2 : (fun p : ℝ × ℝ × ℝ => p.2.1) '' joint0 =
    Set.Icc 0 1 ∧ (fun p : ℝ × ℝ × ℝ => p.2.1) '' joint1 = Set.Icc 0 1 := by
  constructor
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.1
    · intro ht
      refine ⟨(0,t,0),?_,rfl⟩
      simp only [joint0,mem_setOf_eq,mem_Icc]
      exact ⟨by norm_num,ht,by norm_num,by linarith [ht.2]⟩
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.1
    · intro ht
      refine ⟨(1,t,1),?_,rfl⟩
      simp only [joint1,mem_setOf_eq,mem_Icc]
      exact ⟨by norm_num,ht,by norm_num,by linarith [ht.1]⟩

theorem joint_same_marginal3 : (fun p : ℝ × ℝ × ℝ => p.2.2) '' joint0 =
    Set.Icc 0 1 ∧ (fun p : ℝ × ℝ × ℝ => p.2.2) '' joint1 = Set.Icc 0 1 := by
  constructor
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.2.1
    · intro ht
      refine ⟨(0,0,t),?_,rfl⟩
      simp only [joint0,mem_setOf_eq,mem_Icc]
      exact ⟨by norm_num,by norm_num,ht,by linarith [ht.2]⟩
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.2.1
    · intro ht
      refine ⟨(1,1,t),?_,rfl⟩
      simp only [joint1,mem_setOf_eq,mem_Icc]
      exact ⟨by norm_num,by norm_num,ht,by linarith [ht.1]⟩

def binaryDiag : Set (ℝ × ℝ) := {(0,0),(1,1)}

def binaryAnti : Set (ℝ × ℝ) := {(0,1),(1,0)}

theorem binary_joint_nonconvex :
    binaryDiag ∩ binaryAnti = ∅ ∧
    ((1/2:ℝ),(1/2:ℝ)) ∈ convexHull ℝ binaryDiag ∩ convexHull ℝ binaryAnti := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨h,h'⟩
    simp only [binaryDiag,binaryAnti,mem_insert_iff,mem_singleton_iff] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    all_goals rw [h] at h'; norm_num at h'
  · constructor
    · have h0 : ((0:ℝ),(0:ℝ)) ∈ convexHull ℝ binaryDiag :=
        subset_convexHull ℝ _ (by simp [binaryDiag])
      have h1 : ((1:ℝ),(1:ℝ)) ∈ convexHull ℝ binaryDiag :=
        subset_convexHull ℝ _ (by simp [binaryDiag])
      have h := (convex_convexHull ℝ binaryDiag) h0 h1
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1/2:ℝ)+1/2 = 1 by norm_num)
      convert h using 1; norm_num
    · have h0 : ((0:ℝ),(1:ℝ)) ∈ convexHull ℝ binaryAnti :=
        subset_convexHull ℝ _ (by simp [binaryAnti])
      have h1 : ((1:ℝ),(0:ℝ)) ∈ convexHull ℝ binaryAnti :=
        subset_convexHull ℝ _ (by simp [binaryAnti])
      have h := (convex_convexHull ℝ binaryAnti) h0 h1
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1/2:ℝ)+1/2 = 1 by norm_num)
      convert h using 1; norm_num

end AffineTrace
end AccordMeasured
