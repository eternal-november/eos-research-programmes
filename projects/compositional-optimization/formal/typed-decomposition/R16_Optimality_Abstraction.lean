import Mathlib

namespace OptimalityProbeCore

variable {B I X L : Type*}

/-- A real row shifted upwards to dominate the target and touching somewhere. -/
def CanonicalShift (φ : B → ℝ) (γ : I → B → ℝ) (sh : I → ℝ) : Prop :=
  (∀ i b, φ b ≤ sh i + γ i b) ∧ ∀ i, ∃ b, φ b = sh i + γ i b

def Tight (φ : B → ℝ) (γ : I → B → ℝ) (sh : I → ℝ) (i : I) (b : B) : Prop :=
  φ b = sh i + γ i b

def TropicalRep (φ : B → ℝ) (γ : I → B → ℝ) (a : I → ℝ) : Prop :=
  (∀ i b, φ b ≤ a i + γ i b) ∧ ∀ b, ∃ i, φ b = a i + γ i b

theorem canonical_shift_le {φ : B → ℝ} {γ : I → B → ℝ} {sh : I → ℝ}
    (h : CanonicalShift φ γ sh) (i : I) (a : ℝ)
    (ha : ∀ b, φ b ≤ a + γ i b) : sh i ≤ a := by
  obtain ⟨b,hb⟩ := h.2 i
  have he := ha b
  linarith

theorem tropical_rep_iff_tight_cover {φ : B → ℝ} {γ : I → B → ℝ} {sh : I → ℝ}
    (h : CanonicalShift φ γ sh) :
    (∃ a, TropicalRep φ γ a) ↔ ∀ b, ∃ i, Tight φ γ sh i b := by
  constructor
  · rintro ⟨a,ha⟩ b
    obtain ⟨i,hi⟩ := ha.2 b
    have hl := canonical_shift_le h i (a i) (ha.1 i)
    have hdom := h.1 i b
    exact ⟨i,by unfold Tight; linarith⟩
  · intro hc
    exact ⟨sh,h.1,hc⟩

theorem canonical_shift_exists [Finite B] [Nonempty B]
    (φ : B → ℝ) (γ : I → B → ℝ) : ∃ sh, CanonicalShift φ γ sh := by
  classical
  letI := Fintype.ofFinite B
  have hh (i : I) : ∃ a : ℝ, (∀ b, φ b ≤ a + γ i b) ∧
      ∃ b, φ b = a + γ i b := by
    let F := fun b => φ b - γ i b
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    refine ⟨F b, ?_, ⟨b,?_⟩⟩
    · intro b'
      have h := hmax b' (Finset.mem_univ b')
      dsimp [F] at *
      linarith
    · dsimp [F]
      ring
  choose sh hsh using hh
  exact ⟨sh,fun i => (hsh i).1,fun i => (hsh i).2⟩

def MinOf (f : X → ℝ) (m : ℝ) : Prop :=
  (∀ x,m≤f x) ∧ ∃ x,f x=m

theorem min_unique {f : X → ℝ} {m n : ℝ} (hm : MinOf f m)
    (hn : MinOf f n) : m=n := by
  obtain ⟨x,hx⟩ := hm.2
  obtain ⟨y,hy⟩ := hn.2
  exact le_antisymm (hy ▸ hm.1 y) (hx ▸ hn.1 x)

theorem finite_min_exists [Finite X] [Nonempty X] (f : X → ℝ) :
    ∃ m, MinOf f m := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f x,fun y => hx y (Finset.mem_univ y),⟨x,rfl⟩⟩

def Score (b : X → B) (c : X → ℝ) (γ : B → ℝ) (x : X) : ℝ :=
  c x + γ (b x)

theorem shifted_row_bound {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a : I → ℝ}
    (hdom : ∀ i t, φ t ≤ a i + γ i t) {m : ℝ} {r : I → ℝ}
    (hm : MinOf (Score b c φ) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i)) (i : I) :
    m ≤ a i + r i := by
  obtain ⟨x,hx⟩ := (hr i).2
  have h := hm.1 x
  change c x + γ i (b x)=r i at hx
  change m≤c x+φ (b x) at h
  have h' := hdom i (b x)
  linarith

theorem tropical_minimum_recovered {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a r : I → ℝ} (h : TropicalRep φ γ a)
    {m : ℝ} (hm : MinOf (Score b c φ) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i)) :
    MinOf (fun i => a i+r i) m := by
  refine ⟨shifted_row_bound h.1 hm hr,?_⟩
  obtain ⟨x,hx⟩ := hm.2
  obtain ⟨i,hi⟩ := h.2 (b x)
  refine ⟨i,?_⟩
  have hlow := (hr i).1 x
  have hup := shifted_row_bound h.1 hm hr i
  change c x+φ (b x)=m at hx
  change r i≤c x+γ i (b x) at hlow
  linarith

theorem tropical_minimum_suffices {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a r : I → ℝ} (h : TropicalRep φ γ a)
    {m : ℝ} (hm : MinOf (fun i => a i+r i) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i)) :
    MinOf (Score b c φ) m := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := h.2 (b x)
    have h1 := hm.1 i
    have h2 := (hr i).1 x
    change r i≤c x+γ i (b x) at h2
    change m≤c x+φ (b x)
    linarith
  · obtain ⟨i,hi⟩ := hm.2
    obtain ⟨x,hx⟩ := (hr i).2
    refine ⟨x,?_⟩
    change c x+γ i (b x)=r i at hx
    change c x+φ (b x)=m
    have h1 := h.1 i (b x)
    obtain ⟨j,hj⟩ := h.2 (b x)
    have h2 := hm.1 j
    have h3 := (hr j).1 x
    change r j≤c x+γ j (b x) at h3
    linarith

theorem all_ties_recovered {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a r : I → ℝ} (h : TropicalRep φ γ a)
    {m : ℝ} (hm : MinOf (Score b c φ) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i)) (x : X) :
    Score b c φ x=m ↔ ∃ i,a i+r i=m ∧ Score b c (γ i) x=r i := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := h.2 (b x)
    have h1 := (hr i).1 x
    have h2 := shifted_row_bound h.1 hm hr i
    change r i≤c x+γ i (b x) at h1
    change c x+φ (b x)=m at hx
    refine ⟨i,by linarith,?_⟩
    change c x+γ i (b x)=r i
    linarith
  · rintro ⟨i,hi,hxi⟩
    have h1 := hm.1 x
    have h2 := h.1 i (b x)
    change m≤c x+φ (b x) at h1
    change c x+γ i (b x)=r i at hxi
    change c x+φ (b x)=m
    linarith

theorem active_row_exact_tight {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a r : I → ℝ}
    (hdom : ∀ i t, φ t≤a i+γ i t)
    {m : ℝ} (hm : MinOf (Score b c φ) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i))
    (i : I) (hi : a i+r i=m) (x : X) :
    Score b c (γ i) x=r i ↔
      Score b c φ x=m ∧ Tight φ γ a i (b x) := by
  unfold Tight Score
  have h := hm.1 x
  change m≤c x+φ (b x) at h
  have h' := hdom i (b x)
  constructor
  · intro hx
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    linarith

theorem tight_target_opt_makes_active {b : X → B} {c : X → ℝ} {φ : B → ℝ}
    {γ : I → B → ℝ} {a r : I → ℝ}
    (hdom : ∀ i t, φ t≤a i+γ i t)
    {m : ℝ} (hm : MinOf (Score b c φ) m)
    (hr : ∀ i, MinOf (Score b c (γ i)) (r i))
    (i : I) (x : X) (hx : Score b c φ x=m)
    (ht : Tight φ γ a i (b x)) : a i+r i=m := by
  have h1 := (hr i).1 x
  have h2 := shifted_row_bound hdom hm hr i
  change r i≤c x+γ i (b x) at h1
  unfold Tight at ht
  unfold Score at hx
  linarith

def MarkAt (b : X→B) (c : X→ℝ) (mark : X→L→Prop)
    (φ : B→ℝ) (m : ℝ) (S : Set B) (ℓ : L) : Prop :=
  ∃ x, Score b c φ x=m ∧ b x∈S ∧ mark x ℓ

def CoveredBy (T : I→Set B) (S : Set B) : Prop :=
  ∀ t∈S, ∃ i,T i ⊆ S ∧ t∈T i

theorem restricted_marks_recovered
    {b : X → B} {c : X → ℝ} {φ : B → ℝ} {γ : I → B → ℝ} {a r : I → ℝ}
    (hdom : ∀ i t, φ t≤a i+γ i t)
    {m : ℝ} (hm : MinOf (Score b c φ) m) (hr : ∀ i, MinOf (Score b c (γ i)) (r i))
    (mark : X→L→Prop) (S : Set B)
    (hs : CoveredBy (fun i => {t | Tight φ γ a i t}) S) (ℓ : L) :
    MarkAt b c mark φ m S ℓ ↔
      ∃ i, {t | Tight φ γ a i t}⊆S ∧ a i+r i=m ∧
        MarkAt b c mark (γ i) (r i) Set.univ ℓ := by
  constructor
  · rintro ⟨x,hx,hb,hmark⟩
    obtain ⟨i,hsub,ht⟩ := hs (b x) hb
    have hi := tight_target_opt_makes_active hdom hm hr i x hx ht
    have hx' := (active_row_exact_tight hdom hm hr i hi x).mpr ⟨hx,ht⟩
    exact ⟨i,hsub,hi,x,hx',Set.mem_univ _,hmark⟩
  · rintro ⟨i,hsub,hi,x,hx,_,hmark⟩
    obtain ⟨hx',ht⟩ := (active_row_exact_tight hdom hm hr i hi x).mp hx
    exact ⟨x,hx',hsub ht,hmark⟩

theorem all_marks_recovered
    {b : X → B} {c : X → ℝ} {φ : B → ℝ} {γ : I → B → ℝ} {a r : I → ℝ}
    (h : TropicalRep φ γ a) {m : ℝ}
    (hm : MinOf (Score b c φ) m) (hr : ∀ i, MinOf (Score b c (γ i)) (r i))
    (mark : X→L→Prop) (ℓ : L) :
    MarkAt b c mark φ m Set.univ ℓ ↔
      ∃ i,a i+r i=m ∧ MarkAt b c mark (γ i) (r i) Set.univ ℓ := by
  constructor
  · rintro ⟨x,hx,_,hmark⟩
    obtain ⟨i,hi,hx'⟩ := (all_ties_recovered h hm hr x).mp hx
    exact ⟨i,hi,x,hx',Set.mem_univ _,hmark⟩
  · rintro ⟨i,hi,x,hx,_,hmark⟩
    exact ⟨x,(all_ties_recovered h hm hr x).mpr ⟨i,hi,hx⟩,Set.mem_univ _,hmark⟩

end OptimalityProbeCore

namespace OptimalityProbeCore

section Separation
variable {B I : Type*}

theorem base_cost_row_minimum {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (i : I) :
    MinOf (fun b => -φ b+γ i b) (-sh i) := by
  constructor
  · intro b
    have h' := h.1 i b
    linarith
  · obtain ⟨b,hb⟩ := h.2 i
    exact ⟨b,by linarith⟩

theorem missing_tight_strict_slack {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (b : B)
    (hb : ∀ i, ¬ Tight φ γ sh i b) (i : I) :
    0 < sh i + γ i b - φ b := by
  have hle := h.1 i b
  have hne := hb i
  unfold Tight at hne
  linarith [lt_of_le_of_ne hle hne]

theorem finite_positive_common_margin [Finite I] (s : I→ℝ) (hs : ∀i,0<s i) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i,δ<s i := by
  classical
  by_cases hI : Nonempty I
  · letI := hI
    obtain ⟨m,hm⟩ := finite_min_exists s
    obtain ⟨i,hi⟩ := hm.2
    have hm0 : 0 < m := hi ▸ hs i
    refine ⟨m/2,by linarith,?_⟩
    intro j
    have h := hm.1 j
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro i
    exact False.elim (hI ⟨i⟩)

noncomputable def Lowered (φ : B→ℝ) (b0 : B) (δ : ℝ) (b : B) : ℝ := by
  classical
  exact -φ b - if b=b0 then δ else 0

theorem lowered_old_minimum {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (b0 : B) (δ : ℝ)
    (hδ : 0<δ) (hgap : ∀ i, δ<sh i+γ i b0-φ b0) (i : I) :
    MinOf (fun b => Lowered φ b0 δ b + γ i b) (-sh i) := by
  classical
  constructor
  · intro b
    by_cases hb : b=b0
    · subst b
      unfold Lowered
      simp only [if_pos rfl,if_true]
      linarith [hgap i]
    · unfold Lowered
      simp only [if_neg hb,sub_zero]
      linarith [h.1 i b]
  · obtain ⟨b,hb⟩ := h.2 i
    have hne : b≠b0 := by
      intro e
      subst b
      linarith [hgap i]
    refine ⟨b,?_⟩
    unfold Lowered
    simp only [if_neg hne,sub_zero]
    linarith

theorem lowered_old_ties_unchanged {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (b0 : B) (δ : ℝ)
    (hδ : 0<δ) (hgap : ∀ i, δ<sh i+γ i b0-φ b0) (i : I) (b : B) :
    Lowered φ b0 δ b+γ i b = -sh i ↔ -φ b+γ i b = -sh i := by
  classical
  by_cases hb : b=b0
  · subst b
    unfold Lowered
    simp only [if_pos rfl,if_true]
    constructor <;> intro he <;> exfalso <;> linarith [hgap i]
  · simp [Lowered,hb]

theorem hidden_is_not_old_optimum {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (b0 : B) (δ : ℝ) (hgap : ∀i,δ<sh i+γ i b0-φ b0) (i : I) :
    Lowered φ b0 δ b0+γ i b0 ≠ -sh i := by
  classical
  unfold Lowered
  simp only [if_pos rfl,if_true]
  intro h
  linarith [hgap i]

theorem hidden_deletion_preserves_old_minimum {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (b0 : B) (δ : ℝ)
    (hδ : 0<δ) (hgap : ∀i,δ<sh i+γ i b0-φ b0) (i : I) :
    MinOf (fun b : {b : B // b≠b0} => Lowered φ b0 δ b.1+γ i b.1) (-sh i) := by
  have hm := lowered_old_minimum h b0 δ hδ hgap i
  refine ⟨fun b => hm.1 b.1,?_⟩
  obtain ⟨b,hb⟩ := hm.2
  have hne : b≠b0 := fun e => hidden_is_not_old_optimum b0 δ hgap i (e ▸ hb)
  exact ⟨⟨b,hne⟩,hb⟩

theorem hidden_deletion_preserves_all_old_ties {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (b0 : B) (δ : ℝ) (hgap : ∀i,δ<sh i+γ i b0-φ b0) (i : I) (b : B) :
    Lowered φ b0 δ b+γ i b=-sh i ↔
      ∃ y : {b : B // b≠b0}, y.1=b ∧ Lowered φ b0 δ y.1+γ i y.1=-sh i := by
  constructor
  · intro hb
    have hne : b≠b0 := fun e => hidden_is_not_old_optimum b0 δ hgap i (e ▸ hb)
    exact ⟨⟨b,hne⟩,rfl,hb⟩
  · rintro ⟨y,rfl,hy⟩
    exact hy

theorem lowered_new_minimum_unique {φ : B→ℝ} (b0 : B) (δ : ℝ) (hδ : 0<δ) :
    MinOf (fun b => Lowered φ b0 δ b+φ b) (-δ) ∧
      ∀b, Lowered φ b0 δ b+φ b=-δ ↔ b=b0 := by
  classical
  have hval : ∀b, Lowered φ b0 δ b+φ b = if b=b0 then -δ else 0 := by
    intro b
    by_cases hb : b=b0 <;> simp [Lowered,hb] <;> ring
  constructor
  · refine ⟨?_,⟨b0,by change Lowered φ b0 δ b0+φ b0=-δ; rw [hval,if_pos rfl]⟩⟩
    intro b
    change -δ≤Lowered φ b0 δ b+φ b
    rw [hval]
    split_ifs <;> linarith
  · intro b
    rw [hval]
    split_ifs with hb
    · simp [hb]
    · simp [hb,ne_of_lt (neg_neg_of_pos hδ),ne_of_gt (neg_neg_of_pos hδ)]

theorem deletion_removes_unique_new_optimum {φ : B→ℝ} (b0 : B) (δ : ℝ)
    (hδ : 0<δ) (b : {b : B // b≠b0}) :
    Lowered φ b0 δ b.1+φ b.1 ≠ -δ := by
  intro he
  exact b.2 ((lowered_new_minimum_unique b0 δ hδ).2 b.1 |>.mp he)

theorem nonspan_fixed_source_deletion_witness [Finite B] [Nonempty B] [Finite I]
    (φ : B→ℝ) (γ : I→B→ℝ) (hn : ¬∃ a,TropicalRep φ γ a) :
    ∃ (b0 : B) (δ : ℝ) (sh : I→ℝ), 0<δ ∧
      (∀ i, MinOf (fun b => Lowered φ b0 δ b+γ i b) (-sh i) ∧
        MinOf (fun b : {b : B // b≠b0} => Lowered φ b0 δ b.1+γ i b.1) (-sh i)) ∧
      MinOf (fun b => Lowered φ b0 δ b+φ b) (-δ) ∧
      (∀b : {b : B // b≠b0}, Lowered φ b0 δ b.1+φ b.1 ≠ -δ) := by
  classical
  obtain ⟨sh,hs⟩ := canonical_shift_exists φ γ
  have hb : ∃ b,∀ i, ¬Tight φ γ sh i b := by
    by_contra! he
    exact hn ((tropical_rep_iff_tight_cover hs).mpr he)
  obtain ⟨b0,hb0⟩ := hb
  obtain ⟨δ,hδ,hgap⟩ := finite_positive_common_margin _
    (missing_tight_strict_slack hs b0 hb0)
  exact ⟨b0,δ,sh,hδ,fun i => ⟨lowered_old_minimum hs b0 δ hδ hgap i,
      hidden_deletion_preserves_old_minimum hs b0 δ hδ hgap i⟩,
    (lowered_new_minimum_unique b0 δ hδ).1, deletion_removes_unique_new_optimum b0 δ hδ⟩

end Separation

section SetLogic

variable {B I : Type*}

def Hits (T U : Set B) : Prop := ∃ b,b∈T ∧ b∈U

theorem covered_hits_recover {T : I→Set B} {S M : Set B}
    (hs : CoveredBy T S) :
    Hits S M ↔ ∃i,T i⊆S ∧ Hits (T i) M := by
  constructor
  · rintro ⟨b,hb,hm⟩
    obtain ⟨i,hi,ht⟩ := hs b hb
    exact ⟨i,hi,b,ht,hm⟩
  · rintro ⟨i,hi,b,ht,hm⟩
    exact ⟨b,hi ht,hm⟩

theorem uncovered_hit_counterexample {T : I→Set B} {S : Set B} {b : B}
    (hb : b∈S) (hn : ∀ i, b∈T i → ¬T i⊆S) :
    ∃ M N : Set B, (∀i,Hits (T i) M ↔ Hits (T i) N) ∧
      ¬Hits S M ∧ Hits S N := by
  classical
  refine ⟨Sᶜ,Sᶜ∪{b},?_,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨x,hx,hm⟩
      exact ⟨x,hx,Or.inl hm⟩
    · rintro ⟨x,hx,hm|hm⟩
      · exact ⟨x,hx,hm⟩
      · have he : x=b := hm
        subst x
        have hn' := hn i hx
        have he : ∃ y,y∈T i ∧ y∉S := by
          by_contra! hh
          exact hn' (fun {y} hy => hh y hy)
        obtain ⟨y,hy,hys⟩ := he
        exact ⟨y,hy,hys⟩
  · rintro ⟨x,hx,hm⟩
    exact hm hx
  · exact ⟨b,hb,Or.inr rfl⟩

theorem hit_determination_iff_union {T : I→Set B} {S : Set B} :
    (∀ M N : Set B, (∀ i,Hits (T i) M ↔ Hits (T i) N) →
      (Hits S M ↔ Hits S N)) ↔ CoveredBy T S := by
  classical
  constructor
  · intro h
    by_contra hn
    unfold CoveredBy at hn
    push_neg at hn
    obtain ⟨b,hb,hn⟩ := hn
    have hh : ∀ i,b∈T i → ¬T i⊆S := fun i hi hh => hn i hh hi
    obtain ⟨M,N,he,hm,hN⟩ := uncovered_hit_counterexample hb hh
    exact hm ((h M N he).mpr hN)
  · intro hs M N he
    rw [covered_hits_recover hs,covered_hits_recover hs]
    constructor <;> rintro ⟨i,hi,hh⟩
    · exact ⟨i,hi,(he i).mp hh⟩
    · exact ⟨i,hi,(he i).mpr hh⟩

theorem hitting_requirement_forced_iff {A : I→Set B} {S : Set B} :
    (∀ Y : Set B, (∀i,Hits (A i) Y) → Hits S Y) ↔ ∃i,A i⊆S := by
  classical
  constructor
  · intro h
    by_contra! hn
    have ha : ∀i,Hits (A i) Sᶜ := by
      intro i
      have hi := hn i
      have he : ∃ b,b∈A i ∧ b∉S := by
        by_contra! hh
        exact hi (fun {b} hb => hh b hb)
      obtain ⟨b,hb,hbs⟩ := he
      exact ⟨b,hb,hbs⟩
    obtain ⟨b,hbs,hbn⟩ := h Sᶜ ha
    exact hbn hbs
  · rintro ⟨i,hi⟩ Y hY
    obtain ⟨b,hb,hy⟩ := hY i
    exact ⟨b,hi hb,hy⟩

theorem canonical_tight_set_of_derived_row
    {φ v : B→ℝ} {γ : I→B→ℝ} {sh a : I→ℝ}
    (h : CanonicalShift φ γ sh) (hv : TropicalRep v γ a)
    (t : ℝ) (hdom : ∀ b, φ b≤t+v b) (b : B) :
    φ b=t+v b ↔ ∃i,t+a i=sh i ∧ Tight φ γ sh i b := by
  have hs : ∀i,sh i≤t+a i := by
    intro i
    apply canonical_shift_le h i
    intro b
    have h1 := hdom b
    have h2 := hv.1 i b
    linarith
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := hv.2 b
    have h1 := hs i
    have h2 := h.1 i b
    refine ⟨i,by linarith,?_⟩
    unfold Tight
    linarith
  · rintro ⟨i,hi,ht⟩
    unfold Tight at ht
    have h1 := hdom b
    have h2 := hv.1 i b
    linarith

end SetLogic
end OptimalityProbeCore

namespace OptimalityProbeCore

section StaticKernel
variable {B C X Y I L Z : Type*}

/-- All finite minima in this core are actual attained mathematical minima. -/
def KernelMarginal (k : B→C→ℝ) (δ : C→ℝ) (φ : B→ℝ) : Prop :=
  ∀ b, MinOf (fun c => k b c+δ c) (φ b)

theorem kernel_pullback_preserves_tropical_rep
    (k : B→C→ℝ) {δ : C→ℝ} {γ : I→C→ℝ} {a : I→ℝ}
    (h : TropicalRep δ γ a) {φ : B→ℝ} {ψ : I→B→ℝ}
    (hφ : KernelMarginal k δ φ) (hψ : ∀i,KernelMarginal k (γ i) (ψ i)) :
    TropicalRep φ ψ a := by
  constructor
  · intro i b
    obtain ⟨c,hc⟩ := (hψ i b).2
    have h1 := (hφ b).1 c
    have h2 := h.1 i c
    change k b c+γ i c=ψ i b at hc
    change φ b≤k b c+δ c at h1
    linarith
  · intro b
    obtain ⟨c,hc⟩ := (hφ b).2
    obtain ⟨i,hi⟩ := h.2 c
    have h1 := (hψ i b).1 c
    change k b c+δ c=φ b at hc
    change ψ i b≤k b c+γ i c at h1
    have h2 : φ b≤a i+ψ i b := by
      obtain ⟨c',hc'⟩ := (hψ i b).2
      have h3 := (hφ b).1 c'
      have h4 := h.1 i c'
      change k b c'+γ i c'=ψ i b at hc'
      change φ b≤k b c'+δ c' at h3
      linarith
    exact ⟨i,by linarith⟩

theorem joint_minimum_from_true_marginal
    (b : X→B) (c : X→ℝ) (k : B→C→ℝ) (φ : B→ℝ)
    (hk : ∀ t,MinOf (k t) (φ t)) (m : ℝ)
    (hm : MinOf (Score b c φ) m) :
    MinOf (fun p : X×C => c p.1+k (b p.1) p.2) m := by
  constructor
  · rintro ⟨x,y⟩
    have h1 := hm.1 x
    change m≤c x+φ (b x) at h1
    have h2 := (hk (b x)).1 y
    change m≤c x+k (b x) y
    linarith
  · obtain ⟨x,hx⟩ := hm.2
    obtain ⟨y,hy⟩ := (hk (b x)).2
    refine ⟨(x,y),?_⟩
    change c x+φ (b x)=m at hx
    change c x+k (b x) y=m
    linarith

theorem joint_minimum_recovers_local
    (b : X→B) (c : X→ℝ) (k : B→C→ℝ) (φ : B→ℝ)
    (hk : ∀ t,MinOf (k t) (φ t)) (m : ℝ)
    (hm : MinOf (fun p : X×C => c p.1+k (b p.1) p.2) m) :
    MinOf (Score b c φ) m := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := (hk (b x)).2
    have h := hm.1 (x,y)
    change m≤c x+k (b x) y at h
    change m≤c x+φ (b x)
    linarith
  · obtain ⟨⟨x,y⟩,hxy⟩ := hm.2
    refine ⟨x,?_⟩
    change c x+k (b x) y=m at hxy
    have h1 := (hk (b x)).1 y
    obtain ⟨y',hy'⟩ := (hk (b x)).2
    have h2 := hm.1 (x,y')
    change m≤c x+k (b x) y' at h2
    change c x+φ (b x)=m
    linarith

theorem exact_joint_ties
    (b : X→B) (c : X→ℝ) (k : B→C→ℝ) (φ : B→ℝ)
    (hk : ∀ t,MinOf (k t) (φ t)) (m : ℝ)
    (hm : MinOf (Score b c φ) m) (x : X) (y : C) :
    c x+k (b x) y=m ↔ Score b c φ x=m ∧ k (b x) y=φ (b x) := by
  have h1 := hm.1 x
  change m≤c x+φ (b x) at h1
  have h2 := (hk (b x)).1 y
  change c x+k (b x) y=m ↔ c x+φ (b x)=m ∧ k (b x) y=φ (b x)
  constructor
  · intro h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h,h'⟩
    linarith

def ContextMarkSupport (k : B→C→ℝ) (φ : B→ℝ)
    (markK : B→C→Z→Prop) (z : Z) : Set B :=
  {b | ∃ y,k b y=φ b ∧ markK b y z}

def JointMark (b : X→B) (c : X→ℝ) (k : B→C→ℝ)
    (markX : X→L→Prop) (markK : B→C→Z→Prop) (m : ℝ) (ℓ : L) (z : Z) : Prop :=
  ∃ x y,c x+k (b x) y=m ∧ markX x ℓ ∧ markK (b x) y z

theorem exact_joint_marks_from_restricted_opt
    (b : X→B) (c : X→ℝ) (k : B→C→ℝ) (φ : B→ℝ)
    (hk : ∀t,MinOf (k t) (φ t)) (m : ℝ)
    (hm : MinOf (Score b c φ) m)
    (markX : X→L→Prop) (markK : B→C→Z→Prop) (ℓ : L) (z : Z) :
    JointMark b c k markX markK m ℓ z ↔
      MarkAt b c markX φ m (ContextMarkSupport k φ markK z) ℓ := by
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    obtain ⟨hxopt,hyopt⟩ := (exact_joint_ties b c k φ hk m hm x y).mp hxy
    exact ⟨x,hxopt,⟨y,hyopt,hy⟩,hx⟩
  · rintro ⟨x,hx,⟨y,hy,hz⟩,hℓ⟩
    exact ⟨x,y,(exact_joint_ties b c k φ hk m hm x y).mpr ⟨hx,hy⟩,hℓ,hz⟩

theorem probe_equivalent_target_values
    {bx : X→B} {cx : X→ℝ} {by' : Y→B} {cy : Y→ℝ}
    {φ : B→ℝ} {γ : I→B→ℝ} {a r : I→ℝ} (h : TropicalRep φ γ a)
    {mx my : ℝ} (hxm : MinOf (Score bx cx φ) mx)
    (hym : MinOf (Score by' cy φ) my)
    (hxr : ∀ i,MinOf (Score bx cx (γ i)) (r i))
    (hyr : ∀ i,MinOf (Score by' cy (γ i)) (r i)) :
    mx=my :=
  min_unique (tropical_minimum_recovered h hxm hxr)
    (tropical_minimum_recovered h hym hyr)

theorem probe_equivalent_target_restricted_marks
    {bx : X→B} {cx : X→ℝ} {by' : Y→B} {cy : Y→ℝ}
    {φ : B→ℝ} {γ : I→B→ℝ} {a r : I→ℝ}
    (hdom : ∀i t,φ t≤a i+γ i t)
    {m : ℝ} (hxm : MinOf (Score bx cx φ) m)
    (hym : MinOf (Score by' cy φ) m)
    (hxr : ∀i,MinOf (Score bx cx (γ i)) (r i))
    (hyr : ∀i,MinOf (Score by' cy (γ i)) (r i))
    (markX : X→L→Prop) (markY : Y→L→Prop)
    (he : ∀i ℓ,MarkAt bx cx markX (γ i) (r i) Set.univ ℓ ↔
      MarkAt by' cy markY (γ i) (r i) Set.univ ℓ)
    (S : Set B) (hs : CoveredBy (fun i=>{t | Tight φ γ a i t}) S) (ℓ : L) :
    MarkAt bx cx markX φ m S ℓ ↔ MarkAt by' cy markY φ m S ℓ := by
  rw [restricted_marks_recovered hdom hxm hxr markX S hs ℓ,
      restricted_marks_recovered hdom hym hyr markY S hs ℓ]
  constructor <;> rintro ⟨i,hi,ha,hℓ⟩
  · exact ⟨i,hi,ha,(he i ℓ).mp hℓ⟩
  · exact ⟨i,hi,ha,(he i ℓ).mpr hℓ⟩

theorem exact_marked_kernel_congruence
    {bx : X→B} {cx : X→ℝ} {by' : Y→B} {cy : Y→ℝ}
    (k : B→C→ℝ) {φ : B→ℝ} (hk : ∀t,MinOf (k t) (φ t))
    {γ : I→B→ℝ} {a r : I→ℝ} (hdom : ∀i t,φ t≤a i+γ i t)
    {m : ℝ} (hxm : MinOf (Score bx cx φ) m) (hym : MinOf (Score by' cy φ) m)
    (hxr : ∀i,MinOf (Score bx cx (γ i)) (r i))
    (hyr : ∀i,MinOf (Score by' cy (γ i)) (r i))
    (markX : X→L→Prop) (markY : Y→L→Prop) (markK : B→C→Z→Prop)
    (he : ∀i ℓ,MarkAt bx cx markX (γ i) (r i) Set.univ ℓ ↔
      MarkAt by' cy markY (γ i) (r i) Set.univ ℓ)
    (hs : ∀z,CoveredBy (fun i=>{t | Tight φ γ a i t}) (ContextMarkSupport k φ markK z)) :
    ∀ℓ z,JointMark bx cx k markX markK m ℓ z ↔ JointMark by' cy k markY markK m ℓ z := by
  intro ℓ z
  rw [exact_joint_marks_from_restricted_opt bx cx k φ hk m hxm,
      exact_joint_marks_from_restricted_opt by' cy k φ hk m hym]
  exact probe_equivalent_target_restricted_marks hdom hxm hym hxr hyr markX markY he
    _ (hs z) ℓ

end StaticKernel

section FiberSemantics
variable {B X Y L : Type*}

theorem projection_fiberwise_minimum
    (b : X→B) (c : X→ℝ) (f : B→ℝ) (γ : B→ℝ)
    (hf : ∀ t,MinOf (fun x : {x : X // b x=t} => c x.1) (f t))
    (m : ℝ) (hm : MinOf (fun t=>f t+γ t) m) :
    MinOf (Score b c γ) m := by
  constructor
  · intro x
    have h1 := (hf (b x)).1 ⟨x,rfl⟩
    have h2 := hm.1 (b x)
    change f (b x)≤c x at h1
    change m≤f (b x)+γ (b x) at h2
    change m≤c x+γ (b x)
    linarith
  · obtain ⟨t,ht⟩ := hm.2
    obtain ⟨⟨x,hxt⟩,hx⟩ := (hf t).2
    refine ⟨x,?_⟩
    change c x=f t at hx
    change f t+γ t=m at ht
    unfold Score
    rw [hxt,hx,ht]

theorem projection_fiberwise_exact_ties
    (b : X→B) (c : X→ℝ) (f : B→ℝ) (γ : B→ℝ)
    (hf : ∀ t,MinOf (fun x : {x : X // b x=t} => c x.1) (f t))
    (m : ℝ) (hm : MinOf (fun t=>f t+γ t) m) (x : X) :
    Score b c γ x=m ↔ c x=f (b x) ∧ f (b x)+γ (b x)=m := by
  have h1 := (hf (b x)).1 ⟨x,rfl⟩
  have h2 := hm.1 (b x)
  change f (b x)≤c x at h1
  change m≤f (b x)+γ (b x) at h2
  unfold Score
  constructor
  · intro h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h,h'⟩
    linarith

theorem strict_fiber_dominance_never_optimal
    (b : X→B) (c : X→ℝ) (γ : B→ℝ) (x y : X)
    (hb : b x=b y) (hc : c y<c x) (m : ℝ)
    (hm : MinOf (Score b c γ) m) :
    Score b c γ x≠m := by
  intro hx
  have hy := hm.1 y
  unfold Score at hx hy
  rw [hb] at hx
  linarith

theorem singleton_marks_resolve_every_subset {B : Type*} (S : Set B) :
    CoveredBy (fun b : B => ({b} : Set B)) S := by
  intro t ht
  exact ⟨t,by simpa using ht,rfl⟩

end FiberSemantics
end OptimalityProbeCore

namespace OptimalityProbeCore

section FixedMarkedDeletion
variable {B I : Type*}

/-- Actual dummy original record at every boundary, plus marked records on U.
    Enlarging U adds actual records; shrinking it is literal subrepresentation. -/
abbrev MarkedRecords (U : Set B) := {p : B×Bool // p.2=false ∨ p.1∈U}

def recordBoundary {U : Set B} (x : MarkedRecords U) : B := x.1.1
def recordCost {U : Set B} (φ : B→ℝ) (x : MarkedRecords U) : ℝ := -φ x.1.1
def recordMark {U : Set B} (x : MarkedRecords U) (t : Bool) : Prop := x.1.2=t

theorem marked_records_old_minimum {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (U : Set B) (i : I) :
    MinOf (Score (recordBoundary (U:=U)) (recordCost φ) (γ i)) (-sh i) := by
  constructor
  · intro x
    exact (base_cost_row_minimum h i).1 x.1.1
  · obtain ⟨b,hb⟩ := (base_cost_row_minimum h i).2
    exact ⟨⟨(b,false),Or.inl rfl⟩,hb⟩

theorem marked_old_dummy_always_visible {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (U : Set B) (i : I) :
    MarkAt recordBoundary (recordCost φ) (recordMark (U:=U))
      (γ i) (-sh i) Set.univ false := by
  obtain ⟨b,hb⟩ := (base_cost_row_minimum h i).2
  exact ⟨⟨(b,false),Or.inl rfl⟩,hb,Set.mem_univ _,rfl⟩

theorem marked_old_visibility_is_hit {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (U : Set B) (i : I) :
    MarkAt recordBoundary (recordCost φ) (recordMark (U:=U))
      (γ i) (-sh i) Set.univ true ↔ Hits {b | Tight φ γ sh i b} U := by
  constructor
  · rintro ⟨⟨⟨b,t⟩,ht⟩,hx,_,hm⟩
    change t=true at hm
    subst t
    have hu : b∈U := ht.resolve_left (by simp)
    refine ⟨b,?_,hu⟩
    change -φ b+γ i b=-sh i at hx
    change φ b = sh i + γ i b
    linarith
  · rintro ⟨b,hb,hu⟩
    refine ⟨⟨(b,true),Or.inr hu⟩,?_,Set.mem_univ _,rfl⟩
    change -φ b+γ i b=-sh i
    change φ b = sh i + γ i b at hb
    linarith

theorem marked_target_minimum [Nonempty B] (φ : B→ℝ) (U : Set B) :
    MinOf (Score recordBoundary (recordCost (U:=U) φ) φ) 0 := by
  constructor
  · intro x
    change 0≤ -φ x.1.1+φ x.1.1
    linarith
  · obtain ⟨b⟩ := ‹Nonempty B›
    refine ⟨⟨(b,false),Or.inl rfl⟩,?_⟩
    change -φ b+φ b=0
    ring

theorem marked_target_restricted_visibility (φ : B→ℝ) (U S : Set B) :
    MarkAt recordBoundary (recordCost φ) (recordMark (U:=U)) φ 0 S true ↔ Hits S U := by
  constructor
  · rintro ⟨⟨⟨b,t⟩,ht⟩,_,hb,hm⟩
    change t=true at hm
    subst t
    exact ⟨b,hb,ht.resolve_left (by simp)⟩
  · rintro ⟨b,hb,hu⟩
    refine ⟨⟨(b,true),Or.inr hu⟩,?_,hb,rfl⟩
    change -φ b+φ b=0
    ring

theorem fixed_marked_subrepresentation_counterexample [Nonempty B]
    {φ : B→ℝ} {γ : I→B→ℝ} {sh : I→ℝ}
    (h : CanonicalShift φ γ sh) (S : Set B)
    (hn : ¬CoveredBy (fun i=>{b | Tight φ γ sh i b}) S) :
    ∃ U V : Set B,U⊆V ∧
      (∀i,MinOf (Score recordBoundary (recordCost (U:=U) φ) (γ i)) (-sh i) ∧
        MinOf (Score recordBoundary (recordCost (U:=V) φ) (γ i)) (-sh i)) ∧
      (∀i t,MarkAt recordBoundary (recordCost φ) (recordMark (U:=U))
          (γ i) (-sh i) Set.univ t ↔
        MarkAt recordBoundary (recordCost φ) (recordMark (U:=V))
          (γ i) (-sh i) Set.univ t) ∧
      (MinOf (Score recordBoundary (recordCost (U:=U) φ) φ) 0 ∧
        MinOf (Score recordBoundary (recordCost (U:=V) φ) φ) 0) ∧
      ¬MarkAt recordBoundary (recordCost φ) (recordMark (U:=U)) φ 0 S true ∧
      MarkAt recordBoundary (recordCost φ) (recordMark (U:=V)) φ 0 S true := by
  classical
  unfold CoveredBy at hn
  push_neg at hn
  obtain ⟨b0,hb0,hn⟩ := hn
  let U := Sᶜ
  let V := Sᶜ∪{b0}
  have hhit : ∀i,Hits {b | Tight φ γ sh i b} U ↔ Hits {b | Tight φ γ sh i b} V := by
    intro i
    constructor
    · rintro ⟨b,hb,hu⟩
      exact ⟨b,hb,Or.inl hu⟩
    · rintro ⟨b,hb,hv⟩
      change b∈Sᶜ ∨ b∈({b0}:Set B) at hv
      rcases hv with hv|hv
      · exact ⟨b,hb,hv⟩
      · have he : b=b0 := hv
        subst b
        have hnot : ¬{b | Tight φ γ sh i b}⊆S := fun hsub => hn i hsub hb
        have hex : ∃ x,x∈{b | Tight φ γ sh i b} ∧ x∉S := by
          by_contra! hbad
          exact hnot (fun {x} hx => hbad x hx)
        obtain ⟨x,hx,hxs⟩ := hex
        exact ⟨x,hx,hxs⟩
  refine ⟨U,V,fun x hx => Or.inl hx,
    fun i => ⟨marked_records_old_minimum h U i,marked_records_old_minimum h V i⟩,?_ ,
    ⟨marked_target_minimum φ U,marked_target_minimum φ V⟩,?_,?_⟩
  · intro i t
    cases t with
    | false => exact ⟨fun _ => marked_old_dummy_always_visible h V i,
        fun _ => marked_old_dummy_always_visible h U i⟩
    | true =>
      exact (marked_old_visibility_is_hit U i).trans ((hhit i).trans
        (marked_old_visibility_is_hit V i).symm)
  · intro hm
    obtain ⟨b,hb,hu⟩ := (marked_target_restricted_visibility φ U S).mp hm
    exact hu hb
  · exact (marked_target_restricted_visibility φ V S).mpr ⟨b0,hb0,Or.inr rfl⟩

end FixedMarkedDeletion
end OptimalityProbeCore
