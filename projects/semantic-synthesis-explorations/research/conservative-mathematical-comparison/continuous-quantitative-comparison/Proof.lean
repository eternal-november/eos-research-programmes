import Mathlib

open Set
namespace MetricObservation
universe u v z
variable {X : Type u}

structure Pseudo (d : X→X→ℝ) : Prop where
  nonneg : ∀ x y,0≤d x y
  diag : ∀ x,d x x=0
  symm : ∀ x y,d x y=d y x
  tri : ∀ x y z,d x z≤d x y+d y z

inductive Walk (w : X→X→ℝ) : X→X→ℝ→Prop
  | nil (x : X) : Walk w x x 0
  | one (x y : X) : Walk w x y (w x y)
  | join {x y z a b} : Walk w x y a → Walk w y z b → Walk w x z (a+b)

def Costs (w : X→X→ℝ) (x y : X) : Set ℝ := {c | Walk w x y c}
noncomputable def ChainD (w : X→X→ℝ) (x y : X) : ℝ := sInf (Costs w x y)

theorem walk_nonnegative (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    {x y c} (h : Walk w x y c) : 0≤c := by
  induction h with
  | nil => exact le_rfl
  | one x y => exact hn x y
  | join _ _ ha hb => exact add_nonneg ha hb

theorem costs_nonempty (w : X→X→ℝ) (x y : X) : (Costs w x y).Nonempty :=
  ⟨w x y,Walk.one x y⟩

theorem costs_below (w : X→X→ℝ) (hn : ∀ x y,0≤w x y) (x y : X) :
    BddBelow (Costs w x y) :=
  ⟨0,fun _ h=>walk_nonnegative w hn h⟩

theorem chainD_nonnegative (w : X→X→ℝ) (hn : ∀ x y,0≤w x y) (x y : X) : 0≤ChainD w x y :=
  Real.sInf_nonneg (fun _ h=>walk_nonnegative w hn h)

theorem chainD_le_walk (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    {x y c} (h : Walk w x y c) : ChainD w x y≤c :=
  csInf_le (costs_below w hn x y) h

theorem bound_le_chainD (w : X→X→ℝ) {x y} {b : ℝ}
    (h : ∀ c,Walk w x y c→b≤c) : b≤ChainD w x y :=
  le_csInf (costs_nonempty w x y) h

theorem chainD_le_direct (w : X→X→ℝ) (hn : ∀ x y,0≤w x y) (x y : X) :
    ChainD w x y≤w x y :=
  chainD_le_walk w hn (Walk.one x y)

theorem chainD_diag (w : X→X→ℝ) (hn : ∀ x y,0≤w x y) (x : X) : ChainD w x x=0 :=
  le_antisymm (chainD_le_walk w hn (Walk.nil x)) (chainD_nonnegative w hn x x)

theorem walk_reverse (w : X→X→ℝ) (hs : ∀ x y,w x y=w y x)
    {x y c} (h : Walk w x y c) : Walk w y x c := by
  induction h with
  | nil x => exact Walk.nil x
  | one x y => rw [hs x y]; exact Walk.one y x
  | @join x y z a b h1 h2 ha hb => rw [add_comm]; exact Walk.join hb ha

theorem chainD_symmetric (w : X→X→ℝ) (hs : ∀ x y,w x y=w y x) (x y : X) :
    ChainD w x y=ChainD w y x := by
  have he : Costs w x y=Costs w y x := by
    ext c
    exact ⟨walk_reverse w hs,walk_reverse w hs⟩
  unfold ChainD
  rw [he]

theorem chainD_triangle (w : X→X→ℝ) (hn : ∀ x y,0≤w x y) (x y z : X) :
    ChainD w x z≤ChainD w x y+ChainD w y z := by
  have ha : ∀ a,Walk w x y a→ChainD w x z-ChainD w y z≤a := by
    intro a hA
    have hB : ChainD w x z-a≤ChainD w y z := by
      apply bound_le_chainD w
      intro b hB
      have h := chainD_le_walk w hn (Walk.join hA hB)
      linarith
    linarith
  have h := bound_le_chainD w ha
  linarith

theorem chainD_pseudo (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    (hs : ∀ x y,w x y=w y x) : Pseudo (ChainD w) :=
  ⟨chainD_nonnegative w hn,chainD_diag w hn,chainD_symmetric w hs,chainD_triangle w hn⟩

theorem walk_pseudo_bound (d w : X→X→ℝ) (hd : Pseudo d)
    (h : ∀ x y,d x y≤w x y) {x y c} (p : Walk w x y c) : d x y≤c := by
  induction p with
  | nil x => rw [hd.diag]
  | one x y => exact h x y
  | @join x y z a b _ _ ha hb => exact (hd.tri x y z).trans (add_le_add ha hb)

theorem chain_greatest_pseudo (d w : X→X→ℝ) (hd : Pseudo d)
    (h : ∀ x y,d x y≤w x y) (x y : X) : d x y≤ChainD w x y :=
  bound_le_chainD w (fun _ p=>walk_pseudo_bound d w hd h p)

theorem walk_weight_mono (v w : X→X→ℝ) (h : ∀ x y,v x y≤w x y)
    {x y c} (p : Walk w x y c) : ∃ b≤c,Walk v x y b := by
  induction p with
  | nil x => exact ⟨0,le_rfl,Walk.nil x⟩
  | one x y => exact ⟨v x y,h x y,Walk.one x y⟩
  | join _ _ ha hb =>
    obtain ⟨a,ha,pa⟩ := ha
    obtain ⟨b,hb,pb⟩ := hb
    exact ⟨a+b,add_le_add ha hb,Walk.join pa pb⟩

theorem chainD_weight_mono (v w : X→X→ℝ) (hv : ∀ x y,0≤v x y)
    (h : ∀ x y,v x y≤w x y) (x y : X) : ChainD v x y≤ChainD w x y := by
  apply bound_le_chainD w
  intro c pc
  obtain ⟨b,hb,pb⟩ := walk_weight_mono v w h pc
  exact (chainD_le_walk v hv pb).trans hb

theorem chainD_lt_path (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    (x y : X) (t : ℝ) :
    ChainD w x y<t ↔ ∃ c<t,Walk w x y c := by
  constructor
  · intro h
    obtain ⟨c,hc,ht⟩ := exists_lt_of_csInf_lt (costs_nonempty w x y) h
    exact ⟨c,ht,hc⟩
  · rintro ⟨c,hc,pc⟩
    exact lt_of_le_of_lt (chainD_le_walk w hn pc) hc

def AdmittedScalar (w : X→X→ℝ) (f : X→ℝ) : Prop :=
  ∀ x y,|f x-f y|≤w x y

theorem scalar_walk_bound (w : X→X→ℝ) (f : X→ℝ) (hf : AdmittedScalar w f)
    {x y c} (p : Walk w x y c) : |f x-f y|≤c := by
  induction p with
  | nil x => simp
  | one x y => exact hf x y
  | @join x y z a b _ _ ha hb => exact (abs_sub_le (f x) (f y) (f z)).trans (add_le_add ha hb)

theorem scalar_chain_bound (w : X→X→ℝ) (f : X→ℝ) (hf : AdmittedScalar w f)
    (x y : X) : |f x-f y|≤ChainD w x y :=
  bound_le_chainD w (fun _ p=>scalar_walk_bound w f hf p)

theorem anchor_lipschitz (d : X→X→ℝ) (hd : Pseudo d) (a : X) :
    AdmittedScalar d (d a) := by
  intro x y
  rw [abs_sub_le_iff]
  have h1 := hd.tri a y x
  have h2 := hd.tri a x y
  rw [hd.symm y x] at h1
  constructor <;> linarith

theorem chain_anchor_admitted (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    (hs : ∀ x y,w x y=w y x) (a : X) : AdmittedScalar w (ChainD w a) :=
  fun x y=>(anchor_lipschitz _ (chainD_pseudo w hn hs) a x y).trans (chainD_le_direct w hn x y)

theorem anchor_attains_chain_value (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    (x y : X) : |ChainD w x x-ChainD w x y|=ChainD w x y := by
  rw [chainD_diag w hn x,zero_sub,abs_neg,abs_of_nonneg (chainD_nonnegative w hn x y)]

theorem chain_zero_iff_scalar_agreement (w : X→X→ℝ) (hn : ∀ x y,0≤w x y)
    (hs : ∀ x y,w x y=w y x) (x y : X) :
    ChainD w x y=0 ↔ ∀ f,AdmittedScalar w f→f x=f y := by
  constructor
  · intro h f hf
    have hl := scalar_chain_bound w f hf x y
    rw [h] at hl
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hl (abs_nonneg _)))
  · intro h
    have ha := h (ChainD w x) (chain_anchor_admitted w hn hs x)
    rw [chainD_diag w hn x] at ha
    exact ha.symm

noncomputable def Edge (d : X→X→ℝ) (S : Set (X×X)) (x y : X) : ℝ := by
  classical
  exact if (x,y)∈S ∨ (y,x)∈S then 0 else d x y

noncomputable def SeedD (d : X→X→ℝ) (S : Set (X×X)) : X→X→ℝ := ChainD (Edge d S)

def Kernel (d : X→X→ℝ) (S : Set (X×X)) : Set (X×X) :=
  {p | SeedD d S p.1 p.2=0}

theorem edge_nonneg (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (x y : X) :
    0≤Edge d S x y := by
  classical
  unfold Edge
  split <;> simp [hd.nonneg]

theorem edge_symm (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (x y : X) :
    Edge d S x y=Edge d S y x := by
  classical
  simp [Edge,or_comm,hd.symm]

theorem edge_le_native (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (x y : X) :
    Edge d S x y≤d x y := by
  classical
  unfold Edge
  split <;> simp [hd.nonneg]

theorem seedD_pseudo (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) :
    Pseudo (SeedD d S) :=
  chainD_pseudo _ (edge_nonneg d hd S) (edge_symm d hd S)

theorem seedD_le_native (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (x y : X) :
    SeedD d S x y≤d x y :=
  (chainD_le_direct _ (edge_nonneg d hd S) x y).trans (edge_le_native d hd S x y)

theorem seed_zero (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    {x y : X} (h : (x,y)∈S) : SeedD d S x y=0 := by
  classical
  apply le_antisymm _ ((seedD_pseudo d hd S).nonneg x y)
  have hl := chainD_le_direct _ (edge_nonneg d hd S) x y
  simpa [Edge,h,SeedD] using hl

theorem edge_admitted_scalar_iff (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (f : X→ℝ) :
    AdmittedScalar (Edge d S) f ↔ AdmittedScalar d f ∧ ∀ p∈S,f p.1=f p.2 := by
  classical
  constructor
  · intro h
    have hn : ∀ x y,0≤Edge d S x y := fun x y=>(abs_nonneg _).trans (h x y)
    refine ⟨?_,?_⟩
    · intro x y
      by_cases hs : (x,y)∈S∨(y,x)∈S
      · have hz := h x y
        rw [Edge,if_pos hs] at hz
        have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
        rw [he,sub_self,abs_zero]
        exact hd.nonneg x y
      · simpa [Edge,hs] using h x y
    · intro p hp
      have hz := h p.1 p.2
      rw [Edge,if_pos (Or.inl hp)] at hz
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
  · rintro ⟨h,hS⟩ x y
    by_cases hs : (x,y)∈S∨(y,x)∈S
    · have he : f x=f y := hs.elim (fun hp=>hS (x,y) hp) (fun hp=>(hS (y,x) hp).symm)
      simp [Edge,hs,he]
    · simpa [Edge,hs] using h x y


theorem seedD_greatest (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    (m : X→X→ℝ) (hm : Pseudo m) (hmd : ∀ x y,m x y≤d x y)
    (hS : ∀ p∈S,m p.1 p.2=0) (x y : X) :
    m x y≤SeedD d S x y := by
  apply chain_greatest_pseudo m _ hm
  intro a b
  classical
  by_cases h : (a,b)∈S∨(b,a)∈S
  · rw [Edge,if_pos h]
    rcases h with h | h
    · exact le_of_eq (hS (a,b) h)
    · rw [hm.symm a b,hS (b,a) h]
  · simpa [Edge,h] using hmd a b

theorem seedD_anti (d : X→X→ℝ) (hd : Pseudo d) (S T : Set (X×X))
    (h : S⊆T) (x y : X) : SeedD d T x y≤SeedD d S x y :=
  seedD_greatest d hd S _ (seedD_pseudo d hd T) (seedD_le_native d hd T)
    (fun p hp=>seed_zero d hd T (h hp)) x y

theorem kernel_extensive (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) :
    S⊆Kernel d S :=
  fun _ hp=>seed_zero d hd S hp

theorem kernel_mono (d : X→X→ℝ) (hd : Pseudo d) (S T : Set (X×X)) (h : S⊆T) :
    Kernel d S⊆Kernel d T := by
  intro p hp
  have hle := seedD_anti d hd S T h p.1 p.2
  change SeedD d S p.1 p.2=0 at hp
  rw [hp] at hle
  exact le_antisymm hle ((seedD_pseudo d hd T).nonneg _ _)

theorem seedD_kernel_invariant (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) :
    SeedD d (Kernel d S)=SeedD d S := by
  funext x y
  apply le_antisymm
  · exact seedD_anti d hd S _ (kernel_extensive d hd S) x y
  · exact seedD_greatest d hd _ _ (seedD_pseudo d hd S) (seedD_le_native d hd S)
      (fun p hp=>hp) x y

theorem kernel_idempotent (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) :
    Kernel d (Kernel d S)=Kernel d S := by
  ext p
  change SeedD d (Kernel d S) p.1 p.2=0 ↔ SeedD d S p.1 p.2=0
  rw [seedD_kernel_invariant d hd S]

theorem kernel_equivalence (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) :
    Equivalence (fun x y=>(x,y)∈Kernel d S) := by
  let h := seedD_pseudo d hd S
  constructor
  · exact h.diag
  · intro x y hxy
    change SeedD d S x y=0 at hxy
    change SeedD d S y x=0
    rw [←h.symm x y]
    exact hxy
  · intro x y z hxy hyz
    change SeedD d S x y=0 at hxy
    change SeedD d S y z=0 at hyz
    change SeedD d S x z=0
    have hl := h.tri x y z
    rw [hxy,hyz,add_zero] at hl
    exact le_antisymm hl (h.nonneg x z)

theorem seedD_zero_iff_native_scalars (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    (x y : X) :
    SeedD d S x y=0 ↔ ∀ f,AdmittedScalar d f→(∀ p∈S,f p.1=f p.2)→f x=f y := by
  unfold SeedD
  rw [chain_zero_iff_scalar_agreement _ (edge_nonneg d hd S) (edge_symm d hd S)]
  constructor
  · intro h f hf hS
    exact h f ((edge_admitted_scalar_iff d hd S f).mpr ⟨hf,hS⟩)
  · intro h f hf
    obtain ⟨h1,h2⟩ := (edge_admitted_scalar_iff d hd S f).mp hf
    exact h f h1 h2

theorem edge_anti (d : X→X→ℝ) (hd : Pseudo d) (S T : Set (X×X)) (h : S⊆T)
    (x y : X) : Edge d T x y≤Edge d S x y := by
  classical
  by_cases hs : (x,y)∈S∨(y,x)∈S
  · have ht := hs.elim (fun hxy=>Or.inl (h hxy)) (fun hyx=>Or.inr (h hyx))
    simp [Edge,hs,ht]
  · have he : Edge d S x y=d x y := by simp [Edge,hs]
    rw [he]
    exact edge_le_native d hd T x y

theorem single_edge_finite_support (d : X→X→ℝ) (S : Set (X×X)) (x y : X) :
    ∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧ Edge d (T : Set (X×X)) x y=Edge d S x y := by
  classical
  by_cases hx : (x,y)∈S
  · refine ⟨{(x,y)},?_,?_⟩
    · simpa using hx
    · simp [Edge,hx]
  · by_cases hy : (y,x)∈S
    · refine ⟨{(y,x)},?_,?_⟩
      · simpa using hy
      · simp [Edge,hy]
    · exact ⟨∅,by simp,by simp [Edge,hx,hy]⟩

theorem walk_finite_seed_support (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    {x y c} (h : Walk (Edge d S) x y c) :
    ∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧ ∃ a≤c,Walk (Edge d T) x y a := by
  classical
  induction h with
  | nil x => exact ⟨∅,by simp,0,le_rfl,Walk.nil x⟩
  | one x y =>
    obtain ⟨T,hT,he⟩ := single_edge_finite_support d S x y
    exact ⟨T,hT,Edge d T x y,le_of_eq he,Walk.one x y⟩
  | @join x y z a b _ _ ha hb =>
    obtain ⟨T,hT,c,hc,pc⟩ := ha
    obtain ⟨U,hU,e,he,pe⟩ := hb
    let V := T∪U
    have hTV : (T : Set (X×X))⊆V := fun _ ht=>Finset.mem_union_left U ht
    have hUV : (U : Set (X×X))⊆V := fun _ hu=>Finset.mem_union_right T hu
    obtain ⟨c',hc',pc'⟩ := walk_weight_mono _ _ (edge_anti d hd _ _ hTV) pc
    obtain ⟨e',he',pe'⟩ := walk_weight_mono _ _ (edge_anti d hd _ _ hUV) pe
    refine ⟨V,?_,c'+e',add_le_add (hc'.trans hc) (he'.trans he),Walk.join pc' pe'⟩
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hT h
    · exact hU h

theorem seedD_lt_finite_support (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    (x y : X) (r : ℝ) :
    SeedD d S x y<r ↔ ∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧ SeedD d T x y<r := by
  constructor
  · intro h
    obtain ⟨c,hc,pc⟩ := (chainD_lt_path _ (edge_nonneg d hd S) x y r).mp h
    obtain ⟨T,hT,b,hb,pb⟩ := walk_finite_seed_support d hd S pc
    exact ⟨T,hT,lt_of_le_of_lt ((chainD_le_walk _ (edge_nonneg d hd T) pb).trans hb) hc⟩
  · rintro ⟨T,hT,h⟩
    exact lt_of_le_of_lt (seedD_anti d hd _ _ hT x y) h


theorem finite_in_directed {A : Type*} {I : Type*} [Nonempty I]
    (C : I→Set A) (hdir : ∀ i j,∃ k,C i⊆C k∧C j⊆C k)
    (T : Finset A) (hT : (T : Set A)⊆⋃ i,C i) : ∃ i,(T : Set A)⊆C i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨i,hi⟩ := ih (fun p hp=>hT (Finset.mem_insert_of_mem hp))
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hT (Finset.mem_insert_self _ _))
    obtain ⟨k,hik,hjk⟩ := hdir i j
    refine ⟨k,?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hjk hj
    · exact hik (hi hp)

theorem directed_seed_lower_bound {I : Type*} [Nonempty I] (d : X→X→ℝ) (hd : Pseudo d)
    (C : I→Set (X×X)) (hdir : ∀ i j,∃ k,C i⊆C k∧C j⊆C k)
    (x y : X) (r : ℝ) (h : ∀ i,r≤SeedD d (C i) x y) :
    r≤SeedD d (⋃ i,C i) x y := by
  by_contra! hn
  obtain ⟨T,hT,hlt⟩ := (seedD_lt_finite_support d hd _ x y r).mp hn
  obtain ⟨i,hi⟩ := finite_in_directed C hdir T hT
  exact (not_lt_of_ge (h i)) (lt_of_le_of_lt (seedD_anti d hd _ _ hi x y) hlt)


section Margin
variable {W : Type v}

def MarginSafe (d : X→X→ℝ) (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (S : Set (X×X)) : Prop :=
  ∀ w∈B,∃ p∈req w,τ w≤SeedD d S p.1 p.2

theorem margin_safe_down (d : X→X→ℝ) (hd : Pseudo d) (B : Set W)
    (req : W→Finset (X×X)) (τ : W→ℝ) (S T : Set (X×X)) (h : S⊆T)
    (hs : MarginSafe d B req τ T) : MarginSafe d B req τ S := by
  intro w hw
  obtain ⟨p,hp,hτ⟩ := hs w hw
  exact ⟨p,hp,hτ.trans (seedD_anti d hd _ _ h p.1 p.2)⟩

theorem margin_safe_kernel (d : X→X→ℝ) (hd : Pseudo d) (B : Set W)
    (req : W→Finset (X×X)) (τ : W→ℝ) (S : Set (X×X)) :
    MarginSafe d B req τ (Kernel d S) ↔ MarginSafe d B req τ S := by
  unfold MarginSafe
  rw [seedD_kernel_invariant d hd S]

theorem finite_pairs_lt_support (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    (F : Finset (X×X)) (r : ℝ) (h : ∀ p∈F,SeedD d S p.1 p.2<r) :
    ∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧ ∀ p∈F,SeedD d T p.1 p.2<r := by
  classical
  have H : ∀ p∈F,∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧ SeedD d T p.1 p.2<r :=
    fun p hp=>(seedD_lt_finite_support d hd S p.1 p.2 r).mp (h p hp)
  choose T hT hlt using H
  let G := F.attach.biUnion fun p=>T p p.property
  refine ⟨G,?_,?_⟩
  · intro x hx
    obtain ⟨p,_,hxp⟩ := Finset.mem_biUnion.mp hx
    exact hT p p.property hxp
  · intro p hp
    have hsub : (T p hp : Set (X×X))⊆G := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,hx⟩
    exact lt_of_le_of_lt (seedD_anti d hd _ _ hsub p.1 p.2) (hlt p hp)

theorem margin_unsafe_finite_support (d : X→X→ℝ) (hd : Pseudo d) (B : Set W)
    (req : W→Finset (X×X)) (τ : W→ℝ) (S : Set (X×X)) :
    ¬ MarginSafe d B req τ S ↔
    ∃ w∈B,∃ T : Finset (X×X),(T : Set (X×X))⊆S ∧
      ∀ p∈req w,SeedD d T p.1 p.2<τ w := by
  classical
  constructor
  · intro h
    unfold MarginSafe at h
    push_neg at h
    obtain ⟨w,hw,hn⟩ := h
    obtain ⟨T,hT,hlt⟩ := finite_pairs_lt_support d hd S (req w) (τ w) hn
    exact ⟨w,hw,T,hT,hlt⟩
  · rintro ⟨w,hw,T,hT,hlt⟩ h
    obtain ⟨p,hp,hτ⟩ := h w hw
    have hlt' := lt_of_le_of_lt (seedD_anti d hd _ _ hT p.1 p.2) (hlt p hp)
    exact (not_lt_of_ge hτ) hlt'

theorem directed_margin_safe {I : Type*} [Nonempty I] (d : X→X→ℝ) (hd : Pseudo d)
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (C : I→Set (X×X)) (hdir : ∀ i j,∃ k,C i⊆C k∧C j⊆C k)
    (hC : ∀ i,MarginSafe d B req τ (C i)) :
    MarginSafe d B req τ (Kernel d (⋃ i,C i)) := by
  apply (margin_safe_kernel d hd B req τ _).mpr
  by_contra hn
  obtain ⟨w,hw,T,hT,hlt⟩ := (margin_unsafe_finite_support d hd B req τ _).mp hn
  obtain ⟨i,hi⟩ := finite_in_directed C hdir T hT
  obtain ⟨p,hp,hτ⟩ := hC i w hw
  exact (not_lt_of_ge hτ) (lt_of_le_of_lt (seedD_anti d hd _ _ hi p.1 p.2) (hlt p hp))

def MSafe (d : X→X→ℝ) (L U : Set (X×X)) (B : Set W)
    (req : W→Finset (X×X)) (τ : W→ℝ) (S : Set (X×X)) : Prop :=
  L⊆S ∧ S⊆U ∧ Kernel d S=S ∧ MarginSafe d B req τ S

theorem margin_closed_subset_safe (d : X→X→ℝ) (hd : Pseudo d)
    (L U : Set (X×X)) (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (S T : Set (X×X)) (hT : MSafe d L U B req τ T)
    (hLS : L⊆S) (hST : S⊆T) (hS : Kernel d S=S) :
    MSafe d L U B req τ S :=
  ⟨hLS,hST.trans hT.2.1,hS,margin_safe_down d hd B req τ _ _ hST hT.2.2.2⟩

theorem directed_closed_margin_join {I : Type*} [Nonempty I] (d : X→X→ℝ) (hd : Pseudo d)
    (L U : Set (X×X)) (hU : Kernel d U=U)
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (C : I→Set (X×X)) (hdir : ∀ i j,∃ k,C i⊆C k∧C j⊆C k)
    (hC : ∀ i,MSafe d L U B req τ (C i)) :
    MSafe d L U B req τ (Kernel d (⋃ i,C i)) := by
  refine ⟨?_,?_,kernel_idempotent d hd _,directed_margin_safe d hd B req τ C hdir (fun i=>(hC i).2.2.2)⟩
  · let i := Classical.choice (inferInstance : Nonempty I)
    exact (hC i).1.trans ((Set.subset_iUnion C i).trans (kernel_extensive d hd _))
  · have hsub : (⋃ i,C i)⊆U := by
      intro p hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
      exact (hC i).2.1 hi
    have hh := kernel_mono d hd _ _ hsub
    rwa [hU] at hh

def Individual (d : X→X→ℝ) (L U : Set (X×X)) (B : Set W)
    (req : W→Finset (X×X)) (τ : W→ℝ) : Set (X×X) :=
  {a | MSafe d L U B req τ (Kernel d (L∪{a}))}

theorem individually_seed_in (d : X→X→ℝ) (hd : Pseudo d) (L : Set (X×X)) (a : X×X) :
    a∈Kernel d (L∪{a}) := kernel_extensive d hd _ (Or.inr rfl)

theorem margin_safe_subset_individual (d : X→X→ℝ) (hd : Pseudo d) (L U : Set (X×X))
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ) (S : Set (X×X))
    (hS : MSafe d L U B req τ S) : S⊆Individual d L U B req τ := by
  intro a ha
  apply margin_closed_subset_safe d hd L U B req τ _ S hS
  · exact fun p hp=>kernel_extensive d hd _ (Or.inl hp)
  · have hsub : L∪{a}⊆S := by
      intro p hp
      rcases hp with hp | hp
      · exact hS.1 hp
      · have he : p=a := hp
        exact he ▸ ha
    have h := kernel_mono d hd _ _ hsub
    rwa [hS.2.2.1] at h
  · exact kernel_idempotent d hd _

theorem individual_upper (d : X→X→ℝ) (hd : Pseudo d) (L U : Set (X×X))
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ) :
    Individual d L U B req τ⊆U :=
  fun a ha=>ha.2.1 (individually_seed_in d hd L a)

theorem greatest_margin_iff (d : X→X→ℝ) (hd : Pseudo d) (L U : Set (X×X))
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ) :
    (∃ S,MSafe d L U B req τ S ∧ ∀ T,MSafe d L U B req τ T→T⊆S) ↔
      MSafe d L U B req τ (Kernel d (L∪Individual d L U B req τ)) := by
  constructor
  · rintro ⟨S,hS,hG⟩
    apply margin_closed_subset_safe d hd L U B req τ _ S hS
    · exact fun p hp=>kernel_extensive d hd _ (Or.inl hp)
    · have hsub : L∪Individual d L U B req τ⊆S := by
        intro p hp
        rcases hp with hp | hp
        · exact hS.1 hp
        · exact hG _ hp (individually_seed_in d hd L p)
      have h := kernel_mono d hd _ _ hsub
      rwa [hS.2.2.1] at h
    · exact kernel_idempotent d hd _
  · intro h
    refine ⟨_,h,fun T hT=>?_⟩
    exact (margin_safe_subset_individual d hd L U B req τ T hT).trans
      (fun _ hp=>kernel_extensive d hd _ (Or.inr hp))

theorem no_greatest_margin_finite_support (d : X→X→ℝ) (hd : Pseudo d)
    (L U : Set (X×X)) (hLU : L⊆U) (hU : Kernel d U=U)
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (hn : ¬ ∃ S,MSafe d L U B req τ S ∧ ∀ T,MSafe d L U B req τ T→T⊆S) :
    ∃ w∈B,∃ T : Finset (X×X),(T : Set (X×X))⊆Individual d L U B req τ ∧
      ∀ p∈req w,SeedD d (L∪(T : Set (X×X))) p.1 p.2<τ w := by
  classical
  let I := Individual d L U B req τ
  let G := Kernel d (L∪I)
  have hNG : ¬ MSafe d L U B req τ G :=
    fun h=>hn ((greatest_margin_iff d hd L U B req τ).mpr h)
  have hLG : L⊆G := fun p hp=>kernel_extensive d hd _ (Or.inl hp)
  have hGU : G⊆U := by
    have hsub : L∪I⊆U := fun _ hp=>hp.elim (fun h=>hLU h) (fun h=>individual_upper d hd L U B req τ h)
    have h := kernel_mono d hd _ _ hsub
    rwa [hU] at h
  have hK : Kernel d G=G := kernel_idempotent d hd _
  have hm : ¬ MarginSafe d B req τ (L∪I) :=
    fun h=>hNG ⟨hLG,hGU,hK,(margin_safe_kernel d hd B req τ _).mpr h⟩
  obtain ⟨w,hw,T,hT,hlt⟩ := (margin_unsafe_finite_support d hd B req τ _).mp hm
  let S := T.filter fun a=>a∉L
  refine ⟨w,hw,S,?_,?_⟩
  · intro a ha
    obtain ⟨ht,hnl⟩ := Finset.mem_filter.mp ha
    exact (hT ht).resolve_left hnl
  · intro p hp
    have hsub : (T : Set (X×X))⊆L∪(S : Set (X×X)) := by
      intro a ha
      by_cases hl : a∈L
      · exact Or.inl hl
      · exact Or.inr (Finset.mem_filter.mpr ⟨ha,hl⟩)
    exact lt_of_le_of_lt (seedD_anti d hd _ _ hsub p.1 p.2) (hlt p hp)

theorem witness_precludes_greatest_margin (d : X→X→ℝ) (hd : Pseudo d)
    (L U : Set (X×X)) (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ)
    (w : W) (hw : w∈B) (T : Finset (X×X))
    (hT : (T : Set (X×X))⊆Individual d L U B req τ)
    (hbad : ∀ p∈req w,SeedD d (L∪(T : Set (X×X))) p.1 p.2<τ w) :
    ¬ ∃ S,MSafe d L U B req τ S ∧ ∀ R,MSafe d L U B req τ R→R⊆S := by
  rintro ⟨S,hS,hG⟩
  have hsub : L∪(T : Set (X×X))⊆S := by
    intro a ha
    rcases ha with ha | ha
    · exact hS.1 ha
    · exact hG _ (hT ha) (individually_seed_in d hd L a)
  obtain ⟨p,hp,hτ⟩ := hS.2.2.2 w hw
  exact (not_lt_of_ge hτ) (lt_of_le_of_lt (seedD_anti d hd _ _ hsub p.1 p.2) (hbad p hp))

end Margin


section ScalarMargins

theorem anchor_approx (d : X→X→ℝ) (hd : Pseudo d) (a x y : X) :
    d x y-2*d a x≤|d a x-d a y| := by
  have h1 := hd.tri x a y
  rw [hd.symm x a] at h1
  have h2 := le_abs_self (d a y-d a x)
  rw [abs_sub_comm] at h2
  linarith

theorem finite_anchor_margin {W : Type v} (d : X→X→ℝ) (hd : Pseudo d)
    (B : Set W) (req : W→Finset (X×X)) (τ : W→ℝ) (A : Finset X) (ε : ℝ)
    (net : ∀ x,∃ a∈A,d a x≤ε)
    (h : ∀ w∈B,∃ p∈req w,τ w≤d p.1 p.2) :
    ∀ w∈B,∃ p∈req w,∃ a∈A,τ w-2*ε≤|d a p.1-d a p.2| := by
  intro w hw
  obtain ⟨p,hp,hτ⟩ := h w hw
  obtain ⟨a,ha,he⟩ := net p.1
  refine ⟨p,hp,a,ha,?_⟩
  have hb := anchor_approx d hd a p.1 p.2
  linarith

theorem scalar_margin_upper (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X))
    (f : X→ℝ) (hf : AdmittedScalar d f) (hS : ∀ p∈S,f p.1=f p.2) (x y : X) :
    |f x-f y|≤SeedD d S x y :=
  scalar_chain_bound _ f ((edge_admitted_scalar_iff d hd S f).mpr ⟨hf,hS⟩) x y

theorem seed_anchor_original_admitted (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (a : X) :
    AdmittedScalar d (SeedD d S a) ∧ ∀ p∈S,SeedD d S a p.1=SeedD d S a p.2 :=
  (edge_admitted_scalar_iff d hd S _).mp
    (chain_anchor_admitted _ (edge_nonneg d hd S) (edge_symm d hd S) a)

theorem each_pair_optimal_native_scalar (d : X→X→ℝ) (hd : Pseudo d) (S : Set (X×X)) (x y : X) :
    ∃ f : X→ℝ,AdmittedScalar d f ∧ (∀ p∈S,f p.1=f p.2) ∧
      |f x-f y|=SeedD d S x y := by
  obtain ⟨h1,h2⟩ := seed_anchor_original_admitted d hd S x
  exact ⟨_,h1,h2,anchor_attains_chain_value _ (edge_nonneg d hd S) x y⟩

theorem max_pair_attainment_unique_oriented (d : X→X→ℝ) (hd : Pseudo d)
    (M : ℝ) (hM : ∀ x y,d x y≤M)
    (unique : ∀ x y z,d x y=M→d x z=M→y=z)
    (f : X→ℝ) (hf : AdmittedScalar d f) (a b c e : X)
    (hab : f a-f b=M) (hce : f c-f e=M) :
    a=c ∧ b=e := by
  have hbe := (abs_sub_le_iff.mp (hf a e)).1
  have hcb := (abs_sub_le_iff.mp (hf c b)).1
  have h1 : f a=f c := by have := hM a e; have := hM c b; linarith
  have h2 : f b=f e := by linarith
  have hAB : d a b=M := le_antisymm (hM a b) (by
    have h := (abs_sub_le_iff.mp (hf a b)).1; linarith)
  have hAE : d a e=M := le_antisymm (hM a e) (by linarith)
  have hCB : d c b=M := le_antisymm (hM c b) (by linarith)
  have hbe : b=e := unique a b e hAB hAE
  have hac : a=c := unique b a c (by rw [hd.symm b a,hAB]) (by rw [hd.symm b c,hCB])
  exact ⟨hac,hbe⟩

theorem max_pair_attainment_unique_unoriented (d : X→X→ℝ) (hd : Pseudo d)
    (M : ℝ) (hM : ∀ x y,d x y≤M)
    (unique : ∀ x y z,d x y=M→d x z=M→y=z)
    (f : X→ℝ) (hf : AdmittedScalar d f) (a b c e : X)
    (hab : |f a-f b|=M) (hce : |f c-f e|=M) :
    (a=c∧b=e)∨(a=e∧b=c) := by
  rcases le_total (f b) (f a) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    rcases le_total (f e) (f c) with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hce
      exact Or.inl (max_pair_attainment_unique_oriented d hd M hM unique f hf a b c e hab hce)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')] at hce
      exact Or.inr (max_pair_attainment_unique_oriented d hd M hM unique f hf a b e c hab hce)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hab
    rcases le_total (f e) (f c) with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hce
      have hh := max_pair_attainment_unique_oriented d hd M hM unique f hf b a c e hab hce
      exact Or.inr ⟨hh.2,hh.1⟩
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')] at hce
      have hh := max_pair_attainment_unique_oriented d hd M hM unique f hf b a e c hab hce
      exact Or.inl ⟨hh.2,hh.1⟩

theorem pseudo_joint_difference (d : X→X→ℝ) (hd : Pseudo d) (a b x y : X) :
    |d a b-d x y|≤d a x+d b y := by
  have h1 := hd.tri a x b
  have h2 := hd.tri x y b
  have h3 := hd.tri x a y
  have h4 := hd.tri a b y
  rw [hd.symm x a] at h3
  rw [hd.symm y b] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

section Metric
variable [PseudoMetricSpace X]

theorem native_dist_pseudo : Pseudo (dist : X→X→ℝ) :=
  ⟨fun _ _=>dist_nonneg,dist_self,dist_comm,dist_triangle⟩

theorem seedD_joint_lipschitz (S : Set (X×X)) :
    LipschitzWith 2 (fun p : X×X=>SeedD dist S p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Prod.dist_eq]
  have h := pseudo_joint_difference _ (seedD_pseudo _ native_dist_pseudo S) a.1 a.2 b.1 b.2
  have h1 := seedD_le_native _ native_dist_pseudo S a.1 b.1
  have h2 := seedD_le_native _ native_dist_pseudo S a.2 b.2
  have hm1 := le_max_left (dist a.1 b.1) (dist a.2 b.2)
  have hm2 := le_max_right (dist a.1 b.1) (dist a.2 b.2)
  norm_num
  linarith

theorem metric_kernel_closed (S : Set (X×X)) : IsClosed (Kernel dist S) :=
  isClosed_eq (seedD_joint_lipschitz S).continuous continuous_const

end Metric
end ScalarMargins

section ClosedPairMerge
variable {Y : Type v}

def MergePair (a b : Y) (x y : Y) : Prop :=
  x=y∨(x=a∨x=b)∧(y=a∨y=b)

theorem merge_pair_equivalence (a b : Y) : Equivalence (MergePair a b) := by
  constructor
  · exact fun x=>Or.inl rfl
  · intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2,h.1⟩
  · intro x y z h h'
    rcases h with he | h
    · exact he ▸ h'
    · rcases h' with he | h'
      · exact he ▸ Or.inr h
      · exact Or.inr ⟨h.1,h'.2⟩

theorem merge_pair_identifies (a b : Y) : MergePair a b a b :=
  Or.inr ⟨Or.inl rfl,Or.inr rfl⟩

theorem merge_unmarked_preserves (M : Set Y) (a b : Y) (ha : a∉M) (x y : Y)
    (hx : x∈M) (hy : y∈M) :
    MergePair a b x y ↔ x=y := by
  constructor
  · intro h
    rcases h with h | ⟨h1,h2⟩
    · exact h
    · have hb : x=b := h1.resolve_left (fun he=>ha (he ▸ hx))
      have hc : y=b := h2.resolve_left (fun he=>ha (he ▸ hy))
      exact hb.trans hc.symm
  · exact Or.inl

theorem merge_pair_closed [TopologicalSpace Y] [T2Space Y] (a b : Y) :
    IsClosed {p : Y×Y | MergePair a b p.1 p.2} := by
  have he : {p : Y×Y | MergePair a b p.1 p.2}
      =Set.diagonal Y∪(({a,b} : Set Y)×ˢ({a,b} : Set Y)) := by
    ext p; simp [MergePair,Set.mem_diagonal]
  rw [he]
  have hc : IsClosed ({a,b} : Set Y) := by
    simpa only [Set.singleton_union] using (isClosed_singleton (x:=a)).union (isClosed_singleton (x:=b))
  exact isClosed_diagonal.union (hc.prod hc)

end ClosedPairMerge


section CompactAssignments
variable {A : Type u} {I : Type v}

theorem compact_closed_constraints [TopologicalSpace A] [CompactSpace A]
    (C : I→Set A) (hC : ∀ i,IsClosed (C i)) :
    (∃ a,∀ i,a∈C i) ↔ ∀ F : Finset I,∃ a,∀ i∈F,a∈C i := by
  constructor
  · rintro ⟨a,ha⟩ F
    exact ⟨a,fun i _=>ha i⟩
  · intro h
    have hn : (Set.univ ∩ ⋂ i,C i).Nonempty := isCompact_univ.inter_iInter_nonempty C hC (by
      intro F
      obtain ⟨a,ha⟩ := h F
      refine ⟨a,Set.mem_univ _,?_⟩
      simp only [Set.mem_iInter]
      exact ha)
    obtain ⟨a,ha,hC⟩ := hn
    exact ⟨a,Set.mem_iInter.mp hC⟩

variable {Y : Type u} {Z : Type v} [PseudoMetricSpace Z]

theorem fiber_condition_closed (F : Y→Set Z) (hF : ∀ y,IsClosed (F y)) (y : Y) :
    IsClosed {f : Y→Z | f y∈F y} :=
  (hF y).preimage (continuous_apply y)

theorem pair_modulus_condition_closed (b : Y→Y→ℝ) (y z : Y) :
    IsClosed {f : Y→Z | dist (f y) (f z)≤b y z} :=
  isClosed_le ((continuous_apply y).dist (continuous_apply z)) continuous_const

theorem finite_record_condition_closed {n : ℕ} (nodes : Fin n→Y)
    (R : Set (Fin n→Z)) (hR : IsClosed R) :
    IsClosed {f : Y→Z | (fun i=>f (nodes i))∈R} := by
  apply hR.preimage
  exact continuous_pi (fun i=>continuous_apply (nodes i))

theorem compact_modulus_sections [CompactSpace Z] (F : Y→Set Z)
    (hF : ∀ y,IsClosed (F y)) (b : Y→Y→ℝ) :
    (∃ f : Y→Z,(∀ y,f y∈F y) ∧ ∀ y z,dist (f y) (f z)≤b y z) ↔
    ∀ K : Finset Y,∃ f : Y→Z,(∀ y∈K,f y∈F y) ∧
      ∀ y∈K,∀ z∈K,dist (f y) (f z)≤b y z := by
  classical
  constructor
  · rintro ⟨f,hf,hb⟩ K
    exact ⟨f,fun y _=>hf y,fun y _ z _=>hb y z⟩
  · intro h
    let C : Y⊕(Y×Y)→Set (Y→Z) := Sum.elim
      (fun y=>{f | f y∈F y})
      (fun p=>{f | dist (f p.1) (f p.2)≤b p.1 p.2})
    have hc : ∀ i,IsClosed (C i) := by
      intro i
      cases i with
      | inl y => exact fiber_condition_closed F hF y
      | inr p => exact pair_modulus_condition_closed b p.1 p.2
    have hf : ∀ H : Finset (Y⊕(Y×Y)),∃ f : Y→Z,∀ i∈H,f∈C i := by
      intro H
      let nodes : Y⊕(Y×Y)→Finset Y := Sum.elim (fun y=>{y}) (fun p=>{p.1,p.2})
      let K := H.biUnion nodes
      obtain ⟨f,hF,hB⟩ := h K
      refine ⟨f,?_⟩
      intro i hi
      cases i with
      | inl y =>
        exact hF y (Finset.mem_biUnion.mpr ⟨Sum.inl y,hi,by simp [nodes]⟩)
      | inr p =>
        exact hB p.1 (Finset.mem_biUnion.mpr ⟨Sum.inr p,hi,by simp [nodes]⟩)
          p.2 (Finset.mem_biUnion.mpr ⟨Sum.inr p,hi,by simp [nodes]⟩)
    obtain ⟨f,hf⟩ := (compact_closed_constraints C hc).mpr hf
    exact ⟨f,fun y=>hf (Sum.inl y),fun y z=>hf (Sum.inr (y,z))⟩

end CompactAssignments

end MetricObservation
