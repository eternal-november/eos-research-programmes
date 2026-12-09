import Mathlib
open Set Filter
namespace ScaleSeam

section Basic
variable {S K : Type*} {X : S → Type*} [MetricSpace K]

def RecordLimit (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s → K) : Set K :=
  {a | ∀ ε : ℝ, 0<ε → ∀ᶠ s in l, ∃ x∈D s, dist (c s x) a < ε}

def Qualified (D : ∀ s, Set (X s)) (r : ∀ s, X s → ℝ) (s : S) : Set (X s) :=
  {x∈D s | r s x=0}

def DefectApprox (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (r : ∀ s, X s→ℝ) (ρ : K→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ s in l, ∀ x∈D s, dist (r s x) (ρ (c s x))<ε

def Repair (l : Filter S) (D Z : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (r : ∀ s, X s→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ s in l,
    ∀ x∈D s, r s x<δ → ∃ y∈Z s, dist (c s y) (c s x)<ε

theorem RecordLimit_filter (l l' : Filter S) (h : l'≤l)
    (D : ∀ s, Set (X s)) (c : ∀ s, X s→K) :
    RecordLimit l D c ⊆ RecordLimit l' D c := by
  intro a ha ε hε
  exact (ha ε hε).filter_mono h

theorem RecordLimit_dom (l : Filter S) (D E : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (h : ∀ᶠ s in l, D s⊆E s) :
    RecordLimit l D c ⊆ RecordLimit l E c := by
  intro a ha ε hε
  filter_upwards [ha ε hε, h] with s hs he
  obtain ⟨x,hx,hn⟩ := hs
  exact ⟨x,he hx,hn⟩

theorem RecordLimit_closed (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) : IsClosed (RecordLimit l D c) := by
  rw [←closure_subset_iff_isClosed]
  intro a ha ε hε
  obtain ⟨b,hb,hab⟩ := Metric.mem_closure_iff.mp ha (ε/2) (by positivity)
  filter_upwards [hb (ε/2) (by positivity)] with s hs
  obtain ⟨x,hx,hxb⟩ := hs
  refine ⟨x,hx,?_⟩
  have h := dist_triangle (c s x) b a
  rw [dist_comm b a] at h
  linarith

theorem repair_filter (l l' : Filter S) (h : l'≤l)
    (D Z : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (r : ∀ s, X s→ℝ) (hr : Repair l D Z c r) : Repair l' D Z c r := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := hr ε hε
  exact ⟨δ,hδ,hc.filter_mono h⟩

theorem qualified_limit_upper (l : Filter S) [l.NeBot] (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hc : Continuous ρ) (ha : DefectApprox l D c r ρ) :
    RecordLimit l (Qualified D r) c ⊆ {a∈RecordLimit l D c | ρ a=0} := by
  intro a h
  refine ⟨(RecordLimit_dom l _ D c (Eventually.of_forall (by intro s x hx; exact hx.1))) h,?_⟩
  by_contra hn
  let e := |ρ a|/3
  have he : 0<e := by dsimp [e]; exact div_pos (abs_pos.mpr hn) (by norm_num)
  obtain ⟨δ,hδ,hρ⟩ := Metric.continuousAt_iff.mp hc.continuousAt e he
  obtain ⟨s,hs,hap⟩ := ((h δ hδ).and (ha e he)).exists
  obtain ⟨x,hx,hnx⟩ := hs
  have hh := hρ hnx
  have hrr := hap x hx.1
  have hx0 : r s x=0 := hx.2
  rw [hx0] at hrr
  have ht := dist_triangle (0:ℝ) (ρ (c s x)) (ρ a)
  have hdist : dist (0:ℝ) (ρ a)=|ρ a| := by simp [Real.dist_eq]
  rw [hdist] at ht
  dsimp [e] at he hh hrr
  linarith

theorem qualified_limit_lower (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hc : Continuous ρ) (ha : DefectApprox l D c r ρ)
    (hr : Repair l D (Qualified D r) c r) :
    {a∈RecordLimit l D c | ρ a=0} ⊆ RecordLimit l (Qualified D r) c := by
  rintro a ⟨h,ha0⟩ ε hε
  obtain ⟨δ,hδ,hrep⟩ := hr (ε/2) (by positivity)
  obtain ⟨η,hη,hρ⟩ := Metric.continuousAt_iff.mp hc.continuousAt (δ/3) (by positivity)
  let q := min η (ε/2)
  have hq : 0<q := by dsimp [q]; positivity
  filter_upwards [h q hq,ha (δ/3) (by positivity),hrep] with s hs hap hrepair
  obtain ⟨x,hx,hxnear⟩ := hs
  have hnη : dist (c s x) a < η := hxnear.trans_le (min_le_left _ _)
  have hnε : dist (c s x) a < ε/2 := hxnear.trans_le (min_le_right _ _)
  have hρx := hρ hnη
  rw [ha0] at hρx
  have hrx := hap x hx
  have ht : dist (r s x) 0<δ := lt_of_le_of_lt (dist_triangle _ (ρ (c s x)) _) (by linarith)
  rw [Real.dist_eq,sub_zero] at ht
  have hdef : r s x<δ := (le_abs_self _).trans_lt ht
  obtain ⟨y,hy,hd⟩ := hrepair x hx hdef
  exact ⟨y,hy,(dist_triangle _ (c s x) _).trans_lt (by linarith)⟩

theorem qualified_limit_exact (l : Filter S) [l.NeBot] (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hc : Continuous ρ) (ha : DefectApprox l D c r ρ)
    (hr : Repair l D (Qualified D r) c r) :
    RecordLimit l (Qualified D r) c = {a∈RecordLimit l D c | ρ a=0} :=
  Subset.antisymm (qualified_limit_upper l D c r ρ hc ha)
    (qualified_limit_lower l D c r ρ hc ha hr)
end Basic

section Product
variable {S I : Type*} [Fintype I] {X : I → S → Type*} {K : I → Type*}
  [∀ i, MetricSpace (K i)]

def ProductDomain (D : ∀ i s, Set (X i s)) (s : S) : Set (∀ i, X i s) :=
  {x | ∀ i, x i∈D i s}

def ProductRecord (c : ∀ i s, X i s→K i) (s : S) (x : ∀ i, X i s) : ∀ i, K i :=
  fun i => c i s (x i)

theorem shared_schedule_product (l : Filter S) (D : ∀ i s, Set (X i s))
    (c : ∀ i s, X i s→K i) (a : ∀ i, K i) :
    a∈RecordLimit l (ProductDomain D) (ProductRecord c) ↔
    ∀ i, a i∈RecordLimit l (D i) (c i) := by
  constructor
  · intro h i ε hε
    filter_upwards [h ε hε] with s hs
    obtain ⟨x,hx,hd⟩ := hs
    exact ⟨x i,hx i,(dist_pi_lt_iff hε).mp hd i⟩
  · intro h ε hε
    have ha : ∀ᶠ s in l, ∀ i, ∃ x∈D i s, dist (c i s x) (a i)<ε :=
      eventually_all.mpr (fun i => h i ε hε)
    filter_upwards [ha] with s hs
    choose x hx hdist using hs
    exact ⟨x,hx,(dist_pi_lt_iff hε).mpr hdist⟩

theorem joint_local_seam (l : Filter S) [l.NeBot] (D : ∀ i s, Set (X i s))
    (c : ∀ i s, X i s→K i) (r : ∀ s, (∀ i, X i s)→ℝ) (ρ : (∀ i, K i)→ℝ)
    (hc : Continuous ρ)
    (ha : DefectApprox l (ProductDomain D) (ProductRecord c) r ρ)
    (hr : Repair l (ProductDomain D) (Qualified (ProductDomain D) r) (ProductRecord c) r) :
    RecordLimit l (Qualified (ProductDomain D) r) (ProductRecord c) =
      {a | (∀ i, a i∈RecordLimit l (D i) (c i)) ∧ ρ a=0} := by
  rw [qualified_limit_exact l _ _ _ _ hc ha hr]
  ext a
  exact and_congr (shared_schedule_product l D c a) Iff.rfl
end Product

end ScaleSeam

namespace ScaleSeam
section PairGerm
variable {S W K : Type*} [MetricSpace K]

theorem pair_germ_exists (l : Filter S) (σ : W→S) (q : W→K) (B : Set W) (a : K)
    (h : ∀ ε : ℝ, 0<ε → ∀ A∈l, ∃ w∈B, σ w∈A ∧ dist (q w) a<ε) :
    ∃ U : Ultrafilter W, Tendsto σ (U : Filter W) l ∧
      Tendsto q (U : Filter W) (nhds a) ∧ B∈(U : Filter W) := by
  let J := (comap σ l ⊓ comap q (nhds a)) ⊓ 𝓟 B
  have hJ : J.NeBot := by
    apply inf_neBot_iff.mpr
    intro C hC E hE
    obtain ⟨C1,hC1,C2,hC2,rfl⟩ := mem_inf_iff.mp hC
    obtain ⟨A,hA,hAsub⟩ := mem_comap.mp hC1
    obtain ⟨N,hN,hNsub⟩ := mem_comap.mp hC2
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
    obtain ⟨w,hw,hσ,hq⟩ := h ε hε A hA
    exact ⟨w,⟨hAsub hσ,hNsub (hball hq)⟩,mem_principal.mp hE hw⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le J
  have ha : (U : Filter W)≤comap σ l := hU.trans (inf_le_left.trans inf_le_left)
  have hb : (U : Filter W)≤comap q (nhds a) := hU.trans (inf_le_left.trans inf_le_right)
  have hc : (U : Filter W)≤𝓟 B := hU.trans inf_le_right
  exact ⟨U,map_le_iff_le_comap.mpr ha,map_le_iff_le_comap.mpr hb,le_principal_iff.mp hc⟩

theorem every_ultra_eventual (l : Filter S) (p : S→Prop)
    (h : ∀ U : Ultrafilter S, (U:Filter S)≤l → ∀ᶠ s in (U:Filter S), p s) :
    ∀ᶠ s in l, p s := by
  classical
  by_contra hn
  let B : Set S := {s | ¬p s}
  let F := l ⊓ 𝓟 B
  have hF : F.NeBot := by
    apply inf_neBot_iff.mpr
    intro A hA C hC
    have hBC : B ⊆ C := mem_principal.mp hC
    by_contra! hnone
    apply hn
    exact mem_of_superset hA (by
      intro s hs
      by_contra hns
      have hmem : s∈A∩C := ⟨hs,hBC hns⟩
      rw [hnone] at hmem
      exact hmem)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le F
  have hp := h U (hU.trans inf_le_left)
  have hb : B∈(U:Filter S) := le_principal_iff.mp (hU.trans inf_le_right)
  obtain ⟨s,hs,hns⟩ := (hp.and (show ∀ᶠ s in (U:Filter S), ¬p s from hb)).exists
  exact hns hs

theorem every_ultra_eventual_iff (l : Filter S) (p : S→Prop) :
    (∀ᶠ s in l,p s) ↔ ∀ U : Ultrafilter S, (U:Filter S)≤l →
      ∀ᶠ s in (U:Filter S),p s := by
  exact ⟨fun h U hU => h.filter_mono hU,every_ultra_eventual l p⟩
end PairGerm

section Compact
variable {S K : Type*} {X : S→Type*} [MetricSpace K]

def ActualPairs (D : ∀ s, Set (X s)) : Set (Sigma X) :=
  {x | x.2∈D x.1}

def Outer (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K) : Set K :=
  {a | ∀ ε : ℝ, 0<ε → ∀ A∈l, ∃ s∈A, ∃ x∈D s, dist (c s x) a<ε}

theorem pair_record_limit (V : Ultrafilter (Sigma X)) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (a : K) (hD : ActualPairs D∈(V:Filter (Sigma X)))
    (hc : Tendsto (fun x : Sigma X => c x.1 x.2) (V:Filter (Sigma X)) (nhds a)) :
    a∈RecordLimit (V.map Sigma.fst : Filter S) D c := by
  intro ε hε
  change ∀ᶠ x : Sigma X in (V:Filter (Sigma X)),
    ∃ y∈D x.1, dist (c x.1 y) a<ε
  filter_upwards [hD, Metric.tendsto_nhds.mp hc ε hε] with x hx hn
  exact ⟨x.2,hx,hn⟩

theorem outer_iff_ultra (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (a : K) :
    a∈Outer l D c ↔ ∃ U : Ultrafilter S, (U:Filter S)≤l ∧
      a∈RecordLimit (U:Filter S) D c := by
  constructor
  · intro h
    have hf : ∀ ε : ℝ, 0<ε → ∀ A∈l,
        ∃ x∈ActualPairs D, Sigma.fst x∈A ∧ dist (c x.1 x.2) a<ε := by
      intro ε hε A hA
      obtain ⟨s,hs,x,hx,hn⟩ := h ε hε A hA
      exact ⟨⟨s,x⟩,hx,hs,hn⟩
    obtain ⟨V,hV,hcv,hDV⟩ := pair_germ_exists l Sigma.fst
      (fun x : Sigma X => c x.1 x.2) (ActualPairs D) a hf
    exact ⟨V.map Sigma.fst,hV,pair_record_limit V D c a hDV hcv⟩
  · rintro ⟨U,hU,h⟩ ε hε A hA
    have hAU : A∈(U:Filter S) := hU hA
    obtain ⟨s,hs,hx⟩ := ((show ∀ᶠ s in (U:Filter S), s∈A from hAU).and (h ε hε)).exists
    exact ⟨s,hs,hx⟩

theorem inner_iff_all_ultra (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (a : K) :
    a∈RecordLimit l D c ↔ ∀ U : Ultrafilter S, (U:Filter S)≤l →
      a∈RecordLimit (U:Filter S) D c := by
  constructor
  · intro h U hu
    exact RecordLimit_filter _ _ hu D c h
  · intro h ε hε
    apply every_ultra_eventual
    intro U hU
    exact h U hU ε hε

theorem not_repair_pairs (l : Filter S) (D Z : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (hn : ¬Repair l D Z c r) :
    ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0<δ → ∀ A∈l,
      ∃ s∈A, ∃ x∈D s, r s x<δ ∧ ∀ y∈Z s, ε≤dist (c s y) (c s x) := by
  classical
  unfold Repair at hn
  push_neg at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  refine ⟨ε,hε,?_⟩
  intro δ hδ A hA
  exact frequently_iff.mp (hbad δ hδ) hA

variable [CompactSpace K]
theorem uniform_repair_necessary (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hρ : Continuous ρ) (ha : DefectApprox l D c r ρ)
    (hr : ∀ s x, 0≤r s x)
    (he : ∀ U : Ultrafilter S, (U:Filter S)≤l →
      {a∈RecordLimit (U:Filter S) D c | ρ a=0} ⊆
        RecordLimit (U:Filter S) (Qualified D r) c) :
    Repair l D (Qualified D r) c r := by
  by_contra hn
  obtain ⟨ε,hε,hbad⟩ := not_repair_pairs l D (Qualified D r) c r hn
  let B : Set (Sigma X) := {x | x.2∈D x.1 ∧
    ∀ y∈Qualified D r x.1, ε≤dist (c x.1 y) (c x.1 x.2)}
  have hb : ∀ δ : ℝ, 0<δ → ∀ A∈l, ∃ x∈B,
      Sigma.fst x∈A ∧ dist (r x.1 x.2) 0<δ := by
    intro δ hδ A hA
    obtain ⟨s,hs,x,hx,hres,havoid⟩ := hbad δ hδ A hA
    exact ⟨⟨s,x⟩,⟨hx,havoid⟩,hs,by simpa [Real.dist_eq,abs_of_nonneg (hr s x)] using hres⟩
  obtain ⟨V,hscale,hres,hBV⟩ := pair_germ_exists l Sigma.fst
    (fun x : Sigma X => r x.1 x.2) B 0 hb
  let U := V.map Sigma.fst
  have hU : (U:Filter S)≤l := hscale
  have hD : ActualPairs D∈(V:Filter (Sigma X)) :=
    mem_of_superset hBV (fun _ hx => hx.1)
  let q := fun x : Sigma X => c x.1 x.2
  obtain ⟨a,_,hq⟩ := isCompact_univ.ultrafilter_le_nhds (V.map q) (by simp)
  have hq' : Tendsto q (V:Filter (Sigma X)) (nhds a) := hq
  have ha' : a∈RecordLimit (U:Filter S) D c := pair_record_limit V D c a hD hq'
  have hzero : ρ a=0 := by
    by_contra hz
    let e := |ρ a|/4
    have he' : 0<e := by dsimp [e]; exact div_pos (abs_pos.mpr hz) (by norm_num)
    have ht : Tendsto (fun x : Sigma X => ρ (q x)) (V:Filter (Sigma X)) (nhds (ρ a)) :=
      hρ.continuousAt.tendsto.comp hq'
    have h1 := Metric.tendsto_nhds.mp hres e he'
    have h2 := Metric.tendsto_nhds.mp ht e he'
    have h3 := hscale.eventually (ha e he')
    obtain ⟨x,hx,hres',hnear',hap⟩ := ((show ∀ᶠ x in (V:Filter (Sigma X)), x∈ActualPairs D from hD).and (h1.and (h2.and h3))).exists
    have h4 := hap x.2 hx
    have h5 := dist_triangle (0:ℝ) (r x.1 x.2) (ρ a)
    have h6 := dist_triangle (r x.1 x.2) (ρ (q x)) (ρ a)
    have hdist : dist (0:ℝ) (ρ a)=|ρ a| := by simp [Real.dist_eq]
    rw [hdist,dist_comm (0:ℝ)] at h5
    change dist (r x.1 x.2) (ρ (q x))<e at h4
    dsimp [e] at hres' hnear' h4
    linarith only [hres',hnear',h4,h5,h6,abs_pos.mpr hz]
  have hz : a∈RecordLimit (U:Filter S) (Qualified D r) c := he U hU ⟨ha',hzero⟩
  have hhit := hz (ε/3) (by positivity)
  change ∀ᶠ x : Sigma X in (V:Filter (Sigma X)),
    ∃ y∈Qualified D r x.1, dist (c x.1 y) a<ε/3 at hhit
  obtain ⟨x,hx,hqnear,hy⟩ := ((show ∀ᶠ x in (V:Filter (Sigma X)), x∈B from hBV).and ((Metric.tendsto_nhds.mp hq' (ε/3) (by positivity)).and hhit)).exists
  obtain ⟨y,hy,hyn⟩ := hy
  have h1 := hx.2 y hy
  have h2 := dist_triangle (c x.1 y) a (c x.1 x.2)
  change dist (c x.1 x.2) a < ε/3 at hqnear
  rw [dist_comm a] at h2
  linarith only [h1,h2,hyn,hqnear,hε]

theorem uniform_repair_iff_all_germs (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hρ : Continuous ρ) (ha : DefectApprox l D c r ρ)
    (hr : ∀ s x, 0≤r s x) :
    Repair l D (Qualified D r) c r ↔
    ∀ U : Ultrafilter S, (U:Filter S)≤l →
      RecordLimit (U:Filter S) (Qualified D r) c =
        {a∈RecordLimit (U:Filter S) D c | ρ a=0} := by
  constructor
  · intro h U hU
    apply qualified_limit_exact _ D c r ρ hρ
    · intro ε hε
      exact (ha ε hε).filter_mono hU
    · exact repair_filter _ _ hU D _ c r h
  · intro h
    apply uniform_repair_necessary l D c r ρ hρ ha hr
    intro U hU
    rw [h U hU]
end Compact
end ScaleSeam

namespace ScaleSeam
section Readout
variable {S K Y : Type*} {X : S→Type*} [MetricSpace K] [MetricSpace Y]

def ReadApprox (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→Y) (p : ∀ s, X s→Y) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ s in l, ∀ x∈D s, dist (p s x) (P (c s x))<ε

theorem readout_forward (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→Y) (p : ∀ s, X s→Y) (hP : Continuous P) (h : ReadApprox l D c P p) :
    P '' RecordLimit l D c ⊆ RecordLimit l D p := by
  rintro y ⟨a,ha,rfl⟩
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hP.continuousAt (ε/2) (by positivity)
  filter_upwards [ha δ hδ,h (ε/2) (by positivity)] with s hs hap
  obtain ⟨x,hx,hn⟩ := hs
  exact ⟨x,hx,(dist_triangle _ (P (c s x)) _).trans_lt (by linarith [hap x hx,hc hn])⟩

theorem pair_readout_tendsto (l : Filter S) (V : Ultrafilter (Sigma X))
    (D : ∀ s, Set (X s)) (c : ∀ s, X s→K) (P : K→Y) (p : ∀ s, X s→Y)
    (hP : Continuous P) (h : ReadApprox l D c P p)
    (hscale : Tendsto Sigma.fst (V:Filter (Sigma X)) l)
    (hD : ActualPairs D ∈ (V:Filter (Sigma X))) (a : K)
    (hrec : Tendsto (fun x : Sigma X => c x.1 x.2) (V:Filter (Sigma X)) (nhds a)) :
    Tendsto (fun x : Sigma X => p x.1 x.2) (V:Filter (Sigma X)) (nhds (P a)) := by
  have hc : Tendsto (fun x : Sigma X => P (c x.1 x.2))
    (V:Filter (Sigma X)) (nhds (P a)) := hP.continuousAt.tendsto.comp hrec
  apply hc.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(show ∀ᶠ x : Sigma X in (V:Filter (Sigma X)), x∈ActualPairs D from hD),
    hscale.eventually (h ε hε)] with x hx hn
  have h1 := hn x.2 hx
  simpa [Real.dist_eq,abs_of_nonneg (dist_nonneg : 0≤dist (P (c x.1 x.2)) (p x.1 x.2)),
    dist_comm] using h1

variable [CompactSpace K]
theorem readout_reverse (U : Ultrafilter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→Y) (p : ∀ s, X s→Y) (hP : Continuous P) (h : ReadApprox (U:Filter S) D c P p) :
    RecordLimit (U:Filter S) D p ⊆ P '' RecordLimit (U:Filter S) D c := by
  intro y hy
  have hf : ∀ ε : ℝ, 0<ε → ∀ A∈(U:Filter S),
    ∃ x∈ActualPairs D, Sigma.fst x∈A ∧ dist (p x.1 x.2) y<ε := by
    intro ε hε A hA
    obtain ⟨s,hs,x,hx,hn⟩ :=
      ((show ∀ᶠ s in (U:Filter S),s∈A from hA).and (hy ε hε)).exists
    exact ⟨⟨s,x⟩,hx,hs,hn⟩
  obtain ⟨V,hscale,hp,hD⟩ := pair_germ_exists (U:Filter S) Sigma.fst
    (fun x : Sigma X => p x.1 x.2) (ActualPairs D) y hf
  have hU : V.map Sigma.fst=U := Ultrafilter.eq_of_le hscale
  obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds
    (V.map (fun x : Sigma X => c x.1 x.2)) (by simp)
  have ha' : Tendsto (fun x : Sigma X => c x.1 x.2) (V:Filter (Sigma X)) (nhds a) := ha
  have hc := pair_record_limit V D c a hD ha'
  rw [hU] at hc
  have hp' := pair_readout_tendsto _ V D c P p hP h hscale hD a ha'
  exact ⟨a,hc,tendsto_nhds_unique hp' hp⟩

theorem readout_exact (U : Ultrafilter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→Y) (p : ∀ s, X s→Y) (hP : Continuous P) (h : ReadApprox (U:Filter S) D c P p) :
    RecordLimit (U:Filter S) D p = P '' RecordLimit (U:Filter S) D c :=
  Subset.antisymm (readout_reverse U D c P p hP h) (readout_forward _ D c P p hP h)

theorem joint_readout_exact (U : Ultrafilter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (P : K→Y) (p : ∀ s, X s→Y) (hr : Continuous ρ)
    (ha : DefectApprox (U:Filter S) D c r ρ)
    (hrep : Repair (U:Filter S) D (Qualified D r) c r)
    (hP : Continuous P) (hp : ReadApprox (U:Filter S) (Qualified D r) c P p) :
    RecordLimit (U:Filter S) (Qualified D r) p =
      P '' {a∈RecordLimit (U:Filter S) D c | ρ a=0} := by
  rw [readout_exact U _ c P p hP hp,qualified_limit_exact _ D c r ρ hr ha hrep]
end Readout

section Gap
variable {S K : Type*} {X : S→Type*} [MetricSpace K]

def NearGap (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (g : ∀ s, X s→ℝ) : Set K :=
  {a | ∀ ε : ℝ, 0<ε → ∀ᶠ s in l,
    ∃ x∈D s, dist (c s x) a<ε ∧ g s x<ε}

theorem near_gap_lower (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (g : ∀ s, X s→ℝ) (ρ : K→ℝ) (hρ : Continuous ρ)
    (ha : DefectApprox l D c g ρ) :
    {a∈RecordLimit l D c | ρ a=0} ⊆ NearGap l D c g := by
  rintro a ⟨h,ha0⟩ ε hε
  obtain ⟨δ,hδ,hρ⟩ := Metric.continuousAt_iff.mp hρ.continuousAt (ε/3) (by positivity)
  let q := min δ ε
  filter_upwards [h q (by dsimp [q]; positivity),ha (ε/3) (by positivity)] with s hs hap
  obtain ⟨x,hx,hn⟩ := hs
  have hnδ : dist (c s x) a<δ := hn.trans_le (min_le_left _ _)
  have hnorm := hρ hnδ
  rw [ha0] at hnorm
  have h1 := hap x hx
  have h2 : dist (g s x) 0 < ε := (dist_triangle _ (ρ (c s x)) _).trans_lt (by linarith)
  rw [Real.dist_eq,sub_zero] at h2
  exact ⟨x,hx,hn.trans_le (min_le_right _ _),(le_abs_self _).trans_lt h2⟩

theorem near_gap_upper (l : Filter S) [l.NeBot] (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (g : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hg : ∀ s x, 0≤g s x) (hρ : Continuous ρ) (ha : DefectApprox l D c g ρ) :
    NearGap l D c g ⊆ {a∈RecordLimit l D c | ρ a=0} := by
  intro a h
  refine ⟨?_,?_⟩
  · intro ε hε
    filter_upwards [h ε hε] with s hs
    obtain ⟨x,hx,hn,hg⟩ := hs
    exact ⟨x,hx,hn⟩
  · by_contra hzero
    let e := |ρ a|/4
    have he : 0<e := by dsimp [e]; exact div_pos (abs_pos.mpr hzero) (by norm_num)
    obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hρ.continuousAt e he
    let q := min δ e
    obtain ⟨s,hs,hap⟩ := ((h q (by dsimp [q]; positivity)).and (ha e he)).exists
    obtain ⟨x,hx,hn,hgq⟩ := hs
    have hnδ : dist (c s x) a<δ := hn.trans_le (min_le_left _ _)
    have h1 := hc hnδ
    have h2 := hap x hx
    have h3 : dist (0:ℝ) (g s x)<e := by
      rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (hg s x)]
      exact hgq.trans_le (min_le_right _ _)
    have h4 := dist_triangle (0:ℝ) (g s x) (ρ a)
    have h5 := dist_triangle (g s x) (ρ (c s x)) (ρ a)
    have heq : dist (0:ℝ) (ρ a)=|ρ a| := by simp [Real.dist_eq]
    rw [heq] at h4
    dsimp [e] at h1 h2 h3
    linarith only [h1,h2,h3,h4,h5,abs_pos.mpr hzero]

theorem near_gap_exact (l : Filter S) [l.NeBot] (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (g : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hg : ∀ s x, 0≤g s x) (hρ : Continuous ρ) (ha : DefectApprox l D c g ρ) :
    NearGap l D c g = {a∈RecordLimit l D c | ρ a=0} :=
  Subset.antisymm (near_gap_upper l D c g ρ hg hρ ha) (near_gap_lower l D c g ρ hρ ha)

theorem exact_gap_witnesses (l : Filter S) [l.NeBot] (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (g : ∀ s, X s→ℝ) (ρ : K→ℝ)
    (hg : ∀ s x, 0≤g s x) (hρ : Continuous ρ) (ha : DefectApprox l D c g ρ)
    (hr : Repair l D (Qualified D g) c g) :
    NearGap l D c g = RecordLimit l (Qualified D g) c := by
  rw [near_gap_exact l D c g ρ hg hρ ha,qualified_limit_exact l D c g ρ hρ ha hr]

end Gap
end ScaleSeam

namespace ScaleSeam
section Certificates
variable {S K : Type*} {X : S→Type*} [MetricSpace K]

theorem repair_from_scaled_bound (l : Filter S) (D Z : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (M : ℝ) (hM : 0≤M)
    (h : ∀ᶠ s in l, ∀ x∈D s, ∃ y∈Z s, dist (c s y) (c s x)≤M*r s x) :
    Repair l D Z c r := by
  intro ε hε
  let δ := ε/(1+M)
  have hden : 0<1+M := by linarith
  have hδ : 0<δ := div_pos hε hden
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with s hs x hx hr
  obtain ⟨y,hy,hnear⟩ := hs x hx
  have h1 := mul_le_mul_of_nonneg_left hr.le hM
  have heq : δ*(1+M)=ε := div_mul_cancel₀ _ (ne_of_gt hden)
  exact ⟨y,hy,by nlinarith⟩

theorem repair_from_germ_repairs (l : Filter S) (D Z : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (hr : ∀ s x, 0≤r s x)
    (h : ∀ U : Ultrafilter S, (U:Filter S)≤l → Repair (U:Filter S) D Z c r) :
    Repair l D Z c r := by
  by_contra hn
  obtain ⟨ε,hε,hbad⟩ := not_repair_pairs l D Z c r hn
  let B : Set (Sigma X) := {x | x.2∈D x.1 ∧
    ∀ y∈Z x.1, ε≤dist (c x.1 y) (c x.1 x.2)}
  have hb : ∀ δ : ℝ, 0<δ → ∀ A∈l, ∃ x∈B,
      x.1∈A ∧ dist (r x.1 x.2) 0<δ := by
    intro δ hδ A hA
    obtain ⟨s,hs,x,hx,hres,havoid⟩ := hbad δ hδ A hA
    exact ⟨⟨s,x⟩,⟨hx,havoid⟩,hs,by simpa [Real.dist_eq,abs_of_nonneg (hr s x)] using hres⟩
  obtain ⟨V,hscale,hd,hB⟩ := pair_germ_exists l Sigma.fst
    (fun x : Sigma X => r x.1 x.2) B 0 hb
  let U := V.map Sigma.fst
  obtain ⟨δ,hδ,hrep⟩ := h U hscale ε hε
  change ∀ᶠ x : Sigma X in (V:Filter (Sigma X)),
    ∀ y∈D x.1, r x.1 y<δ → ∃ z∈Z x.1, dist (c x.1 z) (c x.1 y)<ε at hrep
  obtain ⟨x,hx,hres,hre⟩ := ((show ∀ᶠ x in (V:Filter (Sigma X)),x∈B from hB).and
    ((Metric.tendsto_nhds.mp hd δ hδ).and hrep)).exists
  have hrx : r x.1 x.2<δ := by rwa [Real.dist_eq,sub_zero,abs_of_nonneg (hr x.1 x.2)] at hres
  obtain ⟨z,hz,hn⟩ := hre x.2 hx.1 hrx
  exact (not_lt_of_ge (hx.2 z hz)) hn

theorem repair_iff_germ_repairs (l : Filter S) (D Z : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (r : ∀ s, X s→ℝ) (hr : ∀ s x, 0≤r s x) :
    Repair l D Z c r ↔
    ∀ U : Ultrafilter S, (U:Filter S)≤l → Repair (U:Filter S) D Z c r :=
  ⟨fun h _ hU => repair_filter _ _ hU D Z c r h,repair_from_germ_repairs l D Z c r hr⟩

variable [CompactSpace K]
theorem varying_gap_profiles_iff (l : Filter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (g : ∀ s, X s→ℝ) (ρ : Ultrafilter S→K→ℝ)
    (hg : ∀ s x, 0≤g s x)
    (hc : ∀ U : Ultrafilter S, (U:Filter S)≤l → Continuous (ρ U))
    (ha : ∀ U : Ultrafilter S, (U:Filter S)≤l → DefectApprox (U:Filter S) D c g (ρ U)) :
    Repair l D (Qualified D g) c g ↔
      ∀ U : Ultrafilter S, (U:Filter S)≤l →
      NearGap (U:Filter S) D c g = RecordLimit (U:Filter S) (Qualified D g) c := by
  constructor
  · intro h U hU
    exact exact_gap_witnesses _ D c g (ρ U) hg (hc U hU) (ha U hU)
      (repair_filter _ _ hU D _ c g h)
  · intro h
    apply repair_from_germ_repairs l D _ c g hg
    intro U hU
    apply (uniform_repair_iff_all_germs (U:Filter S) D c g (ρ U) (hc U hU) (ha U hU) hg).mpr
    intro V hV
    have hVU := Ultrafilter.eq_of_le hV
    subst V
    rw [←h U hU,near_gap_exact _ D c g (ρ U) hg (hc U hU) (ha U hU)]
end Certificates

section Scalar
variable {S K : Type*} {X : S→Type*} [MetricSpace K]
omit [MetricSpace K] in
theorem scalar_gap_approx (l : Filter S) (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→ℝ) (p : ∀ s, X s→ℝ) (m : S→ℝ) (v : ℝ)
    (ha : ReadApprox l D c P p) (hm : Tendsto m l (nhds v)) :
    DefectApprox l D c (fun s x => p s x-m s) (fun a=>P a-v) := by
  intro ε hε
  filter_upwards [ha (ε/2) (by positivity),Metric.tendsto_nhds.mp hm (ε/2) (by positivity)]
    with s hs hms x hx
  have ha' := hs x hx
  rw [Real.dist_eq] at ha' hms ⊢
  calc
    |p s x-m s-(P (c s x)-v)|=|(p s x-P (c s x))-(m s-v)| := by congr 1; ring
    _≤|p s x-P (c s x)|+|m s-v| := abs_sub _ _
    _<ε := by linarith

theorem scalar_lower_from_actual_germ (U : Ultrafilter S) (D : ∀ s, Set (X s))
    (c : ∀ s, X s→K) (P : K→ℝ) (p : ∀ s, X s→ℝ)
    (m : S→ℝ) (v : ℝ) (hm : Tendsto m (U:Filter S) (nhds v))
    (hP : Continuous P) (ha : ReadApprox (U:Filter S) D c P p)
    (hl : ∀ᶠ s in (U:Filter S), ∀ x∈D s,m s≤p s x)
    (a : K) (h : a∈RecordLimit (U:Filter S) D c) : v≤P a := by
  have hq : P a∈RecordLimit (U:Filter S) D p := readout_forward _ D c P p hP ha
    ⟨a,h,rfl⟩
  by_contra! hn
  let e := (v-P a)/3
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨s,hs,hnear,hlow⟩ :=
    ((Metric.tendsto_nhds.mp hm e he).and ((hq e he).and hl)).exists
  obtain ⟨x,hx,hp⟩ := hnear
  have hh := hlow x hx
  rw [Real.dist_eq] at hs hp
  have h1 := (abs_lt.mp hs).1
  have h2 := (abs_lt.mp hp).2
  dsimp [e] at h1 h2
  linarith

variable [CompactSpace K]
theorem scalar_limit_min_has_actual_profile (U : Ultrafilter S)
    (D : ∀ s, Set (X s)) (c : ∀ s, X s→K) (P : K→ℝ) (p : ∀ s, X s→ℝ)
    (m : S→ℝ) (v : ℝ) (hm : Tendsto m (U:Filter S) (nhds v))
    (hP : Continuous P) (ha : ReadApprox (U:Filter S) D c P p)
    (hnear : ∀ ε : ℝ, 0<ε → ∀ᶠ s in (U:Filter S),
      ∃ x∈D s, dist (p s x) (m s)<ε) :
    ∃ a∈RecordLimit (U:Filter S) D c, P a=v := by
  have hf : ∀ ε : ℝ, 0<ε → ∀ A∈(U:Filter S),∃ x∈ActualPairs D,
    x.1∈A ∧ dist (p x.1 x.2-m x.1) 0<ε := by
    intro ε hε A hA
    obtain ⟨s,hs,x,hx,hn⟩ :=
      ((show ∀ᶠ s in (U:Filter S),s∈A from hA).and (hnear ε hε)).exists
    exact ⟨⟨s,x⟩,hx,hs,by simpa [Real.dist_eq] using hn⟩
  obtain ⟨V,hscale,hd,hD⟩ := pair_germ_exists (U:Filter S) Sigma.fst
    (fun x : Sigma X => p x.1 x.2-m x.1) (ActualPairs D) 0 hf
  have hU := Ultrafilter.eq_of_le (show (V.map Sigma.fst:Filter S)≤U from hscale)
  obtain ⟨a,_,hq⟩ := isCompact_univ.ultrafilter_le_nhds
    (V.map (fun x : Sigma X=>c x.1 x.2)) (by simp)
  have hq' : Tendsto (fun x : Sigma X=>c x.1 x.2) (V:Filter (Sigma X)) (nhds a) := hq
  have ha' := pair_record_limit V D c a hD hq'
  rw [hU] at ha'
  have hp := pair_readout_tendsto _ V D c P p hP ha hscale hD a hq'
  have hm' := hm.comp hscale
  have hpv : Tendsto (fun x : Sigma X=>p x.1 x.2) (V:Filter (Sigma X)) (nhds v) := by
    have hs := hd.add hm'
    simpa [Function.comp_def] using hs
  exact ⟨a,ha',tendsto_nhds_unique hp hpv⟩

theorem scalar_limit_exact (U : Ultrafilter S)
    (D : ∀ s, Set (X s)) (c : ∀ s, X s→K) (P : K→ℝ) (p : ∀ s, X s→ℝ)
    (m : S→ℝ) (v : ℝ) (hm : Tendsto m (U:Filter S) (nhds v))
    (hP : Continuous P) (ha : ReadApprox (U:Filter S) D c P p)
    (hl : ∀ᶠ s in (U:Filter S),∀ x∈D s,m s≤p s x)
    (hnear : ∀ ε : ℝ, 0<ε → ∀ᶠ s in (U:Filter S),∃ x∈D s,dist (p s x) (m s)<ε) :
    (∀ a∈RecordLimit (U:Filter S) D c,v≤P a) ∧
    ∃ a∈RecordLimit (U:Filter S) D c,P a=v :=
  ⟨fun a ha' => scalar_lower_from_actual_germ U D c P p m v hm hP ha hl a ha',
    scalar_limit_min_has_actual_profile U D c P p m v hm hP ha hnear⟩
end Scalar
end ScaleSeam

namespace ScaleSeam
section Pareto
variable {S K Y : Type*} {X : S→Type*}
  [MetricSpace K] [MetricSpace Y] [PartialOrder Y]

def MinWitness (D : ∀ s, Set (X s)) (p : ∀ s, X s→Y) (s : S) : Set (X s) :=
  {x∈D s | ∀ z∈D s, p s z≤p s x → p s z=p s x}

def StrongMin (A : Set Y) : Set Y :=
  {y∈A | ∀ z∈A, z≤y → z=y}

theorem pareto_limit_no_open_rival (l : Filter S) [l.NeBot]
    (D : ∀ s, Set (X s)) (p : ∀ s, X s→Y) (y z : Y)
    (hy : y∈RecordLimit l (MinWitness D p) p)
    (hz : z∈RecordLimit l D p)
    (δ : ℝ) (hδ : 0<δ)
    (hbetter : ∀ a b, dist a z<δ → dist b y<δ → a≤b ∧ a≠b) :
    False := by
  obtain ⟨s,hya,hza⟩ := ((hy δ hδ).and (hz δ hδ)).exists
  obtain ⟨x,hx,hnx⟩ := hya
  obtain ⟨w,hw,hnw⟩ := hza
  obtain ⟨hle,hne⟩ := hbetter (p s w) (p s x) hnw hnx
  exact hne (hx.2 w hw hle)

variable [CompactSpace K] [OrderClosedTopology Y]
theorem pareto_strong_limit_recovers (U : Ultrafilter S)
    (D : ∀ s, Set (X s)) (c : ∀ s, X s→K)
    (P : K→Y) (p : ∀ s, X s→Y) (hP : Continuous P)
    (ha : ReadApprox (U:Filter S) D c P p)
    (hdom : ∀ᶠ s in (U:Filter S), ∀ x∈D s,
        ∃ z∈MinWitness D p s, p s z≤p s x)
    (y : Y) (hy : y∈StrongMin (RecordLimit (U:Filter S) D p)) :
    y∈RecordLimit (U:Filter S) (MinWitness D p) p := by
  intro ε hε
  let H : Set S := {s | ∃ z∈MinWitness D p s, dist (p s z) y<ε}
  by_contra hn
  have hH : H∉(U:Filter S) := hn
  have hb : ∀ᶠ s in (U:Filter S), s∈Hᶜ :=
    (U.mem_or_compl_mem H).resolve_left hH
  let W := Sigma (fun s => X s × X s)
  let σ : W→S := Sigma.fst
  let q1 : W→Y := fun w=>p w.1 w.2.1
  let q2 : W→Y := fun w=>p w.1 w.2.2
  let q : W→K := fun w=>c w.1 w.2.2
  let B : Set W := {w | w.2.1∈D w.1 ∧ w.2.2∈MinWitness D p w.1 ∧
    q2 w≤q1 w ∧ ε≤dist (q2 w) y}
  have hbf : ∀ δ : ℝ, 0<δ → ∀ A∈(U:Filter S),∃ w∈B,σ w∈A ∧ dist (q1 w) y<δ := by
    intro δ hδ A hA
    obtain ⟨s,hs,hab,hx,hd⟩ :=
      ((show ∀ᶠ s in (U:Filter S),s∈A from hA).and
        (hb.and ((hy.1 δ hδ).and hdom))).exists
    obtain ⟨x,hx,hnx⟩ := hx
    obtain ⟨z,hz,hnz⟩ := hd x hx
    have hnz' : ε≤dist (p s z) y := by
      by_contra! hh
      exact hab ⟨z,hz,hh⟩
    exact ⟨⟨s,x,z⟩,⟨hx,hz,hnz,hnz'⟩,hs,hnx⟩
  obtain ⟨V,hscale,hq1,hBV⟩ := pair_germ_exists (U:Filter S) σ q1 B y hbf
  have hU : V.map σ=U := Ultrafilter.eq_of_le hscale
  obtain ⟨a,_,hq⟩ := isCompact_univ.ultrafilter_le_nhds (V.map q) (by simp)
  have hq' : Tendsto q (V:Filter W) (nhds a) := hq
  have hq2 : Tendsto q2 (V:Filter W) (nhds (P a)) := by
    apply (hP.continuousAt.tendsto.comp hq').congr_dist
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [(show ∀ᶠ w in (V:Filter W),w∈B from hBV),
      hscale.eventually (ha e he)] with w hw ha'
    have hd := ha' w.2.2 hw.2.1.1
    simpa [q,q2,σ,Function.comp_def,Real.dist_eq,abs_of_nonneg (dist_nonneg : 0≤dist (P (q w)) (q2 w)),dist_comm] using hd
  have hp2 : P a∈RecordLimit (V.map σ:Filter S) D p := by
    intro e he
    change ∀ᶠ w in (V:Filter W), ∃ z∈D (σ w), dist (p (σ w) z) (P a)<e
    filter_upwards [(show ∀ᶠ w in (V:Filter W),w∈B from hBV),
      Metric.tendsto_nhds.mp hq2 e he] with w hw hd
    exact ⟨w.2.2,hw.2.1.1,hd⟩
  rw [hU] at hp2
  have hle : P a≤y := le_of_tendsto_of_tendsto hq2 hq1
    (mem_of_superset hBV (fun w hw=>hw.2.2.1))
  have heq : P a=y := hy.2 _ hp2 hle
  rw [heq] at hq2
  obtain ⟨w,hw,hd⟩ := ((show ∀ᶠ w in (V:Filter W),w∈B from hBV).and
    (Metric.tendsto_nhds.mp hq2 ε hε)).exists
  exact (not_lt_of_ge hw.2.2.2) hd
end Pareto

section Worked
def LocalUnit (_ : Bool) : Set Unit := univ
def First (s : Bool) (_ : Unit) : ℝ := if s then 0 else 1
def Second (s : Bool) (_ : Unit) : ℝ := if s then 1 else 0
def Matched (s : Bool) : Set Unit := {x | First s x=Second s x}

theorem local_outer_first_zero :
    (0:ℝ)∈Outer (⊤:Filter Bool) LocalUnit First := by
  intro ε hε A hA
  have heq := mem_top.mp hA
  subst A
  exact ⟨true,mem_univ _,(),mem_univ _,by simpa [First] using hε⟩

theorem local_outer_second_zero :
    (0:ℝ)∈Outer (⊤:Filter Bool) LocalUnit Second := by
  intro ε hε A hA
  have heq := mem_top.mp hA
  subst A
  exact ⟨false,mem_univ _,(),mem_univ _,by simpa [Second] using hε⟩

theorem no_matched_schedule (s : Bool) : Matched s=∅ := by
  cases s <;> simp [Matched,First,Second]

theorem no_joint_outer (a : ℝ) :
    a∉Outer (⊤:Filter Bool) Matched First := by
  intro h
  obtain ⟨s,_,x,hx,_⟩ := h 1 (by norm_num) univ (by simp)
  rw [no_matched_schedule s] at hx
  exact hx

theorem no_persistent_profile (a : ℝ) :
    a∉RecordLimit (⊤:Filter Bool) LocalUnit First := by
  intro h
  have h' := eventually_top.mp (h (1/3) (by norm_num))
  obtain ⟨x,_,h0⟩ := h' true
  obtain ⟨z,_,h1⟩ := h' false
  change dist (0:ℝ) a < 1/3 at h0
  change dist (1:ℝ) a < 1/3 at h1
  have hd := dist_triangle (0:ℝ) a 1
  rw [dist_comm a 1,show dist (0:ℝ) 1=1 by norm_num [Real.dist_eq]] at hd
  linarith

theorem constant_visible_all_schedules :
    (0:ℝ)∈RecordLimit (⊤:Filter Bool) LocalUnit (fun _ _=>0) := by
  intro ε hε
  exact eventually_top.mpr (fun s=>⟨(),mem_univ _,by simpa using hε⟩)

theorem sharp_scale_boundary (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (1/b)*(b*a)=a ∧ a/a=1 ∧ ∀ x : ℝ,b*x=0 → x/a=0 := by
  refine ⟨by field_simp,div_self (ne_of_gt ha),?_⟩
  intro x hx
  have hx' : x=0 := (mul_eq_zero.mp hx).resolve_left (ne_of_gt hb)
  simp [hx']

theorem rising_switch (n : ℕ) (t : ℝ) (ht : 0<t) :
    0<t^(n+1) ∧ -(t^(n+1))<0 := by
  constructor
  · positivity
  · exact neg_lt_zero.mpr (by positivity)

def Rival (x y : ℝ×ℝ) : Prop := x.1≤y.1 ∧ x.2≤y.2 ∧ x≠y

theorem higher_order_pareto_switch (n : ℕ) (t : ℝ) (ht : 0<t) :
    ¬ Rival (0,t^(n+1)) (t,0) ∧ Rival (0,-t^(n+1)) (t,0) := by
  constructor
  · intro h
    have hp : 0<t^(n+1) := by positivity
    exact (not_le_of_gt hp) h.2.1
  · refine ⟨ht.le,?_,?_⟩
    · change -(t^(n+1))≤0
      exact neg_nonpos.mpr (by positivity)
    · intro h
      have he := congrArg Prod.fst h
      dsimp at he
      linarith

end Worked
end ScaleSeam
