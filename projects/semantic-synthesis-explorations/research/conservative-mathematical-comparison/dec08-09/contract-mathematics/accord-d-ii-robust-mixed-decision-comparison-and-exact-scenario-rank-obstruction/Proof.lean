import Mathlib
open Set
namespace AccordAmbiguity
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {I : Type*} [Fintype I] [Nonempty I]
def MinOn (U : Set E) (h : E→ℝ) (x : E) := x∈U ∧ ∀ y∈U,h x≤h y
def AmbiguityFamily (Λ U : Set E) := U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧ U⊆Λ
def BoundAt (H : E→ℝ) (h : I→E→ℝ) (a : I→ℝ) (U : Set E) :=
  ∃ ℓ : I→E, (∀i,MinOn U (h i) (ℓ i)) ∧ ∃ p∈U,H p≤∑ i,a i*h i (ℓ i)
def FiniteLawTest (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ) (a : I→ℝ) :=
  ∀ ℓ : I→E, (∀i,ℓ i∈Λ)→
    ∃ p∈convexHull ℝ (range ℓ),H p≤∑ i,a i*h i (ℓ i)

theorem finite_law_test_necessary (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (a : I→ℝ) (ha : ∀i,0≤a i) (hc : Convex ℝ Λ)
    (hu : ∀ U, AmbiguityFamily Λ U→BoundAt H h a U) :
    FiniteLawTest Λ H h a := by
  intro ℓ hℓ
  let U := convexHull ℝ (range ℓ)
  have hin : ∀i,ℓ i∈U := fun i=>subset_convexHull ℝ _ ⟨i,rfl⟩
  have hFam : AmbiguityFamily Λ U :=
    ⟨⟨ℓ (Classical.choice inferInstance),hin _⟩,
     (finite_range ℓ).isCompact_convexHull,convex_convexHull ℝ _,
     convexHull_min (range_subset_iff.mpr hℓ) hc⟩
  obtain ⟨ℓ',hm,p,hp,hB⟩:=hu U hFam
  refine ⟨p,hp,hB.trans ?_⟩
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left ((hm i).2 _ (hin i)) (ha i)

omit [Nonempty I] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem finite_law_test_sufficient (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (a : I→ℝ) (ht : FiniteLawTest Λ H h a)
    (hh : ∀i,LowerSemicontinuousOn (h i) Λ) :
    ∀U, AmbiguityFamily Λ U→BoundAt H h a U := by
  classical
  intro U hU
  have hmin : ∀i,∃x,MinOn U (h i) x := by
    intro i
    obtain ⟨x,hx,hm⟩:=LowerSemicontinuousOn.exists_isMinOn hU.1 hU.2.1 ((hh i).mono hU.2.2.2)
    exact ⟨x,hx,fun y hy=>hm hy⟩
  choose ℓ hℓ using hmin
  obtain ⟨p,hp,hB⟩:=ht ℓ (fun i=>hU.2.2.2 (hℓ i).1)
  exact ⟨ℓ,hℓ,p,convexHull_min (range_subset_iff.mpr fun i=>(hℓ i).1) hU.2.2.1 hp,hB⟩

theorem finite_law_test_iff (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (a : I→ℝ) (ha : ∀i,0≤a i) (hc : Convex ℝ Λ)
    (hh : ∀i,LowerSemicontinuousOn (h i) Λ) :
    (∀U, AmbiguityFamily Λ U→BoundAt H h a U)↔FiniteLawTest Λ H h a :=
  ⟨finite_law_test_necessary Λ H h a ha hc,fun h' => finite_law_test_sufficient Λ H h a h' hh⟩

omit [Nonempty I] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem finite_law_counterexample (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (a : I→ℝ) (hh : ∀i,LowerSemicontinuousOn (h i) Λ)
    (U : Set E) (hU : AmbiguityFamily Λ U) (hf : ¬BoundAt H h a U) :
    ∃ ℓ : I→E,(∀i,ℓ i∈U) ∧
      (∀p∈convexHull ℝ (range ℓ), (∑ i,a i*h i (ℓ i))<H p) := by
  classical
  have hmin : ∀i,∃x,MinOn U (h i) x := by
    intro i
    obtain ⟨x,hx,hm⟩:=LowerSemicontinuousOn.exists_isMinOn hU.1 hU.2.1 ((hh i).mono hU.2.2.2)
    exact ⟨x,hx,fun y hy=>hm hy⟩
  choose ℓ hℓ using hmin
  refine ⟨ℓ,fun i=>(hℓ i).1,?_⟩
  intro p hp
  by_contra hn
  exact hf ⟨ℓ,hℓ,p,convexHull_min (range_subset_iff.mpr fun i=>(hℓ i).1) hU.2.2.1 hp,
      le_of_not_gt hn⟩

omit [Fintype I] [Nonempty I] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem robust_zero_box (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (hzero : ∀ℓ : I→E,(∀i,ℓ i∈Λ∧h i (ℓ i)=0)→
      ∃p∈convexHull ℝ (range ℓ), H p=0) :
    ∀U⊆Λ, Convex ℝ U→(∀i,∃p∈U,h i p=0)→∃p∈U,H p=0 := by
  classical
  intro U hU hcv hz
  choose ℓ hℓ using hz
  obtain ⟨p,hp,hH⟩:=hzero ℓ (fun i=>⟨hU (hℓ i).1,(hℓ i).2⟩)
  exact ⟨p,convexHull_min (range_subset_iff.mpr fun i=>(hℓ i).1) hcv hp,hH⟩

theorem finite_zero_test_iff (Λ : Set E) (H : E→ℝ) (h : I→E→ℝ)
    (hc : Convex ℝ Λ) :
    (∀U, AmbiguityFamily Λ U→(∀i,∃p∈U,h i p=0)→∃p∈U,H p=0) ↔
    (∀ℓ : I→E,(∀i,ℓ i∈Λ∧h i (ℓ i)=0)→
      ∃p∈convexHull ℝ (range ℓ), H p=0) := by
  constructor
  · intro h' ℓ hl
    let U := convexHull ℝ (range ℓ)
    have hin : ∀i,ℓ i∈U := fun i=>subset_convexHull ℝ _ ⟨i,rfl⟩
    have hFam : AmbiguityFamily Λ U :=
      ⟨⟨ℓ (Classical.choice inferInstance),hin _⟩,
       (finite_range ℓ).isCompact_convexHull,convex_convexHull ℝ _,
       convexHull_min (range_subset_iff.mpr fun i=>(hl i).1) hc⟩
    exact h' U hFam (fun i=>⟨ℓ i,hin i,(hl i).2⟩)
  · intro h' U hU
    exact robust_zero_box Λ H h h' U hU.2.2.2 hU.2.2.1

end AccordAmbiguity


namespace AccordAmbiguity
open Set
variable {I J : Type*} [Fintype I] [Fintype J]
def ComplementScore (i : I) (p : I→ℝ) := 1-p i

theorem simplex_coordinate_le_one (p : I→ℝ) (hp : p∈stdSimplex ℝ I) (i : I) : p i≤1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _=>hp.1 j) (Finset.mem_univ i)

omit [Fintype I] in
theorem hull_coordinate_le_sum (p : J→I→ℝ) (hp : ∀j i,0≤p j i)
    (x : I→ℝ) (hx : x∈convexHull ℝ (range p)) (i : I) :
    x i≤∑ j,p j i := by
  have hc : Convex ℝ ({x : I→ℝ | x i≤∑ j,p j i}) :=
    convex_halfSpace_le (LinearMap.proj (R:=ℝ) (φ:=fun _ : I=>ℝ) i).isLinear _
  apply convexHull_min _ hc hx
  rintro _ ⟨j,rfl⟩
  exact Finset.single_le_sum (fun k _=>hp k i) (Finset.mem_univ j)

theorem scenario_count_gap (p : J→I→ℝ) (hp : ∀j,p j∈stdSimplex ℝ I)
    (ell : I→I→ℝ) (he : ∀i,ell i∈convexHull ℝ (range p)) :
    (Fintype.card I : ℝ)-(Fintype.card J : ℝ)≤∑ i,ComplementScore i (ell i) := by
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>
      hull_coordinate_le_sum p (fun j k=>(hp j).1 k) (ell i) (he i) i)
  have hs : (∑ i,∑ j,p j i)=(Fintype.card J : ℝ) := by
    rw [Finset.sum_comm]
    simp [fun j=>(hp j).2]
  rw [hs] at h
  unfold ComplementScore
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  linarith

theorem fewer_scenarios_suffice_bound (p : J→I→ℝ) (hp : ∀j,p j∈stdSimplex ℝ I)
    (ell : I→I→ℝ) (he : ∀i,ell i∈convexHull ℝ (range p))
    (hn : Fintype.card J<Fintype.card I) :
    (1:ℝ)≤∑ i,ComplementScore i (ell i) := by
  have ht : (Fintype.card J : ℝ)+1≤Fintype.card I := by exact_mod_cast hn
  linarith [scenario_count_gap p hp ell he]

omit [Fintype J] in
theorem simplex_vertex_minimum [DecidableEq I] (i : I) :
    MinOn (stdSimplex ℝ I) (ComplementScore i) (Pi.single i 1) := by
  refine ⟨single_mem_stdSimplex ℝ i,?_⟩
  intro p hp
  unfold ComplementScore
  rw [Pi.single_eq_same]
  linarith [simplex_coordinate_le_one p hp i]

omit [Fintype J] in
theorem full_simplex_failure [Nonempty I] :
    ¬BoundAt (fun _ : I→ℝ=>1) ComplementScore (fun _=>1) (stdSimplex ℝ I) := by
  classical
  rintro ⟨ell,he,p,hp,hb⟩
  have hz : ∀i,ComplementScore i (ell i)=0 := by
    intro i
    have hle := (he i).2 _ (single_mem_stdSimplex ℝ i)
    unfold ComplementScore at hle ⊢
    rw [Pi.single_eq_same] at hle
    linarith [simplex_coordinate_le_one (ell i) (he i).1 i]
  norm_num [hz] at hb

omit [Fintype J] in
theorem pointwise_complement_coverage (p : I→ℝ) (hp : p∈stdSimplex ℝ I)
    (hn : 2≤Fintype.card I) : (1:ℝ)≤∑i,ComplementScore i p := by
  unfold ComplementScore
  rw [Finset.sum_sub_distrib,hp.2]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have h : (2:ℝ)≤Fintype.card I := by exact_mod_cast hn
  linarith

theorem every_smaller_hull_passes [Nonempty J] (p : J→I→ℝ)
    (hp : ∀j,p j∈stdSimplex ℝ I) (hn : Fintype.card J<Fintype.card I) :
    BoundAt (fun _ : I→ℝ=>1) ComplementScore (fun _=>1) (convexHull ℝ (range p)) := by
  classical
  let U := convexHull ℝ (range p)
  have hnemp : U.Nonempty := ⟨p (Classical.choice inferInstance),subset_convexHull ℝ _ ⟨_,rfl⟩⟩
  have hcompact : IsCompact U := (finite_range p).isCompact_convexHull
  have hh : ∀i : I,Continuous (ComplementScore i) :=
    fun i=>continuous_const.sub (continuous_apply i)
  have hmin : ∀i,∃x,MinOn U (ComplementScore i) x := by
    intro i
    obtain ⟨x,hx,hm⟩:=hcompact.exists_isMinOn hnemp (hh i).continuousOn
    exact ⟨x,hx,fun y hy=>hm hy⟩
  choose ell he using hmin
  obtain ⟨x,hx⟩:=hnemp
  refine ⟨ell,he,x,hx,?_⟩
  simp only [one_mul]
  exact fewer_scenarios_suffice_bound p hp ell (fun i=>(he i).1) hn

end AccordAmbiguity


namespace AccordAmbiguity
open Set
variable {I : Type*} [Fintype I] [DecidableEq I]
def LowerBox (t : ℝ) : Set (I→ℝ) := {x | ∀i,x i≤t}
def WeightedGain (w x : I→ℝ) : ℝ := ∑i,w i*x i

omit [Fintype I] [DecidableEq I] in
theorem lower_box_closed (t : ℝ) : IsClosed (LowerBox (I:=I) t) := by
  have h : LowerBox (I:=I) t = ⋂ i : I, {x : I→ℝ | x i≤t} := by ext x; simp [LowerBox]
  rw [h]
  exact isClosed_iInter (fun i=>isClosed_le (continuous_apply i) continuous_const)

omit [Fintype I] [DecidableEq I] in
theorem lower_box_convex (t : ℝ) : Convex ℝ (LowerBox (I:=I) t) := by
  have h : LowerBox (I:=I) t = ⋂ i : I, {x : I→ℝ | x i≤t} := by ext x; simp [LowerBox]
  rw [h]
  exact convex_iInter (fun i=>convex_halfSpace_le (LinearMap.proj (R:=ℝ) (φ:=fun _ : I=>ℝ) i).isLinear t)

theorem linear_coordinate_sum (f : (I→ℝ)→L[ℝ] ℝ) (x : I→ℝ) :
    f x = ∑i,x i*f (Pi.single (M:=fun _ : I=>ℝ) i 1) := by
  have heq : x = ∑ i, x i • (Pi.single (M:=fun _ : I=>ℝ) i (1:ℝ)) := by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hn
      simp [Pi.single_eq_of_ne (Ne.symm hn)]
    · simp
  conv_lhs => rw [heq]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem finite_gain_separation (K : Set (I→ℝ)) (t : ℝ)
    (hK : K.Nonempty) (hc : Convex ℝ K) (hcompact : IsCompact K)
    (hd : Disjoint K (LowerBox t)) :
    ∃ w∈stdSimplex ℝ I, ∀x∈K,t<WeightedGain w x := by
  classical
  obtain ⟨f,u,v,hlo,huv,hhi⟩:=geometric_hahn_banach_compact_closed hc hcompact
    (lower_box_convex (I:=I) t) (lower_box_closed t) hd
  have hw : ∀i : I,f (Pi.single (M:=fun _ : I=>ℝ) i 1)≤0 := by
    intro i
    by_contra hn
    have hpos : 0<f (Pi.single (M:=fun _ : I=>ℝ) i 1) := lt_of_not_ge hn
    let z : I→ℝ := fun _=>t
    let a : ℝ := (|f z|+|v|+1)/(f (Pi.single (M:=fun _ : I=>ℝ) i 1))
    have ha : 0≤a := div_nonneg (by positivity) hpos.le
    have hmem : (z-a•Pi.single (M:=fun _ : I=>ℝ) i 1)∈LowerBox t := by
      intro j
      change t-a*(Pi.single (M:=fun _ : I=>ℝ) i (1:ℝ) j)≤t
      by_cases hji : j=i
      · subst j
        simp only [Pi.single_eq_same,mul_one]
        linarith
      · simp [Pi.single_eq_of_ne hji]
    have hgt := hhi _ hmem
    rw [map_sub,map_smul,smul_eq_mul] at hgt
    dsimp only [a] at hgt
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hgt
    linarith [le_abs_self (f z),neg_abs_le v]
  let w₀ : I→ℝ := fun i=> -f (Pi.single (M:=fun _ : I=>ℝ) i 1)
  have hwn : ∀i,0≤w₀ i := fun i=>neg_nonneg.mpr (hw i)
  let Z : ℝ := ∑i,w₀ i
  have hZ : 0<Z := by
    by_contra hn
    have hZ0 : Z=0 := le_antisymm (le_of_not_gt hn) (Finset.sum_nonneg fun i _=>hwn i)
    have hw0 : ∀i,w₀ i=0 := by
      intro i
      have hle : w₀ i≤Z := Finset.single_le_sum (fun j _=>hwn j) (Finset.mem_univ i)
      linarith [hwn i]
    have hf0 : ∀x : I→ℝ,f x=0 := by
      intro x
      rw [linear_coordinate_sum]
      apply Finset.sum_eq_zero
      intro i _
      have heq := hw0 i
      dsimp [w₀] at heq
      have he : f (Pi.single (M:=fun _ : I=>ℝ) i 1)=0 := by linarith
      rw [he,mul_zero]
    obtain ⟨x,hx⟩:=hK
    have h := hlo x hx
    have h' := hhi (fun _=>t) (fun _=>le_rfl)
    simp only [hf0] at h h'
    linarith
  let w : I→ℝ := fun i=>w₀ i/Z
  have hws : w∈stdSimplex ℝ I := by
    refine ⟨fun i=>div_nonneg (hwn i) hZ.le,?_⟩
    change (∑ i,w₀ i/Z)=1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  refine ⟨w,hws,?_⟩
  intro x hx
  have hh := hlo x hx
  have hv := hhi (fun _=>t) (fun _=>le_rfl)
  have hlt : f x<f (fun _=>t) := hh.trans (huv.trans hv)
  rw [linear_coordinate_sum f x,linear_coordinate_sum f (fun _=>t)] at hlt
  have heq : (∑ i,t*f (Pi.single (M:=fun _ : I=>ℝ) i 1)) = -(t*Z) := by
    simp [Z,w₀,Finset.mul_sum,Finset.sum_neg_distrib]
  rw [heq] at hlt
  unfold WeightedGain
  change t<∑ i,(w₀ i/Z)*x i
  have hsum : (∑ i,(w₀ i/Z)*x i)=(∑ i,w₀ i*x i)/Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum,lt_div_iff₀ hZ]
  have hneg : (∑ i,w₀ i*x i)=-(∑ i,x i*f (Pi.single (M:=fun _ : I=>ℝ) i 1)) := by
    dsimp [w₀]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hneg]
  linarith

theorem finite_gain_zero_saddle_iff (K : Set (I→ℝ)) (t : ℝ)
    (hK : K.Nonempty) (hc : Convex ℝ K) (hcompact : IsCompact K) :
    (∃ x∈K,∀i,x i≤t) ↔
       ¬∃w∈stdSimplex ℝ I,∀x∈K,t<WeightedGain w x := by
  constructor
  · rintro ⟨x,hx,hbound⟩ ⟨w,hw,hwin⟩
    have hle : WeightedGain w x≤t := by
      unfold WeightedGain
      calc
        _≤∑i,w i*t := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hbound i) (hw.1 i))
        _=t := by rw [← Finset.sum_mul,hw.2,one_mul]
    exact (not_lt_of_ge hle) (hwin x hx)
  · intro hn
    by_contra h
    have hd : Disjoint K (LowerBox t) := disjoint_left.mpr (fun x hx hy=>h ⟨x,hx,hy⟩)
    exact hn (finite_gain_separation K t hK hc hcompact hd)

end AccordAmbiguity


namespace AccordAmbiguity
open Set
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
variable {D : Type*}
def CommonUpper (U : Set E) (g : D→E→L[ℝ]ℝ) (t : ℝ) :=
    ∃p∈U, ∀d,g d p≤t

theorem finite_gain_subfamily (U : Set E) (g : D→E→L[ℝ]ℝ) (t : ℝ)
    (hk : IsCompact U) (hn : ¬CommonUpper U g t) :
    ∃S : Finset D,¬∃p∈U,∀d∈S,g d p≤t := by
  classical
  by_contra h
  push_neg at h
  have hclosed : ∀d, IsClosed ({p : E|g d p≤t}) :=
    fun d=>isClosed_le (g d).continuous continuous_const
  have hfip : ∀s : Finset D,(U∩⋂ d∈s,{p : E|g d p≤t}).Nonempty := by
    intro s
    obtain ⟨p,hp,hg⟩ := h s
    refine ⟨p,hp,?_⟩
    simpa using hg
  obtain ⟨p,hp,hm⟩:=hk.inter_iInter_nonempty _ hclosed hfip
  exact hn ⟨p,hp,by simpa using hm⟩

theorem finite_mixture_uniform_gain (U : Set E) (g : D→E→L[ℝ]ℝ) (t : ℝ)
    (hne : U.Nonempty) (hk : IsCompact U) (hc : Convex ℝ U)
    (hn : ¬CommonUpper U g t) :
    ∃S : Finset D, ∃w : S→ℝ,w∈stdSimplex ℝ S ∧
      ∀p∈U,t<∑ d : S,w d*g d.val p := by
  classical
  obtain ⟨S,hS⟩ := finite_gain_subfamily U g t hk hn
  let A : E→L[ℝ](S→ℝ) := ContinuousLinearMap.pi (fun d=>g d.val)
  let K : Set (S→ℝ) := A '' U
  have hcomp : IsCompact K := hk.image A.continuous
  have hconv : Convex ℝ K := hc.linear_image A.toLinearMap
  have hneK : K.Nonempty := hne.image _
  have hd : Disjoint K (LowerBox t) := by
    apply disjoint_left.mpr
    rintro z ⟨p,hp,rfl⟩ hz
    apply hS
    refine ⟨p,hp,fun d hd=>?_⟩
    exact hz ⟨d,hd⟩
  obtain ⟨w,hw,hwm⟩ := finite_gain_separation K t hneK hconv hcomp hd
  exact ⟨S,w,hw,fun p hp=>hwm (A p) ⟨p,hp,rfl⟩⟩

theorem mixability_actual_threshold_duality
    (U : Set E) (g : D→E→L[ℝ]ℝ) (t : ℝ)
    (hne : U.Nonempty) (hk : IsCompact U) (hc : Convex ℝ U)
    (hmix : ∀S : Finset D,∀w : S→ℝ,w∈stdSimplex ℝ S →
         ∃d : D,∀p∈U,g d p=∑ e : S,w e*g e.val p) :
    CommonUpper U g t ↔ ¬∃d,∀p∈U,t<g d p := by
  constructor
  · rintro ⟨p,hp,hg⟩ ⟨d,hd⟩
    exact (not_lt_of_ge (hg d)) (hd p hp)
  · intro hn
    by_contra hno
    obtain ⟨S,w,hw,hgt⟩:=finite_mixture_uniform_gain U g t hne hk hc hno
    obtain ⟨d,hd⟩:=hmix S w hw
    exact hn ⟨d,fun p hp=>by rw [hd p hp]; exact hgt p hp⟩

theorem robust_witness_strict_finite (U : Set E) (g : D→E→L[ℝ]ℝ)
    (hne : U.Nonempty) (hk : IsCompact U) (hc : Convex ℝ U) :
    (¬∃p∈U,∀d,g d p≤0) →
      ∃S : Finset D,∃w : S→ℝ,w∈stdSimplex ℝ S ∧
       ∀p∈U,0<∑ d:S,w d*g d.val p :=
  finite_mixture_uniform_gain U g 0 hne hk hc

end AccordAmbiguity


namespace AccordAmbiguity
open Set
section Witness
variable {P D E I : Type*}
def RobustWitness (U : Set P) (g : D→P→ℝ) (r : ℝ) : Set D :=
  {d | ∀p∈U,r≤g d p}
def AdverseWitness (U : Set P) (g : D→P→ℝ) (r : ℝ) : Set P :=
  {p | p∈U ∧ ∀d,g d p≤r}
def SaddleAt (U : Set P) (g : D→P→ℝ) (r : ℝ) (d : D) (p : P) :=
  p∈U ∧ g d p=r ∧ (∀p'∈U,g d p≤g d p') ∧ ∀d',g d' p≤g d p

theorem saddle_product_actual (U : Set P) (g : D→P→ℝ) (r : ℝ) (d : D) (p : P) :
    SaddleAt U g r d p↔d∈RobustWitness U g r ∧ p∈AdverseWitness U g r := by
  constructor
  · rintro ⟨hp,he,hbest,hlo⟩
    exact ⟨fun p' hp' => he▸hbest p' hp',⟨hp,fun d'=>he▸hlo d'⟩⟩
  · rintro ⟨hd,hp,hmax⟩
    have he : g d p=r := le_antisymm (hmax d) (hd p hp)
    exact ⟨hp,he,fun p' hp'=>he.symm▸hd p' hp',fun d' =>he.symm▸hmax d'⟩

theorem robust_witness_transport (U : Set P) (U' : Set E) (g : D→P→ℝ) (g' : I→E→ℝ)
    (q : P→E) (v : D→I) (hU : q '' U=U')
    (hg : ∀d p,p∈U→ g' (v d) (q p)=g d p) (r : ℝ) :
    RobustWitness U g r = v⁻¹' RobustWitness U' g' r := by
  ext d; constructor
  · intro hd p' hp'
    rw [←hU] at hp'
    obtain ⟨p,hp,rfl⟩:=hp'
    rw [hg d p hp]; exact hd p hp
  · intro hd p hp
    rw [←hg d p hp]
    apply hd (q p)
    rw [←hU]; exact ⟨p,hp,rfl⟩

theorem adverse_witness_transport (U : Set P) (U' : Set E) (g : D→P→ℝ) (g' : I→E→ℝ)
    (q : P→E) (v : D→I) (hU : q '' U=U') (hv : Function.Surjective v)
    (hg : ∀d p,p∈U→ g' (v d) (q p)=g d p) (r : ℝ) :
    AdverseWitness U g r=U∩q⁻¹' AdverseWitness U' g' r := by
  ext p; constructor
  · rintro ⟨hp,hl⟩
    refine ⟨hp,?_⟩
    refine ⟨?_,?_⟩
    · rw [←hU]; exact ⟨p,hp,rfl⟩
    · intro i
      obtain ⟨d,rfl⟩:=hv i
      rw [hg d p hp]
      exact hl d
  · rintro ⟨hp,h'⟩
    refine ⟨hp,fun d=>?_⟩
    rw [←hg d p hp]
    exact h'.2 (v d)

theorem universal_threshold_lift (K U : Set P) (f : I→P→ℝ) :
    (∀ t : I→ℝ,(∃p∈K,∀i,f i p≤t i)→∃p∈U,∀i,f i p≤t i) ↔
    (∀x∈K,∃p∈U,∀i,f i p≤f i x) := by
  constructor
  · intro h x hx
    exact h (fun i=>f i x) ⟨x,hx,fun _=>le_rfl⟩
  · rintro h t ⟨x,hx,ht⟩
    obtain ⟨p,hp,hl⟩:=h x hx
    exact ⟨p,hp,fun i=>(hl i).trans (ht i)⟩

theorem signed_threshold_lift (K U : Set P) (f : I→P→ℝ) :
    (∀ t t' : I→ℝ,(∃p∈K,∀i,t i≤f i p∧f i p≤t' i)→
      ∃p∈U,∀i,t i≤f i p∧f i p≤t' i) ↔
    (∀x∈K,∃p∈U,∀i,f i p=f i x) := by
  constructor
  · intro h x hx
    obtain ⟨p,hp,hl⟩:=h (fun i=>f i x) (fun i=>f i x) ⟨x,hx,fun _=>⟨le_rfl,le_rfl⟩⟩
    exact ⟨p,hp,fun i=>le_antisymm (hl i).2 (hl i).1⟩
  · rintro h t t' ⟨p,hp,ht⟩
    obtain ⟨p',hp',hl⟩:=h p hp
    exact ⟨p',hp',fun i=>by rw [hl i]; exact ht i⟩

theorem pooled_adverse_intersection (U : Set P) (g : I→D→P→ℝ) (r : ℝ) :
    AdverseWitness U (fun p : I×D =>g p.1 p.2) r =
      {p∈U | ∀i,p∈AdverseWitness U (g i) r} := by
  ext p; constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun i=>⟨hp,fun d=>h (i,d)⟩⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun id=>(h id.1).2 id.2⟩

end Witness

section WorstValue
variable {P : Type*}
theorem paired_gain_bounds (U : Set P) (a b : P→ℝ)
    (va vb lo hi : ℝ)
    (ha : ∃p∈U,a p=va) (hb : ∃p∈U,b p=vb)
    (hA : ∀p∈U,va≤a p) (hB : ∀p∈U,vb≤b p)
    (hg : ∀p∈U,lo≤b p-a p∧b p-a p≤hi) :
    lo≤vb-va∧vb-va≤hi := by
  obtain ⟨x,hx,hax⟩:=ha
  obtain ⟨y,hy,hby⟩:=hb
  exact ⟨by linarith [(hg y hy).1,hA y hy],by linarith [(hg x hx).2,hB x hx]⟩

theorem lower_paired_value_equality (U : Set P) (a b : P→ℝ) (va vb lo : ℝ)
    (hb : ∃p∈U,b p=vb)
    (hA : ∀p∈U,va≤a p) (hB : ∀p∈U,vb≤b p)
    (hg : ∀p∈U,lo≤b p-a p) :
    vb-va=lo ↔ ∃p∈U,a p=va∧b p-a p=lo := by
  constructor
  · intro he
    obtain ⟨p,hp,hbp⟩:=hb
    refine ⟨p,hp,?_,?_⟩ <;> linarith [hA p hp,hg p hp]
  · rintro ⟨p,hp,ha,hg0⟩
    obtain ⟨p',hp',hbp'⟩:=hb
    linarith [hB p hp,hA p' hp',hg p' hp']

end WorstValue

end AccordAmbiguity


namespace AccordAmbiguity
open Set
section Graph
variable {X : Type*} [Fintype X]
def SupportedEdge (mu : X→ℝ) (R : X→X→Prop) (x y : X) := 0 < mu x ∧ R x y
def NoSwitchImprovement (mu : X→ℝ) (R : X→X→Prop) (f : X→ℝ) :=
  ∀x y, SupportedEdge mu R x y→mu x*(f y-f x)≤0
def EdgeNonincrease (mu : X→ℝ) (R : X→X→Prop) (f : X→ℝ) :=
  ∀x y, SupportedEdge mu R x y→f y≤f x
def SupportMaximum (mu f : X→ℝ) :=
  ∀x y,0 < mu x→f y≤f x
def LawValue (mu f : X→ℝ) := ∑ x,mu x*f x
def LawMaximum (mu f : X→ℝ) :=
  ∀nu∈stdSimplex ℝ X, LawValue nu f≤LawValue mu f

omit [Fintype X] in
theorem singleton_switch_test (mu : X→ℝ) (R : X→X→Prop) (f : X→ℝ) :
    NoSwitchImprovement mu R f ↔ EdgeNonincrease mu R f := by
  constructor
  · intro h x y he
    have hg := h x y he
    by_contra hn
    have hp : 0 < mu x*(f y-f x) := mul_pos he.1 (sub_pos.mpr (lt_of_not_ge hn))
    linarith
  · intro h x y he
    exact mul_nonpos_of_nonneg_of_nonpos he.1.le (sub_nonpos.mpr (h x y he))

theorem law_maximum_support (mu f : X→ℝ) (hmu : mu∈stdSimplex ℝ X) :
    LawMaximum mu f ↔ SupportMaximum mu f := by
  classical
  constructor
  · intro hm x y hx
    by_contra hn
    have hlt : f x<f y := lt_of_not_ge hn
    have hh : ∀z,0 < mu z→f z≤LawValue mu f := by
      intro z _
      have h := hm (Pi.single z 1) (single_mem_stdSimplex ℝ z)
      unfold LawValue at h
      rw [Finset.sum_eq_single z] at h
      · simpa using h
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have hhy : f y≤LawValue mu f := by
      have h := hm (Pi.single y 1) (single_mem_stdSimplex ℝ y)
      unfold LawValue at h
      rw [Finset.sum_eq_single y] at h
      · simpa using h
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have hhx : f x<LawValue mu f := hlt.trans_le hhy
    have hsum : (∑ z,mu z*f z)<∑ z,mu z*LawValue mu f := by
      apply Finset.sum_lt_sum
      · intro z _
        by_cases hp:0 < mu z
        · exact mul_le_mul_of_nonneg_left (hh z hp) hp.le
        · have he : mu z=0 := le_antisymm (le_of_not_gt hp) (hmu.1 z)
          simp [he]
      · exact ⟨x,Finset.mem_univ x,mul_lt_mul_of_pos_left hhx hx⟩
    rw [←Finset.sum_mul,hmu.2,one_mul] at hsum
    exact (lt_irrefl _) hsum
  · intro hm nu hnu
    have h : ∀y, f y≤LawValue mu f := by
      intro y
      unfold LawValue
      have hsum : (∑ x,mu x*f y)≤∑ x,mu x*f x := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx:0 < mu x
        · exact mul_le_mul_of_nonneg_left (hm x y hx) hx.le
        · have he : mu x=0 := le_antisymm (le_of_not_gt hx) (hmu.1 x)
          simp [he]
      rwa [←Finset.sum_mul,hmu.2,one_mul] at hsum
    unfold LawValue
    calc
      (∑ y,nu y*f y)≤∑ y,nu y*LawValue mu f :=
        Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (h y) (hnu.1 y))
      _= (∑ x,mu x*f x) := by rw [←Finset.sum_mul,hnu.2,one_mul]; rfl

omit [Fintype X] in
theorem path_nonincrease (mu : X→ℝ) (R : X→X→Prop) (f : X→ℝ)
    (h : EdgeNonincrease mu R f) (x y : X)
    (hpath : Relation.ReflTransGen (SupportedEdge mu R) x y) : f y≤f x := by
  induction hpath with
  | refl => exact le_rfl
  | tail _ he hi => exact (h _ _ he).trans hi

omit [Fintype X] in
theorem graph_support_iff (mu : X→ℝ) (R : X→X→Prop) :
    (∀f : X→ℝ,EdgeNonincrease mu R f→SupportMaximum mu f)↔
    ∀x y,0 < mu x→Relation.ReflTransGen (SupportedEdge mu R) x y := by
  classical
  constructor
  · intro h x y hx
    by_contra hn
    let f : X→ℝ := fun z=>if Relation.ReflTransGen (SupportedEdge mu R) x z then 0 else 1
    have hmono : EdgeNonincrease mu R f := by
      intro a b he
      by_cases ha:Relation.ReflTransGen (SupportedEdge mu R) x a
      · have hb := ha.tail he
        simp [f,ha,hb]
      · by_cases hb:Relation.ReflTransGen (SupportedEdge mu R) x b <;> simp [f,ha,hb]
    have hbad := h f hmono x y hx
    have hrefl : Relation.ReflTransGen (SupportedEdge mu R) x x := Relation.ReflTransGen.refl
    norm_num [f,hn,hrefl] at hbad
  · intro h f hf x y hx
    exact path_nonincrease mu R f hf x y (h x y hx)

theorem joint_law_switch_graph_iff (mu : X→ℝ) (R : X→X→Prop)
    (hmu : mu∈stdSimplex ℝ X) :
    (∀f : X→ℝ,NoSwitchImprovement mu R f ↔ LawMaximum mu f)↔
    ∀x y,0 < mu x→Relation.ReflTransGen (SupportedEdge mu R) x y := by
  constructor
  · intro h
    apply (graph_support_iff mu R).mp
    intro f hf
    exact (law_maximum_support mu f hmu).mp ((h f).mp ((singleton_switch_test mu R f).mpr hf))
  · intro h f
    rw [singleton_switch_test,law_maximum_support mu f hmu]
    exact ⟨(graph_support_iff mu R).mpr h f,fun hf x y he=>hf x y he.1⟩

end Graph
end AccordAmbiguity


namespace AccordAmbiguity
open Set
section Robust
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {I : Type*} [Fintype I] [Nonempty I] {D : Type*}

def SupportExact (Λ : Set E) (H : E→ℝ) (g : D→E→L[ℝ]ℝ) :=
  ∀p∈Λ,(∀d,g d p≤H p) ∧ ∀t,(∀d,g d p≤t)→H p≤t

theorem finite_law_test_gain_iff (Λ : Set E) (H : E→ℝ)
    (h : I→E→ℝ) (a : I→ℝ) (g : D→E→L[ℝ]ℝ)
    (hc : Convex ℝ Λ) (hs : SupportExact Λ H g)
    (hmix : ∀S : Finset D,∀w : S→ℝ,w∈stdSimplex ℝ S →
         ∃d : D,∀p∈Λ,g d p=∑ e : S,w e*g e.val p) :
    FiniteLawTest Λ H h a ↔
      ∀ell : I→E, (∀i,ell i∈Λ)→ ∀d,∃i,g d (ell i)≤∑ j,a j*h j (ell j) := by
  classical
  constructor
  · intro ht ell hel d
    obtain ⟨p,hp,hbound⟩:=ht ell hel
    let t := ∑ j,a j*h j (ell j)
    by_contra hn
    push_neg at hn
    have hv : Convex ℝ {p : E|t<g d p} :=
      convex_halfSpace_gt (g d).toLinearMap.isLinear t
    have hsub : range ell⊆{p : E|t<g d p} := by
      rintro _ ⟨i,rfl⟩
      exact hn i
    have heval : t<g d p := convexHull_min hsub hv hp
    have hΛ := convexHull_min (range_subset_iff.mpr hel) hc hp
    linarith [(hs p hΛ).1 d]
  · intro ht ell hel
    let U := convexHull ℝ (range ell)
    let t := ∑ j,a j*h j (ell j)
    have hU : U⊆Λ := convexHull_min (range_subset_iff.mpr hel) hc
    have hne : U.Nonempty := ⟨ell (Classical.choice inferInstance),subset_convexHull ℝ _ ⟨_,rfl⟩⟩
    have hsup : CommonUpper U g t := by
      apply (mixability_actual_threshold_duality U g t hne (finite_range ell).isCompact_convexHull
        (convex_convexHull ℝ _) _).mpr
      · rintro ⟨d,hd⟩
        obtain ⟨i,hi⟩:=ht ell hel d
        exact (not_lt_of_ge hi) (hd _ (subset_convexHull ℝ _ ⟨i,rfl⟩))
      · intro S w hw
        obtain ⟨d,hd⟩:=hmix S w hw
        exact ⟨d,fun p hp=>hd p (hU hp)⟩
    obtain ⟨p,hp,hu⟩:=hsup
    exact ⟨p,hp,(hs p (hU hp)).2 t hu⟩

end Robust

section SumMinimum
variable {P I : Type*} [Fintype I]
theorem weighted_minimum_coherence (U : Set P) (h : I→P→ℝ)
    (a m : I→ℝ) (p : P) (hp : p∈U)
    (ha : ∀i,0<a i) (hm : ∀i,∀q∈U,m i≤h i q)
    (hmin : ∀q∈U,(∑i,a i*h i p)≤∑i,a i*h i q) :
    ((∑i,a i*h i p)=∑i,a i*m i) ↔ ∃q∈U,∀i,h i q=m i := by
  constructor
  · intro he
    refine ⟨p,hp,fun i=>?_⟩
    have hsum : ∑i,a i*(h i p-m i)=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,he,sub_self]
    have hn : ∀i,0≤a i*(h i p-m i) :=
      fun i=>mul_nonneg (ha i).le (sub_nonneg.mpr (hm i p hp))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hn i)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hzero with h'|h'
    · exact False.elim ((ne_of_gt (ha i)) h')
    · exact sub_eq_zero.mp h'
  · rintro ⟨q,hq,hqeq⟩
    have hup := hmin q hq
    simp only [hqeq] at hup
    exact le_antisymm hup (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hm i p hp) (ha i).le))

end SumMinimum
end AccordAmbiguity


namespace AccordAmbiguity
open Set
section Controls
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem proper_owner_common_law (S : Finset I) (j : I) (hj : j∉S) :
    ∃p∈stdSimplex ℝ I,∀i∈S,p i=0 := by
  refine ⟨Pi.single j 1,single_mem_stdSimplex ℝ j,?_⟩
  intro i hi
  apply Pi.single_eq_of_ne
  exact fun h=>hj (h▸hi)

omit [DecidableEq I] in
theorem all_owner_no_common_law :
    ¬∃p∈stdSimplex ℝ I,∀i,p i≤0 := by
  rintro ⟨p,hp,h⟩
  have hz : ∀i,p i=0 := fun i=>le_antisymm (h i) (hp.1 i)
  have hs := hp.2
  norm_num [hz] at hs

omit [DecidableEq I] in
theorem uniform_pool_lower (w : I→ℝ) (hw : w∈stdSimplex ℝ I)
    (t : ℝ) (h : ∀i,t≤w i) :
    (Fintype.card I : ℝ)*t≤1 := by
  have hle : (∑_i : I,t)≤∑i,w i :=
    Finset.sum_le_sum (fun i _=>h i)
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hw.2] at hle

omit [DecidableEq I] in
theorem uniform_pool_achieves [Nonempty I] :
    ∃w∈stdSimplex ℝ I,∀p∈stdSimplex ℝ I,
      WeightedGain w p=1/(Fintype.card I : ℝ) := by
  have hc : (Fintype.card I : ℝ)≠0 := by positivity
  refine ⟨fun _=>1/(Fintype.card I : ℝ),⟨fun _=>by positivity,?_⟩,?_⟩
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
    rw [div_self hc]
  · intro p hp
    unfold WeightedGain
    rw [←Finset.mul_sum,hp.2,mul_one]

end Controls

section PrivateSignal
def Agreement (x y : Bool) : ℝ := if x=y then 1 else 0

theorem private_left_switch_value (f : Bool→Bool) :
    (∑ a : Bool×Bool,(1/4:ℝ)*Agreement (f a.1) a.2)=1/2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only
  rw [Fintype.sum_bool,Fintype.sum_bool]
  cases h₁ : f true <;> cases h₂ : f false <;> norm_num [Agreement]

theorem private_right_switch_value (f : Bool→Bool) :
    (∑ a : Bool×Bool,(1/4:ℝ)*Agreement a.1 (f a.2))=1/2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only
  rw [Fintype.sum_bool,Fintype.sum_bool]
  cases h₁ : f true <;> cases h₂ : f false <;> norm_num [Agreement]

theorem private_joint_gain_not_global :
    ¬LawMaximum (fun _ : Bool×Bool=>1/4) (fun a=>Agreement a.1 a.2) := by
  intro hh
  have hmu : (fun _ : Bool×Bool=> (1/4:ℝ))∈stdSimplex ℝ (Bool×Bool) := by
    refine ⟨fun _=>by norm_num,?_⟩
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  have hx := (law_maximum_support _ _ hmu).mp hh (true,false) (true,true) (by norm_num)
  norm_num [Agreement] at hx

theorem shared_conditional_counterexample :
    (∀u : ℝ,0≤u→u≤1→(u/2+(1-u)/2)=1/2) ∧
    (∃u : ℝ,0≤u∧u≤1∧u=0)∧
    (∃u : ℝ,0≤u∧u≤1∧1-u=0) ∧
    ¬(∃u : ℝ,0≤u∧u≤1∧u=0∧1-u=0) := by
  refine ⟨fun u _ _=>by ring,⟨0,by norm_num,by norm_num,rfl⟩,
    ⟨1,by norm_num,by norm_num,by norm_num⟩,?_⟩
  rintro ⟨u,_,_,h,h'⟩
  linarith

theorem pure_mix_robust_separation :
    (∃x : Fin 2,(if x=0 then (2:ℝ) else -1)≤0) ∧
    (∃x : Fin 2,(if x=0 then (-1:ℝ) else 2)≤0) ∧
    (∀x : Fin 2,0<((if x=0 then (2:ℝ) else -1)+(if x=0 then -1 else 2))/2) := by
  refine ⟨⟨1,by norm_num⟩,⟨0,by norm_num⟩,?_⟩
  intro x
  by_cases h:x=0 <;> norm_num [h]

end PrivateSignal
end AccordAmbiguity
