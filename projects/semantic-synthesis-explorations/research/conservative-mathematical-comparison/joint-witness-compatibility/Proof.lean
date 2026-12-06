import Mathlib

namespace JointObservable
open Classical
open Set
open scoped BigOperators
noncomputable section

section Support
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℝ V]

-- A fixed column map includes the actual compatibility equalities.
def Feas (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) (x : I→ℝ) : Prop :=
  (∀ i, 0≤x i) ∧ A x=0 ∧ ∀ i ∉ S, x i=0

def Supp (x : I→ℝ) : Finset I := Finset.univ.filter (fun i=>0<x i)

def trim (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) : Finset I :=
  S.filter (fun i=>∃ x, Feas A S x ∧ 0<x i)

theorem mem_support (x : I→ℝ) (i : I) : i ∈ Supp x ↔ 0<x i := by
  simp [Supp]

theorem feas_zero (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) : Feas A S 0 := by
  simp [Feas]

theorem feas_add (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) {x y : I→ℝ}
    (hx : Feas A S x) (hy : Feas A S y) : Feas A S (x+y) := by
  refine ⟨fun i=>add_nonneg (hx.1 i) (hy.1 i), ?_, ?_⟩
  · rw [map_add,hx.2.1,hy.2.1,add_zero]
  · intro i hi; simp [hx.2.2 i hi,hy.2.2 i hi]

theorem feas_sum {J : Type*} (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I)
    (s : Finset J) (f : J→I→ℝ) (hf : ∀ j∈s, Feas A S (f j)) :
    Feas A S (∑ j∈s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using feas_zero A S
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact feas_add A S (hf j (Finset.mem_insert_self _ _))
      (ih (fun k hk=>hf k (Finset.mem_insert_of_mem hk)))

theorem support_le (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) {x : I→ℝ}
    (h : Feas A S x) : Supp x ⊆ S := by
  intro i hi
  have hp:= (mem_support x i).mp hi
  by_contra hn
  have := h.2.2 i hn
  linarith

theorem support_maximal (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) {x : I→ℝ}
    (h : Feas A S x) : Supp x ⊆ trim A S := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨support_le A S h hi,⟨x,h,(mem_support x i).mp hi⟩⟩

theorem trim_le (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) : trim A S ⊆ S :=
  Finset.filter_subset _ _

theorem feas_mono (A : (I→ℝ) →ₗ[ℝ] V) {S T : Finset I} (h : S⊆T)
    {x : I→ℝ} (hx : Feas A S x) : Feas A T x := by
  exact ⟨hx.1,hx.2.1,fun i hi=>hx.2.2 i (fun hh=>hi (h hh))⟩

theorem trim_mono (A : (I→ℝ) →ₗ[ℝ] V) {S T : Finset I} (h : S⊆T) :
    trim A S ⊆ trim A T := by
  intro i hi
  obtain ⟨hS,⟨x,hf,hpos⟩⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hS,⟨x,feas_mono A h hf,hpos⟩⟩

theorem trim_achieved (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) :
    ∃ x, Feas A S x ∧ Supp x=trim A S := by
  have h : ∀ i, i∈trim A S → ∃ x, Feas A S x ∧ 0<x i :=
    fun i hi=>(Finset.mem_filter.mp hi).2
  let f (i : I) : I→ℝ := if h0:i∈trim A S then Classical.choose (h i h0) else 0
  have hf : ∀ i, Feas A S (f i) := by
    intro i
    by_cases hi:i∈trim A S
    · simp [f,hi,(Classical.choose_spec (h i hi)).1]
    · simpa [f,hi] using feas_zero A S
  have hp : ∀ i∈trim A S, 0<f i i := by
    intro i hi
    simp [f,hi,(Classical.choose_spec (h i hi)).2]
  let z := ∑ i∈trim A S,f i
  have hz : Feas A S z := feas_sum A S _ _ (fun i _=>hf i)
  refine ⟨z,hz,Finset.Subset.antisymm (support_maximal A S hz) ?_⟩
  intro i hi
  apply (mem_support z i).mpr
  have hh : f i i ≤ z i := by
    simp only [z,Finset.sum_apply]
    exact Finset.single_le_sum (fun j _=>(hf j).1 i) hi
  exact lt_of_lt_of_le (hp i hi) hh

theorem feas_trim_iff (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) (x : I→ℝ) :
    Feas A S x ↔ Feas A (trim A S) x := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro i hi
    have hn : ¬0<x i := fun hpos=>hi (support_maximal A S h ((mem_support x i).mpr hpos))
    exact le_antisymm (le_of_not_gt hn) (h.1 i)
  · exact feas_mono A (trim_le A S)

theorem trim_idem (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) :
    trim A (trim A S) = trim A S := by
  obtain ⟨x,hx,he⟩:=trim_achieved A S
  apply Finset.Subset.antisymm (trim_le A _)
  have hh := support_maximal A (trim A S) ((feas_trim_iff A S x).mp hx)
  rwa [he] at hh

def Realizable (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) : Prop :=
  ∃ x, Feas A S x ∧ Supp x=S

theorem realized_iff_fixed (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) :
    Realizable A S ↔ trim A S=S := by
  constructor
  · rintro ⟨x,hx,he⟩
    apply Finset.Subset.antisymm (trim_le A S)
    have hh := support_maximal A S hx
    rwa [he] at hh
  · intro h; obtain ⟨x,hx,he⟩:=trim_achieved A S
    exact ⟨x,hx,he.trans h⟩

theorem realized_trim (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I) :
    Realizable A (trim A S) :=
  (realized_iff_fixed A _).mpr (trim_idem A S)

theorem support_add (x y : I→ℝ) (hx : ∀i,0≤x i) (hy : ∀i,0≤y i) :
    Supp (x+y)=Supp x∪Supp y := by
  ext i
  simp only [mem_support,Finset.mem_union,Pi.add_apply]
  constructor
  · intro h
    by_contra! hn
    linarith [hn.1,hn.2]
  · rintro (h|h)
    · exact add_pos_of_pos_of_nonneg h (hy i)
    · exact add_pos_of_nonneg_of_pos (hx i) h

theorem realized_union (A : (I→ℝ) →ₗ[ℝ] V) {S T : Finset I}
    (hS : Realizable A S) (hT : Realizable A T) : Realizable A (S∪T) := by
  obtain ⟨x,hx,hS⟩:=hS
  obtain ⟨y,hy,hT⟩:=hT
  exact ⟨x+y,feas_add A _ (feas_mono A Finset.subset_union_left hx)
    (feas_mono A Finset.subset_union_right hy),by rw [support_add x y hx.1 hy.1,hS,hT]⟩

-- Raw masks independently supplied by the native profile tests.
def Meets (P : Set (Finset I)) (S : Finset I) : Prop :=
  ∀ R∈P,(R∩S).Nonempty
theorem meets_mono {P : Set (Finset I)} {S T : Finset I}
    (h : S⊆T) (m : Meets P S) : Meets P T := by
  intro R hr
  obtain ⟨i,hi⟩:=m R hr
  exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,h (Finset.mem_inter.mp hi).2⟩⟩

theorem actual_profile_feasible (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I)
    (P : Set (Finset I)) :
    (∃ x, Feas A S x ∧ Meets P (Supp x)) ↔ Meets P (trim A S) := by
  constructor
  · rintro ⟨x,hx,hm⟩; exact meets_mono (support_maximal A S hx) hm
  · intro h; obtain ⟨x,hx,he⟩:=trim_achieved A S; exact ⟨x,hx,he ▸ h⟩

-- Nonnegative rowspace witnesses forbid all positive coefficients at the indicated positions.
theorem row_obstruction (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I)
    (b : I→ℝ) (hrow : ∀ x, A x=0 → ∑ i,b i*x i=0)
    (hb : ∀ i∈S, 0≤b i) {x : I→ℝ} (hx : Feas A S x) {i : I}
    (hi : i∈S) (hpos : 0<b i) : x i=0 := by
  have hn : ∀ j∈Finset.univ,0≤b j*x j := by
    intro j _
    by_cases hj:j∈S
    · exact mul_nonneg (hb j hj) (hx.1 j)
    · rw [hx.2.2 j hj,mul_zero]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (hrow x hx.2.1) i (Finset.mem_univ i)
  exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpos)

theorem row_excludes_trim (A : (I→ℝ) →ₗ[ℝ] V) (S : Finset I)
    (b : I→ℝ) (hrow : ∀ x, A x=0 → ∑ i,b i*x i=0)
    (hb : ∀ i∈S,0≤b i) (i : I) (hi : i∈S) (hpos : 0<b i) :
    i∉trim A S := by
  intro h
  obtain ⟨x,hx,hp⟩:=(Finset.mem_filter.mp h).2
  have := row_obstruction A S b hrow hb hx hi hpos
  linarith

end Support

section Differences
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

def Diff (P Q : Set V) : Set V := {d | ∃ x∈P,∃ y∈Q,x-y=d}
def Safe (T : V→ₗ[ℝ]W) (P Q : Set V) : Prop :=
    ∀ x∈P,∀ y∈Q,T x=T y→x=y

theorem safe_iff_difference (T : V→ₗ[ℝ]W) (P Q : Set V) :
    Safe T P Q ↔ ∀ d∈Diff P Q,T d=0→d=0 := by
  constructor
  · intro h d hd h0
    obtain ⟨x,hx,y,hy,rfl⟩:=hd
    rw [map_sub,sub_eq_zero] at h0
    rw [h x hx y hy h0,sub_self]
  · intro h x hx y hy he
    have he' : T (x-y)=0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (h (x-y) ⟨x,hx,y,hy,rfl⟩ he')

def PosRows (g : V→ₗ[ℝ]ℝ) (D : Set V) : Prop := ∀ d∈D,0<g d

theorem strict_dual_excludes (T : V→ₗ[ℝ]W) (g : W→ₗ[ℝ]ℝ)
    (P Q : Set V) (h : PosRows (g.comp T) (Diff P Q)) :
    ∀ x∈P,∀ y∈Q,T x≠T y := by
  intro x hx y hy e
  have h0 := h (x-y) ⟨x,hx,y,hy,rfl⟩
  change 0 < g (T (x-y)) at h0
  rw [map_sub,e,sub_self,map_zero] at h0
  exact lt_irrefl _ h0

theorem subspace_safe_iff (T : V→ₗ[ℝ]W) (P Q : Set V)
    (S : Submodule ℝ V) (he : Diff P Q=(S:Set V)) :
    Safe T P Q ↔ Disjoint S T.ker := by
  rw [safe_iff_difference,he,Submodule.disjoint_def]
  simp [LinearMap.mem_ker]

theorem subspace_rank_lower (T : V→ₗ[ℝ]W) [FiniteDimensional ℝ W]
    (P Q : Set V) (S : Submodule ℝ V)
    (he : Diff P Q=(S:Set V)) (hs : Safe T P Q) :
    Module.finrank ℝ S ≤ Module.finrank ℝ W := by
  have hd := (subspace_safe_iff T P Q S he).mp hs
  have hi : Function.Injective (T.domRestrict S) := by
    intro x y h
    have hm : (x-y : S).val∈T.ker := by
      change T ((x-y:S).val)=0
      change T x.val=T y.val at h
      simp [map_sub,h]
    have h0:= (Submodule.disjoint_def.mp hd) _ (x-y).property hm
    have := Subtype.ext (show (x-y:S).val=(0:S).val from h0)
    exact sub_eq_zero.mp this
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem full_difference_forbid (T : V→ₗ[ℝ]W) (P Q : Set V)
    (he : Diff P Q=Set.univ) (hs : Safe T P Q) :
    Function.Injective T := by
  intro x y h
  have h0 := (safe_iff_difference T P Q).mp hs (x-y) (he.symm ▸ trivial) (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp h0

-- A difference aperture at an actual shared point expands to the entire subspace
-- if both sets are homogeneous and their differences absorb that subspace.
theorem absorb_difference (P Q : Set V) (S : Submodule ℝ V)
    (leS : Diff P Q ⊆ (S:Set V))
    (abs : ∀ d∈S,∃ t:ℝ,0<t ∧ t • d∈Diff P Q)
    (scale : ∀ t:ℝ,0<t→∀ d∈Diff P Q,t • d∈Diff P Q) :
    Diff P Q=(S:Set V) := by
  apply Set.Subset.antisymm leS
  intro d hd
  obtain ⟨t,ht,h⟩ := abs d hd
  have h0:=scale t⁻¹ (inv_pos.mpr ht) _ h
  rwa [smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul] at h0

end Differences

section StrictImages
variable {I J V W : Type*} [Fintype I] [Fintype J]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def StrictImage (A : (I→ℝ) →ₗ[ℝ] V) : Set V :=
  {x | ∃ a : I→ℝ, (∀ i,0<a i) ∧ A a=x}

theorem common_strict_gives_difference (A : (I→ℝ) →ₗ[ℝ] V)
    (B : (J→ℝ) →ₗ[ℝ] V) (x : V) :
    x∈StrictImage A ∧ x∈StrictImage B ↔
    ∃ a:I→ℝ,∃ b:J→ℝ,(∀ i,0<a i) ∧ (∀ j,0<b j) ∧ A a=x ∧ B b=x := by
  constructor
  · rintro ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
    exact ⟨a,b,ha,hb,hea,heb⟩
  · rintro ⟨a,b,ha,hb,hea,heb⟩
    exact ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩

theorem shift_positive (a u : I→ℝ) (ha : ∀ i,0<a i) :
    ∃ T:ℝ,0<T ∧ ∀t:ℝ,T≤t→∀i,0<t*a i+u i := by
  let T := 1+∑ i, |u i|/a i
  have hn : ∀ i,0≤|u i|/a i := fun i=>div_nonneg (abs_nonneg _) (ha i).le
  have hT : 0<T := by
    have := Finset.sum_nonneg (s:=Finset.univ) (fun i _=>hn i)
    dsimp [T]; linarith
  refine ⟨T,hT,?_⟩
  intro t ht i
  have h1 : |u i|/a i ≤ ∑ j,|u j|/a j :=
    Finset.single_le_sum (fun j _=>hn j) (Finset.mem_univ i)
  have h2 : |u i|/a i<t := by dsimp [T] at ht; linarith
  have h3 := (div_lt_iff₀ (ha i)).mp h2
  linarith [neg_le_abs (u i)]

theorem strict_difference_absorbs (A : (I→ℝ) →ₗ[ℝ] V)
    (B : (J→ℝ) →ₗ[ℝ] V)
    (hex : ∃ x, x∈StrictImage A ∧ x∈StrictImage B) :
    Diff (StrictImage A) (StrictImage B)=((A.range⊔B.range:Submodule ℝ V):Set V) := by
  apply Set.Subset.antisymm
  · rintro d ⟨x,⟨a,_,rfl⟩,y,⟨b,_,rfl⟩,rfl⟩
    exact Submodule.sub_mem _ ((show A.range≤A.range⊔B.range from le_sup_left) ⟨a,rfl⟩) ((show B.range≤A.range⊔B.range from le_sup_right) ⟨b,rfl⟩)
  · intro v hv
    obtain ⟨p,⟨a,rfl⟩,q,⟨b,rfl⟩,h⟩ := Submodule.mem_sup.mp hv
    obtain ⟨x,⟨c,hc,hec⟩,⟨d,hd,hed⟩⟩ := hex
    obtain ⟨T,htT,ht⟩:=shift_positive c a hc
    obtain ⟨U,huU,hu⟩:=shift_positive d (-b) hd
    let L := max T U
    have hL : T≤L := le_max_left _ _
    have hL' : U≤L := le_max_right _ _
    refine ⟨A (L • c+a),⟨L • c+a,ht L hL,rfl⟩,
          B (L • d-b),⟨L • d-b,?_,rfl⟩,?_⟩
    · intro i
      have hh:=hu L hL' i
      simpa [sub_eq_add_neg] using hh
    · rw [map_add,map_sub,map_smul,map_smul,hec,hed,←h]
      abel

theorem joint_rank_minimum (A : (I→ℝ) →ₗ[ℝ] V)
    (B : (J→ℝ) →ₗ[ℝ] V) (T:V→ₗ[ℝ]W) [FiniteDimensional ℝ W]
    (hex : ∃ x, x∈StrictImage A ∧ x∈StrictImage B)
    (hs : Safe T (StrictImage A) (StrictImage B)) :
    Module.finrank ℝ ↥(A.range⊔B.range) ≤ Module.finrank ℝ W :=
  subspace_rank_lower T _ _ _ (strict_difference_absorbs A B hex) hs

theorem zero_in_difference (P Q : Set V) :
    (0:V)∈Diff P Q ↔ ∃x,x∈P∧x∈Q := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    have he := sub_eq_zero.mp h
    exact ⟨x,hx,he.symm ▸ hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,x,hy,sub_self x⟩

theorem safe_disjoint_cells (T:V→ₗ[ℝ]W) (P Q : Set V)
    (hbad : ¬∃x,x∈P∧x∈Q) :
    Safe T P Q ↔ ¬∃x∈P,∃y∈Q,T x=T y := by
  constructor
  · intro hs H
    obtain ⟨x,hx,y,hy,e⟩:=H
    exact hbad ⟨x,hx,(hs x hx y hy e).symm ▸ hy⟩
  · intro h x hx y hy he
    exact False.elim (h ⟨x,hx,y,hy,he⟩)

-- Strict positive coefficients give all signed-direction tests, enabling
-- certificates on the genuine native column span rather than free codes.
variable [DecidableEq I]
theorem apply_columns (A : (I→ℝ) →ₗ[ℝ] V) (a : I→ℝ) :
    A a=∑i,a i • A (Pi.single i 1) := by
  have hl : a=∑i,a i • (Pi.single i (1:ℝ) : I→ℝ) := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [Finset.sum_ite_eq, mul_ite]
  calc
    A a = A (∑i,a i • (Pi.single i (1:ℝ) : I→ℝ)) := congrArg A hl
    _ = _ := by simp [map_sum]

theorem columns_separate_strict (A : (I→ℝ) →ₗ[ℝ] V) (g : V→ₗ[ℝ]ℝ)
    (h : ∀ i,0≤g (A (Pi.single i 1))) (hp : ∃i,0<g (A (Pi.single i 1))) :
    ∀ x∈StrictImage A,0<g x := by
  rintro x ⟨a,ha,rfl⟩
  rw [apply_columns A a,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_pos'
  · intro i hi; exact mul_nonneg (ha i).le (h i)
  · obtain ⟨i,hi⟩:=hp
    exact ⟨i,Finset.mem_univ i,mul_pos (ha i) hi⟩

theorem column_separation_characterization (A : (I→ℝ) →ₗ[ℝ] V) (g : V→ₗ[ℝ]ℝ) :
    (∀ x∈StrictImage A,0<g x) ↔
    (∀ i,0≤g (A (Pi.single i 1))) ∧ ∃i,0<g (A (Pi.single i 1)) := by
  constructor
  · intro H
    have h : ∀ i,0≤g (A (Pi.single i 1)) := by
      intro i
      by_contra! hn
      let base : I→ℝ := fun _=>1
      let c:ℝ := g (A base)
      let m := (|c|+1)/(-g (A (Pi.single i 1)))
      have hm : 0 < m := div_pos (by positivity) (by linarith)
      let a : I→ℝ := base + m • (Pi.single i (1:ℝ) : I→ℝ)
      have ha : ∀j,0<a j := by
        intro j
        by_cases hji:j=i <;> simp [a,base,Pi.single_apply,hji,hm.le] <;> linarith
      have hq := H (A a) ⟨a,ha,rfl⟩
      have hmul : m * (-g (A (Pi.single i 1))) = |c|+1 := by
        dsimp [m]; exact div_mul_cancel₀ _ (by linarith)
      dsimp [a] at hq
      rw [map_add,map_smul,map_add,map_smul] at hq
      change 0<c+m*g (A (Pi.single i 1)) at hq
      have hmul' : - (m*g (A (Pi.single i 1))) = |c|+1 := by linarith
      linarith [le_abs_self c]
    refine ⟨h,?_⟩
    by_contra! H0
    let a:I→ℝ := fun _=>1
    have hpos := H (A a) ⟨a,fun _=>by norm_num [a],rfl⟩
    rw [apply_columns A a,map_sum] at hpos
    have hs : ∀i, g (a i • A (Pi.single i 1))=0 := by
      intro i
      rw [map_smul,le_antisymm (H0 i) (h i),smul_zero]
    simp [hs] at hpos
  · rintro ⟨h,hp⟩; exact columns_separate_strict A g h hp


theorem positive_kernel_fills_range (A :(I→ℝ)→ₗ[ℝ]V)
    (h:∃ a:I→ℝ,(∀i,0<a i) ∧ A a=0) :
    StrictImage A=(A.range:Set V) := by
  apply Set.Subset.antisymm
  · rintro x ⟨a,_,rfl⟩; exact ⟨a,rfl⟩
  · rintro x ⟨u,rfl⟩
    obtain ⟨a,ha,hz⟩:=h
    obtain ⟨M,hM,hs⟩:=shift_positive a u ha
    refine ⟨M•a+u,hs M le_rfl,?_⟩
    rw [map_add,map_smul,hz,smul_zero,zero_add]

def JointSafe (T:V→ₗ[ℝ]W) (R:Set V) :=
    ∀d∈R,T d=0→d=0

theorem realizable_joint_rank (A:(I→ℝ)→ₗ[ℝ]V) (T:V→ₗ[ℝ]W)
    [FiniteDimensional ℝ W] (h:∃a:I→ℝ,(∀i,0<a i)∧A a=0)
    (safe:JointSafe T (StrictImage A)) :
    Module.finrank ℝ A.range ≤ Module.finrank ℝ W := by
  rw [JointSafe,positive_kernel_fills_range A h] at safe
  have hj : Function.Injective (T.domRestrict A.range) := by
    intro x y he
    change T x.val=T y.val at he
    have hr:(x-y:A.range).val∈((A.range):Set V):=(x-y).property
    have hz:=safe _ hr (by change T (x.val-y.val)=0; rw [map_sub,he,sub_self])
    exact sub_eq_zero.mp (Subtype.ext hz)
  exact LinearMap.finrank_le_finrank_of_injective hj

theorem residual_strict_separator (A:(I→ℝ)→ₗ[ℝ]V) (T:V→ₗ[ℝ]W)
    (g:W→ₗ[ℝ]ℝ) (h:∀i,0≤g (T (A (Pi.single i 1))))
    (hp:∃i,0<g (T (A (Pi.single i 1)))) :
    ∀d∈StrictImage A,T d≠0 := by
  intro d hd hz
  have H := columns_separate_strict A (g.comp T) h hp d hd
  change 0<g (T d) at H
  rw [hz,map_zero] at H
  exact lt_irrefl _ H

end StrictImages

section UniformLP
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]

theorem support_smul_pos (x : I→ℝ) (t : ℝ) (ht : 0<t) :
    Supp (t • x)=Supp x := by
  ext i
  simp only [mem_support,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro h; exact pos_of_mul_pos_right h ht.le
  · exact mul_pos ht

theorem feas_smul (A : (I→ℝ)→ₗ[ℝ]V) (S:Finset I) (x:I→ℝ)
    (hx:Feas A S x) (t:ℝ) (ht:0≤t) : Feas A S (t • x) := by
  refine ⟨fun i=>mul_nonneg ht (hx.1 i),?_,?_⟩
  · rw [map_smul,hx.2.1,smul_zero]
  · intro i hi; simp [hx.2.2 i hi]

def Bounded (x z : I→ℝ) : Prop := ∀ i, 0≤z i ∧ z i≤1 ∧ z i≤x i

theorem positive_marker_requires_support (x z:I→ℝ) (h:Bounded x z)
    {i:I} (hp:0<z i) : i∈Supp x := (mem_support x i).mpr (lt_of_lt_of_le hp (h i).2.2)

theorem uniformLP_upper (A:(I→ℝ)→ₗ[ℝ]V) (S:Finset I) (x z:I→ℝ)
    (hx:Feas A S x) (hz:Bounded x z) :
    ∑ i,z i ≤ ((trim A S).card:ℝ) := by
  have hle : ∀i∈Finset.univ,z i≤ if i∈trim A S then (1:ℝ) else 0 := by
    intro i _
    split
    · exact (hz i).2.1
    · rename_i hi
      by_contra! hpos
      exact hi (support_maximal A S hx (positive_marker_requires_support x z hz hpos))
  have h := Finset.sum_le_sum hle
  simpa using h

theorem uniformLP_achieves (A:(I→ℝ)→ₗ[ℝ]V) (S:Finset I) :
    ∃ x z:I→ℝ,Feas A S x∧Bounded x z∧(∑i,z i)=((trim A S).card:ℝ) := by
  obtain ⟨u,hu,he⟩:=trim_achieved A S
  let Z := trim A S
  let a := 1+∑ i∈Z,(u i)⁻¹
  have hp : ∀ i∈Z,0<u i := fun i hi=>(mem_support u i).mp (he.symm ▸ hi)
  have ha : 0<a := by
    have hn := Finset.sum_nonneg (s:=Z) (fun i hi=>(inv_pos.mpr (hp i hi)).le)
    dsimp [a]; linarith
  let x := a • u
  let z : I→ℝ := fun i=>if i∈Z then 1 else 0
  have hx : Feas A S x := feas_smul A S u hu a ha.le
  refine ⟨x,z,hx,?_,?_⟩
  · intro i
    by_cases hi:i∈Z
    · have h0 : (u i)⁻¹≤∑j∈Z,(u j)⁻¹ :=
        Finset.single_le_sum (fun j hj=>(inv_pos.mpr (hp j hj)).le) hi
      have h1 : (u i)⁻¹≤a := by dsimp [a]; linarith
      have h2:=mul_le_mul_of_nonneg_right h1 (hp i hi).le
      rw [inv_mul_cancel₀ (ne_of_gt (hp i hi))] at h2
      simp [z,x,hi]; exact h2
    · simp [z,hi]; exact hx.1 i
  · simp [z,Z]

end UniformLP

section Homogenized
variable {I V W : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem homogeneous_exact_profile (A:(I→ℝ)→ₗ[ℝ]V) (B:(I→ℝ)→ₗ[ℝ]W)
    (b:W) (S:Finset I) (P:Set (Finset I)) :
    (∃ x, Feas A S x∧B x=b∧Meets P (Supp x)) ↔
    (∃ (x : I→ℝ) (t:ℝ), Feas A S x∧0<t∧B x=t•b∧Meets P (Supp x)) := by
  constructor
  · rintro ⟨x,hx,hb,hp⟩
    exact ⟨x,1,hx,zero_lt_one,by simpa using hb,hp⟩
  · rintro ⟨x,t,hx,ht,hb,hp⟩
    let y:=t⁻¹ • x
    refine ⟨y,feas_smul A S x hx _ (inv_pos.mpr ht).le,?_,?_⟩
    · dsimp [y]
      rw [map_smul,hb,smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul]
    · simpa [y,support_smul_pos x _ (inv_pos.mpr ht)] using hp

end Homogenized



section HResidual
variable {I V W Y : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]
def RestrictedImage (A:(I→ℝ)→ₗ[ℝ]V) (B:(I→ℝ)→ₗ[ℝ]W) : Set W :=
  {w|∃ x:I→ℝ,(∀i,0<x i)∧A x=0∧B x=w}

theorem restricted_full_span (A:(I→ℝ)→ₗ[ℝ]V) (B:(I→ℝ)→ₗ[ℝ]W)
    (h:∃ x:I→ℝ,(∀i,0<x i)∧A x=0∧B x=0) :
    RestrictedImage A B=((B.domRestrict A.ker).range:Set W) := by
  apply Set.Subset.antisymm
  · rintro w ⟨x,hx,ha,hb⟩
    exact ⟨⟨x,ha⟩,hb⟩
  · rintro w ⟨u,rfl⟩
    obtain ⟨x,hx,ha,hb⟩:=h
    obtain ⟨c,hc,hs⟩:=shift_positive x u.val hx
    refine ⟨c • x+u.val,hs c le_rfl,?_,?_⟩
    · rw [map_add,map_smul,ha,smul_zero,zero_add]
      exact u.property
    · change B (c • x+u.val)=B u.val
      rw [map_add,map_smul,hb,smul_zero,zero_add]

theorem restricted_rank_lower (A:(I→ℝ)→ₗ[ℝ]V) (B:(I→ℝ)→ₗ[ℝ]W)
    (T:W→ₗ[ℝ]Y) [FiniteDimensional ℝ Y]
    (h:∃x:I→ℝ,(∀i,0<x i)∧A x=0∧B x=0)
    (safe:JointSafe T (RestrictedImage A B)) :
    Module.finrank ℝ (B.domRestrict A.ker).range ≤ Module.finrank ℝ Y := by
  rw [JointSafe,restricted_full_span A B h] at safe
  let S:Submodule ℝ W := (B.domRestrict A.ker).range
  have hi : Function.Injective (T.domRestrict S) := by
    intro x y hxy
    have eq:T x.val=T y.val:=hxy
    have h0 := safe (x-y:S).val (x-y).property (by
      change T (x.val-y.val)=0
      rw [map_sub,eq,sub_self])
    exact sub_eq_zero.mp (Subtype.ext h0)
  exact LinearMap.finrank_le_finrank_of_injective hi

variable [DecidableEq I]
theorem restricted_row_separator (A:(I→ℝ)→ₗ[ℝ]V)
    (B:(I→ℝ)→ₗ[ℝ]W) (T:W→ₗ[ℝ]Y) (g:V→ₗ[ℝ]ℝ) (h:Y→ₗ[ℝ]ℝ)
    (hn:∀j,0≤g (A (Pi.single j 1))+h (T (B (Pi.single j 1))))
    (hp:∃j,0<g (A (Pi.single j 1))+h (T (B (Pi.single j 1)))) :
    ∀w∈RestrictedImage A B,T w≠0 := by
  rintro w ⟨x,hx,ha,hb⟩ hz
  let p := g.comp A+h.comp (T.comp B)
  have h1:0<p x := by
    rw [apply_columns p x]
    simp only [smul_eq_mul]
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hx j).le (hn j)
    · obtain ⟨j,hj⟩:=hp
      exact ⟨j,Finset.mem_univ j,mul_pos (hx j) hj⟩
  change 0<g (A x)+h (T (B x)) at h1
  rw [ha,hb,hz,map_zero,map_zero,add_zero] at h1
  exact lt_irrefl _ h1

end HResidual

end
end JointObservable
