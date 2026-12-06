import Mathlib
namespace SymbolicDecomposition
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

section Gluing
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I]

def Killed (K : Submodule R M) (a : R) : Prop := ∀ x ∈ K, a • x = 0

def AnnPartition (H : I → Ideal R) (a : I → R) : Prop :=
  (∑ i, a i)=1 ∧ ∀ i r, r ∈ H i → a i*r = 0

def idealKernel (H : Ideal R) : Submodule R M := H • (⊤ : Submodule R M)

omit [Fintype I] in
theorem ideal_ann_kills (H : Ideal R) (a : R) (h : ∀ r∈H,a*r=0) :
    Killed (idealKernel (M:=M) H) a := by
  intro x hx
  apply Submodule.smul_induction_on (p:=fun x=>a • x=0) hx
  · intro r hr m _
    rw [smul_smul,h r hr,zero_smul]
  · intro x y hx hy
    rw [smul_add,hx,hy,add_zero]

theorem partition_kills (H : I→Ideal R) (a : I→R) (ha : AnnPartition H a) :
    ∀ i, Killed (idealKernel (M:=M) (H i)) (a i) :=
  fun i => ideal_ann_kills _ _ (ha.2 i)

omit [Fintype I] in
theorem killed_sum_pair {K L : Submodule R M} {a : R} (ha : Killed K a) {x : M}
    (hx : x∈K⊔L) : a • x ∈ L := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [smul_add,ha y hy,zero_add]
  exact L.smul_mem _ hz

theorem weighted_glue (K : I→Submodule R M) (a : I→R)
    (hs : (∑ i, a i)=1) (ha : ∀ i, Killed (K i) (a i))
    (x : I→M) (hc : ∀ i j, x i - x j ∈ K i ⊔ K j) :
    ∀ j, (∑ i, a i • x i)-x j ∈ K j := by
  intro j
  have he : (∑ i, a i • (x i-x j)) = (∑ i, a i • x i)-x j := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,one_smul]
  rw [← he]
  apply Submodule.sum_mem
  exact fun i _ => killed_sum_pair (ha i) (hc i j)

theorem joint_inject_from_kills (K : I→Submodule R M) (a : I→R)
    (hs : (∑ i, a i)=1) (ha : ∀ i, Killed (K i) (a i)) {x : M}
    (hx : ∀ i, x∈K i) : x=0 := by
  calc
    x = (∑ i, a i) • x := by rw [hs,one_smul]
    _ = ∑ i, a i • x := Finset.sum_smul
    _ = 0 := Finset.sum_eq_zero (fun i _ => ha i x (hx i))

theorem exact_glue (H : I→Ideal R) (a : I→R) (ha : AnnPartition H a)
    (x : I→M) (hc : ∀ i j, x i-x j ∈ idealKernel (H i) ⊔ idealKernel (H j)) :
    ∃! m : M, ∀ i,m-x i ∈ idealKernel (H i) := by
  refine ⟨∑ i, a i • x i,weighted_glue _ _ ha.1 (partition_kills _ _ ha) x hc,?_⟩
  intro y hy
  apply sub_eq_zero.mp
  apply joint_inject_from_kills (fun i=>idealKernel (H i)) a ha.1 (partition_kills _ _ ha)
  intro i
  have h := (idealKernel (H i)).sub_mem (hy i) (weighted_glue _ _ ha.1 (partition_kills _ _ ha) x hc i)
  convert h using 1; abel

end Gluing

section MatrixWitness
variable {R I G : Type*} [CommRing R] [Fintype I] [Fintype G]

def presentation (owner : G→I) (g : G→R) : (I→R) →ₗ[R] (Option G→R) where
  toFun a := fun row => match row with
    | none => ∑ i, a i
    | some j => g j * a (owner j)
  map_add' a b := by
    funext row
    cases row with
    | none => simp [Finset.sum_add_distrib]
    | some j => simp [mul_add]
  map_smul' c a := by
    funext row
    cases row with
    | none => simp [Finset.mul_sum]
    | some j => simp; ring

def genIdeal (owner : G→I) (g : G→R) (i : I) : Ideal R :=
  Ideal.span {r | ∃ j, owner j=i ∧ g j=r}

def distinguished : Option G→R := fun row => if row = none then 1 else 0

omit [Fintype G] in
theorem partition_of_generator_ann (owner : G→I) (g : G→R) (a : I→R)
    (hs : (∑ i, a i)=1) (ha : ∀ j,g j*a (owner j)=0) :
    AnnPartition (genIdeal owner g) a := by
  refine ⟨hs,?_⟩
  intro i r hr
  let Q : Ideal R := (LinearMap.lsmul R R (a i)).ker
  have hQ : genIdeal owner g i ≤ Q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change a i * g j=0
    rw [← hj,mul_comm]
    exact ha j
  exact hQ hr

omit [Fintype G] in
theorem distinguished_in_range (owner : G→I) (g : G→R) :
    (distinguished : Option G→R) ∈ (presentation owner g).range ↔
      ∃ a, AnnPartition (genIdeal owner g) a := by
  constructor
  · rintro ⟨a,ha⟩
    have hs := congrFun ha none
    change (∑ i, a i)=1 at hs
    have hgen (j : G) := congrFun ha (some j)
    refine ⟨a,partition_of_generator_ann owner g a hs ?_⟩
    intro j
    simpa [presentation,distinguished] using hgen j
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    funext row
    cases row with
    | none => exact ha.1
    | some j =>
      have hm : g j ∈ genIdeal owner g (owner j) := Ideal.subset_span ⟨j,rfl,rfl⟩
      change g j*a (owner j)=0
      rw [mul_comm]
      exact ha.2 _ _ hm

abbrev WitnessModule (owner : G→I) (g : G→R) :=
  (Option G→R) ⧸ (presentation owner g).range

def witness (owner : G→I) (g : G→R) : WitnessModule owner g :=
  Submodule.Quotient.mk distinguished

omit [Fintype G] in
theorem witness_zero_iff (owner : G→I) (g : G→R) :
    witness owner g=0 ↔ ∃a,AnnPartition (genIdeal owner g) a := by
  rw [witness,Submodule.Quotient.mk_eq_zero,distinguished_in_range]

def unitCoordinate {Z : Type*} (z : Z) : Z→R := fun x=>if x=z then 1 else 0

theorem witness_difference (owner : G→I) (g : G→R) (i : I) :
    distinguished - presentation owner g (unitCoordinate i) =
      ∑ j:G, (if owner j=i then -g j else 0) • unitCoordinate (some j) := by
  funext row
  cases row with
  | none =>
    change (1:R)-(∑ k, if k=i then (1:R) else 0) = _
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i),sub_self,Finset.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [Pi.smul_apply]
    simp [unitCoordinate]
  | some j =>
    change (0:R)-g j*(if owner j=i then 1 else 0) = _
    simp only [Finset.sum_apply,Pi.smul_apply,unitCoordinate,smul_eq_mul,Option.some.injEq]
    rw [Finset.sum_eq_single j]
    · by_cases h : owner j=i <;> simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

theorem witness_locally_killed (owner : G→I) (g : G→R) (i : I) :
    witness owner g ∈ idealKernel (genIdeal owner g i) := by
  let L := presentation owner g
  have he : distinguished - L (unitCoordinate i) ∈ idealKernel (genIdeal owner g i) := by
    rw [witness_difference]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem_smul _ (by trivial)
    by_cases h : owner j=i
    · simp only [h,if_true]
      exact (genIdeal owner g i).neg_mem (Ideal.subset_span ⟨j,h,rfl⟩)
    · simp [h]
  have hw : witness owner g = L.range.mkQ (distinguished-L (unitCoordinate i)) := by
    rw [map_sub]
    have hz : L.range.mkQ (L (unitCoordinate i))=0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [hz,sub_zero]
    rfl
  rw [hw]
  apply Submodule.smul_induction_on (p:=fun x=>L.range.mkQ x∈idealKernel (genIdeal owner g i)) he
  · intro r hr n _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr (by trivial)
  · intro x y hx hy
    rw [map_add]
    exact (idealKernel (genIdeal owner g i)).add_mem hx hy

theorem universal_obstruction (owner : G→I) (g : G→R)
    (h : ¬∃a,AnnPartition (genIdeal owner g) a) :
    ∃ w : WitnessModule owner g,w≠0 ∧ ∀ i,w∈idealKernel (genIdeal owner g i) := by
  exact ⟨witness owner g,fun he=>h ((witness_zero_iff owner g).mp he),witness_locally_killed owner g⟩

end MatrixWitness

section Ledger
variable {R M C I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup C] [Module R C] [Fintype I] [Fintype J]

def crossing (a:I→R) (b:J→R) (g:I→M→ₗ[R] C) (h:J→M→ₗ[R] C)
    (f:M→ₗ[R] C) (i:I) (j:J) : M→ₗ[R] C :=
  b j • g i + a i • h j - (a i*b j) • f

omit [Fintype I] in
theorem crossing_row (a:I→R) (b:J→R) (g:I→M→ₗ[R] C) (h:J→M→ₗ[R] C)
    (f:M→ₗ[R] C) (hb:(∑j,b j)=1) (hh:(∑j,h j)=f) (i:I) :
    (∑j,crossing a b g h f i j)=g i := by
  unfold crossing
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_smul,hb,one_smul,← Finset.smul_sum,hh]
  have he : (∑ j,(a i*b j) • f) = a i • f := by
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum,← Finset.sum_smul,hb,one_smul]
  rw [he,add_sub_cancel_right]

omit [Fintype J] in
theorem crossing_col (a:I→R) (b:J→R) (g:I→M→ₗ[R] C) (h:J→M→ₗ[R] C)
    (f:M→ₗ[R] C) (ha:(∑i,a i)=1) (hg:(∑i,g i)=f) (j:J) :
    (∑i,crossing a b g h f i j)=h j := by
  unfold crossing
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.smul_sum,hg,← Finset.sum_smul,ha,one_smul]
  have he : (∑ i,(a i*b j) • f) = b j • f := by
    simp_rw [mul_comm (a _) (b j),← smul_smul]
    rw [← Finset.smul_sum,← Finset.sum_smul,ha,one_smul]
  rw [he,add_sub_cancel_left]

omit [Fintype I] [Fintype J] in
theorem crossing_kills (K : I→Submodule R M) (L : J→Submodule R M)
    (a:I→R) (b:J→R) (g:I→M→ₗ[R] C) (h:J→M→ₗ[R] C)
    (f:M→ₗ[R] C) (ha:∀i,Killed (K i) (a i)) (hb:∀j,Killed (L j) (b j))
    (hg:∀i x,x∈K i → g i x=0) (hh:∀j x,x∈L j → h j x=0) :
    ∀i j x,x∈K i⊔L j → crossing a b g h f i j x=0 := by
  intro i j x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  have hu0 : crossing a b g h f i j u =0 := by
    unfold crossing
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
    rw [hg i u hu,smul_zero,zero_add,← LinearMap.map_smul,ha i u hu,map_zero]
    rw [← LinearMap.map_smul,mul_comm (a i) (b j),← smul_smul,ha i u hu,smul_zero,map_zero,sub_zero]
  have hv0 : crossing a b g h f i j v =0 := by
    unfold crossing
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
    rw [hh j v hv,smul_zero,add_zero,← LinearMap.map_smul]
    rw [hb j v hv,map_zero]
    rw [← LinearMap.map_smul,← smul_smul,hb j v hv,smul_zero,map_zero,sub_zero]
  rw [hu0,hv0,add_zero]

end Ledger

section AbstractDefect
variable {R F H I : Type*} [Ring R] [AddCommGroup F] [Module R F]
  [AddCommGroup H] [Module R H] [Fintype I] [Nontrivial I]

def diagonalFiber (p : F→ₗ[R] H) : Submodule R (I→F) where
  carrier := {x | ∀ i j,p (x i)=p (x j)}
  zero_mem' := by simp
  add_mem' hx hy := by intro i j; simp [hx i j,hy i j]
  smul_mem' a x hx := by intro i j; simp [hx i j]

omit [Fintype I] [Nontrivial I] in
theorem mem_diag {p:F→ₗ[R] H} {x:I→F} :
    x∈diagonalFiber p ↔ ∀ i j,p (x i)=p (x j) := Iff.rfl

def diagonalProjection (p:F→ₗ[R] H) (i0:I) : diagonalFiber (I:=I) p →ₗ[R] H :=
  p.comp ((LinearMap.proj i0).comp (diagonalFiber p).subtype)

omit [Fintype I] [Nontrivial I] in
theorem diagProjection_eval (p:F→ₗ[R] H) (i0:I) (x:diagonalFiber (I:=I) p) :
    diagonalProjection p i0 x = p (x.val i0) := rfl

omit [Fintype I] [Nontrivial I] in
theorem diagProjection_same (p:F→ₗ[R] H) (i0 i:I) (x:diagonalFiber (I:=I) p) :
    diagonalProjection p i0 x = p (x.val i) := x.property i0 i

omit [Fintype I] [Nontrivial I] in
theorem diagProjection_surj (p:F→ₗ[R] H) (hp:Function.Surjective p) (i0:I) :
    Function.Surjective (diagonalProjection p i0) := by
  intro z
  obtain ⟨v,hv⟩ := hp z
  exact ⟨⟨fun _=>v,fun _ _=>rfl⟩,hv⟩

def smallRelations (p:F→ₗ[R] H) : Submodule R (diagonalFiber (I:=I) p) :=
  Submodule.span R {x | ∃ i, x.val i=0}

omit [Fintype I] [Nontrivial I] in
theorem small_le_ker (p:F→ₗ[R] H) (i0:I) :
    smallRelations p ≤ (diagonalProjection p i0).ker := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,hi⟩
  apply LinearMap.mem_ker.mpr
  rw [diagProjection_same p i0 i x,hi,map_zero]

theorem relation_by_singles (p:F→ₗ[R] H) (i0:I) :
    (diagonalProjection p i0).ker ≤ smallRelations p := by
  intro x hx
  have hx0 (i:I) : p (x.val i)=0 := by
    rw [← diagProjection_same p i0 i x]
    exact LinearMap.mem_ker.mp hx
  have hf (i:I) : Pi.single (M:=fun _ : I => F) i (x.val i) ∈ diagonalFiber p := by
    have hz (j:I) : p (Pi.single (M:=fun _ : I => F) i (x.val i) j)=0 := by
      by_cases hj:j=i
      · subst j; simpa using hx0 i
      · rw [Pi.single_eq_of_ne hj,map_zero]
    exact fun j k => (hz j).trans (hz k).symm
  let z (i:I) : diagonalFiber (I:=I) p := ⟨Pi.single (M:=fun _ : I => F) i (x.val i),hf i⟩
  have hz (i:I) : z i ∈ smallRelations p := by
    apply Submodule.subset_span
    obtain ⟨j,hji⟩ := exists_ne i
    exact ⟨j,Pi.single_eq_of_ne hji _⟩
  have hsum : (∑ i,z i)=x := by
    apply Subtype.ext
    funext j
    rw [Submodule.coe_sum,Finset.sum_apply]
    change (∑ i,Pi.single (M:=fun _ : I => F) i (x.val i) j)=x.val j
    simp [Finset.sum_pi_single]
  rw [← hsum]
  exact (smallRelations p).sum_mem (fun i _=>hz i)

theorem proper_scope_relation_kernel (p:F→ₗ[R] H) (i0:I) :
    smallRelations p=(diagonalProjection p i0).ker :=
  le_antisymm (small_le_ker p i0) (relation_by_singles p i0)

theorem arbitrary_defect (p:F→ₗ[R] H) (hp:Function.Surjective p) (i0:I) :
    Nonempty ((diagonalFiber (I:=I) p ⧸ smallRelations p) ≃ₗ[R] H) := by
  rw [proper_scope_relation_kernel p i0]
  exact ⟨LinearMap.quotKerEquivOfSurjective _ (diagProjection_surj p hp i0)⟩

end AbstractDefect

section ProofResidues
variable {B A : Type*} [AddCommGroup B] [AddCommGroup A]

def NoTorsionAt (A : Type*) [AddCommGroup A] (d:ℕ) : Prop :=
  ∀ a:A,d • a=0 → a=0

theorem multiple_cancel {d:ℕ} (ht : NoTorsionAt A d) {x y:A}
    (h:d • x=d • y) : x=y := by
  apply sub_eq_zero.mp
  apply ht
  rw [nsmul_sub,h,sub_self]

theorem residue_obstruction (P:B→+A) (d:ℕ) (ht:NoTorsionAt A d)
    (u:B) (v:A) (h:P u=d • v) :
    (∃k:B,P k=0 ∧ ∃t:B,u=k+d • t) ↔ v∈P.range := by
  constructor
  · rintro ⟨k,hk,t,hu⟩
    refine ⟨t,?_⟩
    apply multiple_cancel ht
    rw [← h,← map_nsmul,hu,map_add,hk,zero_add]
  · rintro ⟨t,rfl⟩
    refine ⟨u-d • t,?_,t,?_⟩
    · rw [map_sub,map_nsmul,h,sub_self]
    · abel

theorem residue_division_well_defined (P:B→+A) (d:ℕ) (ht:NoTorsionAt A d)
    {u u':B} {v v':A} {t:B}
    (hu:P u=d • v) (hu':P u'=d • v') (he:u'=u+d • t) :
    v'=v+P t := by
  apply multiple_cancel ht
  rw [← hu',nsmul_add,← hu,← map_nsmul,he,map_add]

theorem missing_proof_identity (P:B→+A) (d:ℕ) (ht:NoTorsionAt A d)
    {v:A} (h:d • v∈P.range) (hbad:v∉P.range) :
    ∃u:B,P u=d • v ∧ ¬(∃k:B,P k=0 ∧ ∃t:B,u=k+d • t) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu,fun he=>hbad ((residue_obstruction P d ht u v hu).1 he)⟩

theorem every_local_proof_reduces_iff (P:B→+A) (d:ℕ) (ht:NoTorsionAt A d) :
    (∀u:B, (∃v:A,P u=d • v) → ∃k:B,P k=0 ∧ ∃t:B,u=k+d • t) ↔
      ∀v:A,d • v∈P.range → v∈P.range := by
  constructor
  · intro h v hm
    obtain ⟨u,hu⟩ := hm
    exact (residue_obstruction P d ht u v hu).1 (h u ⟨v,hu⟩)
  · rintro h u ⟨v,hu⟩
    exact (residue_obstruction P d ht u v hu).2 (h v ⟨u,hu⟩)

end ProofResidues

section SplitObstructions
variable {R M Q C : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [AddCommGroup C] [Module R C]

def Extends (q : M→ₗ[R] Q) (f:M→ₗ[R] C) : Prop :=
  ∃g:Q→ₗ[R] C,g.comp q=f

theorem split_extends (q : M→ₗ[R] Q) (s:Q→ₗ[R] M) (hs:s.comp q=LinearMap.id)
    (f:M→ₗ[R] C) : Extends q f := by
  exact ⟨f.comp s,by rw [LinearMap.comp_assoc,hs,LinearMap.comp_id]⟩

theorem id_extends_iff_split (q : M→ₗ[R] Q) :
    Extends q (LinearMap.id : M→ₗ[R] M) ↔
      ∃s:Q→ₗ[R] M,s.comp q=LinearMap.id := Iff.rfl

theorem split_injective (q : M→ₗ[R] Q) (s:Q→ₗ[R] M) (hs:s.comp q=LinearMap.id) :
    Function.Injective q := by
  intro x y he
  have ht (z:M) : s (q z)=z := DFunLike.congr_fun hs z
  rw [← ht x,← ht y,he]

theorem complement_divisibility (U V:Submodule R M) (hdis:Disjoint U V) (hc:U⊔V=⊤)
    {x:M} (hx:x∈U) (r:R) (y:M) (he:x=r • y) :
    ∃u∈U,x=r • u := by
  obtain ⟨u,hu,v,hv,huy⟩ := Submodule.mem_sup.mp (show y∈U⊔V by rw [hc]; trivial)
  refine ⟨u,hu,?_⟩
  have he' : x=r • u+r • v := by rw [he,← huy,smul_add]
  have hd : r • v ∈ U⊓V := by
    refine ⟨?_,V.smul_mem _ hv⟩
    have hz := U.sub_mem hx (U.smul_mem r hu)
    convert hz using 1
    rw [he']; abel
  have hzero : r • v=0 := by
    have hh := disjoint_iff_inf_le.mp hdis hd
    exact (Submodule.mem_bot R).mp hh
  rw [he',hzero,add_zero]

end SplitObstructions

section RelativeGrade
variable {E C : Type*} [AddCommGroup E] [AddCommGroup C]

theorem multiple_invisible (d:ℕ) (hC:∀x:C,d • x=0) (f:E→+C) {x:E}
    (hx:∃y:E,x=d • y) : f x=0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_nsmul,hC]

theorem torsion_invisible (d:ℕ) (hC:NoTorsionAt C d) (f:E→+C) {x:E}
    (hx:d • x=0) : f x=0 := by
  apply hC
  rw [← map_nsmul,hx,map_zero]

theorem all_native_checks_fail (d:ℕ) (hC:∀x:C,d • x=0) {H:AddSubgroup E}
    (h:∃x∈H,x≠0 ∧ ∃y:E,x=d • y) :
    ∃x∈H,x≠0 ∧ ∀f:E→+C,f x=0 := by
  obtain ⟨x,hx,hn,hm⟩ := h
  exact ⟨x,hx,hn,fun f=>multiple_invisible d hC f hm⟩

end RelativeGrade

section CircleDual
open CategoryTheory
abbrev CircleA := AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem circle_extends {E : Type} [AddCommGroup E] (H : AddSubgroup E)
    (φ : H→+CircleA) : ∃ψ:E→+CircleA, ψ.comp H.subtype=φ := by
  letI : Injective (AddCommGrpCat.of CircleA) := AddCommGrpCat.injective_of_divisible _
  let i := AddCommGrpCat.ofHom H.subtype
  haveI : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr H.subtype_injective
  obtain ⟨ψ,hψ⟩ := Injective.factors (AddCommGrpCat.ofHom φ) i
  refine ⟨ψ.hom,?_⟩
  have he := congrArg AddCommGrpCat.Hom.hom hψ
  simpa [i,AddCommGrpCat.hom_comp] using he

theorem factors_through_surj {E M C : Type*} [AddCommGroup E] [AddCommGroup M] [AddCommGroup C]
    (q : E→+M) (hq : Function.Surjective q) (φ:E→+C) :
    (∀x∈q.ker,φ x=0) ↔ ∃ψ:M→+C,φ=ψ.comp q := by
  constructor
  · intro h
    let pick (m:M) := (hq m).choose
    have hp (m:M) : q (pick m)=m := (hq m).choose_spec
    have he (x y:E) (hh:q x=q y) : φ x=φ y := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply h
      simp [AddMonoidHom.mem_ker,hh]
    let ψ : M→+C := {
      toFun := fun m=>φ (pick m)
      map_zero' := by
        change φ (pick 0)=0
        rw [he _ 0 (by rw [hp,map_zero]),map_zero]
      map_add' := fun m n=>by
        change φ (pick (m+n))=φ (pick m)+φ (pick n)
        rw [he _ (pick m+pick n) (by rw [hp,map_add,hp,hp]),map_add] }
    refine ⟨ψ,?_⟩
    ext x
    change φ x = φ (pick (q x))
    exact he x (pick (q x)) (hp _).symm
  · rintro ⟨ψ,rfl⟩ x hx
    rw [AddMonoidHom.comp_apply,AddMonoidHom.mem_ker.mp hx,map_zero]

theorem authentic_character {E M : Type} [AddCommGroup E] [AddCommGroup M]
    (q:E→+M) (φ:E→+CircleA) :
    (∀x∈q.ker,φ x=0) ↔ ∃ψ:M→+CircleA,φ=ψ.comp q := by
  constructor
  · intro h
    obtain ⟨χ,hχ⟩ :=
      (factors_through_surj q.rangeRestrict q.rangeRestrict_surjective φ).1
        (by simpa only [AddMonoidHom.ker_rangeRestrict] using h)
    obtain ⟨ψ,hψ⟩ := circle_extends q.range χ
    refine ⟨ψ,?_⟩
    rw [hχ,← hψ]
    rfl
  · rintro ⟨ψ,rfl⟩ x hx
    rw [AddMonoidHom.comp_apply,AddMonoidHom.mem_ker.mp hx,map_zero]

def restrictCircle {E : Type} [AddCommGroup E] (H:AddSubgroup E) :
    (E→+CircleA) →+ (H→+CircleA) where
  toFun φ := φ.comp H.subtype
  map_zero' := by ext x; rfl
  map_add' f g := by ext x; rfl

theorem restrictCircle_surj {E : Type} [AddCommGroup E] (H:AddSubgroup E) :
    Function.Surjective (restrictCircle H) := by
  intro φ
  exact circle_extends H φ

theorem restrictCircle_kernel {E : Type} [AddCommGroup E] (H:AddSubgroup E)
    (φ:E→+CircleA) :
    φ∈(restrictCircle H).ker ↔ ∀x∈H,φ x=0 := by
  constructor
  · intro h x hx
    have he := AddMonoidHom.mem_ker.mp h
    exact DFunLike.congr_fun he ⟨x,hx⟩
  · intro h
    apply AddMonoidHom.mem_ker.mpr
    ext x
    exact h x.val x.property

theorem dual_defect_exact {E : Type} [AddCommGroup E] (H:AddSubgroup E) :
    Nonempty (((E→+CircleA) ⧸ (restrictCircle H).ker) ≃+ (H→+CircleA)) :=
  ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (restrictCircle_surj H)⟩

end CircleDual

end
end SymbolicDecomposition
