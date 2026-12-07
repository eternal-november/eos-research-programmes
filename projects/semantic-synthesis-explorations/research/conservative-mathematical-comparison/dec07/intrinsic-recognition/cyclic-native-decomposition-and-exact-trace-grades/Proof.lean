import Mathlib

namespace NativeCyclicTrace
open Set
open scoped BigOperators

section Literal
variable {P U X Y E : Type*}

def Closed (s t : P → U) (p : P) : Prop := s p = t p

def ActualTrace (s t : P → U) := {p : P // Closed s t p}

def DiagonalFibre (s t : P → U) (u : U) := {p : P // s p = u ∧ t p = u}

def traceFibreEquiv (s t : P → U) :
    ActualTrace s t ≃ Σ u : U, DiagonalFibre s t u where
  toFun p := ⟨s p.1,⟨p.1,rfl,p.2.symm⟩⟩
  invFun x := ⟨x.2.1,x.2.2.1.trans x.2.2.2.symm⟩
  left_inv p := rfl
  right_inv x := by
    rcases x with ⟨u,p,hp,ht⟩
    cases hp
    rfl

theorem trace_fibre_retains_actual (s t : P → U) (p : ActualTrace s t) :
    (traceFibreEquiv s t p).2.val = p.val := rfl

theorem trace_nonempty_iff_diagonal (s t : P → U) :
    Nonempty (ActualTrace s t) ↔ ∃ u p, s p = u ∧ t p = u := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨s p,p,rfl,hp.symm⟩
  · rintro ⟨u,p,hs,ht⟩
    exact ⟨p,hs.trans ht.symm⟩

theorem trace_equal_endpoints (s t : P → U) (q : P → X) (r : P → Y)
    (x : X) (y : Y) :
    (∃ p, s p = t p ∧ q p = x ∧ r p = y) ↔
      ∃ u p, s p = u ∧ t p = u ∧ q p = x ∧ r p = y := by
  constructor
  · rintro ⟨p,h,hs,ht⟩
    exact ⟨s p,p,rfl,h.symm,hs,ht⟩
  · rintro ⟨u,p,hs,ht,hx,hy⟩
    exact ⟨p,hs.trans ht.symm,hx,hy⟩

theorem actual_trace_weight_sum [Fintype U] [Fintype P] [DecidableEq U] {S : Type*} [AddCommMonoid S]
    (s t : P → U) (w : P → S) :
    (∑ p ∈ Finset.univ.filter (fun p => s p = t p), w p) =
      ∑ u : U, ∑ p ∈ Finset.univ.filter (fun p => s p = u ∧ t p = u), w p := by
  classical
  have hh := Finset.sum_fiberwise (Finset.univ.filter (fun p => s p = t p)) s w
  rw [← hh]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨he,hs⟩
    exact ⟨hs,he.symm.trans hs⟩
  · rintro ⟨hs,ht⟩
    exact ⟨hs.trans ht.symm,hs⟩

variable {B : E → Type*} (s t : ∀ e, P → B e)

def SeamClosed (C : Set E) (p : P) : Prop := ∀ e ∈ C, s e p = t e p

theorem seam_union_iff (C D : Set E) (p : P) :
    SeamClosed s t (C ∪ D) p ↔ SeamClosed s t C p ∧ SeamClosed s t D p := by
  unfold SeamClosed
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inl he),fun e he => h e (Or.inr he)⟩
  · rintro ⟨h,k⟩ e he
    exact he.elim (h e) (k e)

theorem seam_cut_iff (C : Set E) (p : P) :
    (∀ e, s e p = t e p) ↔ SeamClosed s t C p ∧ SeamClosed s t Cᶜ p := by
  constructor
  · intro h
    exact ⟨fun e _ => h e,fun e _ => h e⟩
  · rintro ⟨h,k⟩ e
    by_cases he : e ∈ C
    · exact h e he
    · exact k e he

theorem seam_order_commutes (C D : Set E) (p : P) :
    (SeamClosed s t C p ∧ SeamClosed s t D p) ↔
      SeamClosed s t (D ∪ C) p := by
  rw [seam_union_iff]
  exact and_comm

theorem closed_cut_labels_unique (C : Set E) (p : P)
    (u v : ∀ e : C, B e) (hu : ∀ e : C, s e p = u e)
    (hv : ∀ e : C, s e p = v e) : u = v := by
  funext e
  exact (hu e).symm.trans (hv e)

theorem joint_cut_trace_iff (C : Set E) (p : P) :
    (∀ e, s e p = t e p) ↔
      SeamClosed s t Cᶜ p ∧
      ∃ u : ∀ e : C, B e, ∀ e : C, s e p = u e ∧ t e p = u e := by
  constructor
  · intro h
    exact ⟨fun e _ => h e,fun e => s e p,fun e => ⟨rfl,(h e).symm⟩⟩
  · rintro ⟨hc,u,hu⟩ e
    by_cases he : e ∈ C
    · exact (hu ⟨e,he⟩).1.trans (hu ⟨e,he⟩).2.symm
    · exact hc e he

end Literal

section Costs
variable {I P A : Type*} [Fintype I]

theorem local_lower_sum (fine coarse : I → ℝ) (h : ∀ i, coarse i ≤ fine i) :
    (∑ i, coarse i) ≤ ∑ i, fine i := by
  exact Finset.sum_le_sum (fun i _ => h i)

theorem local_tight_iff (fine coarse : I → ℝ) (h : ∀ i, coarse i ≤ fine i) :
    (∑ i, fine i) = (∑ i,coarse i) ↔ ∀ i, fine i = coarse i := by
  have he := Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => h i)
  simpa only [Finset.mem_univ,true_implies,eq_comm] using he

theorem local_excess_nonneg (fine coarse : I → ℝ) (h : ∀ i, coarse i ≤ fine i) :
    0 ≤ ∑ i, (fine i - coarse i) :=
  Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (h i))

theorem local_excess_identity (fine coarse : I → ℝ) :
    (∑ i, fine i) = (∑ i, coarse i) + ∑ i, (fine i - coarse i) := by
  rw [Finset.sum_sub_distrib]
  ring

theorem local_excess_zero_iff (fine coarse : I → ℝ) (h : ∀ i, coarse i ≤ fine i) :
    (∑ i, (fine i - coarse i)) = 0 ↔ ∀ i, fine i = coarse i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (h i))]
  simp only [Finset.mem_univ,true_implies,sub_eq_zero]

variable (q : P → A) (fine : P → I → ℝ) (coarse : A → I → ℝ)
variable (m : ℝ)

def Tight (p : P) : Prop := ∀ i, fine p i = coarse (q p) i
def CoarseMin (a : A) : Prop := (∑ i, coarse a i) = m
def FineAt (p : P) : Prop := (∑ i, fine p i) = m

theorem global_cost_lower
    (lower : ∀ p i, coarse (q p) i ≤ fine p i)
    (bound : ∀ a, m ≤ ∑ i, coarse a i) (p : P) :
    m ≤ ∑ i, fine p i :=
  (bound (q p)).trans (local_lower_sum _ _ (lower p))

theorem exact_min_record_iff
    (lower : ∀ p i, coarse (q p) i ≤ fine p i)
    (bound : ∀ a, m ≤ ∑ i, coarse a i) (p : P) :
    FineAt fine m p ↔ CoarseMin coarse m (q p) ∧ Tight q fine coarse p := by
  constructor
  · intro h
    change (∑ i, fine p i) = m at h
    have hb := bound (q p)
    have hl := local_lower_sum _ _ (lower p)
    have hm : (∑ i,coarse (q p) i) = m := by linarith
    exact ⟨hm,(local_tight_iff _ _ (lower p)).mp (h.trans hm.symm)⟩
  · rintro ⟨h,t⟩
    exact ((local_tight_iff _ _ (lower p)).mpr t).trans h

theorem one_tight_lift_suffices_value
    (lower : ∀ p i, coarse (q p) i ≤ fine p i)
    (bound : ∀ a, m ≤ ∑ i, coarse a i) :
    (∃ p, FineAt fine m p) ↔ ∃ p, CoarseMin coarse m (q p) ∧ Tight q fine coarse p := by
  exact exists_congr (exact_min_record_iff q fine coarse m lower bound)

theorem exact_optimal_image
    (lower : ∀ p i, coarse (q p) i ≤ fine p i)
    (bound : ∀ a, m ≤ ∑ i, coarse a i) (a : A) :
    (∃ p, q p = a ∧ FineAt fine m p) ↔
      CoarseMin coarse m a ∧ ∃ p, q p = a ∧ Tight q fine coarse p := by
  constructor
  · rintro ⟨p,rfl,h⟩
    have hp := (exact_min_record_iff q fine coarse m lower bound p).mp h
    exact ⟨hp.1,p,rfl,hp.2⟩
  · rintro ⟨ha,p,rfl,ht⟩
    exact ⟨p,rfl,(exact_min_record_iff q fine coarse m lower bound p).mpr ⟨ha,ht⟩⟩

theorem weight_exclusion_iff (S : Finset P) (w : P → ℝ)
    (h : ∀ p ∈ S, 0 ≤ w p) (Q : P → Prop) [DecidablePred Q] :
    (∑ p ∈ S.filter Q, w p) = (∑ p ∈ S, w p) ↔
      ∀ p ∈ S, ¬ Q p → w p = 0 := by
  have hs := Finset.sum_filter_add_sum_filter_not S Q w
  have hz : (∑ p ∈ S.filter (fun p => ¬ Q p), w p) = 0 ↔
    ∀ p ∈ S, ¬ Q p → w p = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_filter,and_imp]
    · intro p hp
      exact h p (Finset.mem_filter.mp hp).1
  rw [← hz]
  constructor <;> intro H <;> linarith

end Costs

section RelWords
variable {X Y Z W : Type*}
abbrev Rel (X Y : Type*) := X → Y → Prop

def comp (R : Rel X Y) (S : Rel Y Z) : Rel X Z :=
  fun x z => ∃ y, R x y ∧ S y z

def diag (R : Rel X X) : Prop := ∃ x, R x x

theorem comp_assoc (R : Rel X Y) (S : Rel Y Z) (T : Rel Z W) :
    comp (comp R S) T = comp R (comp S T) := by
  funext x w
  apply propext
  constructor
  · rintro ⟨z,⟨y,hr,hs⟩,ht⟩
    exact ⟨y,hr,z,hs,ht⟩
  · rintro ⟨y,hr,z,hs,ht⟩
    exact ⟨z,⟨y,hr,hs⟩,ht⟩

theorem diagonal_cyclic (R : Rel X Y) (S : Rel Y X) :
    diag (comp R S) ↔ diag (comp S R) := by
  constructor
  · rintro ⟨x,y,h,k⟩
    exact ⟨y,x,k,h⟩
  · rintro ⟨y,x,h,k⟩
    exact ⟨x,y,k,h⟩

theorem compose_native_graph {f : X → Y} {g : Y → Z} :
    comp (fun x y => f x = y) (fun y z => g y = z) =
      (fun x z => g (f x) = z) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y,rfl,h⟩
    exact h
  · intro h
    exact ⟨f x,rfl,h⟩

theorem diagonal_graph_fixed (f : X → X) :
    diag (fun x y => f x = y) ↔ ∃ x, f x = x := Iff.rfl

theorem same_prefix_same_return (R S : Rel X Y) (suffix : Rel Y X) (h : R = S) :
    diag (comp R suffix) ↔ diag (comp S suffix) := by rw [h]

theorem same_prefix_removes_middle (pref : Rel X Y) (middle : Rel Y Y)
    (suffix : Rel Y X) (h : comp pref middle = pref) :
    diag (comp (comp pref middle) suffix) ↔ diag (comp pref suffix) := by rw [h]

def word (l : List (Rel X X)) : Rel X X :=
  l.foldl comp (fun x y => x = y)

theorem empty_native_word : word ([] : List (Rel X X)) = (fun x y => x = y) := rfl

theorem empty_return [Nonempty X] : diag (word ([] : List (Rel X X))) := by
  rcases ‹Nonempty X› with ⟨x⟩
  exact ⟨x,rfl⟩

theorem word_snoc (l : List (Rel X X)) (R : Rel X X) :
    word (l ++ [R]) = comp (word l) R := by simp [word,List.foldl_append]

end RelWords

section Holonomy
variable {V E B : Type*} {X : V → Type*}
variable (src dst : E → V) (s : ∀ e, X (src e) ≃ X (dst e))
variable (t : ∀ v, B ≃ X v)

def Return (e : E) : B ≃ B := (t (src e)).trans ((s e).trans (t (dst e)).symm)

theorem return_fixed_iff (e : E) (b : B) :
    Return src dst s t e b = b ↔ s e (t (src e) b) = t (dst e) b := by
  change (t (dst e)).symm (s e (t (src e) b)) = b ↔ _
  constructor
  · intro h
    have h' := congrArg (t (dst e)) h
    simpa using h'
  · intro h
    rw [h,Equiv.symm_apply_apply]

theorem all_return_fixed_iff (b : B) :
    (∀ e, Return src dst s t e b = b) ↔
      ∀ e, s e (t (src e) b) = t (dst e) b := by
  simp only [return_fixed_iff]

theorem old_endpoint_mark_retained (v : V) (b : B) (x : X v) :
    t v b = x ↔ b = (t v).symm x := by
  constructor
  · intro h
    rw [← h,Equiv.symm_apply_apply]
  · intro h
    rw [h,Equiv.apply_symm_apply]

def RootCoherence (b : B) : Prop := ∀ e, Return src dst s t e b = b

def TreeLabel (x : ∀ v, X v) : Prop := ∃ b : B, ∀ v, x v = t v b

theorem root_parameter_unique (v : V) (b c : B)
    (h : ∀ j, t j b = t j c) : b = c := (t v).injective (h v)

theorem tree_actual_joint_iff (b : B) (x : ∀ v, X v) (h : ∀ v, x v = t v b) :
    (∀ e,s e (x (src e)) = x (dst e)) ↔ RootCoherence src dst s t b := by
  unfold RootCoherence
  simp only [h,return_fixed_iff]

end Holonomy

section GroupMarks
variable {G B C Y L A : Type*} [Group G] [MulAction G B]

def Fixed (H : Subgroup G) (b : B) : Prop := ∀ h : G, h ∈ H → h • b = b

theorem fixed_stabilizer_iff (H : Subgroup G) (b : B) :
    Fixed H b ↔ H ≤ MulAction.stabilizer G b := by
  unfold Fixed
  simp only [SetLike.le_def,MulAction.mem_stabilizer_iff]

theorem generator_fixed_iff (S : Set G) (b : B) :
    Fixed (Subgroup.closure S) b ↔ ∀ g ∈ S, g • b = b := by
  rw [fixed_stabilizer_iff,Subgroup.closure_le]
  simp only [Set.subset_def,SetLike.mem_coe,MulAction.mem_stabilizer_iff]

theorem fixed_small_subgroup (H K : Subgroup G) (h : H ≤ K) (b : B) :
    Fixed K b → Fixed H b := fun hk g hg => hk g (h hg)

theorem fixed_generated_union (S T : Set G) (b : B) :
    Fixed (Subgroup.closure (S ∪ T)) b ↔
      Fixed (Subgroup.closure S) b ∧ Fixed (Subgroup.closure T) b := by
  simp only [generator_fixed_iff,Set.mem_union]
  constructor
  · intro h
    exact ⟨fun g hg => h g (Or.inl hg),fun g hg => h g (Or.inr hg)⟩
  · rintro ⟨h,k⟩ g hg
    exact hg.elim (h g) (k g)

theorem conditional_fixed_under_base [MulAction G Y] (p : B → Y)
    (equiv : ∀ (g : G) (b : B), p (g • b) = g • p b) (H : Subgroup G)
    (b : B) (y : Y) (hp : p b = y) (hb : Fixed H b) :
    H ≤ MulAction.stabilizer G y := by
  intro h hh
  rw [MulAction.mem_stabilizer_iff,← hp,← equiv,hb h hh]

theorem transported_weight_equiv (c : B → L) (h : G) (b : B) :
    (fun g : G => c (g • (h • b))) = (fun g => c ((g*h) • b)) := by
  funext g
  rw [mul_smul]

theorem transported_weight_original (c : B → L) (b : B) :
    (fun g : G => c (g • b)) 1 = c b := by simp

theorem anchor_orbit_well_defined [MulAction G C] (b : B) (c : C)
    (same : MulAction.stabilizer G b = MulAction.stabilizer G c)
    (g h : G) : g • b = h • b ↔ g • c = h • c := by
  have he (x : B) : g • x = h • x ↔ h⁻¹*g ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff,mul_smul]
    constructor
    · intro H
      rw [H,inv_smul_smul]
    · intro H
      have H' := congrArg (fun z : B => h • z) H
      simpa using H'
  have he' (x : C) : g • x = h • x ↔ h⁻¹*g ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff,mul_smul]
    constructor
    · intro H
      rw [H,inv_smul_smul]
    · intro H
      have H' := congrArg (fun z : C => h • z) H
      simpa using H'
  rw [he,he',same]

theorem equivariant_named_weight [MulAction G C]
    (f : B → C) (equiv : ∀ (g : G) (b : B), f (g • b) = g • f b)
    (c : B → L) (d : C → L) (h : ∀ b,c b = d (f b))
    (b : B) : (fun g : G => c (g • b)) = fun g => d (g • f b) := by
  funext g
  rw [h,equiv]

end GroupMarks

section IsolatedMark
variable {I : Type*} [Fintype I]

theorem signed_orbit_parts (z : ℤ) :
    (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  by_cases h : 0 ≤ z
  · rw [Int.toNat_of_nonneg h,Int.toNat_of_nonpos (by omega : -z ≤ 0)]
    simp
  · rw [Int.toNat_of_nonpos (by omega : z ≤ 0),Int.toNat_of_nonneg (by omega : 0 ≤ -z)]
    simp

theorem isolated_mark_nonnegative_realization [DecidableEq I] (T : I → I → ℤ) (v : I → ℤ)
    (k : I) (N : ℤ) (hN : N ≠ 0)
    (h : ∀ i, (∑ j, T i j * v j) = if i = k then N else 0) :
    ∃ p q : I → ℕ,
      (∀ i ≠ k, (∑ j, T i j * (p j : ℤ)) = ∑ j, T i j * (q j : ℤ)) ∧
      (∑ j, T k j * (p j : ℤ)) ≠ ∑ j, T k j * (q j : ℤ) := by
  classical
  have hd (i : I) :
      (∑ j, T i j * ((v j).toNat : ℤ)) -
        (∑ j, T i j * ((-v j).toNat : ℤ)) = ∑ j, T i j * v j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub,signed_orbit_parts]
  refine ⟨fun j => (v j).toNat,fun j => (-v j).toNat,?_,?_⟩
  · intro i hi
    have he := hd i
    rw [h,if_neg hi] at he
    linarith
  · intro he
    have hd' := hd k
    rw [he,sub_self,h,if_pos rfl] at hd'
    exact hN hd'.symm

end IsolatedMark

section TriangularMarks
variable {I : Type*} [Fintype I] [DecidableEq I] [LinearOrder I]

theorem triangular_mark_det_nonzero (T : Matrix I I ℚ)
    (ht : T.BlockTriangular id) (hd : ∀ i, T i i ≠ 0) : T.det ≠ 0 := by
  rw [Matrix.det_of_upperTriangular ht]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)

theorem triangular_mark_injective (T : Matrix I I ℚ)
    (ht : T.BlockTriangular id) (hd : ∀ i, T i i ≠ 0) :
    Function.Injective T.mulVec := by
  intro a b hab
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr (triangular_mark_det_nonzero T ht hd)
  have h := congrArg (fun x => T⁻¹.mulVec x) hab
  simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul T hu,Matrix.one_mulVec] using h

theorem triangular_mark_rational_isolate (T : Matrix I I ℚ)
    (ht : T.BlockTriangular id) (hd : ∀ i, T i i ≠ 0) (k : I) :
    ∃ x : I → ℚ, T.mulVec x = fun i => if i = k then 1 else 0 := by
  let a : I → ℚ := fun i => if i = k then 1 else 0
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr (triangular_mark_det_nonzero T ht hd)
  refine ⟨T⁻¹.mulVec a,?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hu, Matrix.one_mulVec]

end TriangularMarks

section TraceKernel
variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable (A : Subalgebra k (Matrix I I k))

def TraceEquiv (x y : A) : Prop :=
  ∀ z : A, ((x : Matrix I I k) * (z : Matrix I I k)).trace =
    ((y : Matrix I I k) * (z : Matrix I I k)).trace

theorem trace_equiv_refl (x : A) : TraceEquiv A x x := fun _ => rfl

theorem trace_equiv_eq_kernel (x y : A) :
    TraceEquiv A x y ↔ ∀ z : A, (((x-y : A) : Matrix I I k) * (z : Matrix I I k)).trace = 0 := by
  unfold TraceEquiv
  simp only [Subalgebra.coe_sub,sub_mul,Matrix.trace_sub,sub_eq_zero]

theorem trace_equiv_mul_right (x y a : A) (h : TraceEquiv A x y) :
    TraceEquiv A (x*a) (y*a) := by
  intro z
  have hz := h (a*z)
  simpa only [Subalgebra.coe_mul,Matrix.mul_assoc] using hz

theorem trace_equiv_mul_left (x y a : A) (h : TraceEquiv A x y) :
    TraceEquiv A (a*x) (a*y) := by
  intro z
  change ((a.val*x.val)*z.val).trace = ((a.val*y.val)*z.val).trace
  rw [Matrix.mul_assoc a.val x.val z.val, Matrix.trace_mul_comm a.val (x.val*z.val),
      Matrix.mul_assoc x.val z.val a.val,
      Matrix.mul_assoc a.val y.val z.val,Matrix.trace_mul_comm a.val (y.val*z.val),
      Matrix.mul_assoc y.val z.val a.val]
  exact h (z*a)

theorem trace_equiv_add (x y a b : A) (h : TraceEquiv A x y) (h' : TraceEquiv A a b) :
    TraceEquiv A (x+a) (y+b) := by
  intro z
  change ((x.val+a.val)*z.val).trace = ((y.val+b.val)*z.val).trace
  simp only [add_mul, Matrix.trace_add,h z,h' z]

end TraceKernel

section KleinFour

abbrev V4 := ZMod 2 × ZMod 2
abbrev B6 := Fin 3 × ZMod 2
abbrev C6 := V4 ⊕ Fin 2

def shiftB (g : V4) (x : B6) : B6 :=
  (x.1,x.2 + if x.1 = 0 then g.1 else if x.1 = 1 then g.2 else g.1+g.2)

def shiftC (g : V4) (x : C6) : C6 :=
  match x with
  | Sum.inl h => Sum.inl (g.1+h.1,g.2+h.2)
  | Sum.inr i => Sum.inr i

def fixesB (g : V4) : Finset B6 := Finset.univ.filter (fun x => shiftB g x = x)
def fixesC (g : V4) : Finset C6 := Finset.univ.filter (fun x => shiftC g x = x)

theorem klein_all_single_word_counts (g : V4) : (fixesB g).card = (fixesC g).card := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem klein_native_B_size : (Finset.univ : Finset B6).card = 6 := by decide
theorem klein_native_C_size : (Finset.univ : Finset C6).card = 6 := by decide

theorem klein_two_individual_nonempty (g : V4) : (fixesB g).Nonempty := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem klein_joint_B_empty :
    (fixesB (1,0) ∩ fixesB (0,1)).card = 0 := by decide

theorem klein_joint_C_two :
    (fixesC (1,0) ∩ fixesC (0,1)).card = 2 := by decide

theorem klein_joint_grade_separated :
    (fixesB (1,0) ∩ fixesB (0,1)).card ≠
      (fixesC (1,0) ∩ fixesC (0,1)).card := by
  rw [klein_joint_B_empty,klein_joint_C_two]
  decide

theorem klein_B_composition (g h : V4) (x : B6) :
    shiftB g (shiftB h x) = shiftB (g+h) x := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  rcases x with ⟨i,j⟩
  fin_cases i <;> simp [shiftB,add_assoc,add_comm,add_left_comm]

theorem klein_C_composition (g h : V4) (x : C6) :
    shiftC g (shiftC h x) = shiftC (g+h) x := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  rcases x with ⟨u,v⟩ | i
  · simp [shiftC,add_assoc]
  · rfl

end KleinFour
end NativeCyclicTrace
