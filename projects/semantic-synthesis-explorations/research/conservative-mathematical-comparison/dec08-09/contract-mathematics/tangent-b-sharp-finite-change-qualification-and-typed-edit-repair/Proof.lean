import Mathlib
open Set Filter
namespace TangentRepair
variable {X Y : Type*} [MetricSpace X] [CompleteSpace X]
  [NormedAddCommGroup Y]
def RightLift (F : Set (X × Y)) (k : ℝ) : Prop :=
  ∀ x y, (x,y) ∈ F → ∀ v, ∃ x', (x',v) ∈ F ∧ dist x' x ≤ k * ‖v-y‖

theorem geometric_repair_limit (x : ℕ → X) (k q r : ℝ)
    (hk : 0 ≤ k) (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (hstep : ∀ n, dist (x (n+1)) (x n) ≤ k*r*q^n) :
    ∃ z, Tendsto x atTop (nhds z) ∧ dist z (x 0) ≤ k*r/(1-q) := by
  have hs : Summable (fun n : ℕ => k*r*q^n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left (k*r)
  have hc : CauchySeq x := cauchySeq_of_dist_le_of_summable _ (fun n => by
    rw [dist_comm]; exact hstep n) hs
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,hz,le_of_tendsto (hz.dist tendsto_const_nhds) ?_⟩
  apply Eventually.of_forall
  intro n
  have hb : dist (x n) (x 0) ≤ ∑ i ∈ Finset.range n, dist (x i) (x (i+1)) := by
    rw [dist_comm]; exact dist_le_range_sum_dist x n
  calc
    dist (x n) (x 0) ≤ _ := hb
    _ ≤ ∑ i ∈ Finset.range n, k*r*q^i := Finset.sum_le_sum (fun i _ => by rw [dist_comm]; exact hstep i)
    _ ≤ ∑' i : ℕ, k*r*q^i := Summable.sum_le_tsum _ (fun i _ => by positivity) hs
    _ = k*r/(1-q) := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

theorem residual_iteration_bound (r : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ n, r (n+1) ≤ q*r n) : ∀ n, r n ≤ q^n*r 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      r (n+1) ≤ q*r n := h n
      _ ≤ q*(q^n*r 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q^(n+1)*r 0 := by rw [pow_succ]; ring

theorem global_scalar_edit_repair (F : Set (X × Y)) (hc : IsClosed F)
    (g : X → Y) (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (hkl : l*k < 1)
    (hr : RightLift F k) (hg : Continuous g)
    (hlip : ∀ x x', ‖g x'-g x‖ ≤ l*dist x' x)
    (x0 : X) (y0 v : Y) (h0 : (x0,y0) ∈ F) :
      ∃ x, (x,v-g x) ∈ F ∧ dist x x0 ≤ k*‖v-g x0-y0‖/(1-l*k) := by
  classical
  have hs : ∀ p : {p : X × Y // p ∈ F}, ∃ p' : {p : X × Y // p ∈ F},
      p'.val.2 = v-g p.val.1 ∧
      dist p'.val.1 p.val.1 ≤ k*‖v-g p.val.1-p.val.2‖ := by
    intro p
    obtain ⟨x,hx,hd⟩ := hr p.val.1 p.val.2 p.property (v-g p.val.1)
    exact ⟨⟨(x,v-g p.val.1),hx⟩,rfl,hd⟩
  choose step hy hd using hs
  let s : ℕ → {p : X × Y // p ∈ F} := fun n => (step^[n]) ⟨(x0,y0),h0⟩
  have hsrec (n : ℕ) : s (n+1) = step (s n) := Function.iterate_succ_apply' _ _ _
  let x : ℕ → X := fun n => (s n).val.1
  let y : ℕ → Y := fun n => (s n).val.2
  let r : ℕ → ℝ := fun n => ‖v-g (x n)-y n‖
  have hxy (n : ℕ) : (x n,y n) ∈ F := (s n).property
  have hyrec (n : ℕ) : y (n+1) = v-g (x n) := by
    change (s (n+1)).val.2 = _; rw [hsrec]; exact hy _
  have hxrec (n : ℕ) : dist (x (n+1)) (x n) ≤ k*r n := by
    change dist (s (n+1)).val.1 (s n).val.1 ≤ _; rw [hsrec]; exact hd _
  have hrrec (n : ℕ) : r (n+1) ≤ (l*k)*r n := by
    dsimp [r]
    rw [hyrec]
    have he : v-g (x (n+1))-(v-g (x n)) = g (x n)-g (x (n+1)) := by abel
    rw [he,norm_sub_rev]
    calc
      ‖g (x (n+1))-g (x n)‖ ≤ l*dist (x (n+1)) (x n) := hlip _ _
      _ ≤ l*(k*r n) := mul_le_mul_of_nonneg_left (hxrec n) hl
      _ = (l*k)*r n := by ring
  have hq : 0 ≤ l*k := mul_nonneg hl hk
  have hstep (n : ℕ) : dist (x (n+1)) (x n) ≤ k*r 0*(l*k)^n := by
    calc
      _ ≤ k*r n := hxrec n
      _ ≤ k*((l*k)^n*r 0) :=
        mul_le_mul_of_nonneg_left (residual_iteration_bound r _ hq hrrec n) hk
      _ = _ := by ring
  obtain ⟨z,hz,hbound⟩ := geometric_repair_limit x k (l*k) (r 0) hk hq hkl (norm_nonneg _) hstep
  have hxs : Tendsto (fun n => x (n+1)) atTop (nhds z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hz
  have hys : Tendsto (fun n => v-g (x n)) atTop (nhds (v-g z)) :=
    ((hg.tendsto z).comp hz).const_sub v
  have hzmem : (z,v-g z) ∈ F := hc.mem_of_tendsto (hxs.prodMk_nhds hys) (Eventually.of_forall (fun n => by
    rw [← hyrec n]; exact hxy (n+1)))
  exact ⟨z,hzmem,hbound⟩

end TangentRepair

namespace TangentRepair.Block
open Matrix
variable {m n : Type*} [Fintype m] [Fintype n]
def Positive (K : Matrix m n ℝ) := ∀ i j, 0 ≤ K i j
omit [Fintype m] in
theorem mulVec_order (K : Matrix m n ℝ) (hK : Positive K)
    (u v : n → ℝ) (h : ∀ j, u j ≤ v j) : ∀ i, (K *ᵥ u) i ≤ (K *ᵥ v) i := by
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hK i j))

omit [Fintype m] in
theorem abs_action (K : Matrix m n ℝ) (hK : Positive K) (v : n → ℝ) :
    ∀ i, |(K *ᵥ v) i| ≤ (K *ᵥ fun j => |v j|) i := by
  intro i
  simp only [Matrix.mulVec,dotProduct]
  calc
    |∑ j, K i j * v j| ≤ ∑ j, |K i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, K i j * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul,abs_of_nonneg (hK i j)]

omit [Fintype n] in
theorem positive_composition (K : Matrix m n ℝ) (L : Matrix n m ℝ)
    (hK : Positive K) (hL : Positive L) : Positive (L*K) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun t _ => mul_nonneg (hL i t) (hK t j))

theorem composed_residual_step (K : Matrix m n ℝ) (L : Matrix n m ℝ)
    (hL : Positive L) (u : n → ℝ) (d : m → ℝ) (u' : n → ℝ)
    (h : ∀ i, d i ≤ (K *ᵥ u) i) (h' : ∀ j, u' j ≤ (L *ᵥ d) j) :
    ∀ j, u' j ≤ ((L*K) *ᵥ u) j := by
  intro j
  rw [← Matrix.mulVec_mulVec]
  exact (h' j).trans (mulVec_order L hL _ _ h j)

variable [DecidableEq n]
theorem block_residual_history (A : Matrix n n ℝ) (hA : Positive A)
    (u : ℕ → n → ℝ) (h : ∀ t j, u (t+1) j ≤ (A *ᵥ u t) j) :
    ∀ t j, u t j ≤ (A^t *ᵥ u 0) j := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro j
    rw [pow_succ',← Matrix.mulVec_mulVec]
    exact (h t j).trans (mulVec_order A hA _ _ ih j)

omit [Fintype m] in
theorem block_spend_history (K : Matrix m n ℝ) (hK : Positive K)
    (A : Matrix n n ℝ) (hA : Positive A) (u : ℕ → n → ℝ)
    (d : ℕ → m → ℝ)
    (h : ∀ t j, u (t+1) j ≤ (A *ᵥ u t) j)
    (hd : ∀ t i, d t i ≤ (K *ᵥ u t) i) (t : ℕ) (i : m) :
    ∑ j ∈ Finset.range t, d j i ≤
      ∑ j ∈ Finset.range t, (K *ᵥ (A^j *ᵥ u 0)) i := by
  apply Finset.sum_le_sum
  intro j _
  exact (hd j i).trans (mulVec_order K hK _ _ (block_residual_history A hA u h j) i)

def LinearGraph (K : Matrix m n ℝ) : Set ((m → ℝ) × (n → ℝ)) :=
  {p | p.1 = K *ᵥ p.2}

omit [Fintype m] [DecidableEq n] in
theorem sharp_graph_lift (K : Matrix m n ℝ) (hK : Positive K)
    (x : m → ℝ) (y w : n → ℝ) (h : (x,y) ∈ LinearGraph K) :
    ∃ x', (x',w) ∈ LinearGraph K ∧ ∀ i, |x' i-x i| ≤ (K *ᵥ fun j => |w j-y j|) i := by
  have he : x = K *ᵥ y := h
  refine ⟨K *ᵥ w,rfl,?_⟩
  intro i
  rw [he]
  have hz := abs_action K hK (w-y) i
  rw [Matrix.mulVec_sub] at hz
  exact hz

def LinearEdit (K : Matrix m n ℝ) (L : Matrix n m ℝ) (b : n → ℝ) : Set ((m → ℝ) × (n → ℝ)) :=
  {p | p.1 = K *ᵥ p.2 ∧ p.2 - L *ᵥ p.1 = b}

theorem linear_edit_exact (K : Matrix m n ℝ) (L : Matrix n m ℝ)
    (b y : n → ℝ) (x : m → ℝ) :
    (x,y) ∈ LinearEdit K L b ↔ x = K *ᵥ y ∧ (1-L*K) *ᵥ y = b := by
  change x = K *ᵥ y ∧ y - L *ᵥ x = b ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← hx]
    exact hy
  · rintro ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← hx] at hy
    exact hy

theorem linear_edit_obstruction (K : Matrix m n ℝ) (L : Matrix n m ℝ)
    (b : n → ℝ) (hb : ∀ y, (1-L*K) *ᵥ y ≠ b) :
    LinearEdit K L b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  exact hb y ((linear_edit_exact K L b y x).mp h).2

theorem linear_edit_unique (K : Matrix m n ℝ) (L : Matrix n m ℝ)
    (b : n → ℝ) (Q : Matrix n n ℝ)
    (hQ : Q*(1-L*K)=1) (hQ' : (1-L*K)*Q=1) :
    LinearEdit K L b = {(K *ᵥ (Q *ᵥ b),Q *ᵥ b)} := by
  ext p
  rcases p with ⟨x,y⟩
  rw [linear_edit_exact]
  constructor
  · rintro ⟨hx,hy⟩
    have he : y = Q *ᵥ b := by
      rw [← hy,Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]
    rw [hx,he]
    simp
  · intro h
    have he : (x,y) = (K *ᵥ (Q *ᵥ b),Q *ᵥ b) := h
    cases he
    exact ⟨rfl,by rw [Matrix.mulVec_mulVec,hQ',Matrix.one_mulVec]⟩

theorem sequential_matrix_factor (K : Matrix m n ℝ) (B L : Matrix n m ℝ)
    (N : Matrix n n ℝ) (hN : N*(1-B*K)=1) :
    (1-L*(K*N))*(1-B*K)=1-(B+L)*K := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc L,Matrix.mul_assoc K,hN,Matrix.mul_one,Matrix.add_mul]
  abel

theorem sequential_inverse (K : Matrix m n ℝ) (B L : Matrix n m ℝ)
    (Q N : Matrix n n ℝ) (hN : N*(1-B*K)=1) (hQ : Q*(1-L*(K*N))=1) :
    (N*Q)*(1-(B+L)*K)=1 := by
  rw [← sequential_matrix_factor K B L N hN]
  rw [Matrix.mul_assoc N Q,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,hN]

end TangentRepair.Block

namespace TangentRepair
open Set Filter
variable {X Y W : Type*} [MetricSpace X] [CompleteSpace X]
  [NormedAddCommGroup Y] [CompleteSpace Y] [MetricSpace W] [CompleteSpace W]

def EditLift (E : Set (X × Y × W)) (l h : ℝ) : Prop :=
  ∀ x b w, (x,b,w) ∈ E → ∀ x', ∃ b' w', (x',b',w') ∈ E ∧
    ‖b'-b‖ ≤ l*dist x' x ∧ dist w' w ≤ h*dist x' x

def Actual (F : Set (X × Y)) (E : Set (X × Y × W)) : Set (X × Y × Y × W) :=
  {p | (p.1,p.2.1) ∈ F ∧ (p.1,p.2.2.1,p.2.2.2) ∈ E}

theorem global_relational_edit_repair (F : Set (X × Y)) (hF : IsClosed F)
    (E : Set (X × Y × W)) (hE : IsClosed E)
    (k l h : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (hh : 0 ≤ h) (hq1 : l*k < 1)
    (hr : RightLift F k) (he : EditLift E l h)
    (x0 : X) (y0 b0 v : Y) (w0 : W) (h0 : (x0,y0,b0,w0) ∈ Actual F E) :
    ∃ x y b w, (x,y,b,w) ∈ Actual F E ∧ y+b=v ∧
      dist x x0 ≤ k*‖v-b0-y0‖/(1-l*k) ∧
      dist y y0 ≤ ‖v-b0-y0‖/(1-l*k) ∧
      dist b b0 ≤ l*k*‖v-b0-y0‖/(1-l*k) ∧
      dist w w0 ≤ h*k*‖v-b0-y0‖/(1-l*k) := by
  classical
  let State := {p : X × Y × Y × W // p ∈ Actual F E}
  have hs : ∀ p : State, ∃ p' : State,
      p'.val.2.1 = v-p.val.2.2.1 ∧
      dist p'.val.1 p.val.1 ≤ k*‖v-p.val.2.2.1-p.val.2.1‖ ∧
      ‖p'.val.2.2.1-p.val.2.2.1‖ ≤ l*dist p'.val.1 p.val.1 ∧
      dist p'.val.2.2.2 p.val.2.2.2 ≤ h*dist p'.val.1 p.val.1 := by
    intro p
    obtain ⟨xf,hxf,hxd⟩ := hr p.val.1 p.val.2.1 p.property.1 (v-p.val.2.2.1)
    obtain ⟨be,we,hbe,hbd,hwd⟩ := he p.val.1 p.val.2.2.1 p.val.2.2.2 p.property.2 xf
    exact ⟨⟨(xf,v-p.val.2.2.1,be,we),hxf,hbe⟩,rfl,hxd,hbd,hwd⟩
  choose step hy hd hb hw using hs
  let s : ℕ → State := fun n => (step^[n]) ⟨(x0,y0,b0,w0),h0⟩
  have hsrec (n : ℕ) : s (n+1) = step (s n) := Function.iterate_succ_apply' _ _ _
  let x : ℕ → X := fun n => (s n).val.1
  let y : ℕ → Y := fun n => (s n).val.2.1
  let b : ℕ → Y := fun n => (s n).val.2.2.1
  let w : ℕ → W := fun n => (s n).val.2.2.2
  let r : ℕ → ℝ := fun n => ‖v-b n-y n‖
  have hxy (n : ℕ) : (x n,y n) ∈ F := (s n).property.1
  have hxbw (n : ℕ) : (x n,b n,w n) ∈ E := (s n).property.2
  have hyrec (n : ℕ) : y (n+1) = v-b n := by
    change (s (n+1)).val.2.1 = _; rw [hsrec]; exact hy _
  have hxrec (n : ℕ) : dist (x (n+1)) (x n) ≤ k*r n := by
    change dist (s (n+1)).val.1 (s n).val.1 ≤ _; rw [hsrec]; exact hd _
  have hbrec (n : ℕ) : ‖b (n+1)-b n‖ ≤ l*dist (x (n+1)) (x n) := by
    change ‖(s (n+1)).val.2.2.1-(s n).val.2.2.1‖ ≤ l*dist (s (n+1)).val.1 (s n).val.1
    rw [hsrec]; exact hb _
  have hwrec (n : ℕ) : dist (w (n+1)) (w n) ≤ h*dist (x (n+1)) (x n) := by
    change dist (s (n+1)).val.2.2.2 (s n).val.2.2.2 ≤ h*dist (s (n+1)).val.1 (s n).val.1
    rw [hsrec]; exact hw _
  have hrrec (n : ℕ) : r (n+1) ≤ (l*k)*r n := by
    dsimp [r]
    rw [hyrec]
    have hdv : v-b (n+1)-(v-b n) = b n-b (n+1) := by abel
    rw [hdv,norm_sub_rev]
    calc
      _ ≤ l*dist (x (n+1)) (x n) := hbrec n
      _ ≤ l*(k*r n) := mul_le_mul_of_nonneg_left (hxrec n) hl
      _ = (l*k)*r n := by ring
  have hq : 0 ≤ l*k := mul_nonneg hl hk
  have hr0 : 0 ≤ r 0 := norm_nonneg _
  have hrbd (n : ℕ) : r n ≤ (l*k)^n*r 0 :=
    residual_iteration_bound r _ hq hrrec n
  have hxstep (n : ℕ) : dist (x (n+1)) (x n) ≤ k*r 0*(l*k)^n := by
    calc
      _ ≤ k*r n := hxrec n
      _ ≤ k*((l*k)^n*r 0) := mul_le_mul_of_nonneg_left (hrbd n) hk
      _ = _ := by ring
  have hystep (n : ℕ) : dist (y (n+1)) (y n) ≤ 1*r 0*(l*k)^n := by
    rw [dist_eq_norm,hyrec]
    change r n ≤ _
    simpa [mul_comm] using hrbd n
  have hbstep (n : ℕ) : dist (b (n+1)) (b n) ≤ (l*k)*r 0*(l*k)^n := by
    rw [dist_eq_norm]
    calc
      _ ≤ l*dist (x (n+1)) (x n) := hbrec n
      _ ≤ l*(k*r 0*(l*k)^n) := mul_le_mul_of_nonneg_left (hxstep n) hl
      _ = _ := by ring
  have hwstep (n : ℕ) : dist (w (n+1)) (w n) ≤ (h*k)*r 0*(l*k)^n := by
    calc
      _ ≤ h*dist (x (n+1)) (x n) := hwrec n
      _ ≤ h*(k*r 0*(l*k)^n) := mul_le_mul_of_nonneg_left (hxstep n) hh
      _ = _ := by ring
  obtain ⟨xs,hxs,hxd⟩ := geometric_repair_limit x k (l*k) (r 0) hk hq hq1 hr0 hxstep
  obtain ⟨ys,hys,hyd⟩ := geometric_repair_limit y 1 (l*k) (r 0) (by norm_num) hq hq1 hr0 hystep
  obtain ⟨bs,hbs,hbd⟩ := geometric_repair_limit b (l*k) (l*k) (r 0) hq hq hq1 hr0 hbstep
  obtain ⟨ws,hws,hwd⟩ := geometric_repair_limit w (h*k) (l*k) (r 0) (mul_nonneg hh hk) hq hq1 hr0 hwstep
  have hxf : (xs,ys) ∈ F := hF.mem_of_tendsto (hxs.prodMk_nhds hys) (Eventually.of_forall hxy)
  have hxe : (xs,bs,ws) ∈ E := hE.mem_of_tendsto (hxs.prodMk_nhds (hbs.prodMk_nhds hws)) (Eventually.of_forall hxbw)
  have hys' : Tendsto (fun n => y (n+1)) atTop (nhds ys) :=
    (tendsto_add_atTop_iff_nat 1).mpr hys
  have hybs : Tendsto (fun n => v-b n) atTop (nhds ys) := by
    simpa only [hyrec] using hys'
  have hyv : ys = v-bs := tendsto_nhds_unique hybs (hbs.const_sub v)
  refine ⟨xs,ys,bs,ws,⟨hxf,hxe⟩,?_,hxd,?_,hbd,hwd⟩
  · rw [hyv]; abel
  · simpa only [one_mul] using hyd

end TangentRepair

namespace TangentRepair.Linear
open Set
variable {K U V W T : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup T] [Module K T]

theorem factor_through_iff (A : U →ₗ[K] V) (B : U →ₗ[K] W) :
    A.ker ≤ B.ker ↔ ∃ J : V →ₗ[K] W, J.comp A = B := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective A.range.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    let J := (A.ker.liftQ B h).comp (A.quotKerEquivRange.symm.toLinearMap.comp r)
    refine ⟨J,?_⟩
    ext x
    change A.ker.liftQ B h (A.quotKerEquivRange.symm (r (A x))) = B x
    have hrr : r (A x) = A.quotKerEquivRange (Submodule.Quotient.mk x) := by
      have he := congrArg (fun f : A.range →ₗ[K] A.range => f (A.quotKerEquivRange (Submodule.Quotient.mk x))) hr
      change r (↑(A.quotKerEquivRange (Submodule.Quotient.mk x))) = _ at he
      rwa [LinearMap.quotKerEquivRange_apply_mk] at he
    rw [hrr,LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  · rintro ⟨J,hJ⟩
    rw [← hJ]
    exact LinearMap.ker_le_ker_comp A J

theorem forward_transport_iff (A : U →ₗ[K] V) (A' : T →ₗ[K] W) (G : U →ₗ[K] T) :
    (∀ x, A x = 0 → A' (G x)=0) ↔ ∃ J : V →ₗ[K] W, A'.comp G = J.comp A := by
  constructor
  · intro h
    obtain ⟨J,hJ⟩ := (factor_through_iff A (A'.comp G)).mp (fun x hx => h x hx)
    exact ⟨J,hJ.symm⟩
  · rintro ⟨J,hJ⟩ x hx
    have hh := congrArg (fun f : U →ₗ[K] W => f x) hJ
    simpa [hx] using hh

theorem response_image_sound (A : U →ₗ[K] V) (A' : T →ₗ[K] W)
    (G : U →ₗ[K] T) (J : V →ₗ[K] W) (h : A'.comp G = J.comp A) :
    G '' {x | A x = 0} ⊆ {z | A' z = 0} := by
  rintro _ ⟨x,hx,rfl⟩
  exact (forward_transport_iff A A' G).mpr ⟨J,h⟩ x hx

theorem witness_injective_iff (A : U →ₗ[K] V) (G : U →ₗ[K] T) :
    Set.InjOn G {x | A x=0} ↔ ∀ x, A x=0 → G x=0 → x=0 := by
  constructor
  · intro h x hx hg
    exact h hx (by simp) (by simpa using hg)
  · intro h x hx y hy hxy
    apply sub_eq_zero.mp
    apply h
    · rw [map_sub,hx,hy,sub_zero]
    · rw [map_sub,hxy,sub_self]

theorem observable_transport_iff (A : U →ₗ[K] V) (G : U →ₗ[K] T)
    (Q' : T →ₗ[K] W) (Q : U →ₗ[K] W) :
    (∀ x, A x=0 → Q' (G x)=Q x) ↔
      ∃ J : V →ₗ[K] W, Q'.comp G - Q = J.comp A := by
  constructor
  · intro h
    have hk : A.ker ≤ (Q'.comp G-Q).ker := by
      intro x hx
      change Q' (G x)-Q x=0
      rw [h x hx,sub_self]
    obtain ⟨J,hJ⟩ := (factor_through_iff A _).mp hk
    exact ⟨J,hJ.symm⟩
  · rintro ⟨J,hJ⟩ x hx
    have hh := congrArg (fun f : U →ₗ[K] W => f x) hJ
    apply sub_eq_zero.mp
    simpa [hx] using hh

theorem fiber_coset (A : U →ₗ[K] V) (b : V) (x0 : U) (h0 : A x0=b) :
    {x | A x=b} = {x | A (x-x0)=0} := by
  ext x
  simp [map_sub,h0,sub_eq_zero]

theorem fiber_observable_unique (A : U →ₗ[K] V) (C : U →ₗ[K] W)
    (b : V) (x0 : U) (h0 : A x0=b) :
    (∀ x, A x=b → C x=C x0) ↔ A.ker ≤ C.ker := by
  constructor
  · intro h z hz
    have hh : A (z+x0)=b := by
      rw [map_add,show A z=0 from hz,h0,zero_add]
    have he := h _ hh
    change C z=0
    rw [map_add] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
  · intro h x hx
    have hh : A (x-x0)=0 := by rw [map_sub,hx,h0,sub_self]
    have hz : C (x-x0)=0 := h hh
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

theorem selected_residual_identity (A : U ≃ₗ[K] V)
    (x' xhat : U) (b : V) (h : A x'+b=0) :
      x'-xhat = A.symm (-(A xhat+b)) := by
  apply A.injective
  rw [map_sub,LinearEquiv.apply_symm_apply]
  have he : A x' = -b := eq_neg_of_add_eq_zero_left h
  rw [he]
  abel

theorem selected_reuse_iff (A : U ≃ₗ[K] V)
    (x' xhat : U) (b : V) (h : A x'+b=0) :
    x'=xhat ↔ A xhat+b=0 := by
  constructor
  · rintro rfl; exact h
  · intro hh
    apply A.injective
    exact (eq_neg_of_add_eq_zero_left h).trans (eq_neg_of_add_eq_zero_left hh).symm

theorem observable_residual_identity (A : U ≃ₗ[K] V)
    (C : U →ₗ[K] W) (x' xhat : U) (b : V) (D Jhat : W) (h : A x'+b=0) :
    (C x'+D)-Jhat = (C xhat+D-Jhat)+C (A.symm (-(A xhat+b))) := by
  rw [← selected_residual_identity A x' xhat b h,map_sub]
  abel

variable [FiniteDimensional K T]
theorem full_linear_coverage_iff (A : U →ₗ[K] V) (A' : T →ₗ[K] W)
    (G : U →ₗ[K] T) (h : ∀ x, A x=0 → A' (G x)=0) :
    Submodule.map G A.ker = A'.ker ↔
       Module.finrank K (Submodule.map G A.ker) = Module.finrank K A'.ker := by
  constructor
  · intro he; rw [he]
  · intro he
    apply Submodule.eq_of_le_of_finrank_le
    · rintro z ⟨x,hx,rfl⟩
      exact h x hx
    · rw [he]

end TangentRepair.Linear

namespace TangentRepair.Grades
open Set
variable {X Y : Type*}
def Covers (C : X → Y → Prop) := (∀ x, ∃ y, C x y) ∧ (∀ y, ∃ x, C x y)
def IsMinimum (c : X → ℝ) (x : X) := ∀ z, c x ≤ c z

theorem near_minimum_both (C : X → Y → Prop) (hC : Covers C)
    (c : X → ℝ) (d : Y → ℝ) (δ : ℝ)
    (herr : ∀ x y, C x y → |c x-d y| ≤ δ)
    (x : X) (y : Y) (hxy : C x y) (hx : IsMinimum c x) :
    ∀ y', d y ≤ d y'+2*δ := by
  intro y'
  obtain ⟨x',hx'⟩ := hC.2 y'
  have hp := abs_le.mp (herr x y hxy)
  have hp' := abs_le.mp (herr x' y' hx')
  linarith [hx x']

theorem two_sided_minimum_value (C : X → Y → Prop) (hC : Covers C)
    (c : X → ℝ) (d : Y → ℝ) (δ : ℝ)
    (herr : ∀ x y, C x y → |c x-d y| ≤ δ)
    (x : X) (y : Y) (hx : IsMinimum c x) (hy : IsMinimum d y) :
    |c x-d y| ≤ δ := by
  obtain ⟨x',hx'⟩ := hC.2 y
  obtain ⟨y',hy'⟩ := hC.1 x
  have hp := abs_le.mp (herr x y' hy')
  have hp' := abs_le.mp (herr x' y hx')
  exact abs_le.mpr ⟨by linarith [hy y'],by linarith [hx x']⟩

theorem strict_gap_transports_new_minima (C : X → Y → Prop) (hC : Covers C)
    (c : X → ℝ) (d : Y → ℝ) (δ γ : ℝ)
    (herr : ∀ x y, C x y → |c x-d y| ≤ δ)
    (x0 : X) (_hx0 : IsMinimum c x0)
    (hgap : ∀ x, ¬ IsMinimum c x → c x0+γ ≤ c x)
    (hγ : 2*δ < γ) (x : X) (y : Y) (hxy : C x y) (hy : IsMinimum d y) :
    IsMinimum c x := by
  by_contra hn
  obtain ⟨y0,hy0⟩ := hC.1 x0
  have h1 := abs_le.mp (herr x y hxy)
  have h2 := abs_le.mp (herr x0 y0 hy0)
  linarith [hgap x hn,hy y0]

def Survivor (L : X → X → Prop) (x : X) := ∀ b, L x b
theorem exact_rival_transport (C : X → Y → Prop) (hC : Covers C)
    (L : X → X → Prop) (L' : Y → Y → Prop)
    (h : ∀ x y b c, C x y → C b c → (L x b ↔ L' y c))
    (x : X) (y : Y) (hxy : C x y) : Survivor L x ↔ Survivor L' y := by
  constructor
  · intro hs c
    obtain ⟨b,hbc⟩ := hC.2 c
    exact (h x y b c hxy hbc).mp (hs b)
  · intro hs b
    obtain ⟨c,hbc⟩ := hC.1 b
    exact (h x y b c hxy hbc).mpr (hs c)

theorem tied_value_does_not_retain_witness :
    ∃ (c d : Bool → ℝ), (∀ b, |c b-d b| ≤ 1) ∧
      IsMinimum c true ∧ IsMinimum c false ∧ IsMinimum d false ∧ ¬ IsMinimum d true := by
  refine ⟨fun _ => 0,fun b => if b then 1 else 0,?_,?_,?_,?_,?_⟩
  · intro b; cases b <;> norm_num
  · intro b; norm_num
  · intro b; norm_num
  · intro b; cases b <;> norm_num
  · intro h
    have hh := h false
    norm_num at hh

theorem two_step_error (E0 E1 E2 a0 a1 e0 e1 : ℝ)
    (ha1 : 0 ≤ a1) (h0 : E1 ≤ a0*E0+e0) (h1 : E2 ≤ a1*E1+e1) :
    E2 ≤ a1*a0*E0+a1*e0+e1 := by
  have hb := mul_le_mul_of_nonneg_left h0 ha1
  nlinarith

theorem scalar_robust_sharp (k l r : ℝ) (hk : 0 < k) (_hl : 0 ≤ l)
    (hkl : l*k < 1) (_hr : 0 ≤ r) :
    ∃! x : ℝ, x=k*(l*x+r) := by
  refine ⟨k*r/(1-l*k),?_,?_⟩
  · have hn : 1-l*k ≠ 0 := by linarith
    have hn' : 1-k*l ≠ 0 := by nlinarith
    field_simp [hn,hn']
    ring
  · intro y hy
    apply (eq_div_iff (show 1-l*k ≠ 0 by linarith)).mpr
    nlinarith

theorem scalar_threshold_failure (k l : ℝ) (hk : 0 < k) (hkl : 1 ≤ l*k)
    (r : ℝ) (hr : r ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ l ∧ ¬ ∃ x : ℝ, x=k*(a*x+r) := by
  refine ⟨1/k,by positivity,?_,?_⟩
  · apply (div_le_iff₀ hk).mpr
    exact hkl
  · rintro ⟨x,hx⟩
    have hke : k ≠ 0 := ne_of_gt hk
    field_simp [hke] at hx
    apply hr
    have hh : k*k*r=0 := by nlinarith
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hke hke)

theorem sequential_old_tests_insufficient :
    (1/2:ℝ)*1<1 ∧ (1/2:ℝ)*1<1 ∧
      ¬ ∃ x : ℝ, x=(1/2)*x+(1/2)*x+1 := by
  norm_num
  intro x hx
  linarith

theorem discontinuous_relational_edit_failure (ε : ℝ) (hε : 0 < ε) :
    (∀ x : ℝ, ∃ b : ℝ, (0 ≤ x ∧ b=ε) ∨ (x ≤ 0 ∧ b= -ε)) ∧
      ¬ ∃ (x b : ℝ), ((0 ≤ x ∧ b=ε) ∨ (x ≤ 0 ∧ b= -ε)) ∧ x+b=0 := by
  constructor
  · intro x
    rcases le_total 0 x with h|h
    · exact ⟨ε,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨-ε,Or.inr ⟨h,rfl⟩⟩
  · rintro ⟨x,b,h,hz⟩
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> linarith

end TangentRepair.Grades

namespace TangentRepair.Affine
open Matrix
variable {n p r : Type*} [Fintype n] [Fintype p] [Fintype r]
omit [Fintype p] in
theorem response_residual_factor (A : Matrix n n ℝ) (B X : Matrix n p ℝ)
    (U : Matrix n r ℝ) (V : Matrix r n ℝ) (K : Matrix r r ℝ) (W : Matrix r p ℝ)
    (h : A*X+B=0) :
    (A+U*K*V)*X+(B+U*W) = U*(K*V*X+W) := by
  rw [Matrix.add_mul,Matrix.mul_add]
  simp only [Matrix.mul_assoc] at *
  calc
    _ = (A*X+B)+ (U*(K*(V*X))+U*W) := by abel
    _ = _ := by rw [h,zero_add]

omit [Fintype p] in
theorem response_rank_update_sound [DecidableEq r]
    (A : Matrix n n ℝ) (B X : Matrix n p ℝ)
    (U Z : Matrix n r ℝ) (C H : Matrix r r ℝ) (M : Matrix r p ℝ)
    (h : A*X+B=U*M) (hz : A*Z=U*C) (hc : C*H=1) :
    A*(X-Z*H*M)+B=0 := by
  rw [Matrix.mul_sub]
  have hx : A*(Z*H*M) = U*M := by
    rw [← Matrix.mul_assoc A,← Matrix.mul_assoc A,hz,Matrix.mul_assoc U,hc,Matrix.mul_one]
  rw [hx,← h]
  abel

theorem lowrank_core_identity [DecidableEq r]
    (A : Matrix n n ℝ) (U Z : Matrix n r ℝ) (V : Matrix r n ℝ) (K : Matrix r r ℝ)
    (hz : A*Z = U) :
    (A+U*K*V)*Z = U*(1+K*V*Z) := by
  rw [Matrix.add_mul,hz,Matrix.mul_add,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [Fintype p] in
theorem zero_residual_reuses [DecidableEq n] (A : Matrix n n ℝ) (B X X' : Matrix n p ℝ)
    (Q : Matrix n n ℝ) (hQ : Q*A=1) (h : A*X+B=0) (h' : A*X'+B=0) : X=X' := by
  have he : A*X=A*X' := add_right_cancel (h.trans h'.symm)
  have hh := congrArg (fun z : Matrix n p ℝ => Q*z) he
  change Q*(A*X) = Q*(A*X') at hh
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,Matrix.one_mul] at hh
  exact hh

end TangentRepair.Affine

namespace TangentRepair
open Set Filter
variable {X Y : Type*} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup Y]

theorem local_scalar_edit_repair (F : Set (X × Y)) (hF : IsClosed F)
    (g : X → Y) (hg : Continuous g) (k l R β : ℝ)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hq : l*k < 1) (a x0 : X) (y0 v : Y)
    (h0 : (x0,y0) ∈ F)
    (hr : ∀ x y b, (x,y) ∈ F → dist x a + k*‖b-y‖ < R → ‖b‖ < β →
      ∃ x', (x',b) ∈ F ∧ dist x' x ≤ k*‖b-y‖)
    (hlip : ∀ x x', dist x a < R → dist x' a < R → ‖g x'-g x‖ ≤ l*dist x' x)
    (htrust : dist x0 a + k*‖v-g x0-y0‖/(1-l*k) < R)
    (hout : ‖v-g x0‖ + l*(k*‖v-g x0-y0‖/(1-l*k)) < β) :
    ∃ x, (x,v-g x) ∈ F ∧ dist x x0 ≤ k*‖v-g x0-y0‖/(1-l*k) := by
  classical
  let q := l*k
  let r := ‖v-g x0-y0‖
  let M := k*r/(1-q)
  have hq0 : 0 ≤ q := mul_nonneg hl hk
  have hq1 : q < 1 := hq
  have hr0 : 0 ≤ r := norm_nonneg _
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hk hr0) (by linarith)
  let B := fun n : ℕ => M*(1-q^n)
  have hB0 : B 0 = 0 := by simp [B]
  have hB (n : ℕ) : B n ≤ M := by
    have hh := mul_nonneg hM (pow_nonneg hq0 n)
    dsimp [B]; nlinarith
  have hBsucc (n : ℕ) : B (n+1) = B n+k*(r*q^n) := by
    dsimp [B,M]
    rw [pow_succ]
    field_simp [show 1-q ≠ 0 by linarith]
    ring
  have ha0 : dist x0 a < R := by
    have ht : dist x0 a + M < R := htrust
    linarith
  let State := fun n : ℕ => {p : X × Y // p ∈ F ∧
    dist p.1 x0 ≤ B n ∧ ‖v-g p.1-p.2‖ ≤ r*q^n}
  have hs0 : (x0,y0) ∈ F ∧ dist x0 x0 ≤ B 0 ∧ ‖v-g x0-y0‖ ≤ r*q^0 := by
    simp [h0,hB0,r]
  have hs : ∀ n (p : State n), ∃ p' : State (n+1),
      p'.val.2 = v-g p.val.1 ∧ dist p'.val.1 p.val.1 ≤ k*r*q^n := by
    intro n p
    let x := p.val.1
    let y := p.val.2
    have hx : dist x x0 ≤ B n := p.property.2.1
    have hy : ‖v-g x-y‖ ≤ r*q^n := p.property.2.2
    have hab : dist x a + k*‖v-g x-y‖ < R := by
      have ht : dist x0 a+M<R := htrust
      have hd := dist_triangle x x0 a
      have hkhy := mul_le_mul_of_nonneg_left hy hk
      have hb := hB (n+1)
      rw [hBsucc n] at hb
      linarith
    have ha : dist x a < R := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hk (norm_nonneg _))) hab
    have hv : ‖v-g x‖ < β := by
      have he : v-g x=(v-g x0)+(g x0-g x) := by abel
      rw [he]
      have ht := norm_add_le (v-g x0) (g x0-g x)
      have hgl := hlip x0 x ha0 ha
      rw [norm_sub_rev] at hgl
      have hlb := mul_le_mul_of_nonneg_left (hx.trans (hB n)) hl
      have ho : ‖v-g x0‖+l*M<β := hout
      linarith
    obtain ⟨x',hx',hd⟩ := hr x y (v-g x) p.property.1 hab hv
    have hdx : dist x' x ≤ k*(r*q^n) := hd.trans (mul_le_mul_of_nonneg_left hy hk)
    have hdx0 : dist x' x0 ≤ B (n+1) := by
      rw [hBsucc]
      exact (dist_triangle x' x x0).trans (by linarith)
    have ha' : dist x' a < R := by
      have ht : dist x0 a+M<R := htrust
      have hd' := dist_triangle x' x0 a
      have hb := hB (n+1)
      linarith
    have hn : ‖v-g x'-(v-g x)‖ ≤ r*q^(n+1) := by
      have he : v-g x'-(v-g x)=g x-g x' := by abel
      rw [he,norm_sub_rev]
      calc
        _ ≤ l*dist x' x := hlip x x' ha ha'
        _ ≤ l*(k*(r*q^n)) := mul_le_mul_of_nonneg_left hdx hl
        _ = _ := by rw [pow_succ]; dsimp [q]; ring
    refine ⟨⟨(x',v-g x),hx',hdx0,hn⟩,rfl,?_⟩
    simpa [mul_assoc] using hdx
  choose step hsy hsd using hs
  let s : ∀ n, State n := Nat.rec ⟨(x0,y0),hs0⟩ (fun n p => step n p)
  let x : ℕ → X := fun n => (s n).val.1
  let y : ℕ → Y := fun n => (s n).val.2
  have hyrec (n : ℕ) : y (n+1)=v-g (x n) := hsy n (s n)
  have hxrec (n : ℕ) : dist (x (n+1)) (x n) ≤ k*r*q^n := hsd n (s n)
  obtain ⟨z,hz,hd⟩ := geometric_repair_limit x k q r hk hq0 hq1 hr0 hxrec
  have hxs : Tendsto (fun n => x (n+1)) atTop (nhds z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hz
  have hys : Tendsto (fun n => v-g (x n)) atTop (nhds (v-g z)) :=
    ((hg.tendsto z).comp hz).const_sub v
  have hzmem : (z,v-g z) ∈ F := hF.mem_of_tendsto (hxs.prodMk_nhds hys)
    (Eventually.of_forall (fun n => by rw [← hyrec n]; exact (s (n+1)).property.1))
  exact ⟨z,hzmem,hd⟩

end TangentRepair
