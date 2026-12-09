import Mathlib
namespace NativeSeam
open Set BigOperators
universe u v w
section MultipleTypes
variable {I : Type u} [Fintype I] {X : I → Type v}
abbrev Tuple (X : I → Type v) := (i : I) → X i
def Product (A : (i : I) → Set (X i)) : Set (Tuple X) := {x | ∀ i, x i ∈ A i}
def Cost (u : (i : I) → X i → ℝ) (x : Tuple X) : ℝ := ∑ i, u i (x i)
def Minimizer {T : Type*} (F : Set T) (c : T → ℝ) (x : T) : Prop :=
  x ∈ F ∧ ∀ y ∈ F, c x ≤ c y
variable {K : Type w}
def ExactFamily (F : Set (Tuple X)) (c : Tuple X → ℝ)
    (S : K → Set (Tuple X)) (U : K → Tuple X → ℝ) : Prop :=
  (∀ k, S k ⊆ F) ∧
  (∀ k x, x ∈ S k → c x ≤ U k x) ∧
  (∀ x ∈ F, ∃ k, x ∈ S k ∧ U k x = c x)
def GlobalLift (A : Set (Tuple X)) (S : K → Set (Tuple X))
    (U : K → Tuple X → ℝ) (h : Tuple X → ℝ) (k : K) (x : Tuple X) : Prop :=
  x ∈ A ∧ x ∈ S k ∧ ∀ l y, y ∈ A → y ∈ S l → U k x + h x ≤ U l y + h y
omit [Fintype I] in
theorem original_min_tight_global {F A : Set (Tuple X)} {c : Tuple X → ℝ}
    {S : K → Set (Tuple X)} {U : K → Tuple X → ℝ}
    (hF : ExactFamily F c S U) (h : Tuple X → ℝ) {k : K} {x : Tuple X}
    (hx : Minimizer (F ∩ A) (fun z => c z + h z) x)
    (ht : x ∈ S k ∧ U k x = c x) :
    GlobalLift A S U h k x := by
  refine ⟨hx.1.2,ht.1,?_⟩
  intro l y hyA hyS
  rw [ht.2]
  exact le_trans (hx.2 y ⟨hF.1 l hyS,hyA⟩) (add_le_add_left (hF.2.1 l y hyS) _)
omit [Fintype I] in
theorem global_min_original_tight {F A : Set (Tuple X)} {c : Tuple X → ℝ}
    {S : K → Set (Tuple X)} {U : K → Tuple X → ℝ}
    (hF : ExactFamily F c S U) (h : Tuple X → ℝ) {k : K} {x : Tuple X}
    (hx : GlobalLift A S U h k x) :
    Minimizer (F ∩ A) (fun z => c z + h z) x ∧ U k x = c x := by
  have hxF := hF.1 k hx.2.1
  obtain ⟨l,hlS,hlT⟩ := hF.2.2 x hxF
  have h1 := hx.2.2 l x hx.1 hlS
  have h2 := hF.2.1 k x hx.2.1
  rw [hlT] at h1
  have he : U k x = c x := by linarith
  refine ⟨⟨⟨hxF,hx.1⟩,?_⟩,he⟩
  intro y hy
  obtain ⟨j,hjS,hjT⟩ := hF.2.2 y hy.1
  have hy' := hx.2.2 j y hy.2 hjS
  rwa [he,hjT] at hy'
omit [Fintype I] in
theorem exact_lift_fiber {F A : Set (Tuple X)} {c : Tuple X → ℝ}
    {S : K → Set (Tuple X)} {U : K → Tuple X → ℝ}
    (hF : ExactFamily F c S U) (h : Tuple X → ℝ) (k : K) (x : Tuple X) :
    GlobalLift A S U h k x ↔
    Minimizer (F ∩ A) (fun z => c z + h z) x ∧ x ∈ S k ∧ U k x = c x := by
  constructor
  · intro hx
    obtain ⟨hm,ht⟩ := global_min_original_tight hF h hx
    exact ⟨hm,hx.2.1,ht⟩
  · rintro ⟨hm,ht⟩
    exact original_min_tight_global hF h hm ht
omit [Fintype I] in
theorem projection_all_witnesses {F A : Set (Tuple X)} {c : Tuple X → ℝ}
    {S : K → Set (Tuple X)} {U : K → Tuple X → ℝ}
    (hF : ExactFamily F c S U) (h : Tuple X → ℝ) (x : Tuple X) :
    (∃ k, GlobalLift A S U h k x) ↔ Minimizer (F ∩ A) (fun z => c z + h z) x := by
  constructor
  · rintro ⟨k,hk⟩
    exact (global_min_original_tight hF h hk).1
  · intro hx
    obtain ⟨k,hk⟩ := hF.2.2 x hx.1.1
    exact ⟨k, original_min_tight_global hF h hx hk⟩
def UniqueTight (F : Set (Tuple X)) (c : Tuple X → ℝ)
    (S : K → Set (Tuple X)) (U : K → Tuple X → ℝ) : Prop :=
  ∀ x ∈ F, ∃! k, x ∈ S k ∧ U k x = c x
omit [Fintype I] in
theorem unique_lift_iff {F : Set (Tuple X)} {c : Tuple X → ℝ}
    {S : K → Set (Tuple X)} {U : K → Tuple X → ℝ} (hF : ExactFamily F c S U) :
    UniqueTight F c S U ↔ ∀ A (h : Tuple X → ℝ) x,
      Minimizer (F ∩ A) (fun z => c z + h z) x → ∃! k, GlobalLift A S U h k x := by
  constructor
  · intro hu A h x hx
    obtain ⟨k,hk,huniq⟩ := hu x hx.1.1
    refine ⟨k,original_min_tight_global hF h hx hk,?_⟩
    intro l hl
    exact huniq l ((exact_lift_fiber hF h l x).1 hl).2
  · intro hu x hx
    have hm : Minimizer (F ∩ ({x} : Set (Tuple X))) (fun z => c z + 0) x := by
      refine ⟨⟨hx,by simp⟩,?_⟩
      intro y hy
      have he : y = x := by simpa using hy.2
      subst y
      rfl
    obtain ⟨k,hk,huniq⟩ := hu {x} (fun _ => 0) x hm
    refine ⟨k,((exact_lift_fiber hF (fun _ => 0) k x).1 hk).2,?_⟩
    intro l hl
    exact huniq l (original_min_tight_global hF (fun _ => 0) hm hl)
omit [Fintype I] in
theorem update_in_product [DecidableEq I] (A : (i : I) → Set (X i))
    {x : Tuple X} (hx : x ∈ Product A) (i : I) (z : X i) (hz : z ∈ A i) :
    Function.update x i z ∈ Product A := by
  intro j
  by_cases he : j = i
  · subst j
    simpa using hz
  · rw [Function.update_of_ne he]
    exact hx j
theorem cost_update [DecidableEq I] (u : (i : I) → X i → ℝ)
    (x : Tuple X) (i : I) (z : X i) :
    Cost u (Function.update x i z) + u i (x i) = Cost u x + u i z := by
  unfold Cost
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ (fun j => u j (x j)) (Finset.mem_univ i)]
  have he : ∑ j ∈ (Finset.univ : Finset I).erase i, u j (Function.update x i z j) =
      ∑ j ∈ (Finset.univ : Finset I).erase i, u j (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self]
  ring
theorem tight_global_coordinate_opt [DecidableEq I]
    {F : Set (Tuple X)} {c : Tuple X → ℝ}
    (A : (i : I) → Set (X i)) (S : K → (i : I) → Set (X i))
    (u : K → (i : I) → X i → ℝ) (h : (i : I) → X i → ℝ)
    (hF : ExactFamily F c (fun k => Product (S k)) (fun k => Cost (u k)))
    {k : K} {x : Tuple X}
    (hx : Minimizer (F ∩ Product A) (fun z => c z + Cost h z) x)
    (ht : x ∈ Product (S k) ∧ Cost (u k) x = c x)
    (i : I) (z : X i) (hzA : z ∈ A i) (hzS : z ∈ S k i) :
    u k i (x i) + h i (x i) ≤ u k i z + h i z := by
  have hg := original_min_tight_global hF (Cost h) hx ht
  have ha := update_in_product A hx.1.2 i z hzA
  have hs := update_in_product (S k) ht.1 i z hzS
  have ho := hg.2.2 k (Function.update x i z) ha hs
  have hu := cost_update (u k) x i z
  have hh := cost_update h x i z
  linarith
def Balanced (P N : List (Tuple X)) : Prop :=
  ∀ i, (P.map (fun x => x i)).Perm (N.map (fun x => x i))
theorem sum_list_cost (u : (i : I) → X i → ℝ) (P : List (Tuple X)) :
    (P.map (Cost u)).sum = ∑ i, (P.map (fun x => u i (x i))).sum := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Cost,Finset.sum_add_distrib]
theorem balanced_cost (u : (i : I) → X i → ℝ) (P N : List (Tuple X))
    (hb : Balanced P N) : (P.map (Cost u)).sum = (N.map (Cost u)).sum := by
  rw [sum_list_cost, sum_list_cost]
  apply Finset.sum_congr rfl
  intro i _
  simpa [List.map_map,Function.comp_def] using (List.Perm.map (u i) (hb i)).sum_eq
theorem weak_trade_nonnegative (u : (i : I) → X i → ℝ) (c : Tuple X → ℝ)
    (P N : List (Tuple X)) (hb : Balanced P N)
    (hP : ∀ p ∈ P, c p ≤ Cost u p) (hN : ∀ n ∈ N, Cost u n = c n) :
    (P.map c).sum ≤ (N.map c).sum := by
  have hp := List.sum_le_sum hP
  have hn : (N.map (Cost u)).sum = (N.map c).sum := congrArg List.sum (List.map_congr_left hN)
  exact le_trans hp ((balanced_cost u P N hb).trans hn).le
theorem strict_trade_positive (u : (i : I) → X i → ℝ) (c : Tuple X → ℝ)
    (P N : List (Tuple X)) (hb : Balanced P N)
    (hP : ∀ p ∈ P, c p ≤ Cost u p) (hN : ∀ n ∈ N, Cost u n = c n)
    (hs : ∃ p ∈ P, c p < Cost u p) :
    (P.map c).sum < (N.map c).sum := by
  have hp := List.sum_lt_sum c (Cost u) hP hs
  have hn : (N.map (Cost u)).sum = (N.map c).sum := congrArg List.sum (List.map_congr_left hN)
  exact lt_of_lt_of_eq hp ((balanced_cost u P N hb).trans hn)
end MultipleTypes
end NativeSeam

namespace Calibration
open Set BigOperators
universe u v
variable {I : Type u} [Fintype I] {X : I → Type v}
abbrev Tuple (X : I → Type v) := (i : I) → X i
noncomputable def Differences (x y : Tuple X) : Finset I :=
  by
  classical
  exact Finset.univ.filter (fun i => x i ≠ y i)
noncomputable def Hamming (x y : Tuple X) : ℕ := (Differences x y).card
def Mixed (x y z : Tuple X) : Prop := ∀ i, z i = x i ∨ z i = y i
def Isolated (F : Set (Tuple X)) (x y : Tuple X) : Prop :=
  x ∈ F ∧ y ∈ F ∧ x ≠ y ∧ ∀ z ∈ F, Mixed x y z → z = x ∨ z = y
theorem hamming_zero_iff (x y : Tuple X) : Hamming x y = 0 ↔ x = y := by
  classical
  unfold Hamming
  constructor
  · intro hz
    have he := Finset.card_eq_zero.mp hz
    funext i
    by_contra hne
    have hm : i ∈ Differences x y := by simp [Differences,hne]
    rw [he] at hm
    exact Finset.notMem_empty i hm
  · rintro rfl
    simp [Differences]
theorem hamming_le_arity (x y : Tuple X) : Hamming x y ≤ Fintype.card I :=
  Finset.card_le_univ _
theorem mixed_hamming_add {x y z : Tuple X} (hm : Mixed x y z) :
    Hamming x z + Hamming z y = Hamming x y := by
  classical
  have hd : Disjoint (Differences x z) (Differences z y) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Differences,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    rcases hm i with he|he
    · exact hi he.symm
    · exact hj he
  have hu : Differences x z ∪ Differences z y = Differences x y := by
    ext i
    simp only [Finset.mem_union,Differences,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hm i with he|he
    · rw [he]
      simp
    · rw [he]
      simp
  unfold Hamming
  rw [← Finset.card_union_of_disjoint hd,hu]
def Trace {T : Type*} (R : T → T → Prop) : ℕ → T → T → Prop
| 0,x,y => x = y
| n+1,x,y => ∃ z, R x z ∧ Trace R n z y
theorem trace_concat {T : Type*} (R : T → T → Prop) {n m : ℕ} {x y z : T}
    (h1 : Trace R n x y) (h2 : Trace R m y z) : Trace R (n+m) x z := by
  induction n generalizing x with
  | zero =>
    have he : x = y := h1
    subst x
    simpa using h2
  | succ n ih =>
    obtain ⟨a,ha,ht⟩ := h1
    have hh := ih ht
    rw [Nat.succ_add]
    exact ⟨a,ha,hh⟩
theorem isolated_connected (F : Set (Tuple X)) {x y : Tuple X} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ n ≤ Hamming x y, Trace (Isolated F) n x y := by
  classical
  have aux : ∀ m : ℕ, ∀ x y : Tuple X, x ∈ F → y ∈ F → Hamming x y = m →
      ∃ n ≤ m, Trace (Isolated F) n x y := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y hx hy hxy
      by_cases he : x = y
      · exact ⟨0,Nat.zero_le _,he⟩
      have hp : 0 < Hamming x y := Nat.pos_of_ne_zero (fun hz => he ((hamming_zero_iff x y).1 hz))
      by_cases hall : ∀ z ∈ F, Mixed x y z → z = x ∨ z = y
      · refine ⟨1,by omega,?_⟩
        exact ⟨y,⟨hx,hy,he,hall⟩,rfl⟩
      · push_neg at hall
        obtain ⟨z,hz,hm,hzx,hzy⟩ := hall
        have hsum := mixed_hamming_add hm
        have h1 : 0 < Hamming x z := Nat.pos_of_ne_zero (fun h => hzx ((hamming_zero_iff x z).1 h).symm)
        have h2 : 0 < Hamming z y := Nat.pos_of_ne_zero (fun h => hzy ((hamming_zero_iff z y).1 h))
        obtain ⟨n1,hn1,ht1⟩ := ih (Hamming x z) (by omega) x z hx hz rfl
        obtain ⟨n2,hn2,ht2⟩ := ih (Hamming z y) (by omega) z y hz hy rfl
        exact ⟨n1+n2,by omega,trace_concat _ ht1 ht2⟩
  exact aux _ x y hx hy rfl
theorem trace_error {T : Type*} (R : T → T → Prop)
    (e : T → ℝ) {ε : ℝ} (hE : ∀ x y, R x y → |e y - e x| ≤ ε)
    {n : ℕ} {x y : T} (h : Trace R n x y) :
    |e y - e x| ≤ (n : ℝ) * ε := by
  induction n generalizing x with
  | zero =>
    have he : x = y := h
    simp [he]
  | succ n ih =>
    obtain ⟨z,hxz,hzy⟩ := h
    have h1 := hE x z hxz
    have h2 := ih hzy
    have ht := abs_add_le (e y - e z) (e z - e x)
    have he : e y - e z + (e z - e x) = e y - e x := by ring
    rw [he] at ht
    push_cast
    linarith
theorem contextual_error_bound (F : Set (Tuple X)) (e : Tuple X → ℝ)
    {ε : ℝ} (h0 : 0 ≤ ε) (hE : ∀ x y, Isolated F x y → |e y - e x| ≤ ε)
    {x y : Tuple X} (hx : x ∈ F) (hy : y ∈ F) :
    |e y - e x| ≤ (Hamming x y : ℝ) * ε := by
  obtain ⟨n,hn,ht⟩ := isolated_connected F hx hy
  exact le_trans (trace_error _ e hE ht) (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h0)
theorem context_gauge (F : Set (Tuple X)) (c c' : Tuple X → ℝ)
    (hE : ∀ x y, Isolated F x y → c' y - c' x = c y - c x)
    {x y : Tuple X} (hx : x ∈ F) (hy : y ∈ F) :
    c' y - c y = c' x - c x := by
  have h := contextual_error_bound F (fun x => c' x - c x) (ε:=0) (by norm_num)
    (fun a b hab => by rw [show c' b - c b - (c' a - c a) = 0 by linarith [hE a b hab]]; norm_num) hx hy
  simp only [mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h
theorem distinct_switches_reverse {a b a' b' : ℝ} (h : b-a < b'-a') :
    ∃ t : ℝ, b < a+t ∧ a'+t < b' := by
  exact ⟨((b-a)+(b'-a'))/2,by linarith,by linarith⟩
theorem unary_shift_identifies {a b a' b' : ℝ}
    (h : ∀ t : ℝ, (a+t ≤ b ↔ a'+t ≤ b')) : b-a = b'-a' := by
  have h1 := (h (b-a)).1 (by linarith)
  have h2 := (h (b'-a')).2 (by linarith)
  linarith
end Calibration

namespace SeamRank
open BigOperators
abbrev NS (n : ℕ) := {s : Finset (Fin n) // s.Nonempty}
def Zeta (n : ℕ) : Matrix (NS n) (NS n) ℝ := fun S T => if T.1 ⊆ S.1 then 1 else 0
def NonDisjoint (n : ℕ) : Matrix (NS n) (NS n) ℝ := fun S T =>
  if (S.1 ∩ T.1).Nonempty then 1 else 0
def Sign (n : ℕ) (S : NS n) : ℝ := (-1)^(S.1.card+1)
theorem zeta_det (n : ℕ) : (Zeta n).det = 1 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (NS n))]
  · simp [Zeta]
  · intro σ _ hσ
    have hnot : ∃ i : NS n, ¬ i.1 ⊆ (σ i).1 := by
      by_contra! hn
      have hle : ∀ i : NS n, i.1.card ≤ (σ i).1.card :=
        fun i => Finset.card_le_card (hn i)
      have he : ∀ i : NS n, i.1.card = (σ i).1.card := by
        intro i
        by_contra hne
        have hlt := Finset.sum_lt_sum (fun j _ => hle j)
          (⟨i,Finset.mem_univ i,lt_of_le_of_ne (hle i) hne⟩ :
            ∃ j ∈ (Finset.univ : Finset (NS n)), j.1.card < (σ j).1.card)
        rw [Equiv.sum_comp σ (fun j : NS n => j.1.card)] at hlt
        exact (lt_irrefl _ hlt)
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le (hn i) (he i).ge).symm
    obtain ⟨i,hi⟩ := hnot
    have h0 : Zeta n (σ i) i = 0 := by simp [Zeta,hi]
    have hp : (∏ j, Zeta n (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hp,smul_zero]
  · simp
theorem alternating_nonempty (n : ℕ) (F : Finset (Fin n)) :
    (∑ U : NS n, if U.1 ⊆ F then Sign n U else 0) = if F.Nonempty then 1 else 0 := by
  classical
  let A := (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty
  have he : A.filter (fun U => U ⊆ F) = F.powerset.erase ∅ := by
    ext U
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_powerset,
      Finset.nonempty_iff_ne_empty]
  calc
    (∑ U : NS n, if U.1 ⊆ F then Sign n U else 0) =
        ∑ U ∈ A, if U ⊆ F then (-1 : ℝ)^(U.card+1) else 0 := by
      symm
      exact Finset.sum_subtype A (fun U => by simp [A]) _
    _ = ∑ U ∈ F.powerset.erase ∅, (-1 : ℝ)^(U.card+1) := by
      rw [← Finset.sum_filter, he]
    _ = if F.Nonempty then 1 else 0 := by
      have hA : (∑ U ∈ F.powerset, (-1 : ℝ)^U.card) = if F = ∅ then 1 else 0 := by
        exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x:=F))
      have hB := Finset.sum_erase_add F.powerset (fun U => (-1 : ℝ)^U.card)
        (a:=∅) (by simp [Finset.mem_powerset])
      simp only [Finset.card_empty,pow_zero] at hB
      simp_rw [pow_succ, mul_neg, mul_one, Finset.sum_neg_distrib]
      rw [← hB] at hA
      by_cases hF : F = ∅
      · simp [hF]
      · simp only [hF,if_false,Finset.nonempty_iff_ne_empty,ne_eq,not_false_eq_true,if_true] at hA ⊢
        linarith
theorem nondisjoint_factor (n : ℕ) :
    NonDisjoint n = Zeta n * Matrix.diagonal (Sign n) * (Zeta n).transpose := by
  classical
  ext S T
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Zeta,NonDisjoint]
  rw [← alternating_nonempty n (S.1 ∩ T.1)]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hS : U.1 ⊆ S.1 <;> by_cases hT : U.1 ⊆ T.1 <;>
    simp [hS,hT,Finset.subset_inter_iff]
theorem nondisjoint_det_ne_zero (n : ℕ) : (NonDisjoint n).det ≠ 0 := by
  classical
  rw [nondisjoint_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Matrix.det_diagonal,zeta_det,one_mul,mul_one,Finset.prod_ne_zero_iff]
  intro S _
  exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
theorem nondisjoint_rank (n : ℕ) : (NonDisjoint n).rank = Fintype.card (NS n) := by
  classical
  let M := NonDisjoint n
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (nondisjoint_det_ne_zero n)
  have he := Matrix.rank_mul_le_right M⁻¹ M
  rw [Matrix.nonsing_inv_mul M hu, Matrix.rank_one] at he
  exact le_antisymm (Matrix.rank_le_card_width M) he
theorem ns_card (n : ℕ) : Fintype.card (NS n) = 2^n - 1 := by
  classical
  rw [Fintype.card_subtype]
  have he : (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty = Finset.univ.erase ∅ := by
    ext U
    simp [Finset.nonempty_iff_ne_empty]
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_finset,Fintype.card_fin]
def C (n : ℕ) (S T : Finset (Fin n)) : ℝ := if (S ∩ T).Nonempty then 0 else 1
theorem c_nonneg (n : ℕ) (S T : Finset (Fin n)) : 0 ≤ C n S T := by
  unfold C
  split <;> norm_num
theorem c_le_one (n : ℕ) (S T : Finset (Fin n)) : C n S T ≤ 1 := by
  unfold C
  split <;> norm_num
theorem singleton_diag (n : ℕ) (i : Fin n) : C n {i} {i} = 0 := by simp [C]
theorem singleton_cross (n : ℕ) {i j : Fin n} (h : i ≠ j) : C n {i} {j} = 1 := by
  have he : ({i} : Finset (Fin n)) ∩ {j} = ∅ := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
    rintro ⟨rfl,rfl⟩
    exact h rfl
  simp [C,he]
theorem empty_left (n : ℕ) (T : Finset (Fin n)) : C n ∅ T = 1 := by simp [C]
theorem empty_right (n : ℕ) (S : Finset (Fin n)) : C n S ∅ = 1 := by simp [C]
variable {K : Type*}
def Dom (n : ℕ) (u v : K → Finset (Fin n) → ℝ) : Prop :=
  ∀ k S T, C n S T ≤ u k S + v k T
def Tight (n : ℕ) (u v : K → Finset (Fin n) → ℝ) (k : K)
    (S T : Finset (Fin n)) : Prop := u k S + v k T = C n S T
theorem zero_tight_mixing (n : ℕ) {u v : K → Finset (Fin n) → ℝ} (hdom : Dom n u v)
    {k : K} {S T S' T' : Finset (Fin n)}
    (h1 : u k S + v k T' = 0) (h2 : u k S' + v k T = 0) :
    u k S + v k T = 0 := by
  have hlow := le_trans (c_nonneg n S T) (hdom k S T)
  have hlow' := le_trans (c_nonneg n S' T') (hdom k S' T')
  linarith
theorem empty_term_cannot_zero (n : ℕ) {u v : K → Finset (Fin n) → ℝ} (hdom : Dom n u v)
    {k : K} (he : Tight n u v k ∅ ∅) (S T : Finset (Fin n)) :
    u k S + v k T ≠ 0 := by
  intro hz
  simp only [Tight,empty_left] at he
  have h1 := hdom k ∅ T
  have h2 := hdom k S ∅
  rw [empty_left] at h1
  rw [empty_right] at h2
  linarith
theorem ordinary_rank_lower (n : ℕ) [Fintype K] {u v : K → Finset (Fin n) → ℝ}
    (hdom : Dom n u v) (hcover : ∀ S T, ∃ k, Tight n u v k S T) :
    n+1 ≤ Fintype.card K := by
  classical
  let x : Option (Fin n) → Finset (Fin n) := fun i => i.elim ∅ (fun j => {j})
  let f : Option (Fin n) → K := fun i => Classical.choose (hcover (x i) (x i))
  have ht (i : Option (Fin n)) : Tight n u v (f i) (x i) (x i) :=
    Classical.choose_spec (hcover (x i) (x i))
  have hf : Function.Injective f := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have h0 := ht (some j)
        have h1 := ht none
        change Tight n u v (f none) ∅ ∅ at h1
        change Tight n u v (f (some j)) {j} {j} at h0
        rw [← he,Tight,singleton_diag] at h0
        exact False.elim (empty_term_cannot_zero n hdom h1 _ _ h0)
    | some i =>
      cases j with
      | none =>
        have h0 := ht (some i)
        have h1 := ht none
        change Tight n u v (f none) ∅ ∅ at h1
        change Tight n u v (f (some i)) {i} {i} at h0
        rw [he,Tight,singleton_diag] at h0
        exact False.elim (empty_term_cannot_zero n hdom h1 _ _ h0)
      | some j =>
        by_contra hne
        have hij : i ≠ j := fun eq => hne (congrArg some eq)
        have h0 := ht (some i)
        have h1 := ht (some j)
        change Tight n u v (f (some i)) {i} {i} at h0
        change Tight n u v (f (some j)) {j} {j} at h1
        rw [← he,Tight,singleton_diag] at h1
        rw [Tight,singleton_diag] at h0
        have ha := hdom (f (some i)) {i} {j}
        have hb := hdom (f (some i)) {j} {i}
        rw [singleton_cross n hij] at ha
        rw [singleton_cross n hij.symm] at hb
        linarith
  simpa using Fintype.card_le_of_injective f hf
def UpperU (n : ℕ) (k : Option (Fin n)) (S : Finset (Fin n)) : ℝ :=
  k.elim 1 (fun i => if i ∈ S then 0 else 1)
def UpperV (n : ℕ) (k : Option (Fin n)) (T : Finset (Fin n)) : ℝ :=
  k.elim 0 (fun i => if i ∈ T then 0 else 1)
theorem ordinary_upper_dom (n : ℕ) : Dom n (UpperU n) (UpperV n) := by
  intro k S T
  cases k with
  | none => simpa [UpperU,UpperV] using c_le_one n S T
  | some i =>
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
    · have h : (S ∩ T).Nonempty := ⟨i,Finset.mem_inter.mpr ⟨hs,ht⟩⟩
      simp [UpperU,UpperV,C,hs,ht,h]
    · simpa [UpperU,UpperV,hs,ht] using c_le_one n S T
    · simpa [UpperU,UpperV,hs,ht] using c_le_one n S T
    · simp only [UpperU,UpperV,Option.elim,hs,ht,if_false]
      linarith [c_le_one n S T]
theorem ordinary_upper_cover (n : ℕ) :
    ∀ S T, ∃ k, Tight n (UpperU n) (UpperV n) k S T := by
  intro S T
  by_cases h : (S ∩ T).Nonempty
  · obtain ⟨i,hi⟩ := h
    have hs := (Finset.mem_inter.mp hi).1
    have ht := (Finset.mem_inter.mp hi).2
    exact ⟨some i,by simp [Tight,UpperU,UpperV,C,hs,ht,show (S ∩ T).Nonempty from ⟨i,hi⟩]⟩
  · exact ⟨none,by simp [Tight,UpperU,UpperV,C,h]⟩
def ZeroTerm (n : ℕ) (u v : K → Finset (Fin n) → ℝ) (k : K) : Prop :=
  ∃ S T : NS n, u k S.1 + v k T.1 = 0
noncomputable def ZeroA (n : ℕ) (u v : K → Finset (Fin n) → ℝ) :
    Matrix (NS n) {k : K // ZeroTerm n u v k} ℝ := by
  classical
  exact fun S k => if ∃ T : NS n, u k.1 S.1 + v k.1 T.1 = 0 then 1 else 0
noncomputable def ZeroB (n : ℕ) (u v : K → Finset (Fin n) → ℝ) :
    Matrix {k : K // ZeroTerm n u v k} (NS n) ℝ := by
  classical
  exact fun k T => if ∃ S : NS n, u k.1 S.1 + v k.1 T.1 = 0 then 1 else 0
theorem zero_indicator_factor (n : ℕ) {u v : K → Finset (Fin n) → ℝ}
    (hdom : Dom n u v) (S T : NS n) (k : {k : K // ZeroTerm n u v k}) :
    ZeroA n u v S k * ZeroB n u v k T =
      if u k.1 S.1 + v k.1 T.1 = 0 then 1 else 0 := by
  classical
  by_cases hz : u k.1 S.1 + v k.1 T.1 = 0
  · simp [ZeroA,ZeroB,hz,show ∃ T' : NS n, u k.1 S.1 + v k.1 T'.1 = 0 from ⟨T,hz⟩,
      show ∃ S' : NS n, u k.1 S'.1 + v k.1 T.1 = 0 from ⟨S,hz⟩]
  · have hn : ¬((∃ T' : NS n, u k.1 S.1 + v k.1 T'.1 = 0) ∧
        (∃ S' : NS n, u k.1 S'.1 + v k.1 T.1 = 0)) := by
      rintro ⟨⟨T',h1⟩,⟨S',h2⟩⟩
      exact hz (zero_tight_mixing n hdom h1 h2)
    rcases not_and_or.mp hn with h1|h2
    · simp [ZeroA,ZeroB,h1,hz]
    · simp [ZeroA,ZeroB,h2,hz]
theorem unique_zero_matrix (n : ℕ) [Fintype K]
    {u v : K → Finset (Fin n) → ℝ}
    (hdom : Dom n u v) (hcover : ∀ S T, ∃! k, Tight n u v k S T) :
    letI := Classical.propDecidable
    NonDisjoint n = ZeroA n u v * ZeroB n u v := by
  classical
  ext S T
  rw [Matrix.mul_apply]
  simp_rw [zero_indicator_factor n hdom]
  by_cases hn : (S.1 ∩ T.1).Nonempty
  · obtain ⟨k,hk,hu⟩ := hcover S.1 T.1
    have hz : u k S.1 + v k T.1 = 0 := by simpa [Tight,C,hn] using hk
    let k' : {k : K // ZeroTerm n u v k} := ⟨k,S,T,hz⟩
    rw [Finset.sum_eq_single k']
    · simp [NonDisjoint,hn,k',hz]
    · intro l _ hne
      have h0 : u l.1 S.1 + v l.1 T.1 ≠ 0 := by
        intro hh
        apply hne
        apply Subtype.ext
        exact hu l.1 (by simpa [Tight,C,hn] using hh)
      simp [h0]
    · simp
  · have hz (k : {k : K // ZeroTerm n u v k}) : u k.1 S.1 + v k.1 T.1 ≠ 0 := by
      have hl := hdom k.1 S.1 T.1
      simp [C,hn] at hl
      linarith
    simp [NonDisjoint,hn,hz]
theorem unique_rank_lower (n : ℕ) [Fintype K] {u v : K → Finset (Fin n) → ℝ}
    (hdom : Dom n u v) (hcover : ∀ S T, ∃! k, Tight n u v k S T) :
    2^n ≤ Fintype.card K := by
  classical
  let K' := {k : K // ZeroTerm n u v k}
  have hfac := unique_zero_matrix n hdom hcover
  have hr : Fintype.card (NS n) ≤ Fintype.card K' := by
    rw [← nondisjoint_rank n,hfac]
    exact le_trans (Matrix.rank_mul_le_left (ZeroA n u v) (ZeroB n u v))
      (Matrix.rank_le_card_width _)
  obtain ⟨k,hk,_⟩ := hcover ∅ ∅
  have hn : ¬ZeroTerm n u v k := by
    rintro ⟨S,T,h⟩
    exact empty_term_cannot_zero n hdom hk _ _ h
  have hs : Fintype.card K' < Fintype.card K := Fintype.card_subtype_lt hn
  rw [ns_card] at hr
  have hp : 0 < 2^n := Nat.two_pow_pos n
  omega
def RowU (n : ℕ) (k S : Finset (Fin n)) : ℝ := if k=S then 0 else 2
def RowV (n : ℕ) (k T : Finset (Fin n)) : ℝ := C n k T
theorem row_upper_dom (n : ℕ) : Dom n (RowU n) (RowV n) := by
  intro k S T
  by_cases he : k=S
  · subst k
    simp [RowU,RowV]
  · simp only [RowU,RowV,he,if_false]
    linarith [c_le_one n S T,c_nonneg n k T]
theorem row_upper_unique (n : ℕ) : ∀ S T, ∃! k, Tight n (RowU n) (RowV n) k S T := by
  intro S T
  refine ⟨S,by simp [Tight,RowU,RowV],?_⟩
  intro k hk
  by_contra he
  simp only [Tight,RowU,RowV,he,if_false] at hk
  linarith [c_le_one n S T,c_nonneg n k T]
end SeamRank

namespace NativeTradeBounds
open Set BigOperators
universe u v
variable {I : Type u} [Fintype I] {X : I → Type v}
abbrev Tuple (X : I → Type v) := (i : I) → X i
theorem anchor_lower [DecidableEq I] (u : (i : I) → X i → ℝ)
    (c : Tuple X → ℝ) (t : Tuple X) (i : I) (z : X i)
    (ht : NativeSeam.Cost u t = c t)
    (hd : c (Function.update t i z) ≤ NativeSeam.Cost u (Function.update t i z)) :
    u i (t i) + c (Function.update t i z) - c t ≤ u i z := by
  linarith [NativeSeam.cost_update u t i z]
theorem anchor_upper [DecidableEq I] (u : (i : I) → X i → ℝ)
    (c : Tuple X → ℝ) (t : Tuple X) (i : I) (z : X i)
    (ht : NativeSeam.Cost u t = c t)
    (hd : c (Function.update t i z) ≤ NativeSeam.Cost u (Function.update t i z)) :
    u i (t i) ≤ u i z + c t - c (Function.update t i z) := by
  linarith [NativeSeam.cost_update u t i z]
theorem weighted_cost_swap {P : Type*} [Fintype P]
    (u : (i : I) → X i → ℝ) (p : P → Tuple X) (wt : P → ℝ) :
    (∑ a, wt a * NativeSeam.Cost u (p a)) =
      ∑ i, ∑ a, wt a * u i (p a i) := by
  simp only [NativeSeam.Cost,Finset.mul_sum]
  rw [Finset.sum_comm]
theorem native_support_inequality {P N : Type*} [Fintype P] [Fintype N]
    (u : (i : I) → X i → ℝ) (c : Tuple X → ℝ)
    (p : P → Tuple X) (n : N → Tuple X) (wt : P → ℝ) (ρ : N → ℝ)
    (η : P → ℝ) (H : I → ℝ)
    (hwt : ∀ a, 0 ≤ wt a)
    (hP : ∀ a, c (p a) + η a ≤ NativeSeam.Cost u (p a))
    (hN : ∀ b, NativeSeam.Cost u (n b) = c (n b))
    (hH : ∀ i, (∑ a, wt a * u i (p a i)) - (∑ b, ρ b * u i (n b i)) ≤ H i) :
    (∑ a, wt a * (c (p a) + η a)) - (∑ b, ρ b * c (n b)) ≤ ∑ i, H i := by
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (hP a) (hwt a))
  have hn : (∑ b, ρ b * NativeSeam.Cost u (n b)) = ∑ b, ρ b * c (n b) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hN b]
  rw [weighted_cost_swap u p wt] at hp
  rw [weighted_cost_swap u n ρ] at hn
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hH i)
  rw [Finset.sum_sub_distrib] at hh
  linarith
theorem coordinate_box_bound (w u B : I → ℝ) (hu : ∀ i, |u i| ≤ B i) :
    (∑ i, w i * u i) ≤ ∑ i, |w i| * B i := by
  apply Finset.sum_le_sum
  intro i _
  calc
    w i * u i ≤ |w i * u i| := le_abs_self _
    _ = |w i| * |u i| := abs_mul _ _
    _ ≤ |w i| * B i := mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
end NativeTradeBounds

namespace PathObstruction
-- Exact inductive weighted walks, separate from any optimization encoding.
inductive Walk {V : Type*} (E : V → V → ℝ → Prop) : V → V → ℝ → Prop
| nil (x : V) : Walk E x x 0
| cons {x y z : V} {a b : ℝ} : E x y a → Walk E y z b → Walk E x z (a+b)
theorem walk_bound {V : Type*} {E : V → V → ℝ → Prop} (q : V → ℝ)
    (hq : ∀ x y w, E x y w → w ≤ q y - q x) {x y : V} {w : ℝ}
    (h : Walk E x y w) : w ≤ q y - q x := by
  induction h with
  | nil x => simp
  | @cons x y z a b he hw ih =>
    linarith [hq x y a he]
theorem positive_cycle_impossible {V : Type*} {E : V → V → ℝ → Prop}
    (q : V → ℝ) (hq : ∀ x y w, E x y w → w ≤ q y - q x)
    {x : V} {w : ℝ} (hw : Walk E x x w) (hp : 0 < w) : False := by
  linarith [walk_bound q hq hw]
theorem divergent_paths_impossible (a b : ℝ) (q : ℕ → ℝ)
    (h1 : ∀ n : ℕ, (n : ℝ) ≤ q n - a)
    (h2 : ∀ n, q n ≤ b) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b-a)
  linarith [h1 n,h2 n]
theorem vanishing_reverse_margin (a b : ℝ) (q : ℕ → ℝ)
    (h1 : a < b) (h2 : ∀ n, b ≤ q n)
    (h3 : ∀ n, -(1 / ((n+1 : ℕ) : ℝ)) ≤ a - q n) : False := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < b-a by linarith)
  have hn' : (1:ℝ) / ((n+1 : ℕ) : ℝ) < b-a := by exact_mod_cast hn
  linarith [h2 n,h3 n]
theorem uncountable_partial_no_potential (qN : ℕ → ℝ) (qF : (ℕ → ℝ) → ℝ)
    (h : ∀ (f : ℕ → ℝ) n, f n ≤ qN n - qF f) : False := by
  let f : ℕ → ℝ := fun n => qN n + (n:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt (-qF f)
  have hh := h f n
  dsimp [f] at hh
  linarith
end PathObstruction
