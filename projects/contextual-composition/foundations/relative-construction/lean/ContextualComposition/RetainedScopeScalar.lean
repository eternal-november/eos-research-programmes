module
public import ContextualComposition.NativeFinitePush
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar

open ContextualComposition.NativeFinitePush
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
universe u
variable (S : Type u) [CommSemiring S]

/-- The discrete coefficient category of a scalar rig: a coefficient arrow is an actual equality. -/
abbrev coefficients : Coeff.{u,0} S where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  seq h k := ⟨h.down.trans k.down⟩
  id_seq _ := Subsingleton.elim _ _
  seq_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-- Direct image of a finite scalar family uses the complete preimage, with zero at empty fibres. -/
def fibreSum {n m : Nat} (f : Fin n → Fin m) (p : Fin n → S) (j : Fin m) : S :=
  ∑ i, if f i = j then p i else 0

variable {S}
theorem fibreSum_comp {n m l : Nat} (f : Fin n → Fin m) (g : Fin m → Fin l) (p : Fin n → S) (j : Fin l) :
    fibreSum S (g ∘ f) p j = fibreSum S g (fibreSum S f p) j := by
  calc
    _ = ∑ i, ∑ k : Fin m, if k = f i then (if g k = j then p i else 0) else 0 := by
      simp [fibreSum]
    _ = _ := by
      rw [Finset.sum_comm]
      unfold fibreSum
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : g k = j
      · simp [h, eq_comm]
      · simp [h]

variable (S)
/-- A concrete instance of the original native finite push doctrine, including every empty fibre. -/
def push : Push (coefficients S) where
  obj f p := fibreSum S f p
  map := by
    intro n m f p q a j
    exact ⟨congrArg (fun s => fibreSum S f s j) (funext fun i => (a i).down)⟩
  map_id := by intros; exact Subsingleton.elim _ _
  map_seq := by intros; exact Subsingleton.elim _ _
  single p := fun j => ⟨by simp [fibreSum]⟩
  split f g p := fun j => ⟨fibreSum_comp f g p j⟩
  single_nat := by intros; exact Subsingleton.elim _ _
  split_nat := by intros; exact Subsingleton.elim _ _
  left_unit := by intros; exact Subsingleton.elim _ _
  right_unit := by intros; exact Subsingleton.elim _ _
  pent := by intros; exact Subsingleton.elim _ _

abbrev Scope := Aug (push S) (1 : S)
variable {S}

/-- Regard normalized weights on all raw addresses as an actual earlier native augmented family. -/
@[reducible] def ofWeights {n : Nat} (w : Fin n → S) (h : ∑ i, w i = 1) : Scope S where
  base := ⟨n,w⟩
  ε := {
    addr := fun _ => (0 : Fin 1)
    cell := fun (j : Fin 1) => ⟨by
      change fibreSum S (fun _ : Fin n => (0 : Fin 1)) w j = 1
      have hj : (0 : Fin 1) = j := Subsingleton.elim _ _
      simpa [fibreSum,hj] using h⟩ }

theorem normalized (L : Scope S) : ∑ i, L.base.val i = 1 := by
  have h := (L.ε.cell (0 : Fin 1)).down
  have eq (i : Fin L.base.n) : L.ε.addr i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
  simpa [push,fibreSum,eq,terminalShape] using h

/-- Native scalar maps remember the raw function. The coefficient maps are forced only in the
discrete coefficient category considered here. -/
theorem native_ext {A B : Family S} {f g : Hom (push S) A B} (h : f.addr = g.addr) : f = g := by
  cases f with | mk f p =>
    cases g with | mk g q =>
      cases h
      exact congrArg (Hom.mk f) (Subsingleton.elim _ _)

def nativeMap {A B : Scope S} (f : Fin A.base.n → Fin B.base.n)
    (h : ∀ j, fibreSum S f A.base.val j = B.base.val j) : AugHom (push S) A B where
  native := ⟨f,fun j => ⟨h j⟩⟩
  preserves := native_ext (funext fun _ => @Subsingleton.elim (Fin 1) _ _ _)

/-- The product family has every pair of raw addresses and the scalar-rig tensor weight
at each pair. In particular it keeps addresses with zero weight. -/
@[reducible] noncomputable def independent (A B : Scope S) : Scope S :=
  ofWeights (fun k : Fin (A.base.n * B.base.n) =>
    let z := finProdFinEquiv.symm k
    A.base.val z.1 * B.base.val z.2) (by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, ← Finset.mul_sum, normalized, mul_one])

theorem independent_weight (A B : Scope S) (i : Fin A.base.n) (j : Fin B.base.n) :
    (independent A B).base.val (finProdFinEquiv (i,j)) = A.base.val i * B.base.val j := by
  change A.base.val (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 * B.base.val (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

def diagonalAddr (n : Nat) (i : Fin n) : Fin (n*n) := finProdFinEquiv (i,i)

theorem diagonal_fibre {n : Nat} (w : Fin n → S) (a b : Fin n) :
    fibreSum S (diagonalAddr n) w (finProdFinEquiv (a,b)) = if a = b then w a else 0 := by
  unfold fibreSum diagonalAddr
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : a = b
  · subst b
    simp
  · have empty (i : Fin n) : ¬(i = a ∧ i = b) := fun e => h (e.1.symm.trans e.2)
    simp [empty,h]

/-- A raw diagonal map exists in the original scalar native category exactly at the idempotent
weights with pairwise zero products. The reverse implication constructs the actual augmented arrow. -/
theorem diagonal_native_iff (A : Scope S) :
    (∃ d : AugHom (push S) A (independent A A), d.native.addr = diagonalAddr A.base.n) ↔
      (∀ i, A.base.val i = A.base.val i * A.base.val i) ∧
      (∀ i j, i ≠ j → (0 : S) = A.base.val i * A.base.val j) := by
  constructor
  · rintro ⟨d,hd⟩
    have h (i j : Fin A.base.n) :
        (if i = j then A.base.val i else 0) = A.base.val i * A.base.val j := by
      have h' := (d.native.cell (finProdFinEquiv (i,j))).down
      change fibreSum S d.native.addr A.base.val (finProdFinEquiv (i,j)) = _ at h'
      rw [hd,diagonal_fibre] at h'
      exact h'.trans (independent_weight A A i j)
    exact ⟨fun i => by simpa using h i i, fun i j hij => by simpa [hij] using h i j⟩
  · rintro ⟨diag,off⟩
    refine ⟨nativeMap (diagonalAddr A.base.n) (fun j => ?_),rfl⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [diagonal_fibre,independent_weight]
    by_cases h : a=b
    · subst b; simpa using diag a
    · simpa [h] using off a b h

/-- Presence of the raw zero addresses is compatible with deterministic weights. -/
theorem delta_copyable {n : Nat} (i : Fin n) :
    let A := ofWeights (S := S) (fun j => if j = i then 1 else 0) (by simp)
    ∃ d : AugHom (push S) A (independent A A), d.native.addr = diagonalAddr n := by
  intro A
  apply (diagonal_native_iff A).2
  constructor
  · intro j; by_cases hj : j=i <;> simp [A,hj]
  · intro j k h; by_cases hj : j=i
    · subst j; simp [A,Ne.symm h]
    · simp [A,hj]

section Fair
variable (K : Type u) [Field K] [CharZero K]

@[reducible] noncomputable def fairBit : Scope K :=
  ofWeights (fun _ : Fin 2 => (1 / 2 : K)) (by norm_num [Fin.sum_univ_two])

/-- Native off-diagonal aggregation for the fair-bit scope would require zero to equal one quarter. -/
theorem fairBit_no_diagonal :
    ¬ ∃ d : AugHom (push K) (fairBit K) (independent (fairBit K) (fairBit K)), d.native.addr = diagonalAddr 2 := by
  intro h
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have cross := ((diagonal_native_iff (fairBit K)).mp h).2 (0 : Fin 2) (1 : Fin 2) hij
  norm_num [fairBit,ofWeights] at cross

/-- Over a characteristic-zero field every copyable normalized scope is a single unit weight
on its original carrier; all remaining raw addresses have weight zero. -/
theorem diagonal_iff_point_mass (A : Scope K) :
    (∃ d : AugHom (push K) A (independent A A), d.native.addr = diagonalAddr A.base.n) ↔
      ∃ r : Fin A.base.n, ∀ i, A.base.val i = if i = r then 1 else 0 := by
  rw [diagonal_native_iff]
  constructor
  · rintro ⟨diag,off⟩
    have exists_pos : ∃ r, A.base.val r ≠ 0 := by
      by_contra! zero
      have e := normalized A
      simp [zero] at e
    obtain ⟨r,hr⟩ := exists_pos
    have unit : A.base.val r = 1 := by
      have h : A.base.val r * (A.base.val r - 1) = 0 := by
        rw [mul_sub,mul_one,← diag,sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr)
    refine ⟨r,fun i => ?_⟩
    by_cases e : i = r
    · subst i; simpa using unit
    · simpa [e,unit] using (off i r e).symm
  · rintro ⟨r,hr⟩
    constructor
    · intro i; by_cases h : i=r <;> simp [hr,h]
    · intro i j hij
      by_cases h : i=r
      · subst i; simp [hr,Ne.symm hij]
      · simp [hr,h]

end Fair
end ContextualComposition.RetainedScope.Scalar
