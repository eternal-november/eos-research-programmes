module
public import ContextualComposition.RetainedScopeScalar
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace ContextualComposition.RetainedScope.Scalar

open ContextualComposition.NativeFinitePush
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Type u} [CommSemiring S]

abbrev Branch (L : Scope S) (P : Fin L.base.n → Scope S) := (r : Fin L.base.n) × Fin (P r).base.n
abbrev number (L : Scope S) (P : Fin L.base.n → Scope S) := Fintype.equivFin (Branch L P)

def branchWeight (L : Scope S) (P : Fin L.base.n → Scope S) (z : Branch L P) : S :=
  L.base.val z.1 * (P z.1).base.val z.2

theorem branch_normalized (L : Scope S) (P : Fin L.base.n → Scope S) : ∑ z, branchWeight L P z = 1 := by
  rw [Fintype.sum_sigma]
  simp only [branchWeight, ← Finset.mul_sum, normalized, mul_one]

/-- Integration of a finite scalar family uses its original dependent carrier and product
weights. Coding each finite dependent carrier by Fin changes only the address presentation. -/
@[reducible] def integrateScope (L : Scope S) (P : Fin L.base.n → Scope S) : Scope S :=
  ofWeights (fun k => branchWeight L P ((number L P).symm k))
    ((Equiv.sum_comp (number L P).symm (branchWeight L P)).trans (branch_normalized L P))

theorem integrate_weight (L : Scope S) (P : Fin L.base.n → Scope S) (r : Fin L.base.n) (x : Fin (P r).base.n) :
    (integrateScope L P).base.val (number L P ⟨r,x⟩) = L.base.val r * (P r).base.val x := by
  change branchWeight L P ((number L P).symm ((number L P) ⟨r,x⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

abbrev pointwiseScope {L : Scope S} (P Q : Fin L.base.n → Scope S) (r : Fin L.base.n) := independent (P r) (Q r)

def jointIndex (L : Scope S) (P Q : Fin L.base.n → Scope S) :
    Branch L P × Branch L Q ≃ Fin (independent (integrateScope L P) (integrateScope L Q)).base.n :=
  ((number L P).prodCongr (number L Q)).trans finProdFinEquiv

def splitBranch (L : Scope S) (P Q : Fin L.base.n → Scope S) (z : Branch L (pointwiseScope P Q)) :
    Branch L P × Branch L Q :=
  let xy : Fin (P z.1).base.n × Fin (Q z.1).base.n := finProdFinEquiv.symm z.2
  (⟨z.1,xy.1⟩,⟨z.1,xy.2⟩)

/-- The displayed splitting on complete raw addresses. -/
def splitAddr (L : Scope S) (P Q : Fin L.base.n → Scope S) :
    Fin (integrateScope L (pointwiseScope P Q)).base.n →
      Fin (independent (integrateScope L P) (integrateScope L Q)).base.n := fun k =>
  jointIndex L P Q (splitBranch L P Q ((number L (pointwiseScope P Q)).symm k))

theorem split_addr (L : Scope S) (P Q : Fin L.base.n → Scope S) (r : Fin L.base.n)
    (x : Fin (P r).base.n) (y : Fin (Q r).base.n) :
    splitAddr L P Q ((number L (pointwiseScope P Q)) ⟨r,finProdFinEquiv (x,y)⟩) =
      jointIndex L P Q (⟨r,x⟩,⟨r,y⟩) := by
  unfold splitAddr
  rw [Equiv.symm_apply_apply]
  apply congrArg (jointIndex L P Q)
  simp only [splitBranch,Equiv.symm_apply_apply]

theorem joint_weight (L : Scope S) (P Q : Fin L.base.n → Scope S) (r s : Fin L.base.n)
    (x : Fin (P r).base.n) (y : Fin (Q s).base.n) :
    (independent (integrateScope L P) (integrateScope L Q)).base.val (jointIndex L P Q (⟨r,x⟩,⟨s,y⟩)) =
      (L.base.val r * (P r).base.val x) * (L.base.val s * (Q s).base.val y) :=
  (independent_weight _ _ _ _).trans (congrArg₂ (· * ·) (integrate_weight L P r x) (integrate_weight L Q s y))

theorem coefficient_in_range {A B : Scope S} (f : Fin A.base.n → Fin B.base.n)
    (inj : Function.Injective f) (x : Fin A.base.n) :
    fibreSum S f A.base.val (f x) = A.base.val x := by
  simp [fibreSum, inj.eq_iff]

theorem coefficient_off_range {A B : Scope S} (f : Fin A.base.n → Fin B.base.n)
    (y : Fin B.base.n) (h : y ∉ Set.range f) : fibreSum S f A.base.val y = 0 := by
  have empty (x : Fin A.base.n) : f x ≠ y := fun e => h ⟨x,e⟩
  simp [fibreSum,empty]

theorem address_cases (L : Scope S) (P Q : Fin L.base.n → Scope S)
    (k : Fin (integrateScope L (pointwiseScope P Q)).base.n) :
    ∃ (r : Fin L.base.n) (x : Fin (P r).base.n) (y : Fin (Q r).base.n),
      k = number L (pointwiseScope P Q) ⟨r,finProdFinEquiv (x,y)⟩ := by
  obtain ⟨⟨r,i⟩,rfl⟩ := (number L (pointwiseScope P Q)).surjective k
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨r,x,y,rfl⟩

theorem split_injective (L : Scope S) (P Q : Fin L.base.n → Scope S) :
    Function.Injective (splitAddr L P Q) := by
  intro i j e
  obtain ⟨r,x,y,rfl⟩ := address_cases L P Q i
  obtain ⟨s,z,w,rfl⟩ := address_cases L P Q j
  rw [split_addr,split_addr] at e
  have pq := (jointIndex L P Q).injective e
  have h₁ := congrArg Prod.fst pq
  have h₂ := congrArg Prod.snd pq
  change (⟨r,x⟩ : Branch L P) = ⟨s,z⟩ at h₁
  change (⟨r,y⟩ : Branch L Q) = ⟨s,w⟩ at h₂
  obtain rfl : r = s := congrArg Sigma.fst h₁
  obtain rfl : x = z := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
  obtain rfl : y = w := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
  rfl

theorem off_diagonal_missing (L : Scope S) (P Q : Fin L.base.n → Scope S) {r s : Fin L.base.n}
    (x : Fin (P r).base.n) (y : Fin (Q s).base.n) (h : r ≠ s) :
    jointIndex L P Q (⟨r,x⟩,⟨s,y⟩) ∉ Set.range (splitAddr L P Q) := by
  rintro ⟨i,hi⟩
  obtain ⟨t,z,w,rfl⟩ := address_cases L P Q i
  rw [split_addr] at hi
  have e := (jointIndex L P Q).injective hi
  have hr : t = r := congrArg (fun b : Branch L P × Branch L Q => b.1.1) e
  have hs : t = s := congrArg (fun b : Branch L P × Branch L Q => b.2.1) e
  exact h (hr.symm.trans hs)

/-- A native copy on the parent constructs a native split for every pair of conditional scalar
families. The proof checks its coefficient arrow on every target, including empty preimages. -/
def splitConditional (L : Scope S) (d : AugHom (push S) L (independent L L))
    (daddr : d.native.addr = diagonalAddr L.base.n) (P Q : Fin L.base.n → Scope S) :
    AugHom (push S) (integrateScope L (pointwiseScope P Q)) (independent (integrateScope L P) (integrateScope L Q)) := by
  let A := integrateScope L (pointwiseScope P Q)
  let B := independent (integrateScope L P) (integrateScope L Q)
  have h := (diagonal_native_iff L).mp ⟨d,daddr⟩
  refine nativeMap (splitAddr L P Q) (fun k => ?_)
  obtain ⟨⟨⟨r,x⟩,⟨s,y⟩⟩,rfl⟩ := (jointIndex L P Q).surjective k
  by_cases e : r=s
  · subst s
    let a := (number L (pointwiseScope P Q)) ⟨r,finProdFinEquiv (x,y)⟩
    calc
      _ = A.base.val a := (congrArg (fibreSum S (splitAddr L P Q) A.base.val) (split_addr L P Q r x y).symm).trans
        (coefficient_in_range (A := A) (B := B) _ (split_injective L P Q) a)
      _ = (L.base.val r) * ((P r).base.val x * (Q r).base.val y) :=
        (integrate_weight L (pointwiseScope P Q) r _).trans (congrArg (L.base.val r * ·) (independent_weight (P r) (Q r) x y))
      _ = (L.base.val r * (P r).base.val x) * (L.base.val r * (Q r).base.val y) := by
        conv_lhs => lhs; rw [h.1 r]
        ac_rfl
      _ = _ := (joint_weight L P Q r r x y).symm
  · calc
      _ = 0 := coefficient_off_range (A := A) (B := B) _ _ (off_diagonal_missing L P Q x y e)
      _ = (L.base.val r * L.base.val s) * ((P r).base.val x * (Q s).base.val y) := by rw [← h.2 r s e, zero_mul]
      _ = (L.base.val r * (P r).base.val x) * (L.base.val s * (Q s).base.val y) := by ac_rfl
      _ = _ := (joint_weight L P Q r s x y).symm

theorem splitConditional_addr (L : Scope S) (d : AugHom (push S) L (independent L L))
    (daddr : d.native.addr = diagonalAddr L.base.n) (P Q : Fin L.base.n → Scope S) :
    (splitConditional L d daddr P Q).native.addr = splitAddr L P Q := rfl

/-- Singleton conditional scope used to test necessity. -/
@[reducible] def singletonScope (S : Type u) [CommSemiring S] : Scope S :=
  ofWeights (fun _ : Fin 1 => (1 : S)) (by simp)

private theorem diagonal_test {L : Scope S} (d : AugHom (push S)
    (integrateScope L (pointwiseScope (fun _ => singletonScope S) (fun _ => singletonScope S)))
    (independent (integrateScope L (fun _ => singletonScope S)) (integrateScope L (fun _ => singletonScope S))))
    (h : d.native.addr = splitAddr L (fun _ => singletonScope S) (fun _ => singletonScope S)) :
    (∀ r, L.base.val r = L.base.val r * L.base.val r) ∧
    (∀ r s, r ≠ s → (0 : S) = L.base.val r * L.base.val s) := by
  let P := fun _ : Fin L.base.n => singletonScope S
  let A := integrateScope L (pointwiseScope P P)
  let B := independent (integrateScope L P) (integrateScope L P)
  have target (j : Fin B.base.n) : fibreSum S (splitAddr L P P) A.base.val j = B.base.val j := by
    have eq := (d.native.cell j).down
    change fibreSum S d.native.addr A.base.val j = B.base.val j at eq
    exact (congrArg (fun k => fibreSum S k A.base.val j) h.symm).trans eq
  have jweight (r s : Fin L.base.n) :
      B.base.val (jointIndex L P P (⟨r,(0 : Fin 1)⟩,⟨s,(0 : Fin 1)⟩)) = L.base.val r * L.base.val s := by
    simpa only [P,singletonScope,ofWeights,mul_one] using joint_weight L P P r s (0 : Fin 1) (0 : Fin 1)
  constructor
  · intro r
    let z := number L (pointwiseScope P P) ⟨r,finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))⟩
    have hz : A.base.val z = L.base.val r := by
      have a := integrate_weight L (pointwiseScope P P) r (finProdFinEquiv ((0 : Fin 1),(0 : Fin 1)))
      have b := independent_weight (P r) (P r) (0 : Fin 1) (0 : Fin 1)
      exact a.trans ((congrArg (L.base.val r * ·) b).trans (by change _ * (1 * 1) = _; simp))
    have read := split_addr L P P r (0 : Fin 1) (0 : Fin 1)
    exact hz.symm.trans ((coefficient_in_range (A := A) (B := B) _ (split_injective L P P) z).symm.trans
      ((target _).trans ((congrArg B.base.val read).trans (jweight r r))))
  · intro r s hrs
    have missing := off_diagonal_missing L P P (0 : Fin (P r).base.n) (0 : Fin (P s).base.n) hrs
    exact (coefficient_off_range (A := A) (B := B) _ _ missing).symm.trans ((target _).trans (jweight r s))

/-- Over discrete scalar coefficients, native comparison arrows with the stipulated addresses
exist for all conditional families exactly when the native parent admits the diagonal map. -/
theorem conditional_split_iff (L : Scope S) :
    (∀ P Q : Fin L.base.n → Scope S, ∃ f : AugHom (push S) (integrateScope L (pointwiseScope P Q))
      (independent (integrateScope L P) (integrateScope L Q)), f.native.addr = splitAddr L P Q) ↔
      ∃ d : AugHom (push S) L (independent L L), d.native.addr = diagonalAddr L.base.n := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h (fun _ => singletonScope S) (fun _ => singletonScope S)
    exact (diagonal_native_iff L).2 (diagonal_test f hf)
  · rintro ⟨d,hd⟩ P Q
    exact ⟨splitConditional L d hd P Q,splitConditional_addr L d hd P Q⟩

/-- At a finite fair bit, even a family of native binary comparison arrows is impossible. -/
theorem fairBit_no_conditional_split (K : Type u) [Field K] [CharZero K] :
    ¬ ∀ P Q : Fin (fairBit K).base.n → Scope K, ∃ f : AugHom (push K)
      (integrateScope (fairBit K) (pointwiseScope P Q)) (independent (integrateScope (fairBit K) P) (integrateScope (fairBit K) Q)),
      f.native.addr = splitAddr (fairBit K) P Q :=
  fun h => fairBit_no_diagonal K ((conditional_split_iff (fairBit K)).1 h)

end
end ContextualComposition.RetainedScope.Scalar
