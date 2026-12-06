import Mathlib

open Set Classical
namespace RelationalWitness

universe u v w
variable {I : Type u} {A : I → Type v}

def Op (A : I → Type v) (n : Nat) := ∀ i, (Fin n → A i) → A i

def opTuple {J : Type w} (σ : J → I) {n : Nat}
    (f : Op A n) (x : Fin n → ((j : J) → A (σ j))) :
    (j : J) → A (σ j) := fun j => f (σ j) (fun a => x a j)

def Stable {J : Type w} (σ : J → I) {n : Nat}
    (C : Set (Op A n)) (R : Set ((j : J) → A (σ j))) : Prop :=
  ∀ f ∈ C, ∀ x : Fin n → ((j : J) → A (σ j)),
    (∀ a, x a ∈ R) → opTuple σ f x ∈ R

def Agree {J : Type w} (B : J → Type v)
    (S : Finset J) (x y : (j : J) → B j) : Prop :=
  ∀ j ∈ S, x j = y j

def Shadow {J : Type w} (B : J → Type v)
    (R : Set ((j : J) → B j)) (S : Finset J) (x : (j : J) → B j) : Prop :=
  ∃ y ∈ R, Agree B S y x

def Almost {J : Type w} (B : J → Type v) {n : Nat}
    (S : Finset J) (x : (j : J) → B j)
    (rows : Fin n → ((j : J) → B j)) : Prop :=
  ∀ j ∈ S, ∃ a : Fin n, ∀ b ≠ a, rows b j = x j

def LocalInterp (C : Set (Op A n)) : Prop :=
  ∀ {J : Type w} (σ : J → I) (S : Finset J) (x : (j : J) → A (σ j))
    (rows : Fin n → ((j : J) → A (σ j))),
    Almost (A ∘ σ) S x rows →
    ∃ f ∈ C, Agree (A ∘ σ) S (opTuple σ f rows) x

def GlobalNU (f : Op A n) : Prop :=
  ∀ i (a : A i) (r : Fin n → A i) (e : Fin n),
    (∀ b ≠ e, r b = a) → f i r = a

theorem globalNU_local {n : Nat} (C : Set (Op A n))
    (f : Op A n) (hmem : f ∈ C) (h : GlobalNU f) :
    LocalInterp.{u,v,w} C := by
  intro J σ S x rows hal
  refine ⟨f,hmem,?_⟩
  intro j hj
  obtain ⟨e,he⟩ := hal j hj
  exact h (σ j) (x j) (fun a => rows a j) e he

theorem agree_mono {J : Type w} {B : J → Type v}
    {S T : Finset J} (h : S ⊆ T) {x y : (j : J) → B j}
    (ha : Agree B T x y) : Agree B S x y :=
  fun j hj => ha j (h hj)

theorem agree_symm {J : Type w} {B : J → Type v} {S : Finset J}
    {x y : (j : J) → B j} (ha : Agree B S x y) :
    Agree B S y x :=
  fun j hj => (ha j hj).symm

theorem agree_trans {J : Type w} {B : J → Type v} {S : Finset J}
    {x y z : (j : J) → B j} (ha : Agree B S x y)
    (hb : Agree B S y z) : Agree B S x z :=
  fun j hj => (ha j hj).trans (hb j hj)

theorem shadow_mono {J : Type w} {B : J → Type v}
    (R : Set ((j : J) → B j)) {S T : Finset J} (h : S ⊆ T)
    (x : (j : J) → B j) (hx : Shadow B R T x) : Shadow B R S x := by
  obtain ⟨y,hy,ha⟩ := hx
  exact ⟨y,hy,agree_mono h ha⟩

theorem actual_amalgam {J : Type w} (σ : J → I) {n : Nat}
    (C : Set (Op A n)) (R : Set ((j : J) → A (σ j)))
    (hs : Stable σ C R) (hi : LocalInterp.{u,v,w} C)
    (S : Finset J) (x : (j : J) → A (σ j))
    (rows : Fin n → ((j : J) → A (σ j)))
    (hr : ∀ a, rows a ∈ R) (ha : Almost (A ∘ σ) S x rows) :
    Shadow (A ∘ σ) R S x := by
  obtain ⟨f,hf,hfx⟩ := hi σ S x rows ha
  exact ⟨opTuple σ f rows,hs f hf rows hr,hfx⟩

theorem choose_exceptions {J : Type w} [DecidableEq J]
    (S : Finset J) (n : Nat) (h : n ≤ S.card) :
    ∃ j : Fin n → J, Function.Injective j ∧ ∀ a, j a ∈ S := by
  let e := Fintype.equivFin (↥S)
  have hc : n ≤ Fintype.card (↥S) := by simpa using h
  let inc : Fin n → Fin (Fintype.card (↥S)) := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hc⟩
  let j : Fin n → J := fun a => (e.symm (inc a)).val
  refine ⟨j, ?_, fun a => (e.symm (inc a)).property⟩
  intro a b hab
  have he : e.symm (inc a) = e.symm (inc b) := Subtype.ext hab
  have hc' := e.symm.injective he
  exact Fin.ext (congrArg (fun z : Fin (Fintype.card (↥S)) => z.val) hc')

theorem missing_row_almost {J : Type w} [DecidableEq J]
    {B : J → Type v} {n : Nat} (hn : 0 < n)
    (S : Finset J) (x : (j : J) → B j)
    (j : Fin n → J) (hj : Function.Injective j)
    (rows : Fin n → ((i : J) → B i))
    (hr : ∀ a, Agree B (S.erase (j a)) (rows a) x) :
    Almost B S x rows := by
  intro i hi
  by_cases h : ∃ a, j a = i
  · obtain ⟨a,ha⟩ := h
    refine ⟨a, ?_⟩
    intro b hb
    apply hr b i (Finset.mem_erase.mpr ⟨?_,hi⟩)
    intro hbi
    exact hb (hj (hbi.symm.trans ha.symm))
  · refine ⟨⟨0,hn⟩, ?_⟩
    intro b _
    apply hr b i (Finset.mem_erase.mpr ⟨?_,hi⟩)
    intro hbi
    exact h ⟨b,hbi.symm⟩

theorem finite_shadow_lifting {J : Type w} [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (R : Set ((j : J) → A (σ j))) (hs : Stable σ C R)
    (hi : LocalInterp.{u,v,w} C) (x : (j : J) → A (σ j))
    (S : Finset J)
    (h : ∀ U ⊆ S, U.card ≤ k → Shadow (A ∘ σ) R U x) :
    Shadow (A ∘ σ) R S x := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hc : S.card ≤ k
    · exact h S Finset.Subset.rfl hc
    · have hn : k+1 ≤ S.card := by omega
      obtain ⟨j,hj,hjmem⟩ := choose_exceptions S (k+1) hn
      have hr : ∀ a : Fin (k+1), Shadow (A ∘ σ) R (S.erase (j a)) x := by
        intro a
        apply ih (S.erase (j a)) (Finset.erase_ssubset (hjmem a))
        intro U hU hcard
        exact h U (hU.trans (Finset.erase_subset _ _)) hcard
      choose rows hmem hagree using hr
      exact actual_amalgam σ C R hs hi S x rows hmem
        (missing_row_almost (by omega) S x j hj rows hagree)

def KShadowHull {J : Type w} (B : J → Type v) (k : Nat)
    (R : Set ((j : J) → B j)) : Set ((j : J) → B j) :=
  {x | ∀ S : Finset J, S.card ≤ k → Shadow B R S x}

def FiniteHull {J : Type w} (B : J → Type v)
    (R : Set ((j : J) → B j)) : Set ((j : J) → B j) :=
  {x | ∀ S : Finset J, Shadow B R S x}

theorem finiteHull_subset_kHull {J : Type w} (B : J → Type v)
    (k : Nat) (R : Set ((j : J) → B j)) :
    FiniteHull B R ⊆ KShadowHull B k R := by
  intro x hx S _
  exact hx S

theorem finiteHull_eq_kHull {J : Type w} [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (R : Set ((j : J) → A (σ j))) (hs : Stable σ C R)
    (hi : LocalInterp.{u,v,w} C) :
    FiniteHull (A ∘ σ) R = KShadowHull (A ∘ σ) k R := by
  apply Subset.antisymm (finiteHull_subset_kHull _ _ _)
  intro x hx S
  exact finite_shadow_lifting σ k C R hs hi x S (fun U _ hc => hx U hc)

theorem finite_product_actual_lift {J : Type w} [Fintype J] [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (R : Set ((j : J) → A (σ j))) (hs : Stable σ C R)
    (hi : LocalInterp.{u,v,w} C) (x : (j : J) → A (σ j)) :
    x ∈ R ↔ x ∈ KShadowHull (A ∘ σ) k R := by
  constructor
  · intro hx S _
    exact ⟨x,hx,fun _ _ => rfl⟩
  · intro hx
    have hh : x ∈ FiniteHull (A ∘ σ) R := by
      rw [finiteHull_eq_kHull σ k C R hs hi]; exact hx
    obtain ⟨y,hy,he⟩ := hh Finset.univ
    have hxy : y=x := funext (fun j => he j (Finset.mem_univ _))
    rwa [hxy] at hy


def projOp (A : I → Type v) {n : Nat} (a : Fin n) : Op A n :=
  fun _ r => r a

def compOp {n : Nat} (f : Op A n) (g : Fin n → Op A n) : Op A n :=
  fun i r => f i (fun a => g a i r)

def TestTable {J : Type w} (σ : J → I) {n : Nat}
    (C : Set (Op A n)) (rows : Fin n → ((j : J) → A (σ j))) :
    Set ((j : J) → A (σ j)) :=
  {x | ∃ f ∈ C, opTuple σ f rows = x}

theorem testTable_stable {J : Type w} (σ : J → I) {n : Nat}
    (C : Set (Op A n))
    (hc : ∀ f ∈ C, ∀ g : Fin n → Op A n, (∀ a, g a ∈ C) → compOp f g ∈ C)
    (rows : Fin n → ((j : J) → A (σ j))) :
    Stable σ C (TestTable σ C rows) := by
  intro f hf x hx
  choose g hg hge using hx
  refine ⟨compOp f g,hc f hf g hg,?_⟩
  funext j
  change f (σ j) (fun a => g a (σ j) (fun b => rows b j)) =
    f (σ j) (fun a => x a j)
  congr 1
  funext a
  exact congrFun (hge a) j

theorem testTable_has_projections {J : Type w} (σ : J → I) {n : Nat}
    (C : Set (Op A n)) (hc : ∀ a, projOp A a ∈ C)
    (rows : Fin n → ((j : J) → A (σ j))) (a : Fin n) :
    rows a ∈ TestTable σ C rows :=
  ⟨projOp A a,hc a,rfl⟩

theorem avoid_finitely_many_exceptions {J : Type w} [DecidableEq J]
    {n : Nat} (S : Finset J) (bad : J → Fin n) (hc : S.card < n) :
    ∃ a : Fin n, ∀ j ∈ S, a ≠ bad j := by
  classical
  have hlt : (S.image bad).card < n :=
    lt_of_le_of_lt Finset.card_image_le hc
  have hproper : S.image bad ≠ Finset.univ := by
    intro he
    rw [he,Finset.card_univ,Fintype.card_fin] at hlt
    omega
  obtain ⟨a,ha⟩ : ∃ a : Fin n, a ∉ S.image bad := by
    by_contra hh
    push_neg at hh
    exact hproper (Finset.eq_univ_of_forall hh)
  refine ⟨a,?_⟩
  intro j hj he
  apply ha
  exact Finset.mem_image.mpr ⟨j,hj,he.symm⟩

theorem projection_shadows_of_tests {J : Type w} [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (hc : ∀ a, projOp A a ∈ C) (S : Finset J)
    (x : (j : J) → A (σ j)) (rows : Fin (k+1) → ((j : J) → A (σ j)))
    (ha : Almost (A ∘ σ) S x rows) :
    ∀ U ⊆ S, U.card ≤ k → Shadow (A ∘ σ) (TestTable σ C rows) U x := by
  classical
  intro U hU hcard
  have hbad : ∀ j, ∃ a : Fin (k+1), j ∈ U → ∀ b ≠ a, rows b j = x j := by
    intro j
    by_cases hj : j ∈ U
    · obtain ⟨a,he⟩ := ha j (hU hj)
      exact ⟨a,fun _=>he⟩
    · exact ⟨0, fun h=>False.elim (hj h)⟩
  choose bad hbad using hbad
  obtain ⟨a,ha'⟩ := avoid_finitely_many_exceptions U bad (by omega)
  refine ⟨rows a,testTable_has_projections σ C hc rows a,?_⟩
  intro j hj
  exact hbad j hj a (ha' j hj)

def UniversalFiniteLift (C : Set (Op A (k+1))) : Prop :=
  ∀ {J : Type w} (σ : J → I) (R : Set ((j : J) → A (σ j))),
    Stable σ C R → ∀ S : Finset J, ∀ x : (j : J) → A (σ j),
      (∀ U ⊆ S, U.card ≤ k → Shadow (A ∘ σ) R U x) →
      Shadow (A ∘ σ) R S x

theorem localInterp_universal {k : Nat} (C : Set (Op A (k+1)))
    (hi : LocalInterp.{u,v,w} C) : UniversalFiniteLift.{u,v,w} C := by
  classical
  intro J σ R hs S x hx
  exact finite_shadow_lifting σ k C R hs hi x S hx

theorem universal_localInterp {k : Nat} (C : Set (Op A (k+1)))
    (hc : ∀ a, projOp A a ∈ C)
    (hcomp : ∀ f ∈ C, ∀ g : Fin (k+1) → Op A (k+1),
      (∀ a, g a ∈ C) → compOp f g ∈ C)
    (h : UniversalFiniteLift.{u,v,w} C) :
    LocalInterp.{u,v,w} C := by
  classical
  intro J σ S x rows ha
  obtain ⟨y,hy,he⟩ := h σ (TestTable σ C rows)
    (testTable_stable σ C hcomp rows) S x
    (projection_shadows_of_tests σ k C hc S x rows ha)
  obtain ⟨f,hf,hfy⟩ := hy
  exact ⟨f,hf,hfy.symm ▸ he⟩

theorem universal_lift_iff_interpolation {k : Nat} (C : Set (Op A (k+1)))
    (hc : ∀ a, projOp A a ∈ C)
    (hcomp : ∀ f ∈ C, ∀ g : Fin (k+1) → Op A (k+1),
      (∀ a, g a ∈ C) → compOp f g ∈ C) :
    UniversalFiniteLift.{u,v,w} C ↔ LocalInterp.{u,v,w} C :=
  ⟨universal_localInterp C hc hcomp,localInterp_universal C⟩

theorem lift_failure_test_table {J : Type w} [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (hc : ∀ a, projOp A a ∈ C) (S : Finset J)
    (x : (j : J) → A (σ j)) (rows : Fin (k+1) → ((j : J) → A (σ j)))
    (ha : Almost (A ∘ σ) S x rows)
    (hfail : ¬∃ f ∈ C, Agree (A ∘ σ) S (opTuple σ f rows) x) :
    (∀ U ⊆ S, U.card ≤ k → Shadow (A ∘ σ) (TestTable σ C rows) U x) ∧
    ¬ Shadow (A ∘ σ) (TestTable σ C rows) S x := by
  refine ⟨projection_shadows_of_tests σ k C hc S x rows ha,?_⟩
  rintro ⟨y,⟨f,hf,hfy⟩,hy⟩
  exact hfail ⟨f,hf,hfy.symm ▸ hy⟩


section ActualRecords
variable {J : Type w} {X : Type*}

theorem native_range_stable (σ : J → I) {n : Nat} (C : Set (Op A n))
    (e : X → ((j : J) → A (σ j)))
    (h : ∀ f ∈ C, ∀ r : Fin n → X, ∃ z : X,
      e z = opTuple σ f (fun a => e (r a))) :
    Stable σ C (Set.range e) := by
  intro f hf rows hr
  choose r hrow using hr
  obtain ⟨z,hz⟩ := h f hf r
  refine ⟨z,?_⟩
  rw [hz]
  funext j
  change f (σ j) (fun a => e (r a) j) = f (σ j) (fun a => rows a j)
  congr 1
  funext a
  exact congrFun (hrow a) j

theorem original_shadow_iff (σ : J → I)
    (e : X → ((j : J) → A (σ j))) (S : Finset J)
    (x : (j : J) → A (σ j)) :
    Shadow (A ∘ σ) (Set.range e) S x ↔
      ∃ z : X, Agree (A ∘ σ) S (e z) x := by
  constructor
  · rintro ⟨y,⟨z,rfl⟩,he⟩
    exact ⟨z,he⟩
  · rintro ⟨z,hz⟩
    exact ⟨e z,⟨z,rfl⟩,hz⟩

theorem original_record_finite_lift [DecidableEq J]
    (σ : J → I) (k : Nat) (C : Set (Op A (k+1)))
    (e : X → ((j : J) → A (σ j)))
    (h : ∀ f ∈ C, ∀ r : Fin (k+1) → X, ∃ z : X,
      e z = opTuple σ f (fun a => e (r a)))
    (hi : LocalInterp.{u,v,w} C) (S : Finset J)
    (x : (j : J) → A (σ j))
    (hloc : ∀ U ⊆ S, U.card ≤ k → ∃ z : X, Agree (A ∘ σ) U (e z) x) :
    ∃ z : X, Agree (A ∘ σ) S (e z) x := by
  apply (original_shadow_iff σ e S x).mp
  apply finite_shadow_lifting σ k C (Set.range e)
    (native_range_stable σ C e h) hi x S
  intro U hU hc
  exact (original_shadow_iff σ e U x).mpr (hloc U hU hc)

end ActualRecords

section Tables
variable {J : Type w} {B : J → Type v}
abbrev Table (B : J → Type v) := Finset J → Set ((j : J) → B j)

def TableLE (T U : Table B) : Prop := ∀ S, T S ⊆ U S

def Trim (m : Nat) (T : Table B) : Table B := fun S =>
  {x | x ∈ T S ∧
    (∀ U ⊆ S, x ∈ T U) ∧
    (∀ U : Finset J, S ⊆ U → U.card ≤ m →
      ∃ y ∈ T U, Agree B S y x)}

theorem trim_contract (m : Nat) (T : Table B) :
    TableLE (Trim m T) T := fun _ _ hx => hx.1

theorem trim_mono (m : Nat) {T U : Table B} (h : TableLE T U) :
    TableLE (Trim m T) (Trim m U) := by
  intro S x hx
  refine ⟨h S hx.1,fun D hd => h D (hx.2.1 D hd),?_⟩
  intro D hd hc
  obtain ⟨y,hy,he⟩ := hx.2.2 D hd hc
  exact ⟨y,h D hy,he⟩

def Greatest (m : Nat) (T0 : Table B) : Table B :=
  fun S => {x | ∃ T : Table B, TableLE T T0 ∧ TableLE T (Trim m T) ∧ x ∈ T S}

theorem greatest_le_initial (m : Nat) (T0 : Table B) :
    TableLE (Greatest m T0) T0 := by
  intro S x hx
  obtain ⟨T,hle,_,hx⟩ := hx
  exact hle S hx

theorem greatest_contains_all (m : Nat) (T0 T : Table B)
    (h0 : TableLE T T0) (h : TableLE T (Trim m T)) :
    TableLE T (Greatest m T0) :=
  fun S x hx => ⟨T,h0,h,hx⟩

theorem greatest_postfixed (m : Nat) (T0 : Table B) :
    TableLE (Greatest m T0) (Trim m (Greatest m T0)) := by
  intro S x hx
  obtain ⟨T,h0,hT,hx⟩ := hx
  exact trim_mono m (greatest_contains_all m T0 T h0 hT) S (hT S hx)

theorem greatest_fixed (m : Nat) (T0 : Table B) :
    Trim m (Greatest m T0) = Greatest m T0 := by
  funext S
  exact Subset.antisymm (trim_contract m _ S) (greatest_postfixed m _ S)

theorem greatest_restrict (m : Nat) (T0 : Table B)
    {S U : Finset J} (hU : U ⊆ S)
    {x : (j : J) → B j} (hx : x ∈ Greatest m T0 S) :
    x ∈ Greatest m T0 U :=
  (greatest_postfixed m T0 S hx).2.1 U hU

theorem greatest_extend (m : Nat) (T0 : Table B)
    {S U : Finset J} (hS : S ⊆ U) (hc : U.card ≤ m)
    {x : (j : J) → B j} (hx : x ∈ Greatest m T0 S) :
    ∃ y ∈ Greatest m T0 U, Agree B S y x :=
  (greatest_postfixed m T0 S hx).2.2 U hS hc

theorem actual_solution_survives (m : Nat) (T0 : Table B)
    (x : (j : J) → B j) (h : ∀ S, x ∈ T0 S) (S : Finset J) :
    x ∈ Greatest m T0 S := by
  let T : Table B := fun _ => {x}
  have h0 : TableLE T T0 := by
    intro U y hy
    have he : y = x := hy
    simpa [he] using h U
  have hT : TableLE T (Trim m T) := by
    intro U y hy
    have he : y=x := hy
    subst y
    exact ⟨rfl,fun _ _ => rfl,fun _ _ _ => ⟨x,rfl,fun _ _ => rfl⟩⟩
  exact greatest_contains_all m T0 T h0 hT S (by rfl)

end Tables

section StableTables
variable {J : Type w}

def OpImage (σ : J → I) {n : Nat} (f : Op A n) (T : Table (A ∘ σ)) :
    Table (A ∘ σ) := fun S =>
    {x | ∃ rows : Fin n → ((j : J) → A (σ j)), (∀ a, rows a ∈ T S) ∧
      opTuple σ f rows = x}

theorem opImage_postfixed (σ : J → I) {n : Nat} (f : Op A n)
    (m : Nat) (T : Table (A ∘ σ)) (hT : TableLE T (Trim m T)) :
    TableLE (OpImage σ f T) (Trim m (OpImage σ f T)) := by
  intro S x hx
  obtain ⟨rows,hr,rfl⟩ := hx
  refine ⟨⟨rows,hr,rfl⟩,?_,?_⟩
  · intro U hU
    exact ⟨rows,fun a => (hT S (hr a)).2.1 U hU,rfl⟩
  · intro U hU hc
    have he : ∀ a, ∃ y ∈ T U, Agree (A ∘ σ) S y (rows a) :=
      fun a => (hT S (hr a)).2.2 U hU hc
    choose y hy hagree using he
    refine ⟨opTuple σ f y,⟨y,hy,rfl⟩,?_⟩
    intro j hj
    change f (σ j) (fun a => y a j) = f (σ j) (fun a => rows a j)
    congr 1
    funext a
    exact hagree a j hj

theorem greatest_stable (σ : J → I) {n : Nat} (C : Set (Op A n))
    (m : Nat) (T0 : Table (A ∘ σ))
    (h0 : ∀ S, Stable σ C (T0 S)) (S : Finset J) :
    Stable σ C (Greatest m T0 S) := by
  intro f hf rows hr
  have hle : TableLE (OpImage σ f (Greatest m T0)) T0 := by
    intro U x hx
    obtain ⟨r,hr',rfl⟩ := hx
    exact h0 U f hf r (fun a => greatest_le_initial m T0 U (hr' a))
  exact greatest_contains_all m T0 _ hle
    (opImage_postfixed σ f m _ (greatest_postfixed m T0)) S ⟨rows,hr,rfl⟩

end StableTables


section Saturation
variable {J : Type w} {B : J → Type v}

def Saturated (T : Table B) : Prop :=
  ∀ S x y, x ∈ T S → Agree B S y x → y ∈ T S

def SatTable (T : Table B) : Table B :=
  fun S => {x | ∃ y ∈ T S, Agree B S x y}

theorem sat_postfixed (m : Nat) (T : Table B)
    (hT : TableLE T (Trim m T)) :
    TableLE (SatTable T) (Trim m (SatTable T)) := by
  intro S x hx
  obtain ⟨y,hy,ha⟩ := hx
  refine ⟨⟨y,hy,ha⟩, ?_, ?_⟩
  · intro U hU
    exact ⟨y,(hT S hy).2.1 U hU,agree_mono hU ha⟩
  · intro U hU hc
    obtain ⟨z,hz,hza⟩ := (hT S hy).2.2 U hU hc
    exact ⟨z,⟨z,hz,fun _ _ => rfl⟩,agree_trans hza (agree_symm ha)⟩

theorem greatest_saturated (m : Nat) (T0 : Table B) (h0 : Saturated T0) :
    Saturated (Greatest m T0) := by
  intro S x y hx hxy
  have hle : TableLE (SatTable (Greatest m T0)) T0 := by
    intro U z hz
    obtain ⟨a,ha,hza⟩ := hz
    exact h0 U a z (greatest_le_initial m T0 U ha) hza
  exact greatest_contains_all m T0 _ hle
    (sat_postfixed m _ (greatest_postfixed m T0)) S ⟨x,hx,hxy⟩

def Enlarge (m : Nat) (T : Table B) : Table B :=
  fun S => {x | ∀ U ⊆ S, U.card ≤ m → x ∈ T U}

theorem enlarge_agrees_small (m : Nat) (T : Table B)
    (hT : TableLE T (Trim m T)) {S : Finset J} (hc : S.card ≤ m) :
    Enlarge m T S = T S := by
  apply Subset.antisymm
  · intro x hx
    exact hx S Finset.Subset.rfl hc
  · intro x hx U hU _
    exact (hT S hx).2.1 U hU

theorem enlarge_saturated (m : Nat) (T : Table B) (h : Saturated T) :
    Saturated (Enlarge m T) := by
  intro S x y hx ha U hU hc
  exact h U x y (hx U hU hc) (agree_mono hU ha)

end Saturation

section Patch
variable {J : Type w} [DecidableEq J]

theorem enlarge_stable (σ : J → I) {n : Nat} (C : Set (Op A n))
    (m : Nat) (T : Table (A ∘ σ)) (h : ∀ S, Stable σ C (T S)) (S : Finset J) :
    Stable σ C (Enlarge m T S) := by
  intro f hf rows hr U hU hc
  exact h U f hf rows (fun a => hr a U hU hc)

theorem patch_one (σ : J → I) (k m : Nat) (C : Set (Op A (k+1)))
    (T : Table (A ∘ σ)) (ht : TableLE T (Trim m T))
    (hsat : Saturated T) (hstable : ∀ U, Stable σ C (T U))
    (hi : LocalInterp.{u,v,w} C)
    (S : Finset J) (hm : S.card = m) (hk : k+1 ≤ m)
    (v : J) (hv : v ∉ S) (x : (j : J) → A (σ j)) (hx : x ∈ T S) :
    ∃ y ∈ Enlarge m T (insert v S), Agree (A ∘ σ) S y x := by
  classical
  obtain ⟨j,hj,hjmem⟩ := choose_exceptions S (k+1) (hm ▸ hk)
  let D : J → Finset J := fun r => insert v (S.erase r)
  have hDcard : ∀ r ∈ S, (D r).card ≤ m := by
    intro r hr
    have hv' : v ∉ S.erase r := fun h => hv (Finset.mem_of_mem_erase h)
    change (insert v (S.erase r)).card ≤ m
    rw [Finset.card_insert_of_notMem hv',Finset.card_erase_of_mem hr,hm]
    omega
  have hg : ∀ a : Fin (k+1), ∃ g ∈ T (D (j a)),
      Agree (A ∘ σ) (S.erase (j a)) g x := by
    intro a
    have hsmall : x ∈ T (S.erase (j a)) :=
      (ht S hx).2.1 _ (Finset.erase_subset _ _)
    exact (ht _ hsmall).2.2 _ (Finset.subset_insert _ _) (hDcard _ (hjmem a))
  choose g hgmem hga using hg
  have hrep : ∀ r : ↥S, ∀ a : Fin (k+1), ∃ z ∈ T (D r),
      z v = g a v ∧
      ∀ i ∈ S, i ≠ r.val → i ≠ j a → z i = x i := by
    intro r a
    by_cases he : r.val = j a
    · refine ⟨g a,?_,rfl,?_⟩
      · rw [he]; exact hgmem a
      · intro i hi _ hia
        exact hga a i (Finset.mem_erase.mpr ⟨hia,hi⟩)
    · let U := (D (j a)).erase r.val
      have hsub : U ⊆ D r := by
        intro i hi
        have h1 := Finset.mem_erase.mp hi
        have h2 : i=v ∨ i∈S.erase (j a) := Finset.mem_insert.mp h1.2
        rcases h2 with h|h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h1.1,Finset.mem_of_mem_erase h⟩))
      have hloc : g a ∈ T U :=
        (ht _ (hgmem a)).2.1 _ (Finset.erase_subset _ _)
      obtain ⟨z,hz,hza⟩ := (ht U hloc).2.2 _ hsub (hDcard _ r.property)
      refine ⟨z,hz,?_,?_⟩
      · exact hza v (Finset.mem_erase.mpr ⟨fun h => hv (h ▸ r.property),Finset.mem_insert_self _ _⟩)
      · intro i hi hir hia
        have hu : i ∈ U := Finset.mem_erase.mpr
          ⟨hir,Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hia,hi⟩))⟩
        exact (hza i hu).trans (hga a i (Finset.mem_erase.mpr ⟨hia,hi⟩))
  choose rep hrepMem hrepV hrepOld using hrep
  let P := (Finset.univ : Finset (↥S × ↥S)).filter (fun ri => ri.1.val ≠ ri.2.val)
  let τ : (↥S × ↥S) → I := fun ri => σ ri.2
  let z : (ri : ↥S × ↥S) → A (τ ri) := fun ri => x ri.2
  let Rw : Fin (k+1) → ((ri : ↥S × ↥S) → A (τ ri)) :=
    fun a ri => rep ri.1 a ri.2
  have ha : Almost (A ∘ τ) P z Rw := by
    intro ri hri
    have hne : ri.2.val ≠ ri.1.val := by
      have hp := (Finset.mem_filter.mp hri).2
      exact Ne.symm hp
    by_cases he : ∃ a, j a=ri.2.val
    · obtain ⟨a,hea⟩ := he
      refine ⟨a,?_⟩
      intro b hb
      apply hrepOld ri.1 b ri.2 ri.2.property hne
      intro hbi
      exact hb (hj (hbi.symm.trans hea.symm))
    · refine ⟨0,?_⟩
      intro b _
      apply hrepOld ri.1 b ri.2 ri.2.property hne
      intro hbi
      exact he ⟨b,hbi.symm⟩
  obtain ⟨f,hf,hfa⟩ := hi τ P z Rw ha
  let q := opTuple σ f g
  let y := Function.update x v (q v)
  have hyagree : Agree (A ∘ σ) S y x := by
    intro i hi'
    have hne : i ≠ v := fun h => hv (h ▸ hi')
    exact Function.update_of_ne hne _ _
  have hyv : y v = q v := Function.update_self _ _ _
  have hyD : ∀ r : ↥S, y ∈ T (D r) := by
    intro r
    have hw : opTuple σ f (rep r) ∈ T (D r) :=
      hstable _ f hf (rep r) (hrepMem r)
    apply hsat _ _ _ hw
    intro i hi'
    rcases Finset.mem_insert.mp hi' with he|hs
    · subst i
      rw [hyv]
      change f (σ v) (fun a => g a v) = f (σ v) (fun a => rep r a v)
      congr 1
      funext a
      exact (hrepV r a).symm
    · have hii : i∈S := Finset.mem_of_mem_erase hs
      have hir : i ≠ r.val := (Finset.mem_erase.mp hs).1
      rw [hyagree i hii]
      let ii : ↥S := ⟨i,hii⟩
      have hrp : (r,ii) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hir⟩
      exact (hfa (r,ii) hrp).symm
  refine ⟨y,?_,hyagree⟩
  intro U hU hc
  by_cases hvU : v ∈ U
  · have hproper : U ≠ insert v S := by
      intro he
      rw [he,Finset.card_insert_of_notMem hv,hm] at hc
      omega
    have hex : ∃ r ∈ insert v S, r ∉ U := by
      by_contra hh
      push_neg at hh
      exact hproper (Finset.Subset.antisymm hU hh)
    obtain ⟨r,hr,hrU⟩ := hex
    have hrS : r∈S := by
      rcases Finset.mem_insert.mp hr with he|he
      · exact False.elim (hrU (he ▸ hvU))
      · exact he
    have hsU : U ⊆ D r := by
      intro i hi'
      rcases Finset.mem_insert.mp (hU hi') with he|he
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
          ⟨fun h => hrU (h ▸ hi'),he⟩))
    exact (ht _ (hyD ⟨r,hrS⟩)).2.1 _ hsU
  · have hUS : U ⊆ S := by
      intro i hi'
      rcases Finset.mem_insert.mp (hU hi') with he|he
      · exact False.elim (hvU (he ▸ hi'))
      · exact he
    exact hsat _ _ _ ((ht S hx).2.1 _ hUS) (agree_mono hUS hyagree)

end Patch


section TableExtension
variable {J : Type w} [DecidableEq J]

theorem enlarge_postfixed_next (σ : J → I) (k m : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim m T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C)
    (hm : k+1 ≤ m) :
    TableLE (Enlarge m T) (Trim (m+1) (Enlarge m T)) := by
  classical
  intro S x hx
  refine ⟨hx,?_,?_⟩
  · intro U hU D hD hc
    exact hx D (hD.trans hU) hc
  · intro U hSU hcU
    by_cases hsize : U.card ≤ m
    · have hSsize : S.card ≤ m := (Finset.card_le_card hSU).trans hsize
      have hx' : x ∈ T S := hx S Finset.Subset.rfl hSsize
      obtain ⟨y,hy,he⟩ := (ht S hx').2.2 U hSU hsize
      exact ⟨y,(enlarge_agrees_small m T ht hsize).symm ▸ hy,he⟩
    · have hcard : U.card=m+1 := by omega
      by_cases he : S=U
      · exact ⟨x,he ▸ hx,fun _ _ => rfl⟩
      · have hex : ∃ r∈U,r∉S := by
          by_contra hh
          push_neg at hh
          exact he (Finset.Subset.antisymm hSU hh)
        obtain ⟨r,hr,hrS⟩ := hex
        let W := U.erase r
        have hWcard : W.card=m := by
          change (U.erase r).card=m
          rw [Finset.card_erase_of_mem hr,hcard]; omega
        have hSW : S⊆W := fun i hi' =>
          Finset.mem_erase.mpr ⟨fun h=>hrS (h ▸ hi'),hSU hi'⟩
        have hSsize : S.card≤ m := by
          rw [←hWcard]; exact Finset.card_le_card hSW
        have hx' : x∈T S := hx S Finset.Subset.rfl hSsize
        obtain ⟨z,hz,hza⟩ := (ht S hx').2.2 W hSW hWcard.le
        obtain ⟨y,hy,hya⟩ := patch_one σ k m C T ht hSat hStable hi W hWcard hm
          r (Finset.notMem_erase r U) z hz
        have hUW : insert r W = U := Finset.insert_erase hr
        exact ⟨y,hUW ▸ hy,agree_trans (agree_mono hSW hya) hza⟩

theorem local_table_equals_kshadows (σ : J → I) (k m : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim m T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C)
    (U : Finset J) (hU : U.card≤ m) :
    T U = Enlarge k T U := by
  apply Subset.antisymm
  · intro x hx D hD _
    exact (ht U hx).2.1 D hD
  · intro x hx
    have hshad : ∀ D⊆U,D.card≤ k→Shadow (A ∘ σ) (T U) D x := by
      intro D hd hc
      exact (ht D (hx D hd hc)).2.2 U hd hU
    obtain ⟨y,hy,he⟩ := finite_shadow_lifting σ k C (T U) (hStable U) hi x U hshad
    exact hSat U y x hy (agree_symm he)

theorem enlarge_eq_small_hull (σ : J → I) (k m : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim m T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C)
    (hkm : k≤ m) :
    Enlarge m T = Enlarge k T := by
  funext S
  apply Subset.antisymm
  · intro x hx U hU hc
    exact hx U hU (hc.trans hkm)
  · intro x hx U hU hc
    rw [local_table_equals_kshadows σ k m C T ht hSat hStable hi U hc]
    intro D hD hd
    exact hx D (hD.trans hU) hd

theorem hull_idempotent_above {B : J → Type v}
    (k m : Nat) (T : Table B) (hkm : k≤ m) :
    Enlarge m (Enlarge k T) = Enlarge k T := by
  funext S
  apply Subset.antisymm
  · intro x hx U hU hc
    exact hx U hU (hc.trans hkm) U Finset.Subset.rfl hc
  · intro x hx U hU _ D hD hc
    exact hx D (hD.trans hU) hc

theorem hull_postfixed_initial (σ : J → I) (k : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim (k+1) T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C) :
    TableLE (Enlarge k T) (Trim (k+1) (Enlarge k T)) := by
  intro S x hx
  refine ⟨hx,?_,?_⟩
  · intro U hU D hD hc
    exact hx D (hD.trans hU) hc
  · intro U hSU hU
    have hS := (Finset.card_le_card hSU).trans hU
    have hx' : x∈T S := by
      rw [local_table_equals_kshadows σ k (k+1) C T ht hSat hStable hi S hS]
      exact hx
    obtain ⟨y,hy,he⟩ := (ht S hx').2.2 U hSU hU
    refine ⟨y,?_,he⟩
    rw [←local_table_equals_kshadows σ k (k+1) C T ht hSat hStable hi U hU]
    exact hy

theorem hull_postfixed_arbitrary (σ : J → I) (k : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim (k+1) T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C)
    (n : Nat) :
    TableLE (Enlarge k T) (Trim (k+1+n) (Enlarge k T)) := by
  induction n with
  | zero =>
    simpa using hull_postfixed_initial σ k C T ht hSat hStable hi
  | succ n ih =>
    have hm : k+1 ≤ k+1+n := by omega
    have hp := enlarge_postfixed_next σ k (k+1+n) C (Enlarge k T) ih
      (enlarge_saturated k T hSat) (enlarge_stable σ C k T hStable) hi hm
    rw [hull_idempotent_above k (k+1+n) T (by omega)] at hp
    exact hp

theorem every_finite_anchor_extends (σ : J → I) (k : Nat)
    (C : Set (Op A (k+1))) (T : Table (A ∘ σ))
    (ht : TableLE T (Trim (k+1) T)) (hSat : Saturated T)
    (hStable : ∀ U, Stable σ C (T U)) (hi : LocalInterp.{u,v,w} C)
    (S U : Finset J) (hSU : S⊆U)
    (x : (j : J) → A (σ j)) (hx : x∈Enlarge k T S) :
    ∃ y∈Enlarge k T U,Agree (A ∘ σ) S y x := by
  have h := hull_postfixed_arbitrary σ k C T ht hSat hStable hi U.card
  exact (h S hx).2.2 U hSU (by omega)

theorem greatest_finite_anchor_extends (σ : J → I) (k : Nat)
    (C : Set (Op A (k+1))) (T0 : Table (A ∘ σ))
    (hSat : Saturated T0) (hStable : ∀ U, Stable σ C (T0 U))
    (hi : LocalInterp.{u,v,w} C)
    (S U : Finset J) (hSU : S⊆U)
    (x : (j : J) → A (σ j)) (hx : x∈Enlarge k (Greatest (k+1) T0) S) :
    ∃ y∈Enlarge k (Greatest (k+1) T0) U,Agree (A ∘ σ) S y x :=
  every_finite_anchor_extends σ k C _ (greatest_postfixed (k+1) T0)
    (greatest_saturated (k+1) T0 hSat)
    (greatest_stable σ C (k+1) T0 hStable) hi S U hSU x hx

end TableExtension


section FullFinite
variable {J : Type w} [DecidableEq J]

def LowSol (k : Nat) (T : Table B) (x : (j : J) → B j) : Prop :=
  ∀ U : Finset J, U.card ≤ k → x ∈ T U

theorem finite_anchor_exact [Fintype J] (σ : J → I) (k : Nat)
    (C : Set (Op A (k+1))) (T0 : Table (A ∘ σ))
    (hSat : Saturated T0) (hStable : ∀ U, Stable σ C (T0 U))
    (hi : LocalInterp.{u,v,w} C)
    (S : Finset J) (x : (j : J) → A (σ j)) :
    x ∈ Enlarge k (Greatest (k+1) (Enlarge k T0)) S ↔
      ∃ y, LowSol k T0 y ∧ Agree (A ∘ σ) S y x := by
  let H := Enlarge k (Greatest (k+1) (Enlarge k T0))
  have hHSat : Saturated H :=
    enlarge_saturated k _ (greatest_saturated _ _ (enlarge_saturated _ _ hSat))
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := greatest_finite_anchor_extends σ k C (Enlarge k T0)
      (enlarge_saturated _ _ hSat) (enlarge_stable σ C k T0 hStable) hi
      S Finset.univ (Finset.subset_univ _) x hx
    refine ⟨y,?_,he⟩
    intro U hc
    have hy' := greatest_le_initial (k+1) (Enlarge k T0) U (hy U (Finset.subset_univ _) hc)
    exact hy' U Finset.Subset.rfl hc
  · rintro ⟨y,hy,hya⟩
    have hmem : ∀ U, y∈Enlarge k T0 U := fun U D _ hc => hy D hc
    have hyH : y∈H S := by
      intro U hU hc
      exact actual_solution_survives (k+1) _ y hmem U
    exact hHSat S y x hyH (agree_symm hya)

end FullFinite

section NatChain
variable {B : Nat → Type v}

noncomputable def chainRow (T : Nat → Set ((j : Nat) → B j))
    (h : ∀ n, ∀ x∈T n, ∃ y∈T (n+1), ∀ i < n, y i=x i)
    (x0 : ↥(T 0)) : (n : Nat) → ↥(T n)
  | 0 => x0
  | n+1 =>
    let p := chainRow T h x0 n
    ⟨Classical.choose (h n p.val p.property),
      (Classical.choose_spec (h n p.val p.property)).1⟩

theorem chainRow_step (T : Nat → Set ((j : Nat) → B j))
    (h : ∀ n, ∀ x∈T n, ∃ y∈T (n+1), ∀ i < n, y i=x i)
    (x0 : ↥(T 0)) (n i : Nat) (hi : i < n) :
    (chainRow T h x0 (n+1)).val i=(chainRow T h x0 n).val i := by
  exact (Classical.choose_spec (h n (chainRow T h x0 n).val
    (chainRow T h x0 n).property)).2 i hi

theorem chainRow_coherent (T : Nat → Set ((j : Nat) → B j))
    (h : ∀ n, ∀ x∈T n, ∃ y∈T (n+1), ∀ i < n, y i=x i)
    (x0 : ↥(T 0)) (n m i : Nat) (hi : i < n) (hn : n ≤ m) :
    (chainRow T h x0 m).val i=(chainRow T h x0 n).val i := by
  induction hn with
  | refl => rfl
  | @step m hm ih =>
    exact (chainRow_step T h x0 m i (hi.trans_le hm)).trans ih

noncomputable def chainDiagonal (T : Nat → Set ((j : Nat) → B j))
    (h : ∀ n, ∀ x∈T n, ∃ y∈T (n+1), ∀ i < n, y i=x i)
    (x0 : ↥(T 0)) : (j : Nat) → B j :=
  fun i => (chainRow T h x0 (i+1)).val i

theorem chainDiagonal_agrees (T : Nat → Set ((j : Nat) → B j))
    (h : ∀ n, ∀ x∈T n, ∃ y∈T (n+1), ∀ i < n, y i=x i)
    (x0 : ↥(T 0)) (n : Nat) :
    ∀ i < n, chainDiagonal T h x0 i=(chainRow T h x0 n).val i := by
  intro i hi
  exact (chainRow_coherent T h x0 (i+1) n i (by omega) (by omega)).symm

theorem finite_nat_bounded (S : Finset Nat) : ∃ n, ∀ i∈S,i < n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i S hi ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (i+1) n,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact (hn j hj).trans_le (le_max_right _ _)

theorem countable_table_actual_lift (H : Table B) (hSat : Saturated H)
    (hrestrict : ∀ S U, U⊆S → H S ⊆ H U)
    (hext : ∀ S U, S⊆U → ∀ x∈H S, ∃ y∈H U, Agree B S y x)
    (S : Finset Nat) (x : (j : Nat) → B j) (hx : x∈H S) :
    ∃ y, (∀ U : Finset Nat, y∈H U) ∧ Agree B S y x := by
  classical
  let T : Nat → Set ((j : Nat) → B j) :=
    fun n => {z | z∈H (S∪Finset.range n) ∧ Agree B S z x}
  have hT : ∀ n, ∀ z∈T n, ∃ z'∈T (n+1), ∀ i < n, z' i=z i := by
    intro n z hz
    have hsub : S∪Finset.range n ⊆ S∪Finset.range (n+1) :=
      by
        intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ ((Finset.range_mono (Nat.le_succ n)) h)
    obtain ⟨z',hz',hza⟩ := hext _ _ hsub z hz.1
    refine ⟨z',⟨hz',agree_trans (agree_mono Finset.subset_union_left hza) hz.2⟩,?_⟩
    intro i hi
    exact hza i (Finset.mem_union_right _ (Finset.mem_range.mpr hi))
  let x0 : ↥(T 0) := ⟨x,by
    change x∈H (S∪Finset.range 0) ∧ Agree B S x x
    exact ⟨by simpa using hx,fun _ _ => rfl⟩⟩
  let y := chainDiagonal T hT x0
  refine ⟨y,?_,?_⟩
  · intro U
    obtain ⟨n,hn⟩ := finite_nat_bounded U
    let z := (chainRow T hT x0 n).val
    have hz : z∈T n := (chainRow T hT x0 n).property
    have hU : U⊆S∪Finset.range n := by
      intro i hi
      exact Finset.mem_union_right _ (Finset.mem_range.mpr (hn i hi))
    apply hSat U z y (hrestrict _ _ hU hz.1)
    intro i hi
    exact chainDiagonal_agrees T hT x0 n i (hn i hi)
  · intro i hi
    let z := (chainRow T hT x0 (i+1)).val
    have hz : z∈T (i+1) := (chainRow T hT x0 (i+1)).property
    exact hz.2 i hi

end NatChain

section Counterexamples

def threshold (n : Nat) : Nat → Bool := fun i => decide (n ≤ i)

theorem threshold_lift_every_finite (S : Finset Nat) :
    ∃ n, ∀ i∈S, threshold n i=false := by
  obtain ⟨n,hn⟩ := finite_nat_bounded S
  exact ⟨n,fun i hi => by simp [threshold,show ¬ n ≤ i from (hn i hi).not_ge]⟩

theorem threshold_no_full_zero : ¬∃ n, ∀ i, threshold n i=false := by
  rintro ⟨n,hn⟩
  have h := hn n
  simp [threshold] at h

def BoolMajority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem majority_false_tail (a b c : Nat → Bool)
    (ha : ∃n,∀ i ≥ n,a i=false) (hb : ∃n,∀ i ≥ n,b i=false)
    (hc : ∃n,∀ i ≥ n,c i=false) :
    ∃n,∀ i ≥ n,BoolMajority (a i) (b i) (c i)=false := by
  obtain ⟨x,hx⟩:=ha
  obtain ⟨y,hy⟩:=hb
  obtain ⟨z,hz⟩:=hc
  refine ⟨max x (max y z),?_⟩
  intro i hi
  rw [hx i (le_trans (le_max_left _ _) hi),
    hy i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi),
    hz i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi)]
  rfl

theorem finite_tail_all_true_shadows (S : Finset Nat) :
    ∃ a : Nat→Bool, (∃ n,∀i ≥ n,a i=false) ∧ (∀i∈S,a i=true) := by
  obtain ⟨n,hn⟩ := finite_nat_bounded S
  refine ⟨fun i=>decide (i < n),⟨n,?_⟩,?_⟩
  · intro i hi; simp [not_lt.mpr hi]
  · intro i hi; simp [hn i hi]

theorem finite_tail_no_all_true :
    ¬∃ a : Nat→Bool, (∃ n,∀i ≥ n,a i=false) ∧ (∀i,a i=true) := by
  rintro ⟨a,⟨n,hn⟩,ha⟩
  have h := hn n (le_refl _)
  rw [ha n] at h
  contradiction

end Counterexamples


section FullCountable

theorem countable_anchor_exact (σ : Nat → I) (k : Nat)
    (C : Set (Op A (k+1))) (T0 : Table (A ∘ σ))
    (hSat : Saturated T0) (hStable : ∀ U, Stable σ C (T0 U))
    (hi : LocalInterp.{u,v,0} C)
    (S : Finset Nat) (x : (j : Nat) → A (σ j)) :
    x ∈ Enlarge k (Greatest (k+1) (Enlarge k T0)) S ↔
      ∃ y, LowSol k T0 y ∧ Agree (A ∘ σ) S y x := by
  let H := Enlarge k (Greatest (k+1) (Enlarge k T0))
  have hHSat : Saturated H :=
    enlarge_saturated k _ (greatest_saturated _ _ (enlarge_saturated _ _ hSat))
  constructor
  · intro hx
    have hre : ∀ S U : Finset Nat, U ⊆ S → H S ⊆ H U := by
      intro S U hU z hz D hD hc
      exact hz D (hD.trans hU) hc
    have hExt : ∀ S U : Finset Nat, S ⊆ U →
        ∀ z ∈ H S, ∃ z' ∈ H U, Agree (A ∘ σ) S z' z :=
      fun S U h z hz => greatest_finite_anchor_extends σ k C (Enlarge k T0)
        (enlarge_saturated _ _ hSat) (enlarge_stable σ C k T0 hStable) hi S U h z hz
    obtain ⟨y,hy,he⟩ := countable_table_actual_lift H hHSat hre hExt S x hx
    refine ⟨y,?_,he⟩
    intro U hc
    have hy' := greatest_le_initial (k+1) (Enlarge k T0) U (hy U U Finset.Subset.rfl hc)
    exact hy' U Finset.Subset.rfl hc
  · rintro ⟨y,hy,hya⟩
    have hmem : ∀ U, y∈Enlarge k T0 U := fun U D _ hc => hy D hc
    have hyH : y∈H S := by
      intro U hU hc
      exact actual_solution_survives (k+1) _ y hmem U
    exact hHSat S y x hyH (agree_symm hya)

end FullCountable

section Nonclosed

def NatMedian (a b c : Nat) : Nat :=
  max (min a b) (max (min a c) (min b c))

theorem threshold_median (a b c i : Nat) :
    BoolMajority (threshold a i) (threshold b i) (threshold c i) =
    threshold (NatMedian a b c) i := by
  unfold BoolMajority threshold NatMedian
  by_cases ha : a ≤ i <;> by_cases hb : b ≤ i <;> by_cases hc : c ≤ i <;>
    simp [ha,hb,hc,max_le_iff,min_le_iff]

def capMajority (m : Nat) (r : Fin 3 → Nat) : Nat :=
  if ∀ i, r i ≤ m then
    if r 0 = r 1 ∨ r 0 = r 2 then r 0
    else if r 1 = r 2 then r 1 else r 0
  else r 0

theorem capMajority_local (m a : Nat) (r : Fin 3 → Nat) (e : Fin 3)
    (hm : ∀ i, r i ≤ m) (h : ∀ b ≠ e,r b=a) :
    capMajority m r = a := by
  classical
  unfold capMajority
  rw [if_pos hm]
  fin_cases e
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp [h1,h2]
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    simp [h0,h2]
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp [h0,h1]

theorem capMajority_tail (m : Nat) (r : Fin 3 → Nat)
    (h : m < r 0) : capMajority m r = r 0 := by
  unfold capMajority
  rw [if_neg (fun hn => (Nat.not_le_of_lt h) (hn 0))]

inductive CapTerm
  | pr (i : Fin 3)
  | node (m : Nat) (s t z : CapTerm)

def CapTerm.eval (r : Fin 3 → Nat) : CapTerm → Nat
  | .pr i => r i
  | .node m s t z => capMajority m ![s.eval r,t.eval r,z.eval r]

theorem capTerm_tail_projection (t : CapTerm) :
    ∃ m : Nat, ∃ a : Fin 3,
      ∀ r : Fin 3 → Nat, (∀ i,m < r i) → t.eval r = r a := by
  induction t with
  | pr i => exact ⟨0,i,fun _ _ => rfl⟩
  | node m s t z ihs iht ihz =>
    obtain ⟨a,i,ha⟩ := ihs
    obtain ⟨b,j,hb⟩ := iht
    obtain ⟨c,l,hc⟩ := ihz
    let M := max m (max a (max b c))
    refine ⟨M,i,?_⟩
    intro r hr
    have hs : s.eval r = r i := ha r (fun k => lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_right _ _)) (hr k))
    have hslarge : m < s.eval r := by
      rw [hs]
      exact lt_of_le_of_lt (le_max_left _ _) (hr i)
    change capMajority m ![s.eval r,t.eval r,z.eval r] = r i
    rw [capMajority_tail _ _ (by simpa using hslarge)]
    simpa using hs

theorem no_global_capTerm_NU (t : CapTerm) :
    ¬ ∀ a (r : Fin 3 → Nat) (e : Fin 3),
      (∀ b ≠ e, r b=a) → t.eval r=a := by
  intro h
  obtain ⟨m,i,hm⟩ := capTerm_tail_projection t
  let r : Fin 3 → Nat := fun j => if j=i then m+2 else m+1
  have hr : ∀ j,m < r j := by
    intro j
    by_cases hji:j=i <;> simp [r,hji] <;> omega
  have ha : ∀ j ≠ i,r j=m+1 := by
    intro j hj; simp [r,hj]
  have he := h (m+1) r i ha
  rw [hm r hr] at he
  simp [r] at he

end Nonclosed

end RelationalWitness
