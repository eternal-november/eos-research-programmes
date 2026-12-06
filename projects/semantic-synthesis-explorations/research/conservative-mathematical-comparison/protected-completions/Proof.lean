import Mathlib

open Set Classical
namespace ProtectedCompletion
universe u v w

structure HornRule (A : Type u) where
  premises : Finset A
  conclusion : A

variable {A : Type u}

def IsClosed (R : Set (HornRule A)) (X : Set A) : Prop :=
  ∀ r ∈ R, (↑r.premises : Set A) ⊆ X → r.conclusion ∈ X

def Closure (R : Set (HornRule A)) (X : Set A) : Set A :=
  {a | ∀ Y : Set A, IsClosed R Y → X ⊆ Y → a ∈ Y}

theorem closure_extensive (R : Set (HornRule A)) (X : Set A) :
    X ⊆ Closure R X :=
  fun _ hx _ _ hY => hY hx

theorem closure_least (R : Set (HornRule A)) {X Y : Set A}
    (hY : IsClosed R Y) (hXY : X ⊆ Y) :
    Closure R X ⊆ Y :=
  fun _ ha => ha Y hY hXY

theorem closure_closed (R : Set (HornRule A)) (X : Set A) :
    IsClosed R (Closure R X) := by
  intro r hr hp Y hY hXY
  exact hY r hr (fun a ha => hp ha Y hY hXY)

theorem closure_mono (R : Set (HornRule A)) {X Y : Set A} (h : X ⊆ Y) :
    Closure R X ⊆ Closure R Y :=
  closure_least R (closure_closed R Y) (h.trans (closure_extensive R Y))

theorem closure_idempotent (R : Set (HornRule A)) (X : Set A) :
    Closure R (Closure R X) = Closure R X :=
  Subset.antisymm (closure_least R (closure_closed R X) Subset.rfl)
    (closure_extensive R _)

theorem closure_eq_of_closed (R : Set (HornRule A)) (X : Set A)
    (h : IsClosed R X) : Closure R X = X :=
  Subset.antisymm (closure_least R h Subset.rfl) (closure_extensive R X)

def NatUnion (X : Nat → Set A) : Set A := {a | ∃ n, a ∈ X n}

theorem natUnion_contains (X : Nat → Set A) (n : Nat) :
    X n ⊆ NatUnion X := fun _ h => ⟨n,h⟩

theorem natUnion_le (X : Nat → Set A) (Y : Set A)
    (h : ∀ n, X n ⊆ Y) : NatUnion X ⊆ Y := by
  rintro a ⟨n,ha⟩
  exact h n ha

theorem finite_subset_union_stage (X : Nat → Set A) (hX : Monotone X)
    (F : Finset A) (hF : (↑F : Set A) ⊆ NatUnion X) :
    ∃ n, (↑F : Set A) ⊆ X n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert a F ha ih =>
    obtain ⟨n,hn⟩ := ih (fun b hb => hF (Finset.mem_insert_of_mem hb))
    obtain ⟨m,hm⟩ := hF (Finset.mem_insert_self _ _)
    refine ⟨max m n,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hX (le_max_left _ _) hm
    · exact hX (le_max_right _ _) (hn hb)

theorem directed_natUnion_closed (R : Set (HornRule A)) (X : Nat → Set A)
    (hX : Monotone X) (hc : ∀ n, IsClosed R (X n)) :
    IsClosed R (NatUnion X) := by
  intro r hr hp
  obtain ⟨n,hn⟩ := finite_subset_union_stage X hX r.premises hp
  exact ⟨n,hc n r hr hn⟩

theorem finite_support_merge (R : Set (HornRule A)) (X : Set A)
    (F : Finset A)
    (hF : ∀ a ∈ F, ∃ S : Finset A, (↑S : Set A) ⊆ X ∧
      a ∈ Closure R (↑S : Set A)) :
    ∃ S : Finset A, (↑S : Set A) ⊆ X ∧
      (↑F : Set A) ⊆ Closure R (↑S : Set A) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a F ha ih =>
    obtain ⟨U,hU,hUa⟩ := hF a (Finset.mem_insert_self _ _)
    obtain ⟨V,hV,hFV⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    refine ⟨U∪V,?_,?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hb|hb
      · exact hU hb
      · exact hV hb
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact closure_mono R (fun c hc => Finset.mem_union_left _ hc) hUa
      · exact closure_mono R (fun c hc => Finset.mem_union_right _ hc) (hFV hb)

theorem closure_finite_support (R : Set (HornRule A)) (X : Set A)
    (a : A) :
    a ∈ Closure R X ↔
    ∃ S : Finset A, (↑S : Set A) ⊆ X ∧ a ∈ Closure R (↑S : Set A) := by
  classical
  constructor
  · intro ha
    let Y : Set A := {b | ∃ S : Finset A, (↑S : Set A) ⊆ X ∧
      b ∈ Closure R (↑S : Set A)}
    have hXY : X ⊆ Y := by
      intro b hb
      exact ⟨{b},by simpa using hb,closure_extensive R _ (Finset.mem_singleton_self _)⟩
    have hc : IsClosed R Y := by
      intro r hr hp
      obtain ⟨S,hSX,hSP⟩ := finite_support_merge R X r.premises
        (fun b hb => hp hb)
      exact ⟨S,hSX,closure_closed R _ r hr hSP⟩
    exact ha Y hc hXY
  · rintro ⟨S,hSX,hSa⟩
    exact closure_mono R hSX hSa

structure Doctrine (A : Type u) (Q : Type v) (L : Q → Type w) where
  rules : Set (HornRule A)
  base : Set A
  forbidden : Set (Finset A)
  guard : Q → Finset A
  label : (q : Q) → L q → Finset A

variable {Q : Type v} {L : Q → Type w}

def Admissible (P : Doctrine A Q L) (X : Set A) : Prop :=
  IsClosed P.rules X ∧ P.base ⊆ X ∧
    ∀ F ∈ P.forbidden, ¬ (↑F : Set A) ⊆ X

def Exact (P : Doctrine A Q L) (X : Set A) : Prop :=
  Admissible P X ∧ ∀ q, (↑(P.guard q) : Set A) ⊆ X →
    ∃ l : L q, (↑(P.label q l) : Set A) ⊆ X

def UniqueLabels (P : Doctrine A Q L) : Prop :=
  ∀ X, Admissible P X → ∀ q,
    (↑(P.guard q) : Set A) ⊆ X →
    ∀ l m : L q, (↑(P.label q l) : Set A) ⊆ X →
      (↑(P.label q m) : Set A) ⊆ X → l=m

theorem admissible_down (P : Doctrine A Q L) {X Y : Set A}
    (hY : Admissible P Y) (hXY : X ⊆ Y)
    (hc : IsClosed P.rules X) (hb : P.base ⊆ X) :
    Admissible P X :=
  ⟨hc,hb,fun F hF hFX => hY.2.2 F hF (hFX.trans hXY)⟩

theorem admissible_closed_union (P : Doctrine A Q L) (X : Nat → Set A)
    (hX : Monotone X) (ha : ∀ n, Admissible P (X n)) :
    Admissible P (NatUnion X) := by
  refine ⟨directed_natUnion_closed P.rules X hX (fun n => (ha n).1),
    (ha 0).2.1.trans (natUnion_contains X 0),?_⟩
  intro F hF hfu
  obtain ⟨n,hn⟩ := finite_subset_union_stage X hX F hfu
  exact (ha n).2.2 F hF hn

theorem exact_unique_label (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) (q : Q)
    (hq : (↑(P.guard q) : Set A) ⊆ X) :
    ∃! l : L q, (↑(P.label q l) : Set A) ⊆ X := by
  obtain ⟨l,hl⟩ := hx.2 q hq
  exact ⟨l,hl,fun m hm => hu X hx.1 q hq m l hm hl⟩

def FamilyMeet (F : Set (Set A)) : Set A := {a | ∀ X ∈ F, a ∈ X}

theorem familyMeet_le (F : Set (Set A)) {X : Set A} (hX : X ∈ F) :
    FamilyMeet F ⊆ X := fun _ ha => ha X hX

theorem familyMeet_closed (R : Set (HornRule A)) (F : Set (Set A))
    (h : ∀ X ∈ F, IsClosed R X) : IsClosed R (FamilyMeet F) := by
  intro r hr hp X hX
  exact h X hX r hr (hp.trans (familyMeet_le F hX))

theorem compatible_meet_exact (P : Doctrine A Q L) (hu : UniqueLabels P)
    (F : Set (Set A)) (hn : F.Nonempty)
    (hF : ∀ X ∈ F, Exact P X)
    (U : Set A) (hU : Admissible P U) (hle : ∀ X ∈ F, X ⊆ U) :
    Exact P (FamilyMeet F) := by
  obtain ⟨X0,hX0⟩ := hn
  have hmU : FamilyMeet F ⊆ U := (familyMeet_le F hX0).trans (hle X0 hX0)
  refine ⟨admissible_down P hU hmU
    (familyMeet_closed P.rules F (fun X hX => (hF X hX).1.1))
    (fun a ha X hX => (hF X hX).1.2.1 ha),?_⟩
  intro q hq
  obtain ⟨l,hl⟩ := (hF X0 hX0).2 q (hq.trans (familyMeet_le F hX0))
  refine ⟨l,?_⟩
  intro a ha X hX
  obtain ⟨m,hm⟩ := (hF X hX).2 q (hq.trans (familyMeet_le F hX))
  have he := hu U hU q (hq.trans hmU) l m
    (hl.trans (hle X0 hX0)) (hm.trans (hle X hX))
  exact hm (he ▸ ha)

def Core (P : Doctrine A Q L) (X : Set A) : Set A :=
  FamilyMeet {Y | Exact P Y ∧ Y ⊆ X}

theorem core_subset (P : Doctrine A Q L) {X : Set A} (hx : Exact P X) :
    Core P X ⊆ X :=
  familyMeet_le _ ⟨hx,Subset.rfl⟩

theorem core_least (P : Doctrine A Q L) {X Y : Set A}
    (hy : Exact P Y) (hYX : Y ⊆ X) :
    Core P X ⊆ Y :=
  familyMeet_le _ ⟨hy,hYX⟩

theorem core_exact (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) :
    Exact P (Core P X) :=
  compatible_meet_exact P hu _ ⟨X,hx,Subset.rfl⟩
    (fun Y hY => hY.1) X hx.1 (fun Y hY => hY.2)

theorem core_constant_along (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y) (hXY : X ⊆ Y) :
    Core P X = Core P Y := by
  have hYX : Core P Y ⊆ X := core_least P hx hXY
  apply Subset.antisymm (core_least P (core_exact P hu hy) hYX)
  exact core_least P (core_exact P hu hx) ((core_subset P hx).trans hXY)

def Minimal (P : Doctrine A Q L) (X : Set A) : Prop :=
  Exact P X ∧ ∀ Y, Exact P Y → Y ⊆ X → X ⊆ Y

theorem core_minimal (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) : Minimal P (Core P X) :=
  ⟨core_exact P hu hx,fun Y hy hY => core_least P hy (hY.trans (core_subset P hx))⟩

theorem minimal_eq_core (P : Doctrine A Q L)
    (hu : UniqueLabels P) {X : Set A} (hx : Minimal P X) :
    X = Core P X :=
  Subset.antisymm (hx.2 _ (core_exact P hu hx.1) (core_subset P hx.1)) (core_subset P hx.1)

theorem unique_minimal_below (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) :
    ∃! K : Set A, Minimal P K ∧ K ⊆ X := by
  refine ⟨Core P X,⟨core_minimal P hu hx,core_subset P hx⟩,?_⟩
  intro K hK
  exact (minimal_eq_core P hu hK.1).trans
    (core_constant_along P hu hK.1.1 hx hK.2)

theorem minimal_common_upper_equal (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y U : Set A} (hx : Minimal P X) (hy : Minimal P Y)
    (hU : Exact P U) (hxU : X ⊆ U) (hyU : Y ⊆ U) :
    X=Y := by
  rw [minimal_eq_core P hu hx,minimal_eq_core P hu hy,
    core_constant_along P hu hx.1 hU hxU,core_constant_along P hu hy.1 hU hyU]

def Principal (P : Doctrine A Q L) (X : Set A) : Prop :=
  Exact P X ∧ ∀ Y, Exact P Y → X ⊆ Y

def GlobalMeet (P : Doctrine A Q L) : Set A :=
  FamilyMeet {X | Exact P X}

theorem principal_iff_globalMeet (P : Doctrine A Q L) :
    (∃ X, Principal P X) ↔ Exact P (GlobalMeet P) := by
  constructor
  · rintro ⟨X,hX⟩
    have he : GlobalMeet P = X := by
      exact Subset.antisymm (familyMeet_le _ hX.1) (fun a ha Y hY => hX.2 Y hY ha)
    rw [he]
    exact hX.1
  · intro h
    exact ⟨GlobalMeet P,h,fun Y hY => familyMeet_le _ hY⟩

theorem principal_iff_cores_agree (P : Doctrine A Q L) (hu : UniqueLabels P)
    (hne : ∃ X, Exact P X) :
    (∃ X, Principal P X) ↔
      ∀ X Y, Exact P X → Exact P Y → Core P X=Core P Y := by
  constructor
  · rintro ⟨K,hK⟩ X Y hx hy
    exact (core_constant_along P hu hK.1 hx (hK.2 X hx)).symm.trans
      (core_constant_along P hu hK.1 hy (hK.2 Y hy))
  · intro h
    obtain ⟨X,hX⟩ := hne
    refine ⟨Core P X,core_exact P hu hX,?_⟩
    intro Y hY
    rw [h X Y hX hY]
    exact core_subset P hY


def Forced (P : Doctrine A Q L) (X S : Set A) : Set A :=
  {a | ∃ q, (↑(P.guard q) : Set A) ⊆ S ∧
    ∃ l : L q, (↑(P.label q l) : Set A) ⊆ X ∧
      a ∈ P.label q l}

def ChaseStep (P : Doctrine A Q L) (X S : Set A) : Set A :=
  Closure P.rules (S ∪ Forced P X S)

def Stage (P : Doctrine A Q L) (X : Set A) : Nat → Set A
  | 0 => Closure P.rules P.base
  | n+1 => ChaseStep P X (Stage P X n)

def Chase (P : Doctrine A Q L) (X : Set A) : Set A :=
  NatUnion (Stage P X)

theorem chaseStep_extensive (P : Doctrine A Q L) (X S : Set A) :
    S ⊆ ChaseStep P X S :=
  fun _ h => closure_extensive _ _ (Or.inl h)

theorem forced_subset_upper (P : Doctrine A Q L) (X S : Set A) :
    Forced P X S ⊆ X := by
  rintro a ⟨q,hq,l,hl,ha⟩
  exact hl ha

theorem stage_mono (P : Doctrine A Q L) (X : Set A) :
    Monotone (Stage P X) :=
  monotone_nat_of_le_succ (fun n => chaseStep_extensive P X (Stage P X n))

theorem stage_closed (P : Doctrine A Q L) (X : Set A) (n : Nat) :
    IsClosed P.rules (Stage P X n) := by
  cases n with
  | zero => exact closure_closed _ _
  | succ n => exact closure_closed _ _

theorem base_subset_stage (P : Doctrine A Q L) (X : Set A) (n : Nat) :
    P.base ⊆ Stage P X n :=
  (closure_extensive _ _).trans (stage_mono P X (Nat.zero_le n))

theorem stage_subset_upper (P : Doctrine A Q L) {X : Set A}
    (hx : Admissible P X) (n : Nat) : Stage P X n ⊆ X := by
  induction n with
  | zero => exact closure_least _ hx.1 hx.2.1
  | succ n ih =>
    exact closure_least _ hx.1 (Set.union_subset ih (forced_subset_upper P X _))

theorem chase_subset_upper (P : Doctrine A Q L) {X : Set A}
    (hx : Admissible P X) : Chase P X ⊆ X :=
  natUnion_le _ _ (stage_subset_upper P hx)

theorem chase_closed (P : Doctrine A Q L) (X : Set A) :
    IsClosed P.rules (Chase P X) :=
  directed_natUnion_closed _ _ (stage_mono P X) (stage_closed P X)

theorem chase_exact (P : Doctrine A Q L) {X : Set A}
    (hx : Exact P X) : Exact P (Chase P X) := by
  have hle := chase_subset_upper P hx.1
  refine ⟨admissible_down P hx.1 hle (chase_closed P X)
    ((base_subset_stage P X 0).trans (natUnion_contains _ 0)),?_⟩
  intro q hq
  obtain ⟨n,hn⟩ := finite_subset_union_stage _ (stage_mono P X) (P.guard q) hq
  obtain ⟨l,hl⟩ := hx.2 q (hq.trans hle)
  refine ⟨l,?_⟩
  intro a ha
  exact ⟨n+1,closure_extensive _ _ (Or.inr ⟨q,hn,l,hl,ha⟩)⟩

theorem stages_le_exact_below (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y) (hle : Y ⊆ X)
    (n : Nat) : Stage P X n ⊆ Y := by
  induction n with
  | zero => exact closure_least _ hy.1.1 hy.1.2.1
  | succ n ih =>
    apply closure_least _ hy.1.1
    intro a ha
    rcases ha with ha|ha
    · exact ih ha
    · obtain ⟨q,hq,l,hl,ha⟩ := ha
      obtain ⟨m,hm⟩ := hy.2 q (hq.trans ih)
      have he := hu X hx.1 q (hq.trans (ih.trans hle)) l m hl (hm.trans hle)
      exact hm (he ▸ ha)

theorem chase_le_exact_below (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y) (hle : Y ⊆ X) :
    Chase P X ⊆ Y :=
  natUnion_le _ _ (stages_le_exact_below P hu hx hy hle)

theorem chase_eq_core (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) : Chase P X=Core P X :=
  Subset.antisymm
    (chase_le_exact_below P hu hx (core_exact P hu hx) (core_subset P hx))
    (core_least P (chase_exact P hx) (chase_subset_upper P hx.1))

def Conflict (P : Doctrine A Q L) (X Y : Set A) : Prop :=
  ∃ (n : Nat) (q : Q) (l m : L q), Stage P X n=Stage P Y n ∧
    (↑(P.guard q) : Set A) ⊆ Stage P X n ∧
    (↑(P.label q l) : Set A) ⊆ X ∧
    (↑(P.label q m) : Set A) ⊆ Y ∧ l ≠ m

theorem stages_agree_without_conflict (P : Doctrine A Q L)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y)
    (hn : ¬ Conflict P X Y) (n : Nat) :
    Stage P X n = Stage P Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hforce : Forced P X (Stage P X n)=Forced P Y (Stage P Y n) := by
      apply Subset.antisymm
      · rintro a ⟨q,hq,l,hl,ha⟩
        have hq' : (↑(P.guard q) : Set A) ⊆ Stage P Y n := ih ▸ hq
        obtain ⟨m,hm⟩ := hy.2 q (hq'.trans (stage_subset_upper P hy.1 n))
        have he : l=m := by
          by_contra hne
          exact hn ⟨n,q,l,m,ih,hq,hl,hm,hne⟩
        exact ⟨q,hq',m,hm,he ▸ ha⟩
      · rintro a ⟨q,hq,m,hm,ha⟩
        have hq' : (↑(P.guard q) : Set A) ⊆ Stage P X n := ih.symm ▸ hq
        obtain ⟨l,hl⟩ := hx.2 q (hq'.trans (stage_subset_upper P hx.1 n))
        have he : l=m := by
          by_contra hne
          exact hn ⟨n,q,l,m,ih,hq',hl,hm,hne⟩
        exact ⟨q,hq',l,hl,he.symm ▸ ha⟩
    change Closure P.rules (Stage P X n ∪ Forced P X (Stage P X n)) =
      Closure P.rules (Stage P Y n ∪ Forced P Y (Stage P Y n))
    rw [hforce,ih]

theorem conflict_iff_distinct_cores (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y) :
    Conflict P X Y ↔ Core P X ≠ Core P Y := by
  constructor
  · rintro ⟨n,q,l,m,he,hq,hl,hm,hne⟩ hcore
    have hlC : (↑(P.label q l) : Set A) ⊆ Core P X := by
      rw [←chase_eq_core P hu hx]
      intro a ha
      exact ⟨n+1,closure_extensive _ _ (Or.inr ⟨q,hq,l,hl,ha⟩)⟩
    have hmC : (↑(P.label q m) : Set A) ⊆ Core P Y := by
      rw [←chase_eq_core P hu hy]
      intro a ha
      exact ⟨n+1,closure_extensive _ _ (Or.inr ⟨q,he ▸ hq,m,hm,ha⟩)⟩
    have hgC : (↑(P.guard q) : Set A) ⊆ Core P X := by
      rw [←chase_eq_core P hu hx]
      exact hq.trans (natUnion_contains _ _)
    exact hne (hu (Core P X) (core_exact P hu hx).1 q hgC l m hlC (hcore.symm ▸ hmC))
  · intro h
    by_contra hn
    apply h
    rw [←chase_eq_core P hu hx,←chase_eq_core P hu hy]
    change NatUnion (Stage P X)=NatUnion (Stage P Y)
    rw [show Stage P X=Stage P Y from funext (stages_agree_without_conflict P hx hy hn)]

theorem nonprincipal_has_conflict (P : Doctrine A Q L)
    (hu : UniqueLabels P) (hne : ∃ X, Exact P X)
    (hn : ¬ ∃ X, Principal P X) :
    ∃ X Y, Exact P X ∧ Exact P Y ∧ Conflict P X Y := by
  by_contra h
  apply hn
  apply (principal_iff_cores_agree P hu hne).mpr
  intro X Y hx hy
  by_contra hne'
  exact h ⟨X,Y,hx,hy,(conflict_iff_distinct_cores P hu hx hy).mpr hne'⟩

inductive Derives (P : Doctrine A Q L) (X : Set A) : A → Prop
  | base {a} : a ∈ P.base → Derives P X a
  | horn (r : HornRule A) : r ∈ P.rules →
      (∀ a ∈ r.premises, Derives P X a) → Derives P X r.conclusion
  | chosen (q : Q) (l : L q) :
      (↑(P.label q l) : Set A) ⊆ X →
      (∀ a ∈ P.guard q, Derives P X a) →
      ∀ a ∈ P.label q l, Derives P X a

def TraceSet (P : Doctrine A Q L) (X : Set A) : Set A :=
  {a | Derives P X a}

theorem trace_subset_upper (P : Doctrine A Q L) {X : Set A}
    (hx : Admissible P X) : TraceSet P X ⊆ X := by
  intro a ha
  induction ha with
  | base h => exact hx.2.1 h
  | horn r hr _ ih => exact hx.1 r hr (fun a ha => ih a ha)
  | chosen q l hl _ a ha _ => exact hl ha

theorem trace_exact (P : Doctrine A Q L) {X : Set A} (hx : Exact P X) :
    Exact P (TraceSet P X) := by
  have hle := trace_subset_upper P hx.1
  refine ⟨admissible_down P hx.1 hle
    (fun r hr hp => Derives.horn r hr hp)
    (fun a ha => Derives.base ha),?_⟩
  intro q hq
  obtain ⟨l,hl⟩ := hx.2 q (hq.trans hle)
  exact ⟨l,fun a ha => Derives.chosen q l hl hq a ha⟩

theorem trace_le_exact_below (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y) (hle : Y ⊆ X) :
    TraceSet P X ⊆ Y := by
  intro a ha
  induction ha with
  | base h => exact hy.1.2.1 h
  | horn r hr _ ih => exact hy.1.1 r hr (fun a ha => ih a ha)
  | chosen q l hl hguard a ha ih =>
    obtain ⟨m,hm⟩ := hy.2 q (fun a ha => ih a ha)
    have he := hu X hx.1 q (fun a ha => hle (ih a ha)) l m hl (hm.trans hle)
    exact hm (he ▸ ha)

theorem trace_eq_core (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) : TraceSet P X=Core P X :=
  Subset.antisymm
    (trace_le_exact_below P hu hx (core_exact P hu hx) (core_subset P hx))
    (core_least P (trace_exact P hx) (trace_subset_upper P hx.1))

theorem finite_replay_merge (X : Set A) (D : Set A → A → Prop)
    (S : Finset A)
    (h : ∀ a ∈ S, ∃ F : Finset A, (↑F : Set A) ⊆ X ∧
      ∀ Y, (↑F : Set A) ⊆ Y → D Y a) :
    ∃ F : Finset A, (↑F : Set A) ⊆ X ∧
      ∀ Y, (↑F : Set A) ⊆ Y → ∀ a∈S, D Y a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a S ha ih =>
    obtain ⟨U,hU,hUa⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨V,hV,hVS⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨U∪V,?_,?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hb|hb
      · exact hU hb
      · exact hV hb
    · intro Y hY b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hUa Y (fun c hc => hY (Finset.mem_union_left _ hc))
      · exact hVS Y (fun c hc => hY (Finset.mem_union_right _ hc)) b hb

theorem trace_finite_dependencies (P : Doctrine A Q L) (X : Set A)
    {a : A} (ha : Derives P X a) :
    ∃ F : Finset A, (↑F : Set A) ⊆ X ∧
      ∀ Y, (↑F : Set A) ⊆ Y → Derives P Y a := by
  classical
  induction ha with
  | base h => exact ⟨∅,by simp,fun _ _ => Derives.base h⟩
  | horn r hr _ ih =>
    obtain ⟨F,hF,hD⟩ := finite_replay_merge X (Derives P) r.premises ih
    exact ⟨F,hF,fun Y hY => Derives.horn r hr (hD Y hY)⟩
  | chosen q l hl _ a ha ih =>
    obtain ⟨F,hF,hD⟩ := finite_replay_merge X (Derives P) (P.guard q) ih
    refine ⟨F ∪ P.label q l,?_,?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hb|hb
      · exact hF hb
      · exact hl hb
    · intro Y hY
      exact Derives.chosen q l (fun b hb => hY (Finset.mem_union_right _ hb))
        (hD Y (fun b hb => hY (Finset.mem_union_left _ hb))) a ha

theorem finite_core_replay (P : Doctrine A Q L) (hu : UniqueLabels P)
    {X : Set A} (hx : Exact P X) (S : Finset A)
    (hS : (↑S : Set A) ⊆ Core P X) :
    ∃ F : Finset A, (↑F : Set A) ⊆ X ∧
      ∀ Y, Exact P Y → (↑F : Set A) ⊆ Y →
        (↑S : Set A) ⊆ Core P Y := by
  have hD : ∀ a∈S,Derives P X a := by
    intro a ha
    have h : a ∈ Core P X := hS ha
    rw [←trace_eq_core P hu hx] at h
    exact h
  obtain ⟨F,hF,hrep⟩ := finite_replay_merge X (Derives P) S
    (fun a ha => trace_finite_dependencies P X (hD a ha))
  refine ⟨F,hF,fun Y hy hFY a ha => ?_⟩
  rw [←trace_eq_core P hu hy]
  exact hrep Y hFY a ha


def SkipOK (P : Doctrine A Q L) (q : Q) (S : Set A) : Prop :=
  (¬ (↑(P.guard q) : Set A) ⊆ S) ∨
    ∃ l : L q, (↑(P.label q l) : Set A) ⊆ S

def Step (P : Doctrine A Q L) (q : Q) (S T : Set A) : Prop :=
  (T=S ∧ SkipOK P q S) ∨
    ∃ l : L q, (↑(P.guard q) : Set A) ⊆ S ∧
      (¬ ∃ m : L q, (↑(P.label q m) : Set A) ⊆ S) ∧
      T=Closure P.rules (S ∪ ↑(P.label q l))

theorem step_extensive (P : Doctrine A Q L) {q : Q} {S T : Set A}
    (h : Step P q S T) : S ⊆ T := by
  rcases h with ⟨rfl,_⟩|⟨l,_,_,rfl⟩
  · exact Subset.rfl
  · exact (Set.subset_union_left : S ⊆ S ∪ ↑(P.label q l)).trans (closure_extensive _ _)

theorem step_acts_on_active (P : Doctrine A Q L) {q : Q} {S T : Set A}
    (h : Step P q S T) (hq : (↑(P.guard q) : Set A) ⊆ S) :
    ∃ l : L q, (↑(P.label q l) : Set A) ⊆ T := by
  rcases h with ⟨rfl,hskip⟩|⟨l,_,_,rfl⟩
  · rcases hskip with hn|hyes
    · exact False.elim (hn hq)
    · exact hyes
  · exact ⟨l,Set.subset_union_right.trans (closure_extensive _ _)⟩

theorem step_skip_forced (P : Doctrine A Q L) {q : Q} {S T : Set A}
    (h : Step P q S T) (hs : SkipOK P q S) : T=S := by
  rcases h with ⟨he,_⟩|⟨l,hq,hn,he⟩
  · exact he
  · rcases hs with hskip|hskip
    · exact False.elim (hskip hq)
    · exact False.elim (hn hskip)

theorem step_unique_under_upper (P : Doctrine A Q L)
    (hu : UniqueLabels P) {q : Q} {S T V X : Set A}
    (hX : Admissible P X) (hT : Step P q S T)
    (hV : Step P q S V) (hleT : T ⊆ X) (hleV : V ⊆ X) :
    T=V := by
  by_cases hskip : SkipOK P q S
  · exact (step_skip_forced P hT hskip).trans (step_skip_forced P hV hskip).symm
  · rcases hT with ⟨_,hs⟩|⟨l,hq,hn,heT⟩
    · exact False.elim (hskip hs)
    · rcases hV with ⟨_,hs⟩|⟨m,_,_,heV⟩
      · exact False.elim (hskip hs)
      · have hl : (↑(P.label q l) : Set A) ⊆ X := by
          rw [heT] at hleT
          exact Set.subset_union_right.trans ((closure_extensive _ _).trans hleT)
        have hm : (↑(P.label q m) : Set A) ⊆ X := by
          rw [heV] at hleV
          exact Set.subset_union_right.trans ((closure_extensive _ _).trans hleV)
        have hSX : S ⊆ X := by
          rw [heT] at hleT
          exact Set.subset_union_left.trans ((closure_extensive _ _).trans hleT)
        have he := hu X hX q (hq.trans hSX) l m hl hm
        rw [heT,heV,he]

theorem step_exists_under_exact (P : Doctrine A Q L) {q : Q} {S X : Set A}
    (hx : Exact P X) (hs : Admissible P S) (hle : S ⊆ X) :
    ∃ T, Admissible P T ∧ T ⊆ X ∧ Step P q S T := by
  classical
  by_cases hskip : SkipOK P q S
  · exact ⟨S,hs,hle,Or.inl ⟨rfl,hskip⟩⟩
  · have hq : (↑(P.guard q) : Set A) ⊆ S := by
      by_contra hn
      exact hskip (Or.inl hn)
    have hn : ¬ ∃ m : L q, (↑(P.label q m) : Set A) ⊆ S :=
      fun h => hskip (Or.inr h)
    obtain ⟨l,hl⟩ := hx.2 q (hq.trans hle)
    let T := Closure P.rules (S ∪ ↑(P.label q l))
    have hT : T ⊆ X := closure_least _ hx.1.1 (Set.union_subset hle hl)
    refine ⟨T,admissible_down P hx.1 hT (closure_closed _ _)
      (hs.2.1.trans (Set.subset_union_left.trans (closure_extensive _ _))),
      hT,Or.inr ⟨l,hq,hn,rfl⟩⟩

def Fair (q : Nat → Q) : Prop := ∀ j n, ∃ m ≥ n, q m=j

def LegalRun (P : Doctrine A Q L) (q : Nat → Q) (S : Nat → Set A) : Prop :=
  S 0=Closure P.rules P.base ∧
    (∀ n, Admissible P (S n)) ∧
    ∀ n, Step P (q n) (S n) (S (n+1))

theorem run_mono (P : Doctrine A Q L) {q : Nat → Q} {S : Nat → Set A}
    (h : LegalRun P q S) : Monotone S :=
  monotone_nat_of_le_succ (fun n => step_extensive P (h.2.2 n))

theorem run_admissible (P : Doctrine A Q L) {q : Nat → Q} {S : Nat → Set A}
    (h : LegalRun P q S) : Admissible P (NatUnion S) :=
  admissible_closed_union P S (run_mono P h) h.2.1

theorem fair_run_exact (P : Doctrine A Q L) {q : Nat → Q} {S : Nat → Set A}
    (hf : Fair q) (h : LegalRun P q S) : Exact P (NatUnion S) := by
  refine ⟨run_admissible P h,?_⟩
  intro j hj
  obtain ⟨n,hn⟩ := finite_subset_union_stage S (run_mono P h) (P.guard j) hj
  obtain ⟨m,hm,he⟩ := hf j n
  have hguard : (↑(P.guard (q m)) : Set A) ⊆ S m :=
    he.symm ▸ (hn.trans (run_mono P h hm))
  obtain ⟨l,hl⟩ := step_acts_on_active P (h.2.2 m) hguard
  subst j
  exact ⟨l,hl.trans (natUnion_contains S (m+1))⟩

theorem fair_run_minimal (P : Doctrine A Q L) (hu : UniqueLabels P)
    {q : Nat → Q} {S : Nat → Set A}
    (hf : Fair q) (h : LegalRun P q S) :
    Minimal P (NatUnion S) := by
  have hx := fair_run_exact P hf h
  refine ⟨hx,?_⟩
  intro Y hy hle
  apply natUnion_le S Y
  intro n
  induction n with
  | zero =>
    rw [h.1]
    exact closure_least _ hy.1.1 hy.1.2.1
  | succ n ih =>
    rcases h.2.2 n with ⟨he,_⟩|⟨l,hq,hn,he⟩
    · rw [he]; exact ih
    · rw [he]
      obtain ⟨m,hm⟩ := hy.2 (q n) (hq.trans ih)
      have hl : (↑(P.label (q n) l) : Set A) ⊆ NatUnion S := by
        have hN := natUnion_contains S (n+1)
        rw [he] at hN
        exact Set.subset_union_right.trans ((closure_extensive _ _).trans hN)
      have he' := hu (NatUnion S) hx.1 (q n)
        (hq.trans (natUnion_contains S n)) l m hl (hm.trans hle)
      exact closure_least _ hy.1.1 (Set.union_subset ih (he'.symm ▸ hm))

noncomputable def guidedStates (P : Doctrine A Q L) (q : Nat → Q)
    (X : Set A) (hx : Exact P X) :
    Nat → { S : Set A // Admissible P S ∧ S ⊆ X }
  | 0 =>
    let hle := closure_least P.rules hx.1.1 hx.1.2.1
    ⟨Closure P.rules P.base,
      admissible_down P hx.1 hle (closure_closed _ _) (closure_extensive _ _),hle⟩
  | n+1 =>
    let prev := guidedStates P q X hx n
    let h := step_exists_under_exact P (q:=q n) hx prev.property.1 prev.property.2
    ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩

def Guide (P : Doctrine A Q L) (q : Nat → Q) (X : Set A)
    (hx : Exact P X) : Nat → Set A :=
  fun n => (guidedStates P q X hx n).val

theorem guide_below (P : Doctrine A Q L) (q : Nat → Q) (X : Set A)
    (hx : Exact P X) (n : Nat) : Guide P q X hx n ⊆ X :=
  (guidedStates P q X hx n).property.2

theorem guide_legal (P : Doctrine A Q L) (q : Nat → Q)
    (X : Set A) (hx : Exact P X) : LegalRun P q (Guide P q X hx) := by
  refine ⟨rfl,fun n => (guidedStates P q X hx n).property.1,?_⟩
  intro n
  exact (Classical.choose_spec (step_exists_under_exact P (q:=q n)
    hx (guidedStates P q X hx n).property.1
       (guidedStates P q X hx n).property.2)).2.2

theorem guide_union_eq_core (P : Doctrine A Q L) (hu : UniqueLabels P)
    (q : Nat → Q) (hf : Fair q) (X : Set A) (hx : Exact P X) :
    NatUnion (Guide P q X hx)=Core P X := by
  obtain ⟨K,hK,huniq⟩ := unique_minimal_below P hu hx
  have hm := fair_run_minimal P hu hf (guide_legal P q X hx)
  have hl := natUnion_le _ _ (guide_below P q X hx)
  have he := huniq _ ⟨hm,hl⟩
  have hc := huniq _ ⟨core_minimal P hu hx,core_subset P hx⟩
  exact he.trans hc.symm

theorem runs_unique_under_upper (P : Doctrine A Q L) (hu : UniqueLabels P)
    {q : Nat → Q} {S T : Nat → Set A} {X : Set A}
    (hX : Admissible P X) (hs : LegalRun P q S) (ht : LegalRun P q T)
    (hleS : ∀ n, S n ⊆ X) (hleT : ∀ n, T n ⊆ X) :
    S=T := by
  funext n
  induction n with
  | zero => rw [hs.1,ht.1]
  | succ n ih =>
    exact step_unique_under_upper P hu hX
      (hs.2.2 n) (ih.symm ▸ ht.2.2 n) (hleS _) (hleT _)

theorem fair_runs_eq_iff_union_eq (P : Doctrine A Q L) (hu : UniqueLabels P)
    {q : Nat → Q} {S T : Nat → Set A}
    (hs : LegalRun P q S) (ht : LegalRun P q T) :
    S=T ↔ NatUnion S=NatUnion T := by
  constructor
  · intro h; rw [h]
  · intro h
    exact runs_unique_under_upper P hu (run_admissible P hs) hs ht
      (natUnion_contains S) (fun n => h.symm ▸ natUnion_contains T n)

theorem finite_prefix_replay (P : Doctrine A Q L) (hu : UniqueLabels P)
    {q : Nat → Q} {S : Nat → Set A} (hs : LegalRun P q S) (N : Nat) :
    ∃ F : Finset A, (↑F : Set A) ⊆ NatUnion S ∧
      ∀ X, Admissible P X → (↑F : Set A) ⊆ X →
        ∀ T : Nat → Set A, LegalRun P q T → (∀ n, T n ⊆ X) →
          ∀ n ≤ N, T n=S n := by
  classical
  induction N with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro X hX hFX T ht hle n hn
    have h0 : n=0 := by omega
    rw [h0,ht.1,hs.1]
  | succ N ih =>
    obtain ⟨F,hF,hrep⟩ := ih
    rcases hs.2.2 N with ⟨he,hsSkip⟩|⟨l,hq,hn,he⟩
    · refine ⟨F,hF,?_⟩
      intro X hX hFX T ht hle n hN
      by_cases hlt : n ≤ N
      · exact hrep X hX hFX T ht hle n hlt
      · have hn' : n=N+1 := by omega
        have heN := hrep X hX hFX T ht hle N (le_refl _)
        rw [hn',he,←heN]
        exact step_skip_forced P (ht.2.2 N) (heN.symm ▸ hsSkip)
    · refine ⟨F ∪ P.label (q N) l,?_,?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with ha|ha
        · exact hF ha
        · apply natUnion_contains S (N+1)
          rw [he]
          exact closure_extensive _ _ (Or.inr ha)
      · intro X hX hFX T ht hle n hN
        have hF' : (↑F : Set A) ⊆ X := fun a ha => hFX (Finset.mem_union_left _ ha)
        by_cases hlt : n ≤ N
        · exact hrep X hX hF' T ht hle n hlt
        · have hn' : n=N+1 := by omega
          have heN := hrep X hX hF' T ht hle N (le_refl _)
          have hSX : S (N+1) ⊆ X := by
            rw [he,←heN]
            exact closure_least _ hX.1
              (Set.union_subset (hle N) (fun a ha => hFX (Finset.mem_union_right _ ha)))
          rw [hn']
          exact step_unique_under_upper P hu hX
            (ht.2.2 N) (heN.symm ▸ hs.2.2 N) (hle _) hSX


theorem distinct_cores_finite_cylinders (P : Doctrine A Q L)
    (hu : UniqueLabels P) (q : Nat → Q) (hf : Fair q)
    {X Y : Set A} (hx : Exact P X) (hy : Exact P Y)
    (hne : Core P X ≠ Core P Y) :
    ∃ F G : Finset A, (↑F : Set A) ⊆ X ∧ (↑G : Set A) ⊆ Y ∧
      ∀ X' Y', Exact P X' → Exact P Y' →
        (↑F : Set A) ⊆ X' → (↑G : Set A) ⊆ Y' →
        Core P X' ≠ Core P Y' := by
  have hr : Guide P q X hx ≠ Guide P q Y hy := by
    intro he
    apply hne
    rw [←guide_union_eq_core P hu q hf X hx,
      ←guide_union_eq_core P hu q hf Y hy,he]
  obtain ⟨n,hn⟩ : ∃ n, Guide P q X hx n ≠ Guide P q Y hy n := by
    by_contra h
    push_neg at h
    exact hr (funext h)
  obtain ⟨F,hF,hFrep⟩ := finite_prefix_replay P hu (guide_legal P q X hx) n
  obtain ⟨G,hG,hGrep⟩ := finite_prefix_replay P hu (guide_legal P q Y hy) n
  refine ⟨F,G,hF.trans (natUnion_le _ _ (guide_below P q X hx)),
    hG.trans (natUnion_le _ _ (guide_below P q Y hy)),?_⟩
  intro X' Y' hx' hy' hFX hGY he
  have he' : NatUnion (Guide P q X' hx') = NatUnion (Guide P q Y' hy') := by
    rw [guide_union_eq_core P hu q hf X' hx',guide_union_eq_core P hu q hf Y' hy',he]
  have hr' := (fair_runs_eq_iff_union_eq P hu (guide_legal P q X' hx')
    (guide_legal P q Y' hy')).mpr he'
  have hxrep := hFrep X' hx'.1 hFX _ (guide_legal P q X' hx')
    (guide_below P q X' hx') n (le_refl _)
  have hyrep := hGrep Y' hy'.1 hGY _ (guide_legal P q Y' hy')
    (guide_below P q Y' hy') n (le_refl _)
  exact hn (hxrep.symm.trans ((congrFun hr' n).trans hyrep))

section ModelBridge
variable {M : Type*} {H : M → M → Type*}

structure Realization (P : Doctrine A Q L) (M : Type*) (H : M → M → Type*) where
  facts : M → Set A
  exactFacts : ∀ m, Exact P (facts m)
  modelOf : {X : Set A // Exact P X} → M
  facts_model : ∀ X, facts (modelOf X) = X.val
  arrow_sound : ∀ {m n}, H m n → facts m ⊆ facts n
  arrow_supply : ∀ (X : {X : Set A // Exact P X}) (n : M),
    X.val ⊆ facts n → H (modelOf X) n
  arrow_unique : ∀ (X : {X : Set A // Exact P X}) (n : M),
    Subsingleton (H (modelOf X) n)

def MinimalFamily (P : Doctrine A Q L) := {X : Set A // Minimal P X}

def CoreModel (P : Doctrine A Q L) (R : Realization P M H)
    (K : MinimalFamily P) : M :=
  R.modelOf ⟨K.val,K.property.1⟩

theorem actual_core_arrow_iff (P : Doctrine A Q L) (R : Realization P M H)
    (K : MinimalFamily P) (m : M) :
    Nonempty (H (CoreModel P R K) m) ↔ K.val ⊆ R.facts m := by
  constructor
  · rintro ⟨h⟩
    have he := R.arrow_sound h
    change R.facts (R.modelOf ⟨K.val,K.property.1⟩) ⊆ R.facts m at he
    rwa [R.facts_model] at he
  · intro h
    exact ⟨R.arrow_supply ⟨K.val,K.property.1⟩ m h⟩

theorem actual_multiinitial_index (P : Doctrine A Q L) (hu : UniqueLabels P)
    (R : Realization P M H) (m : M) :
    ∃! K : MinimalFamily P, Nonempty (H (CoreModel P R K) m) := by
  let K : MinimalFamily P := ⟨Core P (R.facts m),core_minimal P hu (R.exactFacts m)⟩
  refine ⟨K,(actual_core_arrow_iff P R K m).mpr (core_subset P (R.exactFacts m)),?_⟩
  intro V hV
  apply Subtype.ext
  exact (minimal_eq_core P hu V.property).trans
    (core_constant_along P hu V.property.1 (R.exactFacts m)
      ((actual_core_arrow_iff P R V m).mp hV))

theorem actual_core_arrow_unique (P : Doctrine A Q L) (R : Realization P M H)
    (K : MinimalFamily P) (m : M)
    (f g : H (CoreModel P R K) m) : f=g :=
  (R.arrow_unique ⟨K.val,K.property.1⟩ m).elim f g

theorem actual_arrows_preserve_branch (P : Doctrine A Q L) (hu : UniqueLabels P)
    (R : Realization P M H) {m n : M} (f : H m n) :
    Core P (R.facts m)=Core P (R.facts n) :=
  core_constant_along P hu (R.exactFacts m) (R.exactFacts n) (R.arrow_sound f)

theorem principal_actual_model (P : Doctrine A Q L) (R : Realization P M H)
    {K : Set A} (hK : Principal P K) :
    ∀ m, Nonempty (H (R.modelOf ⟨K,hK.1⟩) m) :=
  fun m => ⟨R.arrow_supply ⟨K,hK.1⟩ m (hK.2 _ (R.exactFacts m))⟩

end ModelBridge

section TermQuotients
variable {T : Type*}

def SetoidLE (R S : Setoid T) : Prop := ∀ a b, R.r a b → S.r a b

def QuotientArrow (R S : Setoid T) (h : SetoidLE R S) :
    Quotient R → Quotient S :=
  Quotient.lift (fun t => Quotient.mk S t) (fun a b he => Quotient.sound (h a b he))

theorem quotientArrow_mk (R S : Setoid T) (h : SetoidLE R S) (t : T) :
    QuotientArrow R S h (Quotient.mk R t)=Quotient.mk S t := rfl

theorem quotient_morphism_iff (R S : Setoid T) :
    (∃ f : Quotient R → Quotient S,
      ∀ t, f (Quotient.mk R t)=Quotient.mk S t) ↔ SetoidLE R S := by
  constructor
  · rintro ⟨f,h⟩ a b he
    apply Quotient.exact
    have hf := congrArg f (Quotient.sound he)
    rw [h a,h b] at hf
    exact hf
  · intro h
    exact ⟨QuotientArrow R S h,quotientArrow_mk R S h⟩

theorem quotient_morphism_unique (R S : Setoid T) (f g : Quotient R → Quotient S)
    (hf : ∀ t, f (Quotient.mk R t)=Quotient.mk S t)
    (hg : ∀ t, g (Quotient.mk R t)=Quotient.mk S t) : f=g := by
  funext x
  induction x using Quotient.inductionOn with
  | _ t => rw [hf,hg]

theorem protected_labels_distinct (R : Setoid T) {J : Type*}
    (c : J → T) (h : ∀ l m, R.r (c l) (c m) → l=m)
    (a : T) (l m : J) (hl : R.r a (c l)) (hm : R.r a (c m)) :
    l=m :=
  h l m (R.trans (R.symm hl) hm)

end TermQuotients

section MinimalObstruction

def MinimalBy (E : Set A → Prop) (K : Set A) : Prop :=
  E K ∧ ∀ X, E X → X ⊆ K → K ⊆ X

def MultiFamily (E : Set A → Prop) (F : Set (Set A)) : Prop :=
  (∀ K∈F,E K) ∧ ∀ X, E X → ∃! K : Set A, K∈F ∧ K⊆X

theorem common_upper_minima_obstruct_multi (E : Set A → Prop)
    {X Y U : Set A} (hx : MinimalBy E X) (hy : MinimalBy E Y)
    (hne : X ≠ Y) (hU : E U) (hxU : X⊆U) (hyU : Y⊆U) :
    ¬ ∃ F : Set (Set A), MultiFamily E F := by
  rintro ⟨F,hF⟩
  obtain ⟨X',hX',_⟩ := hF.2 X hx.1
  obtain ⟨Y',hY',_⟩ := hF.2 Y hy.1
  have hXe : X'=X := Subset.antisymm hX'.2 (hx.2 _ (hF.1 _ hX'.1) hX'.2)
  have hYe : Y'=Y := Subset.antisymm hY'.2 (hy.2 _ (hF.1 _ hY'.1) hY'.2)
  obtain ⟨K,hK,huniq⟩ := hF.2 U hU
  have hXk := huniq X' ⟨hX'.1,hX'.2.trans hxU⟩
  have hYk := huniq Y' ⟨hY'.1,hY'.2.trans hyU⟩
  exact hne (hXe.symm.trans (hXk.trans (hYk.symm.trans hYe)))

def Ambiguous (X : Set Bool) : Prop := true∈X ∨ false∈X

theorem ambiguous_true_minimal : MinimalBy Ambiguous ({true} : Set Bool) := by
  refine ⟨Or.inl rfl,?_⟩
  intro Y hY hle a ha
  have he : a=true := ha
  subst a
  rcases hY with h|h
  · exact h
  · have hb : false = true := hle h
    contradiction

theorem ambiguous_false_minimal : MinimalBy Ambiguous ({false} : Set Bool) := by
  refine ⟨Or.inr rfl,?_⟩
  intro Y hY hle a ha
  have he : a=false := ha
  subst a
  rcases hY with h|h
  · have hb : true=false := hle h
    contradiction
  · exact h

theorem ambiguous_no_multi : ¬ ∃ F : Set (Set Bool), MultiFamily Ambiguous F := by
  have hne : ({true} : Set Bool) ≠ {false} := by
    intro he
    have h : true∈({false} : Set Bool) := he ▸ (by simp : true∈({true} : Set Bool))
    simp at h
  exact common_upper_minima_obstruct_multi Ambiguous ambiguous_true_minimal
    ambiguous_false_minimal hne (Or.inl (Set.mem_univ _))
    (Set.subset_univ _) (Set.subset_univ _)

end MinimalObstruction


section BranchTransport
variable {B C : Type*} {Qb Qc : Type*}
variable {Lb : Qb → Type*} {Lc : Qc → Type*}

def ExactReduct (P : Doctrine A Q L) (V : Doctrine B Qb Lb) (f : A → B) : Prop :=
  ∀ X : Set B, Exact V X → Exact P (f ⁻¹' X)

theorem reduct_core_branch (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (hu : UniqueLabels P) (hv : UniqueLabels V) (f : A → B)
    (hr : ExactReduct P V f) {X : Set B} (hx : Exact V X) :
    Core P (f ⁻¹' Core V X)=Core P (f ⁻¹' X) :=
  core_constant_along P hu (hr _ (core_exact V hv hx)) (hr _ hx)
    (Set.preimage_mono (core_subset V hx))

theorem reduct_core_fact_inclusion (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (hu : UniqueLabels P) (hv : UniqueLabels V) (f : A → B)
    (hr : ExactReduct P V f) {X : Set B} (hx : Exact V X) :
    Core P (f ⁻¹' X) ⊆ f ⁻¹' Core V X := by
  rw [←reduct_core_branch P V hu hv f hr hx]
  exact core_subset P (hr _ (core_exact V hv hx))

def MapCore (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (hu : UniqueLabels P) (f : A → B) (hr : ExactReduct P V f)
    (K : MinimalFamily V) : MinimalFamily P :=
  ⟨Core P (f ⁻¹' K.val),core_minimal P hu (hr _ K.property.1)⟩

theorem mapCore_actual_branch (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (hu : UniqueLabels P) (hv : UniqueLabels V) (f : A → B)
    (hr : ExactReduct P V f) {X : Set B} (hx : Exact V X) :
    (MapCore P V hu f hr ⟨Core V X,core_minimal V hv hx⟩).val =
      Core P (f ⁻¹' X) :=
  reduct_core_branch P V hu hv f hr hx

theorem exactReduct_comp (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (W : Doctrine C Qc Lc) (f : A → B) (g : B → C)
    (hf : ExactReduct P V f) (hg : ExactReduct V W g) :
    ExactReduct P W (g ∘ f) :=
  fun X hx => hf _ (hg _ hx)

theorem mapCore_comp (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (W : Doctrine C Qc Lc) (hu : UniqueLabels P) (hv : UniqueLabels V)
    (f : A → B) (g : B → C) (hf : ExactReduct P V f)
    (hg : ExactReduct V W g) (K : MinimalFamily W) :
    MapCore P V hu f hf (MapCore V W hv g hg K) =
      MapCore P W hu (g ∘ f) (exactReduct_comp P V W f g hf hg) K := by
  apply Subtype.ext
  change Core P (f ⁻¹' Core V (g ⁻¹' K.val)) =
    Core P (f ⁻¹' (g ⁻¹' K.val))
  exact reduct_core_branch P V hu hv f hf (hg _ K.property.1)

theorem mapCore_identity (P : Doctrine A Q L) (hu : UniqueLabels P)
    (K : MinimalFamily P) :
    MapCore P P hu id (fun X hx => hx) K=K := by
  apply Subtype.ext
  exact (minimal_eq_core P hu K.property).symm

theorem finite_reduct_core_replay (P : Doctrine A Q L) (V : Doctrine B Qb Lb)
    (hu : UniqueLabels P) (f : A → B) (hr : ExactReduct P V f)
    {X : Set B} (hx : Exact V X) (S : Finset A)
    (hS : (↑S : Set A) ⊆ Core P (f ⁻¹' X)) :
    ∃ F : Finset B, (↑F : Set B) ⊆ X ∧
      ∀ Y, Exact V Y → (↑F : Set B) ⊆ Y →
        (↑S : Set A) ⊆ Core P (f ⁻¹' Y) := by
  classical
  obtain ⟨G,hG,hrep⟩ := finite_core_replay P hu (hr _ hx) S hS
  refine ⟨G.image f,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact hG ha
  · intro Y hy hF
    apply hrep _ (hr _ hy)
    intro a ha
    exact hF (Finset.mem_image_of_mem f ha)

theorem source_principal_of_surjective_reduct (P : Doctrine A Q L)
    (V : Doctrine B Qb Lb) (hu : UniqueLabels P) (hv : UniqueLabels V)
    (f : A → B) (hr : ExactReduct P V f)
    (hs : ∀ Y, Exact P Y → ∃ X, Exact V X ∧ f ⁻¹' X=Y)
    (hp : ∃ X, Principal V X) :
    ∃ Y, Principal P Y := by
  obtain ⟨K,hK⟩ := hp
  have hn : ∃ Y, Exact P Y := ⟨f ⁻¹' K,hr _ hK.1⟩
  apply (principal_iff_cores_agree P hu hn).mpr
  intro S T hs' ht'
  obtain ⟨X,hX,rfl⟩ := hs S hs'
  obtain ⟨Y,hY,rfl⟩ := hs T ht'
  have he : Core V X=Core V Y :=
    (core_constant_along V hv hK.1 hX (hK.2 X hX)).symm.trans
      (core_constant_along V hv hK.1 hY (hK.2 Y hY))
  rw [←reduct_core_branch P V hu hv f hr hX,
    ←reduct_core_branch P V hu hv f hr hY,he]

end BranchTransport

end ProtectedCompletion
