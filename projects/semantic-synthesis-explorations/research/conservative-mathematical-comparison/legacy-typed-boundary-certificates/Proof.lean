import Mathlib

namespace TypedBoundaryCertificates
open Set
universe u v w z
variable {X : Type u} {I : Type v} {Y : I → Type w}

/-- The existential profile; no identities of witnesses are identified here. -/
def feasible (K : X → (∀ i, Y i) → Prop) (P : ∀ i, Set (Y i)) : Set X :=
  {x | ∃ y, K x y ∧ ∀ i, y i ∈ P i}

/-- Universal exclusion by native child regions across a genuine typed bridge. -/
def forbid (K : X → (∀ i, Y i) → Prop) (U : ∀ i, Set (Y i)) : Set X :=
  {x | ∀ y, K x y → ∃ i, y i ∈ U i}

theorem forbid_mono (K : X → (∀ i, Y i) → Prop)
    {U V : ∀ i, Set (Y i)} (h : ∀ i, U i ⊆ V i) :
    forbid K U ⊆ forbid K V := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := hx y hy
  exact ⟨i, h i hi⟩

theorem feasible_mono (K : X → (∀ i, Y i) → Prop)
    {P Q : ∀ i, Set (Y i)} (h : ∀ i, P i ⊆ Q i) :
    feasible K P ⊆ feasible K Q := by
  rintro x ⟨y, hy, hp⟩
  exact ⟨y, hy, fun i => h i (hp i)⟩

theorem not_feasible_iff (K : X → (∀ i, Y i) → Prop)
    (P : ∀ i, Set (Y i)) (x : X) :
    x ∉ feasible K P ↔ x ∈ forbid K (fun i => (P i)ᶜ) := by
  classical
  constructor
  · intro h y hy
    by_contra hn
    apply h
    refine ⟨y, hy, fun i => ?_⟩
    by_contra hi
    exact hn ⟨i, hi⟩
  · rintro h ⟨y, hy, hp⟩
    obtain ⟨i, hi⟩ := h y hy
    exact hi (hp i)

theorem not_forbid_iff (K : X → (∀ i, Y i) → Prop)
    (U : ∀ i, Set (Y i)) (x : X) :
    x ∉ forbid K U ↔ ∃ y, K x y ∧ ∀ i, y i ∉ U i := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro y hy
    by_contra hny
    apply hn
    exact ⟨y, hy, fun i hi => hny ⟨i, hi⟩⟩
  · rintro ⟨y, hy, hu⟩ h
    obtain ⟨i, hi⟩ := h y hy
    exact hu i hi

theorem forbid_sound (K : X → (∀ i, Y i) → Prop)
    (P U : ∀ i, Set (Y i)) (h : ∀ i, U i ⊆ (P i)ᶜ) :
    forbid K U ⊆ (feasible K P)ᶜ := by
  intro x hx
  exact (not_feasible_iff K P x).2 (forbid_mono K h hx)

theorem forbid_largest (K : X → (∀ i, Y i) → Prop)
    (U : ∀ i, Set (Y i)) (D : Set X) :
    D ⊆ forbid K U ↔ ∀ x ∈ D, ∀ y, K x y → ∃ i, y i ∈ U i := by
  rfl

theorem forbid_id (U : Unit → Set X) :
    forbid (fun x (y : Unit → X) => y () = x) U = U () := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hx (fun _ => x) rfl
    cases i
    exact hi
  · intro hx y hy
    exact ⟨(), hy ▸ hx⟩

theorem forbid_nullary (A : Set X) (Y : Empty → Type w) (U : ∀ i, Set (Y i)) :
    forbid (fun x (_ : ∀ i, Y i) => x ∈ A) U = Aᶜ := by
  ext x
  constructor
  · intro hx ha
    obtain ⟨i, _⟩ := hx (fun i => nomatch i) ha
    cases i
  · intro hx y hy
    exact False.elim (hx hy)

section Nesting
variable {J : I → Type z} {Z : (i : I) → J i → Type w}

def flat (K : X → (∀ i, Y i) → Prop)
    (L : ∀ i, Y i → (∀ j, Z i j) → Prop) :
    X → (∀ p : Sigma J, Z p.1 p.2) → Prop :=
  fun x z => ∃ y, K x y ∧ ∀ i, L i (y i) (fun j => z ⟨i,j⟩)

theorem feasible_flat (K : X → (∀ i, Y i) → Prop)
    (L : ∀ i, Y i → (∀ j, Z i j) → Prop)
    (P : ∀ p : Sigma J, Set (Z p.1 p.2)) :
    feasible (flat K L) P =
      feasible K (fun i => feasible (L i) (fun j => P ⟨i,j⟩)) := by
  classical
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, hl⟩, hp⟩
    exact ⟨y, hy, fun i => ⟨fun j => z ⟨i,j⟩, hl i, fun j => hp ⟨i,j⟩⟩⟩
  · rintro ⟨y, hy, hp⟩
    choose z hl hz using hp
    exact ⟨fun p => z p.1 p.2, ⟨y, hy, hl⟩, fun p => hz p.1 p.2⟩

theorem forbid_flat (K : X → (∀ i, Y i) → Prop)
    (L : ∀ i, Y i → (∀ j, Z i j) → Prop)
    (U : ∀ p : Sigma J, Set (Z p.1 p.2)) :
    forbid (flat K L) U =
      forbid K (fun i => forbid (L i) (fun j => U ⟨i,j⟩)) := by
  classical
  ext x
  constructor
  · intro hx y hy
    by_contra hn
    have hh : ∀ i, y i ∉ forbid (L i) (fun j => U ⟨i,j⟩) :=
      fun i hi => hn ⟨i,hi⟩
    have hv : ∀ i, ∃ z, L i (y i) z ∧ ∀ j, z j ∉ U ⟨i,j⟩ :=
      fun i => (not_forbid_iff (L i) (fun j => U ⟨i,j⟩) (y i)).1 (hh i)
    choose z hl hz using hv
    obtain ⟨p, hp⟩ := hx (fun p => z p.1 p.2) ⟨y,hy,hl⟩
    exact hz p.1 p.2 hp
  · rintro hx z ⟨y,hy,hl⟩
    obtain ⟨i, hi⟩ := hx y hy
    obtain ⟨j,hj⟩ := hi (fun j => z ⟨i,j⟩) (hl i)
    exact ⟨⟨i,j⟩, hj⟩

/-- Native certificate ideals, viewed simply as downward-directed sets of regions. -/
def combine (K : X → (∀ i, Y i) → Prop) (A : ∀ i, Set (Set (Y i))) :
    Set (Set X) :=
  {D | ∃ U : ∀ i, Set (Y i), (∀ i, U i ∈ A i) ∧ D ⊆ forbid K U}

theorem combine_down (K : X → (∀ i, Y i) → Prop) (A : ∀ i, Set (Set (Y i)))
    {D E : Set X} (hd : D ∈ combine K A) (he : E ⊆ D) :
    E ∈ combine K A := by
  obtain ⟨U, hu, hd⟩ := hd
  exact ⟨U, hu, he.trans hd⟩

theorem combine_union (K : X → (∀ i, Y i) → Prop) (A : ∀ i, Set (Set (Y i)))
    (h : ∀ i, ∀ U ∈ A i, ∀ V ∈ A i, U ∪ V ∈ A i)
    {D E : Set X} (hd : D ∈ combine K A) (he : E ∈ combine K A) :
    D ∪ E ∈ combine K A := by
  obtain ⟨U, hu, hdu⟩ := hd
  obtain ⟨V, hv, hev⟩ := he
  refine ⟨fun i => U i ∪ V i, fun i => h i _ (hu i) _ (hv i), ?_⟩
  exact union_subset (hdu.trans (forbid_mono K (fun _ => subset_union_left)))
    (hev.trans (forbid_mono K (fun _ => subset_union_right)))

theorem combine_flat (K : X → (∀ i, Y i) → Prop)
    (L : ∀ i, Y i → (∀ j, Z i j) → Prop)
    (A : ∀ p : Sigma J, Set (Set (Z p.1 p.2))) :
    combine (flat K L) A =
      combine K (fun i => combine (L i) (fun j => A ⟨i,j⟩)) := by
  classical
  ext D
  constructor
  · rintro ⟨U,hu,hD⟩
    refine ⟨fun i => forbid (L i) (fun j => U ⟨i,j⟩), ?_, ?_⟩
    · intro i
      exact ⟨fun j => U ⟨i,j⟩, fun j => hu ⟨i,j⟩, Subset.rfl⟩
    · rwa [forbid_flat] at hD
  · rintro ⟨V,hV,hD⟩
    choose U hu hsub using hV
    refine ⟨fun p => U p.1 p.2, fun p => hu p.1 p.2, ?_⟩
    rw [forbid_flat]
    exact hD.trans (forbid_mono K hsub)

end Nesting

section Change
variable {X' : Type z} {Y' : I → Type z}

def outer (K : X → (∀ i, Y i) → Prop) (f : X' → X) :
    X' → (∀ i, Y i) → Prop := fun x y => K (f x) y

def inner (K : X → (∀ i, Y i) → Prop) (f : ∀ i, Y' i → Y i) :
    X → (∀ i, Y' i) → Prop := fun x y => K x (fun i => f i (y i))

theorem forbid_outer (K : X → (∀ i, Y i) → Prop) (f : X' → X)
    (U : ∀ i, Set (Y i)) :
    forbid (outer K f) U = f ⁻¹' (forbid K U) := by
  rfl

theorem feasible_outer (K : X → (∀ i, Y i) → Prop) (f : X' → X)
    (P : ∀ i, Set (Y i)) :
    feasible (outer K f) P = f ⁻¹' feasible K P := by
  rfl

theorem forbid_inner_le (K : X → (∀ i, Y i) → Prop) (f : ∀ i, Y' i → Y i)
    (U : ∀ i, Set (Y i)) :
    forbid K U ⊆ forbid (inner K f) (fun i => (f i) ⁻¹' U i) := by
  intro x hx y hy
  exact hx (fun i => f i (y i)) hy

theorem forbid_inner_eq_of_lifts (K : X → (∀ i, Y i) → Prop) (f : ∀ i, Y' i → Y i)
    (h : ∀ x y, K x y → ∃ y' : ∀ i, Y' i, ∀ i, f i (y' i) = y i)
    (U : ∀ i, Set (Y i)) :
    forbid K U = forbid (inner K f) (fun i => (f i) ⁻¹' U i) := by
  apply Subset.antisymm (forbid_inner_le K f U)
  intro x hx y hy
  obtain ⟨y',hy'⟩ := h x y hy
  have heq : (fun i => f i (y' i)) = y := funext hy'
  obtain ⟨i, hi⟩ := hx y' (by show K x (fun i => f i (y' i)); rw [heq]; exact hy)
  exact ⟨i, by simpa only [mem_preimage, hy' i] using hi⟩

theorem forbid_inner_exact_iff (K : X → (∀ i, Y i) → Prop) (f : ∀ i, Y' i → Y i) :
    (∀ U : ∀ i, Set (Y i), forbid K U =
      forbid (inner K f) (fun i => (f i) ⁻¹' U i)) ↔
      (∀ x y, K x y → ∃ y' : ∀ i, Y' i, ∀ i, f i (y' i) = y i) := by
  classical
  constructor
  · intro h x y hy
    let U : ∀ i, Set (Y i) := fun i => ({y i} : Set (Y i))ᶜ
    have hn : x ∉ forbid K U := by
      apply (not_forbid_iff K U x).2
      exact ⟨y,hy,fun i => by simp [U]⟩
    rw [h U] at hn
    obtain ⟨y',_,hh⟩ := (not_forbid_iff (inner K f) _ x).1 hn
    exact ⟨y',fun i => by simpa [U] using hh i⟩
  · intro h U
    exact forbid_inner_eq_of_lifts K f h U

/-- Actual old tuple lift fiber is a dependent product, retaining each coordinate. -/
def liftTupleEquiv (f : ∀ i, Y' i → Y i) (y : ∀ i, Y i) :
    {y' : ∀ i, Y' i // ∀ i, f i (y' i) = y i} ≃
      (∀ i, {a : Y' i // f i a = y i}) where
  toFun a i := ⟨a.1 i,a.2 i⟩
  invFun a := ⟨fun i => (a i).1,fun i => (a i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Nullary identity transport differs from an internal tuple lift. -/
def unitPB {A B : Type*} (f : A → B) := {p : A × A // f p.1 = f p.2}

def unitDiagonal {A B : Type*} (f : A → B) (a : A) : unitPB f :=
  ⟨(a,a),rfl⟩

theorem diagonal_unit_iff {A B : Type*} (f : A → B) :
    Function.Bijective (unitDiagonal f) ↔ Function.Injective f := by
  constructor
  · intro h a b he
    obtain ⟨c,hc⟩ := h.2 ⟨(a,b),he⟩
    have hval : (c,c) = (a,b) := congrArg Subtype.val hc
    exact (congrArg Prod.fst hval).symm.trans (congrArg Prod.snd hval)
  · intro h
    constructor
    · intro a b he
      exact congrArg (fun d : unitPB f => d.1.1) he
    · rintro ⟨⟨a,b⟩,he⟩
      refine ⟨a, Subtype.ext ?_⟩
      exact Prod.ext rfl (h he)

end Change

section Palette
variable {C : I → Type z}

/-- An actual finite selection from occurrence-indexed native certificate records. -/
def selected (U : ∀ i, C i → Set (Y i)) (F : Finset (Sigma C)) : ∀ i, Set (Y i) :=
  fun i => {y | ∃ c : C i, Sigma.mk i c ∈ F ∧ y ∈ U i c}

def allExcluded (U : ∀ i, C i → Set (Y i)) : ∀ i, Set (Y i) :=
  fun i => ⋃ c : C i, U i c

theorem selected_mono (U : ∀ i, C i → Set (Y i)) {F G : Finset (Sigma C)}
    (h : F ⊆ G) : ∀ i, selected U F i ⊆ selected U G i := by
  intro i y hy
  obtain ⟨c,hc,hu⟩ := hy
  exact ⟨c,h hc,hu⟩

theorem selected_le (U : ∀ i, C i → Set (Y i)) (F : Finset (Sigma C)) :
    ∀ i, selected U F i ⊆ allExcluded U i := by
  rintro i y ⟨c,_,hu⟩
  exact mem_iUnion.2 ⟨c,hu⟩

theorem finite_sound (K : X → (∀ i, Y i) → Prop)
    (P : ∀ i, Set (Y i)) (U : ∀ i, C i → Set (Y i))
    (h : ∀ i c, U i c ⊆ (P i)ᶜ) (F : Finset (Sigma C)) :
    forbid K (selected U F) ⊆ (feasible K P)ᶜ := by
  apply forbid_sound K P (selected U F)
  intro i y hy
  obtain ⟨c,_,hu⟩ := hy
  exact h i c hu

theorem all_excluded_exact (K : X → (∀ i, Y i) → Prop)
    (P : ∀ i, Set (Y i)) (U : ∀ i, C i → Set (Y i))
    (h : ∀ i, allExcluded U i = (P i)ᶜ) :
    forbid K (allExcluded U) = (feasible K P)ᶜ := by
  ext x
  rw [show allExcluded U = fun i => (P i)ᶜ from funext h]
  exact (not_feasible_iff K P x).symm

/-- Joint compact slice: finite native certificates, not merely a scalar score. -/
theorem compact_query_finite [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]
    (K : X → (∀ i, Y i) → Prop) (D : Set X) (U : ∀ i, C i → Set (Y i))
    (hcompact : IsCompact {p : X × (∀ i, Y i) | p.1 ∈ D ∧ K p.1 p.2})
    (hopen : ∀ i c, IsOpen (U i c))
    (hcover : D ⊆ forbid K (allExcluded U)) :
    ∃ F : Finset (Sigma C), D ⊆ forbid K (selected U F) := by
  classical
  let O : (Sigma C) → Set (X × (∀ i, Y i)) :=
    fun c => {p | p.2 c.1 ∈ U c.1 c.2}
  have ho : ∀ c, IsOpen (O c) :=
    fun c => (hopen c.1 c.2).preimage ((continuous_apply c.1).comp continuous_snd)
  have hc : {p : X × (∀ i, Y i) | p.1 ∈ D ∧ K p.1 p.2} ⊆ ⋃ c, O c := by
    intro p hp
    obtain ⟨i,hi⟩ := hcover hp.1 p.2 hp.2
    obtain ⟨c,hc⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i,c⟩,hc⟩
  obtain ⟨F,hF⟩ := hcompact.elim_finite_subcover O ho hc
  refine ⟨F,fun x hx y hy => ?_⟩
  have hxy : (x,y) ∈ ⋃ c ∈ F, O c := hF ⟨hx,hy⟩
  obtain ⟨c,hc⟩ := mem_iUnion.1 hxy
  obtain ⟨hcF,hcy⟩ := mem_iUnion.1 hc
  exact ⟨c.1,c.2,hcF,hcy⟩

/-- The exact directed-continuity condition restricted to a given bridge fiber. -/
def directedExclusion (K : X → (∀ i, Y i) → Prop) (x : X)
    (U : ∀ i, C i → Set (Y i)) : Prop :=
  x ∈ forbid K (allExcluded U) → ∃ F : Finset (Sigma C), x ∈ forbid K (selected U F)

theorem fiber_compact_directed [∀ i, TopologicalSpace (Y i)]
    (K : X → (∀ i, Y i) → Prop) (x : X) (U : ∀ i, C i → Set (Y i))
    (hcompact : IsCompact {y : (∀ i, Y i) | K x y})
    (hopen : ∀ i c, IsOpen (U i c)) :
    directedExclusion K x U := by
  classical
  intro hx
  let O : (Sigma C) → Set (∀ i, Y i) := fun c => {y | y c.1 ∈ U c.1 c.2}
  have ho : ∀ c, IsOpen (O c) :=
    fun c => (hopen c.1 c.2).preimage (continuous_apply c.1)
  have hc : {y : (∀ i, Y i) | K x y} ⊆ ⋃ c, O c := by
    intro y hy
    obtain ⟨i,hi⟩ := hx y hy
    obtain ⟨c,hc⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i,c⟩,hc⟩
  obtain ⟨F,hF⟩ := hcompact.elim_finite_subcover O ho hc
  refine ⟨F,fun y hy => ?_⟩
  obtain ⟨c,hc⟩ := mem_iUnion.1 (hF hy)
  obtain ⟨hcf,hcy⟩ := mem_iUnion.1 hc
  exact ⟨c.1,c.2,hcf,hcy⟩

theorem directed_joint_union (K : X → (∀ i, Y i) → Prop)
    (U : ∀ i, C i → Set (Y i))
    (h : ∀ x, directedExclusion K x U) :
    forbid K (allExcluded U) = ⋃ F : Finset (Sigma C), forbid K (selected U F) := by
  ext x
  constructor
  · intro hx
    obtain ⟨F,hF⟩ := h x hx
    exact mem_iUnion.2 ⟨F,hF⟩
  · intro hx
    obtain ⟨F,hF⟩ := mem_iUnion.1 hx
    exact forbid_mono K (selected_le U F) hF

theorem no_finite_refutation_of_noncover (K : X → (∀ i, Y i) → Prop)
    (U : ∀ i, C i → Set (Y i)) (x : X)
    (h : ∀ F : Finset (Sigma C), ∃ y, K x y ∧ ∀ i, y i ∉ selected U F i) :
    ∀ F : Finset (Sigma C), x ∉ forbid K (selected U F) := by
  intro F
  exact (not_forbid_iff K _ x).2 (h F)

end Palette

section Topology
variable [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

theorem open_forbid_of_compact [T2Space X]
    (K : X → (∀ i, Y i) → Prop) (U : ∀ i, Set (Y i))
    (hcompact : IsCompact {p : X × (∀ i, Y i) | K p.1 p.2})
    (hu : ∀ i, IsOpen (U i)) :
    IsOpen (forbid K U) := by
  classical
  let R : Set (X × (∀ i, Y i)) := {p | ∀ i, p.2 i ∉ U i}
  have hR : IsClosed R := by
    have heq : R = ⋂ i, {p : X × (∀ i, Y i) | p.2 i ∉ U i} := by
      ext p
      simp [R]
    rw [heq]
    exact isClosed_iInter (fun i =>
      (hu i).isClosed_compl.preimage ((continuous_apply i).comp continuous_snd))
  have hc := (hcompact.inter_right hR).image continuous_fst
  have hf : forbid K U = (Prod.fst '' ({p : X × (∀ i, Y i) | K p.1 p.2} ∩ R))ᶜ := by
    ext x
    constructor
    · intro hx h
      obtain ⟨p,hp,he⟩ := h
      obtain ⟨i,hi⟩ := hx p.2 (he ▸ hp.1)
      exact hp.2 i hi
    · intro hx y hy
      by_contra hn
      apply hx
      exact ⟨(x,y), ⟨hy, fun i hi => hn ⟨i,hi⟩⟩, rfl⟩
  rw [hf]
  exact hc.isClosed.isOpen_compl

theorem compact_query_of_closed [T2Space X]
    (K : X → (∀ i, Y i) → Prop) (D : Set X)
    (hcompact : IsCompact {p : X × (∀ i, Y i) | K p.1 p.2})
    (hD : IsClosed D) :
    IsCompact {p : X × (∀ i, Y i) | p.1 ∈ D ∧ K p.1 p.2} := by
  have heq : {p : X × (∀ i, Y i) | p.1 ∈ D ∧ K p.1 p.2} =
    {p : X × (∀ i, Y i) | K p.1 p.2} ∩ Prod.fst ⁻¹' D := by
    ext p
    exact and_comm
  rw [heq]
  exact hcompact.inter_right (hD.preimage continuous_fst)

end Topology

section ActualRecords
variable {W : I → Type z}
def records (p : ∀ i, W i → Y i) (K : X → (∀ i, Y i) → Prop) (x : X) :=
  {w : ∀ i, W i // K x (fun i => p i (w i))}

theorem records_support (p : ∀ i, W i → Y i)
    (K : X → (∀ i, Y i) → Prop) (x : X) :
    Nonempty (records p K x) ↔ x ∈ feasible K (fun i => Set.range (p i)) := by
  classical
  constructor
  · rintro ⟨⟨w,hw⟩⟩
    exact ⟨fun i => p i (w i),hw,fun i => ⟨w i,rfl⟩⟩
  · rintro ⟨y,hy,h⟩
    choose w hw using h
    exact ⟨⟨w,by show K x (fun i => p i (w i)); rw [funext hw]; exact hy⟩⟩

theorem exact_records_opt (p : ∀ i, W i → Y i) (K : X → (∀ i, Y i) → Prop)
    (x : X) {A : Type*} (e : records p K x ≃ A) {V : Type*} [Preorder V]
    (v : records p K x → V) (vA : A → V) (h : ∀ w, vA (e w) = v w)
    (w : records p K x) :
    (∀ z, v w ≤ v z) ↔ (∀ a, vA (e w) ≤ vA a) := by
  constructor
  · intro hmin a
    obtain ⟨z,rfl⟩ := e.surjective a
    simpa only [h] using hmin z
  · intro hmin z
    simpa only [h] using hmin (e z)

end ActualRecords
section FullSubbase
variable [∀ i, TopologicalSpace (Y i)]

def cyl (i : I) (U : Set (Y i)) : Set (∀ i, Y i) := {y | y i ∈ U}

def cylinders : Set (Set (∀ i, Y i)) :=
  {V | ∃ (i : I) (U : Set (Y i)), IsOpen U ∧ V = cyl i U}

theorem cylinders_generate :
    (inferInstance : TopologicalSpace (∀ i, Y i)) =
      TopologicalSpace.generateFrom (cylinders (Y := Y)) := by
  let T₀ : TopologicalSpace (∀ i, Y i) := inferInstance
  let T : TopologicalSpace (∀ i, Y i) := TopologicalSpace.generateFrom (cylinders (Y := Y))
  apply le_antisymm
  · apply (@continuous_id_iff_le _ T₀ T).1
    refine (@continuous_generateFrom_iff _ _ id T₀ (cylinders (Y := Y))).2 ?_
    rintro S ⟨i,U,hu,rfl⟩
    exact @IsOpen.preimage _ _ T₀ _ _ (continuous_apply i) _ hu
  · apply (@continuous_id_iff_le _ T T₀).1
    apply @continuous_pi _ _ _ T _
    intro i
    apply continuous_def.2
    intro U hU
    exact @TopologicalSpace.isOpen_generateFrom_of_mem _ (cylinders (Y := Y)) (cyl i U)
      ⟨i,U,hU,rfl⟩

theorem compact_fiber_iff_finite_cylinders
    (K : X → (∀ i, Y i) → Prop) (x : X) :
    IsCompact {y : (∀ i, Y i) | K x y} ↔
      ∀ (C : I → Type w) (U : ∀ i, C i → Set (Y i)),
        (∀ i c, IsOpen (U i c)) → directedExclusion K x U := by
  classical
  constructor
  · intro h C U hu
    exact fiber_compact_directed K x U h hu
  · intro h
    apply isCompact_generateFrom (cylinders_generate (Y := Y))
    intro P hP hcover
    let C : I → Type w := fun i => {U : Set (Y i) // IsOpen U ∧ cyl i U ∈ P}
    let U : ∀ i, C i → Set (Y i) := fun _ u => u.1
    have hu : ∀ i c, IsOpen (U i c) := fun _ c => c.2.1
    have hx : x ∈ forbid K (allExcluded U) := by
      intro y hy
      obtain ⟨V,hV,hmem⟩ := mem_sUnion.1 (hcover hy)
      obtain ⟨i,A,hA,hEq⟩ := hP hV
      refine ⟨i,mem_iUnion.2 ⟨⟨A,hA,hEq ▸ hV⟩,?_⟩⟩
      rw [hEq] at hmem
      exact hmem
    obtain ⟨F,hF⟩ := h C U hu hx
    let g : Sigma C → Set (∀ i, Y i) := fun c => cyl c.1 (U c.1 c.2)
    refine ⟨g '' (↑F : Set (Sigma C)), ?_, F.finite_toSet.image g, ?_⟩
    · rintro V ⟨c,_,rfl⟩
      exact c.2.2.2
    · intro y hy
      obtain ⟨i,c,hc,hyc⟩ := hF y hy
      exact mem_sUnion.2 ⟨g ⟨i,c⟩,⟨⟨i,c⟩,hc,rfl⟩,hyc⟩

end FullSubbase

section ActualBridge
variable {W : I → Type z} {B : Type*}

def fullRecords (p : ∀ i, W i → Y i) (b : B → X × (∀ i, Y i)) (x : X) :=
  (k : {b' : B // (b b').1 = x}) × (∀ i, {w' : W i // p i w' = (b k.1).2 i})

def bridgeSupport (b : B → X × (∀ i, Y i)) (x : X) (y : ∀ i, Y i) : Prop :=
  ∃ k : B, b k = (x,y)

theorem fullRecords_support (p : ∀ i, W i → Y i) (b : B → X × (∀ i, Y i))
    (x : X) : Nonempty (fullRecords p b x) ↔
      x ∈ feasible (bridgeSupport b) (fun i => Set.range (p i)) := by
  classical
  constructor
  · rintro ⟨⟨k,w⟩⟩
    refine ⟨(b k.1).2,⟨k.1,?_⟩,fun i => ⟨(w i).1,(w i).2⟩⟩
    exact Prod.ext k.2 rfl
  · rintro ⟨y,⟨k,hk⟩,hp⟩
    choose w hw using hp
    refine ⟨⟨⟨k,congrArg Prod.fst hk⟩, fun i => ⟨w i, ?_⟩⟩⟩
    rw [hk]
    exact hw i

/-- Specified actual comparison maps preserve *and reflect* exact proof-grade judgments. -/
theorem exact_relation_transport {A B' : Type*} (e : A ≃ B')
    (R : A → A → Prop) (S : B' → B' → Prop)
    (h : ∀ a a', R a a' ↔ S (e a) (e a')) (a : A) :
    (∀ a', ¬ R a' a) ↔ (∀ b', ¬ S b' (e a)) := by
  constructor
  · intro hm b' hb
    obtain ⟨a',rfl⟩ := e.surjective b'
    exact hm a' ((h a' a).2 hb)
  · intro hm a' ha
    exact hm (e a') ((h a' a).1 ha)

end ActualBridge

section DirectedFull
variable [∀ i, TopologicalSpace (Y i)]

theorem selected_open {C : I → Type z} (U : ∀ i, C i → Set (Y i))
    (hopen : ∀ i c, IsOpen (U i c)) (F : Finset (Sigma C)) (i : I) :
    IsOpen (selected U F i) := by
  classical
  have he : selected U F i = ⋃ c : {a : C i // Sigma.mk i a ∈ F}, U i c.1 := by
    ext y
    constructor
    · rintro ⟨c,hc,hy⟩
      exact mem_iUnion.2 ⟨⟨c,hc⟩,hy⟩
    · intro hy
      obtain ⟨c,hc⟩ := mem_iUnion.1 hy
      exact ⟨c.1,c.2,hc⟩
  rw [he]
  exact isOpen_iUnion (fun c => hopen i c.1)

theorem compact_fiber_Scott {A : Type z} [Nonempty A]
    (K : X → (∀ i, Y i) → Prop) (x : X) (U : A → (∀ i, Set (Y i)))
    (hcompact : IsCompact {y : (∀ i,Y i) | K x y})
    (hopen : ∀ a i, IsOpen (U a i))
    (hdir : ∀ a b, ∃ c, ∀ i, U a i ⊆ U c i ∧ U b i ⊆ U c i) :
    x ∈ forbid K (fun i => ⋃ a, U a i) ↔ ∃ a, x ∈ forbid K (U a) := by
  classical
  constructor
  · intro hx
    let V : ∀ i : I, A → Set (Y i) := fun i a => U a i
    obtain ⟨F,hF⟩ := fiber_compact_directed K x V hcompact (fun i a => hopen a i) hx
    have hmax : ∀ F : Finset (Sigma (fun _ : I => A)),
        ∃ a, ∀ c ∈ F, ∀ i, U c.2 i ⊆ U a i := by
      intro Fs
      induction Fs using Finset.induction_on with
      | empty =>
          exact ⟨Classical.choice inferInstance,by simp⟩
      | @insert c Fs hnot ih =>
          obtain ⟨a,ha⟩ := ih
          obtain ⟨b,hb⟩ := hdir c.2 a
          refine ⟨b, ?_⟩
          intro d hd i
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact (hb i).1
          · exact (ha d hd i).trans (hb i).2
    obtain ⟨a,ha⟩ := hmax F
    refine ⟨a,forbid_mono K ?_ hF⟩
    intro i y hy
    obtain ⟨c,hc,hyc⟩ := hy
    exact ha ⟨i,c⟩ hc i hyc
  · rintro ⟨a,ha⟩
    exact forbid_mono K (fun i y hy => mem_iUnion.2 ⟨a,hy⟩) ha

theorem compact_fiber_iff_Scott
    (K : X → (∀ i,Y i) → Prop) (x : X) :
    IsCompact {y : (∀ i,Y i) | K x y} ↔
      ∀ (A : Type (max v w)) [Nonempty A]
        (U : A → (∀ i, Set (Y i))),
        (∀ a i, IsOpen (U a i)) →
        (∀ a b, ∃ c, ∀ i, U a i ⊆ U c i ∧ U b i ⊆ U c i) →
        (x ∈ forbid K (fun i => ⋃ a, U a i) ↔ ∃ a, x ∈ forbid K (U a)) := by
  classical
  constructor
  · intro h A _ U ho hd
    exact compact_fiber_Scott K x U h ho hd
  · intro h
    apply (compact_fiber_iff_finite_cylinders K x).2
    intro C V ho hx
    let A := Finset (Sigma C)
    let U : A → (∀ i, Set (Y i)) := selected V
    have ho' : ∀ a i, IsOpen (U a i) := fun a i => selected_open V ho a i
    have hd : ∀ a b : A, ∃ c : A, ∀ i, U a i ⊆ U c i ∧ U b i ⊆ U c i := by
      intro a b
      exact ⟨a ∪ b, fun i => ⟨selected_mono V Finset.subset_union_left i,
        selected_mono V Finset.subset_union_right i⟩⟩
    have heq : allExcluded V = (fun i => ⋃ a : A, U a i) := by
      funext i
      ext y
      constructor
      · intro hy
        obtain ⟨c,hc⟩ := mem_iUnion.1 hy
        refine mem_iUnion.2 ⟨({Sigma.mk i c} : A), ?_⟩
        exact ⟨c,Finset.mem_singleton_self _,hc⟩
      · intro hy
        obtain ⟨a,ha⟩ := mem_iUnion.1 hy
        exact selected_le V a i ha
    rw [heq] at hx
    letI : Nonempty A := ⟨∅⟩
    exact (h A U ho' hd).1 hx

theorem forbid_inner_open_iff [∀ i, T1Space (Y i)]
    {Y' : I → Type z} (K : X → (∀ i, Y i) → Prop) (f : ∀ i, Y' i → Y i) :
    (∀ U : ∀ i, Set (Y i), (∀ i, IsOpen (U i)) →
      forbid K U = forbid (inner K f) (fun i => (f i) ⁻¹' U i)) ↔
      (∀ x y, K x y → ∃ y' : ∀ i,Y' i, ∀ i, f i (y' i) = y i) := by
  classical
  constructor
  · intro h x y hy
    let U : ∀ i, Set (Y i) := fun i => ({y i} : Set (Y i))ᶜ
    have ho : ∀ i, IsOpen (U i) := fun i => isClosed_singleton.isOpen_compl
    have hn : x ∉ forbid K U :=
      (not_forbid_iff K U x).2 ⟨y,hy,fun i => by simp [U]⟩
    rw [h U ho] at hn
    obtain ⟨y',_,hh⟩ := (not_forbid_iff (inner K f) _ x).1 hn
    exact ⟨y',fun i => by simpa [U] using hh i⟩
  · intro h U _
    exact forbid_inner_eq_of_lifts K f h U

end DirectedFull

section ConditionalExchange

/-- Closure under exchanging one actual child record in a fixed bridge fiber. -/
def Exchange (S : Set (∀ i, Y i)) : Prop :=
  ∀ (a b : ∀ i, Y i), a ∈ S → b ∈ S → ∀ i,
    ∃ c ∈ S, c i = b i ∧ ∀ j, j ≠ i → c j = a j

def CoordinateFull (S : Set (∀ i, Y i)) : Prop :=
  ∀ (i : I) (y : Y i), ∃ a ∈ S, a i = y

theorem finite_match_from_exchange (S : Set (∀ i, Y i))
    (seed : S.Nonempty) (cov : CoordinateFull S) (ex : Exchange S)
    (target : ∀ i, Y i) (F : Finset I) :
    ∃ a ∈ S, ∀ i ∈ F, a i = target i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      obtain ⟨a,ha⟩ := seed
      exact ⟨a,ha,by simp⟩
  | @insert i F hi ih =>
      obtain ⟨a,ha,hm⟩ := ih
      obtain ⟨b,hb,hbi⟩ := cov i (target i)
      obtain ⟨c,hc,hci,hrest⟩ := ex a b ha hb i
      refine ⟨c,hc,fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hci.trans hbi
      · exact (hrest j (fun h => hi (h ▸ hj))).trans (hm j hj)

theorem finite_exchange_full [Finite I] (S : Set (∀ i,Y i))
    (seed : S.Nonempty) (cov : CoordinateFull S) (ex : Exchange S) :
    S = univ := by
  classical
  letI := Fintype.ofFinite I
  apply eq_univ_of_forall
  intro t
  obtain ⟨a,ha,hm⟩ := finite_match_from_exchange S seed cov ex t Finset.univ
  have he : a = t := funext (fun i => hm i (Finset.mem_univ i))
  exact he ▸ ha

theorem closed_exchange_full [∀ i, TopologicalSpace (Y i)]
    (S : Set (∀ i,Y i)) (hclosed : IsClosed S)
    (seed : S.Nonempty) (cov : CoordinateFull S) (ex : Exchange S) :
    S = univ := by
  classical
  apply eq_univ_of_forall
  intro t
  by_contra hn
  have ht : t ∈ Sᶜ := hn
  obtain ⟨F,U,hU,hsub⟩ := (isOpen_pi_iff.1 hclosed.isOpen_compl) t ht
  obtain ⟨a,ha,hm⟩ := finite_match_from_exchange S seed cov ex t F
  have hm' : a ∈ (↑F : Set I).pi U := by
    intro i hi
    rw [hm i hi]
    exact (hU i hi).2
  exact (hsub hm') ha

theorem full_exchange (S : Set (∀ i, Y i)) (h : S = univ) : Exchange S := by
  classical
  subst S
  intro a b _ _ i
  exact ⟨Function.update a i (b i),mem_univ _,Function.update_self i _ _,
    fun j hj => Function.update_of_ne hj _ _⟩

theorem full_coordinate (S : Set (∀ i,Y i)) (h : S = univ)
    [Nonempty (∀ i,Y i)] : CoordinateFull S := by
  classical
  subst S
  intro i y
  let a : ∀ i,Y i := Classical.choice inferInstance
  exact ⟨Function.update a i y,mem_univ _,Function.update_self i _ _⟩

theorem finite_decomposition_exact [Finite I] [Nonempty (∀ i,Y i)] {W : Type*}
    (r : W → (∀ i,Y i)) :
    Function.Bijective r ↔ Function.Injective r ∧
      (Set.range r).Nonempty ∧ CoordinateFull (Set.range r) ∧ Exchange (Set.range r) := by
  classical
  constructor
  · intro h
    have hr : Set.range r = univ := eq_univ_of_forall (fun t => h.2 t)
    exact ⟨h.1,by rw [hr]; exact univ_nonempty,full_coordinate _ hr,full_exchange _ hr⟩
  · rintro ⟨hi,hs,hc,he⟩
    have hf := finite_exchange_full (Set.range r) hs hc he
    refine ⟨hi,fun t => ?_⟩
    have hm : t ∈ Set.range r := by rw [hf]; exact mem_univ t
    exact hm

theorem closed_decomposition_exact [∀ i, TopologicalSpace (Y i)]
    [Nonempty (∀ i,Y i)] {W : Type*} (r : W → (∀ i,Y i))
    (hclosed : IsClosed (Set.range r)) :
    Function.Bijective r ↔ Function.Injective r ∧
      (Set.range r).Nonempty ∧ CoordinateFull (Set.range r) ∧ Exchange (Set.range r) := by
  classical
  constructor
  · intro h
    have hr : Set.range r = univ := eq_univ_of_forall (fun t => h.2 t)
    exact ⟨h.1,by rw [hr]; exact univ_nonempty,full_coordinate _ hr,full_exchange _ hr⟩
  · rintro ⟨hi,hs,hc,he⟩
    have hf := closed_exchange_full (Set.range r) hclosed hs hc he
    refine ⟨hi,fun t => ?_⟩
    have hm : t ∈ Set.range r := by rw [hf]; exact mem_univ t
    exact hm

end ConditionalExchange

end TypedBoundaryCertificates
