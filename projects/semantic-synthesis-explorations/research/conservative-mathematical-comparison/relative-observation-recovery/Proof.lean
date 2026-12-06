import Mathlib

/- Abstract observable relation algebras: finite-prefix evidence and exact descent. -/
namespace ProbeClosure

abbrev Code := ℕ → Bool

def Agree (n : ℕ) (a b : Code) : Prop :=
  ∀ k < n, a k = b k

theorem agree_refl (n : ℕ) (a : Code) : Agree n a a := by
  intro _ _
  rfl

theorem agree_symm {n : ℕ} {a b : Code} (h : Agree n a b) : Agree n b a := by
  intro k hk
  exact (h k hk).symm

theorem agree_trans {n : ℕ} {a b c : Code} (h : Agree n a b) (h' : Agree n b c) :
    Agree n a c := by
  intro k hk
  exact (h k hk).trans (h' k hk)

def Hit (A : Set Code) (n : ℕ) (a : Code) : Prop :=
  ∃ b ∈ A, Agree n a b

def Hull (A : Set Code) : Set Code :=
  { a | ∀ n, Hit A n a }

theorem subset_hull (A : Set Code) : A ⊆ Hull A := by
  intro a ha n
  exact ⟨a,ha,agree_refl _ _⟩

theorem hull_mono {A B : Set Code} (h : A ⊆ B) : Hull A ⊆ Hull B := by
  intro a ha n
  obtain ⟨b,hb,e⟩ := ha n
  exact ⟨b,h hb,e⟩

theorem hit_hull_iff (A : Set Code) (n : ℕ) (a : Code) :
    Hit (Hull A) n a ↔ Hit A n a := by
  constructor
  · rintro ⟨b,hb,e⟩
    obtain ⟨c,hc,e'⟩ := hb n
    exact ⟨c,hc,agree_trans e e'⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨b,subset_hull A hb,e⟩

theorem hull_idem (A : Set Code) : Hull (Hull A) = Hull A := by
  ext a
  change (∀ n, Hit (Hull A) n a) ↔ (∀ n, Hit A n a)
  simp only [hit_hull_iff]

def SameHits (A B : Set Code) : Prop :=
  ∀ n a, Hit A n a ↔ Hit B n a

theorem same_hits_iff_hull (A B : Set Code) :
    SameHits A B ↔ Hull A = Hull B := by
  constructor
  · intro h
    ext a
    change (∀ n, Hit A n a) ↔ (∀ n, Hit B n a)
    exact forall_congr' fun n => h n a
  · intro h n a
    rw [← hit_hull_iff A n a, ← hit_hull_iff B n a,h]

theorem hull_maximal {A B : Set Code} (h : SameHits A B) : B ⊆ Hull A := by
  rw [(same_hits_iff_hull A B).mp h]
  exact subset_hull _

def PrefixClosed (A : Set Code) : Prop := Hull A = A

theorem closed_exact {A B : Set Code} (hA : PrefixClosed A) (hB : PrefixClosed B) :
    SameHits A B ↔ A = B := by
  rw [same_hits_iff_hull,hA,hB]

def PrefixOpen (D : Set Code) : Prop :=
  ∀ x ∈ D, ∃ n, ∀ y, Agree n x y → y ∈ D

def ExistHit (A D : Set Code) : Prop := ∃ x, x ∈ A ∧ x ∈ D

theorem open_hit_preserved {D A B : Set Code} (hD : PrefixOpen D) (h : SameHits A B) :
    ExistHit A D ↔ ExistHit B D := by
  constructor
  · rintro ⟨x,hx,hD'⟩
    obtain ⟨n,hn⟩ := hD x hD'
    obtain ⟨y,hy,e⟩ := (h n x).mp ⟨x,hx,agree_refl _ _⟩
    exact ⟨y,hy,hn y e⟩
  · rintro ⟨x,hx,hD'⟩
    obtain ⟨n,hn⟩ := hD x hD'
    obtain ⟨y,hy,e⟩ := (h n x).mpr ⟨x,hx,agree_refl _ _⟩
    exact ⟨y,hy,hn y e⟩

theorem nonopen_witness {D : Set Code} (hn : ¬ PrefixOpen D) :
    ∃ A B : Set Code, SameHits A B ∧ ¬ ExistHit A D ∧ ExistHit B D := by
  classical
  unfold PrefixOpen at hn
  push_neg at hn
  obtain ⟨x,hx,hn⟩ := hn
  have hx' : x ∈ Hull Dᶜ := by
    intro n
    obtain ⟨y,e,hy⟩ := hn n
    exact ⟨y,hy,e⟩
  refine ⟨Dᶜ,Hull Dᶜ,fun _ _ => (hit_hull_iff _ _ _).symm, ?_, ⟨x,hx',hx⟩⟩
  rintro ⟨y,hy,hdy⟩
  exact hy hdy

theorem recoverable_hits_exact (D : Set Code) :
    PrefixOpen D ↔ ∀ A B : Set Code, SameHits A B → (ExistHit A D ↔ ExistHit B D) := by
  constructor
  · intro h A B he
    exact open_hit_preserved h he
  · intro h
    by_contra hn
    obtain ⟨A,B,he,hA,hB⟩ := nonopen_witness hn
    exact hA ((h A B he).mpr hB)

theorem all_singletons_exact (A B : Set Code) :
    (∀ x, ExistHit A {x} ↔ ExistHit B {x}) ↔ A = B := by
  simp [ExistHit, Set.ext_iff]


def ZeroCode : Code := fun _ => false

def PointCode (n : ℕ) : Code := fun k => decide (k = n)

def Points : Set Code := Set.range PointCode

theorem zero_in_hull_points : ZeroCode ∈ Hull Points := by
  intro n
  refine ⟨PointCode n,⟨n,rfl⟩,?_⟩
  intro k hk
  simp [ZeroCode, PointCode, Nat.ne_of_lt hk]

theorem zero_not_points : ZeroCode ∉ Points := by
  rintro ⟨n,h⟩
  have e := congrFun h n
  simp [PointCode,ZeroCode] at e

theorem singleton_closed (a : Code) : PrefixClosed {a} := by
  apply Set.Subset.antisymm
  · intro x hx
    change ∀ n, Hit {a} n x at hx
    change x = a
    funext k
    obtain ⟨y,hy,h⟩ := hx (k+1)
    have e : y = a := hy
    subst y
    exact h k (Nat.lt_succ_self k)
  · exact subset_hull _

theorem points_not_closed : ¬ PrefixClosed Points := by
  intro h
  exact zero_not_points (Set.ext_iff.mp h ZeroCode |>.mp zero_in_hull_points)

theorem same_hits_insert_of_mem_hull {A : Set Code} {a : Code} (h : a ∈ Hull A) :
    SameHits A (insert a A) := by
  intro n z
  constructor
  · rintro ⟨b,hb,e⟩
    exact ⟨b,Set.mem_insert_of_mem _ hb,e⟩
  · rintro ⟨b,hb,e⟩
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · obtain ⟨c,hc,e'⟩ := h n
      exact ⟨c,hc,agree_trans e e'⟩
    · exact ⟨b,hb,e⟩

/- Finite-prefix evidence can erase an arbitrarily chosen parameter predicate,
   including one not in a named effective pointclass. -/
def Family {X : Type} (P : X → Prop) (x : X) : Set Code :=
  {z | z ∈ Points ∨ (z = ZeroCode ∧ P x)}

theorem family_same_hits {X : Type} (P : X → Prop) (x : X) :
    SameHits Points (Family P x) := by
  intro n a
  constructor
  · rintro ⟨b,hb,e⟩
    exact ⟨b,Or.inl hb,e⟩
  · rintro ⟨b,hb,e⟩
    rcases hb with hb | ⟨rfl,_⟩
    · exact ⟨b,hb,e⟩
    · obtain ⟨c,hc,e'⟩ := zero_in_hull_points n
      exact ⟨c,hc,agree_trans e e'⟩

theorem family_hidden_parameter {X : Type} (P : X → Prop) (x : X) :
    ZeroCode ∈ Family P x ↔ P x := by
  unfold Family
  change (ZeroCode ∈ Points ∨ (ZeroCode = ZeroCode ∧ P x)) ↔ P x
  simp [zero_not_points]


/-- The finite-prefix agreement relation describes ordinary cylinder opens. -/
theorem cylinder_open (n : ℕ) (a : Code) : IsOpen {b | Agree n a b} := by
  have e : {b | Agree n a b} = ⋂ k : Fin n, {b : Code | b k.val = a k.val} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h k
      exact (h k.val k.isLt).symm
    · intro h k hk
      exact (h ⟨k,hk⟩).symm
  rw [e]
  apply isOpen_iInter_of_finite
  intro k
  change IsOpen ((fun b : Code => b k.val) ⁻¹' {a k.val})
  exact (isOpen_discrete ({a k.val} : Set Bool)).preimage (continuous_apply k.val)

theorem hull_eq_topological_closure (A : Set Code) : Hull A = closure A := by
  classical
  ext a
  constructor
  · intro h
    change ∀ n, ∃ b ∈ A, Agree n a b at h
    choose f hf hf' using h
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨f,hf,tendsto_pi_nhds.mpr ?_⟩
    intro k
    apply Filter.EventuallyEq.tendsto
    apply Filter.eventually_atTop.mpr
    refine ⟨k+1,fun n hn => ?_⟩
    exact (hf' n k (lt_of_lt_of_le (Nat.lt_succ_self _) hn)).symm
  · intro h n
    obtain ⟨b,hb⟩ := mem_closure_iff.mp h _ (cylinder_open n a) (agree_refl n a)
    exact ⟨b,hb.2,hb.1⟩

end ProbeClosure

namespace ExactDescent

universe u v w x y z

def imageRel {X : Type u} {Y : Type v} {A : Type w} {B : Type x}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) (a : A) (b : B) : Prop :=
  ∃ i j, q i = a ∧ p j = b ∧ R i j

def Lift {X : Type u} {Y : Type v} {A : Type w} {B : Type x}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) (Q : A → B → Prop) : Prop :=
  ∀ i b, Q (q i) b → ∃ j, R i j ∧ p j = b

def Stable {X : Type u} {Y : Type v} {A : Type w} {B : Type x}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) : Prop :=
  ∀ i i', q i = q i' → ∀ b, (∃ j, R i j ∧ p j = b) ↔ (∃ j, R i' j ∧ p j = b)

theorem stable_iff_lift {X : Type u} {Y : Type v} {A : Type w} {B : Type x}
    (q : X → A) (p : Y → B) (R : X → Y → Prop) :
    Stable q p R ↔ Lift q p R (imageRel q p R) := by
  constructor
  · intro h i b hq
    obtain ⟨i',j,e,e',r⟩ := hq
    exact (h i' i e b).mp ⟨j,r,e'⟩
  · intro h i i' eq b
    constructor
    · rintro ⟨j,r,e⟩
      exact h i' b ⟨i,j,eq,e,r⟩
    · rintro ⟨j,r,e⟩
      exact h i b ⟨i',j,eq.symm,e,r⟩

def compose {X : Type u} {Y : Type v} {Z : Type w}
    (R : X → Y → Prop) (S : Y → Z → Prop) (i : X) (k : Z) : Prop :=
  ∃ j, R i j ∧ S j k

theorem forward_compose {X : Type u} {Y : Type v} {Z : Type w}
    {A : Type x} {B : Type y} {C : Type z}
    (q : X → A) (p : Y → B) (o : Z → C) (R : X → Y → Prop) (S : Y → Z → Prop)
    {a : A} {c : C} (h : imageRel q o (compose R S) a c) :
    compose (imageRel q p R) (imageRel p o S) a c := by
  obtain ⟨i,k,ea,ec,j,r,s⟩ := h
  exact ⟨p j,⟨i,j,ea,rfl,r⟩,⟨j,k,rfl,ec,s⟩⟩

theorem image_compose_exact {X : Type u} {Y : Type v} {Z : Type w}
    {A : Type x} {B : Type y} {C : Type z}
    (q : X → A) (p : Y → B) (o : Z → C) (R : X → Y → Prop) (S : Y → Z → Prop)
    (h : Stable p o S) (a : A) (c : C) :
    imageRel q o (compose R S) a c ↔ compose (imageRel q p R) (imageRel p o S) a c := by
  constructor
  · exact forward_compose q p o R S
  · rintro ⟨b,⟨i,j,ea,eb,r⟩,⟨j',k,eb',ec,s⟩⟩
    obtain ⟨k',s',ec'⟩ := (h j' j (eb'.trans eb.symm) c).mp ⟨k,s,ec⟩
    exact ⟨i,k',ea,ec',j,r,s'⟩

theorem stable_compose {X : Type u} {Y : Type v} {Z : Type w}
    {A : Type x} {B : Type y} {C : Type z}
    (q : X → A) (p : Y → B) (o : Z → C) (R : X → Y → Prop) (S : Y → Z → Prop)
    (hr : Stable q p R) (hs : Stable p o S) : Stable q o (compose R S) := by
  apply (stable_iff_lift _ _ _).mpr
  intro i c h
  obtain ⟨b,u,v⟩ := (image_compose_exact q p o R S hs _ _).mp h
  obtain ⟨j,r,e⟩ := (stable_iff_lift _ _ _).mp hr i b u
  rw [← e] at v
  obtain ⟨k,s,e'⟩ := (stable_iff_lift _ _ _).mp hs j c v
  exact ⟨k,⟨j,r,s⟩,e'⟩

theorem every_lawful_sequence_lifts {X : ℕ → Type u} {A : ℕ → Type v}
    (q : ∀ n, X n → A n)
    (R : ∀ n, X n → X (n+1) → Prop)
    (Q : ∀ n, A n → A (n+1) → Prop)
    (lift : ∀ n, Lift (q n) (q (n+1)) (R n) (Q n))
    (a : ∀ n, A n) (pa : ∀ n, Q n (a n) (a (n+1)))
    (x₀ : X 0) (e₀ : q 0 x₀ = a 0) :
    ∃ s : ∀ n, X n, s 0 = x₀ ∧ (∀ n, q n (s n) = a n) ∧ ∀ n, R n (s n) (s (n+1)) := by
  classical
  let State (n : ℕ) := {i : X n // q n i = a n}
  have step (n : ℕ) (i : State n) : ∃ j : State (n+1), R n i.val j.val := by
    have h : Q n (q n i.val) (a (n+1)) := by rw [i.property]; exact pa n
    obtain ⟨j,hj,e⟩ := lift n i.val (a (n+1)) h
    exact ⟨⟨j,e⟩,hj⟩
  let next (n : ℕ) (i : State n) := Classical.choose (step n i)
  let s (n : ℕ) : State n :=
    Nat.rec (motive := State) ⟨x₀,e₀⟩ (fun n i => next n i) n
  exact ⟨fun n => (s n).val,rfl,fun n => (s n).property,
    fun n => Classical.choose_spec (step n (s n))⟩

/-- Finite-prefix observational stability is sufficient precisely for closed fibers. -/
theorem closed_fibre_stable {X : Type u} {Y : Type v} {A : Type w}
    (q : X → A) (p : Y → ProbeClosure.Code) (R : X → Y → Prop)
    (hclosed : ∀ i, ProbeClosure.PrefixClosed {b | ∃ j, R i j ∧ p j = b}) :
    Stable q p R ↔
      ∀ i i', q i = q i' → ProbeClosure.SameHits
        {b | ∃ j, R i j ∧ p j = b} {b | ∃ j, R i' j ∧ p j = b} := by
  unfold Stable
  constructor
  · intro h i i' e
    apply (ProbeClosure.closed_exact (hclosed i) (hclosed i')).mpr
    ext b
    exact h i i' e b
  · intro h i i' e b
    exact Set.ext_iff.mp ((ProbeClosure.closed_exact (hclosed i) (hclosed i')).mp (h i i' e)) b


theorem closed_graph_compose {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y]
    (R : X → Y → Prop) (S : Y → Z → Prop)
    (hR : IsClosed {p : X × Y | R p.1 p.2})
    (hS : IsClosed {p : Y × Z | S p.1 p.2}) :
    IsClosed {p : X × Z | compose R S p.1 p.2} := by
  let f : (X × Z) × Y → X × Y := fun p => (p.1.1,p.2)
  let g : (X × Z) × Y → Y × Z := fun p => (p.2,p.1.2)
  have hf : Continuous f := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hg : Continuous g := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  let T : Set ((X × Z) × Y) := f ⁻¹' {p | R p.1 p.2} ∩ g ⁻¹' {p | S p.1 p.2}
  have hT : IsClosed T := (hR.preimage hf).inter (hS.preimage hg)
  have eq : Prod.fst '' T = {p : X × Z | compose R S p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨⟨u,y⟩,h,rfl⟩
      exact ⟨y,h.1,h.2⟩
    · rintro ⟨y,h1,h2⟩
      exact ⟨(p,y),⟨h1,h2⟩,rfl⟩
  rw [← eq]
  exact isClosedMap_fst_of_compactSpace T hT

theorem closed_singletons_do_not_compose :
    (∀ n : ℕ, IsClosed ({ProbeClosure.PointCode n} : Set ProbeClosure.Code)) ∧
    ¬ IsClosed {z : ProbeClosure.Code | compose
      (fun (_ : Unit) (_ : ℕ) => True)
      (fun n x => x = ProbeClosure.PointCode n) () z} := by
  constructor
  · intro n
    exact isClosed_singleton
  · intro h
    have eq : {z : ProbeClosure.Code | compose
      (fun (_ : Unit) (_ : ℕ) => True)
      (fun n x => x = ProbeClosure.PointCode n) () z} = ProbeClosure.Points := by
      ext z
      constructor
      · rintro ⟨n,_,rfl⟩
        exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩
        exact ⟨n,trivial,rfl⟩
    rw [eq] at h
    apply ProbeClosure.points_not_closed
    exact (ProbeClosure.hull_eq_topological_closure _).trans h.closure_eq

end ExactDescent

namespace ProbeMeasures

open MeasureTheory

theorem real_value_from_thresholds (x y : ℝ)
    (h : ∀ q : ℚ, (q : ℝ) < x ↔ (q : ℝ) < y) : x = y := by
  rcases lt_trichotomy x y with l | e | l
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn l
    exact False.elim (not_lt_of_ge hx.le ((h q).mpr hy))
  · exact e
  · obtain ⟨q,hy,hx⟩ := exists_rat_btwn l
    exact False.elim (not_lt_of_ge hy.le ((h q).mp hx))

theorem exact_finite_measure_from_probes {X : Type} [m : MeasurableSpace X]
    (C : Set (Set X)) (hgen : m = MeasurableSpace.generateFrom C)
    (hp : IsPiSystem C) (hu : Set.univ ∈ C)
    (μ ν : Measure X) (hμ : μ Set.univ ≠ ⊤) (hν : ν Set.univ ≠ ⊤)
    (h : ∀ s ∈ C, ∀ q : ℚ, (q : ℝ) < (μ s).toReal ↔ (q : ℝ) < (ν s).toReal) :
    μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hgen hp
  · exact Set.iUnion_const _
  · intro _
    exact hu
  · intro _
    exact hμ
  · intro s hs
    have fm : μ s ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono (Set.subset_univ s))
    have fn : ν s ≠ ⊤ := ne_top_of_le_ne_top hν (measure_mono (Set.subset_univ s))
    have eq := congrArg ENNReal.ofReal (real_value_from_thresholds _ _ (h s hs))
    simpa only [ENNReal.ofReal_toReal fm, ENNReal.ofReal_toReal fn] using eq

end ProbeMeasures


namespace ArbitraryProbes

universe u
variable {Y : Type u}

def Hit (F D : Set Y) : Prop := ∃ y, y ∈ F ∧ y ∈ D

def Hull (T : Set (Set Y)) (F : Set Y) : Set Y :=
  {y | ∀ D ∈ T, y ∈ D → Hit F D}

def SameHits (T : Set (Set Y)) (F G : Set Y) : Prop :=
  ∀ D ∈ T, Hit F D ↔ Hit G D

theorem extensive (T : Set (Set Y)) (F : Set Y) : F ⊆ Hull T F := by
  intro x hx D _ hD
  exact ⟨x,hx,hD⟩

theorem mono (T : Set (Set Y)) {F G : Set Y} (h : F ⊆ G) : Hull T F ⊆ Hull T G := by
  intro x hx D hD hy
  obtain ⟨y,hyF,hyD⟩ := hx D hD hy
  exact ⟨y,h hyF,hyD⟩

theorem same_hits_with_hull (T : Set (Set Y)) (F : Set Y) :
    SameHits T F (Hull T F) := by
  intro D hD
  constructor
  · rintro ⟨y,hy,hyD⟩
    exact ⟨y,extensive T F hy,hyD⟩
  · rintro ⟨y,hy,hyD⟩
    exact hy D hD hyD

theorem same_hits_iff_hulls (T : Set (Set Y)) (F G : Set Y) :
    SameHits T F G ↔ Hull T F = Hull T G := by
  constructor
  · intro h
    ext y
    change (∀ D ∈ T, y ∈ D → Hit F D) ↔ ∀ D ∈ T, y ∈ D → Hit G D
    exact ⟨fun f D hD hy => (h D hD).mp (f D hD hy),
      fun f D hD hy => (h D hD).mpr (f D hD hy)⟩
  · intro h D hD
    rw [(same_hits_with_hull T F D hD),(same_hits_with_hull T G D hD),h]

theorem idempotent (T : Set (Set Y)) (F : Set Y) : Hull T (Hull T F) = Hull T F :=
  ((same_hits_iff_hulls T F (Hull T F)).mp (same_hits_with_hull T F)).symm

theorem largest_indistinguishable {T : Set (Set Y)} {F G : Set Y}
    (h : SameHits T F G) : G ⊆ Hull T F := by
  rw [(same_hits_iff_hulls T F G).mp h]
  exact extensive _ _

def Covered (T : Set (Set Y)) (B : Set Y) : Prop :=
  ∀ y ∈ B, ∃ D ∈ T, y ∈ D ∧ D ⊆ B

theorem covered_hit_preserved {T : Set (Set Y)} {B F G : Set Y}
    (hB : Covered T B) (h : SameHits T F G) : Hit F B ↔ Hit G B := by
  constructor
  · rintro ⟨y,hy,hyB⟩
    obtain ⟨D,hD,hyD,sub⟩ := hB y hyB
    obtain ⟨z,hz,hzD⟩ := (h D hD).mp ⟨y,hy,hyD⟩
    exact ⟨z,hz,sub hzD⟩
  · rintro ⟨y,hy,hyB⟩
    obtain ⟨D,hD,hyD,sub⟩ := hB y hyB
    obtain ⟨z,hz,hzD⟩ := (h D hD).mpr ⟨y,hy,hyD⟩
    exact ⟨z,hz,sub hzD⟩

theorem all_recoverable_hits (T : Set (Set Y)) (B : Set Y) :
    Covered T B ↔ ∀ F G, SameHits T F G → (Hit F B ↔ Hit G B) := by
  constructor
  · intro h _ _ he
    exact covered_hit_preserved h he
  · intro h
    classical
    intro y hy
    by_contra hc
    have hyh : y ∈ Hull T Bᶜ := by
      intro D hD hyD
      have hsub : ¬ D ⊆ B := fun hs => hc ⟨D,hD,hyD,hs⟩
      obtain ⟨z,hz,hzB⟩ := Set.not_subset.mp hsub
      exact ⟨z,hzB,hz⟩
    obtain ⟨z,hz,hzB⟩ := (h Bᶜ (Hull T Bᶜ) (same_hits_with_hull T Bᶜ)).mpr ⟨y,hyh,hy⟩
    exact hz hzB

theorem covered_iff_union (T : Set (Set Y)) (B : Set Y) :
    Covered T B ↔ B = ⋃₀ { D ∈ T | D ⊆ B } := by
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      obtain ⟨D,hD,hyD,sub⟩ := h y hy
      exact Set.mem_sUnion.mpr ⟨D,⟨hD,sub⟩,hyD⟩
    · rintro hy
      obtain ⟨D,hD,hyD⟩ := Set.mem_sUnion.mp hy
      exact hD.2 hyD
  · intro h y hy
    rw [h] at hy
    obtain ⟨D,hD,hyD⟩ := Set.mem_sUnion.mp hy
    exact ⟨D,hD.1,hyD,hD.2⟩


def preimage {X : Type*} {Z : Type*} (R : X → Z → Prop) (D : Set Z) : Set X :=
  {x | ∃ z, R x z ∧ z ∈ D}

def image {X : Type*} {Z : Type*} (R : X → Z → Prop) (F : Set X) : Set Z :=
  {z | ∃ x, x ∈ F ∧ R x z}

theorem image_hit_iff {X : Type*} {Z : Type*} (R : X → Z → Prop) (F : Set X) (D : Set Z) :
    Hit (image R F) D ↔ Hit F (preimage R D) := by
  constructor
  · rintro ⟨z,⟨x,hx,r⟩,hz⟩
    exact ⟨x,hx,z,r,hz⟩
  · rintro ⟨x,hx,z,r,hz⟩
    exact ⟨z,⟨x,hx,r⟩,hz⟩

/-- An exact universal criterion on observable relational transport. -/
theorem exact_image_iff {X : Type*} {Z : Type*}
    (T : Set (Set X)) (U : Set (Set Z)) (R : X → Z → Prop) :
    (∀ F G, SameHits T F G → SameHits U (image R F) (image R G)) ↔
      ∀ D ∈ U, Covered T (preimage R D) := by
  constructor
  · intro h D hD
    apply (all_recoverable_hits _ _).mpr
    intro F G hg
    exact (image_hit_iff R F D).symm.trans
      ((h F G hg D hD).trans (image_hit_iff R G D))
  · intro h F G hg D hD
    exact (image_hit_iff R F D).trans
      ((covered_hit_preserved (h D hD) hg).trans (image_hit_iff R G D).symm)

theorem preimage_compose {X Y Z : Type*} (R : X → Y → Prop) (S : Y → Z → Prop)
    (D : Set Z) :
    preimage (ExactDescent.compose R S) D = preimage R (preimage S D) := by
  ext x
  constructor
  · rintro ⟨z,⟨y,r,s⟩,hz⟩
    exact ⟨y,r,z,s,hz⟩
  · rintro ⟨y,r,z,s,hz⟩
    exact ⟨z,⟨y,r,s⟩,hz⟩

def Safe (T : Set (Set Y)) (M : Set (Y → Y → Prop)) (D : Set Y) : Prop :=
  ∀ R ∈ M, Covered T (preimage R D)

theorem preimage_identity (D : Set Y) :
    preimage (fun (x y : Y) => x = y) D = D := by
  ext x
  constructor
  · rintro ⟨y,rfl,hy⟩
    exact hy
  · intro hx
    exact ⟨x,rfl,hx⟩

theorem safe_covered {T : Set (Set Y)} {M : Set (Y → Y → Prop)}
    (idmem : (fun x y => x = y) ∈ M) {D : Set Y} (h : Safe T M D) :
    Covered T D := by
  simpa only [preimage_identity] using h _ idmem

theorem safe_preimage {T : Set (Set Y)} {M : Set (Y → Y → Prop)}
    (closed : ∀ R ∈ M, ∀ S ∈ M, ExactDescent.compose R S ∈ M)
    {D : Set Y} (h : Safe T M D) {R : Y → Y → Prop} (hr : R ∈ M) :
    Safe T M (preimage R D) := by
  intro S hs
  rw [←preimage_compose S R D]
  exact h _ (closed S hs R hr)

theorem safe_greatest {T : Set (Set Y)} {M : Set (Y → Y → Prop)} (L : Set (Set Y))
    (covered : ∀ D ∈ L, Covered T D)
    (closed : ∀ D ∈ L, ∀ R ∈ M, preimage R D ∈ L) :
    ∀ D ∈ L, Safe T M D := by
  intro D hD R hR
  exact covered _ (closed D hD R hR)

theorem safe_union {ι : Sort*} {T : Set (Set Y)} {M : Set (Y → Y → Prop)}
    (D : ι → Set Y) (h : ∀ i, Safe T M (D i)) :
    Safe T M (⋃ i,D i) := by
  intro R hR y hy
  obtain ⟨z,r,hz⟩ := hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨E,hE,hyE,sub⟩ := h i R hR y ⟨z,r,hi⟩
  refine ⟨E,hE,hyE,?_⟩
  intro y' hy'
  obtain ⟨z',r',hz'⟩ := sub hy'
  exact ⟨z',r',Set.mem_iUnion.mpr ⟨i,hz'⟩⟩

end ArbitraryProbes
