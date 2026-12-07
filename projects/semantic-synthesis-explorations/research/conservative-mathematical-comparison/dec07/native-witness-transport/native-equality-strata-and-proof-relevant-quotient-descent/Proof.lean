import Mathlib
namespace EqualityStrata

universe u v w
variable {S : Type u} {A : S → Type v}

structure Contexts (A : S → Type v) where
  maps : ∀ s t, Set (A s → A t)
  id_mem : ∀ s, id ∈ maps s s
  comp_mem : ∀ s t r (f : A s → A t) (g : A t → A r),
    f ∈ maps s t → g ∈ maps t r → g ∘ f ∈ maps s r

def Below (K L : ∀ s, A s → A s → Prop) : Prop :=
  ∀ s x y, K s x y → L s x y

def Stable (C : Contexts A) (K : ∀ s, A s → A s → Prop) : Prop :=
  ∀ s t (f : A s → A t), f ∈ C.maps s t →
    ∀ x y, K s x y → K t (f x) (f y)

def Reflects (O : ∀ s, Set (A s → Prop)) (K : ∀ s, A s → A s → Prop) : Prop :=
  ∀ s (p : A s → Prop), p ∈ O s → ∀ x y, K s x y → (p x ↔ p y)

def ObsEq (C : Contexts A) (O : ∀ s, Set (A s → Prop)) (s : S)
    (x y : A s) : Prop :=
  ∀ t (f : A s → A t), f ∈ C.maps s t →
    ∀ p : A t → Prop, p ∈ O t → (p (f x) ↔ p (f y))

theorem ObsEq_equiv (C : Contexts A) (O : ∀ s, Set (A s → Prop)) (s : S) :
    Equivalence (ObsEq C O s) := by
  constructor
  · intro x t f hf p hp
    rfl
  · intro x y h t f hf p hp
    exact (h t f hf p hp).symm
  · intro x y z hxy hyz t f hf p hp
    exact (hxy t f hf p hp).trans (hyz t f hf p hp)

theorem ObsEq_stable (C : Contexts A) (O : ∀ s, Set (A s → Prop)) :
    Stable C (ObsEq C O) := by
  intro s t f hf x y h r g hg p hp
  exact h r (g ∘ f) (C.comp_mem s t r f g hf hg) p hp

theorem ObsEq_reflects (C : Contexts A) (O : ∀ s, Set (A s → Prop)) :
    Reflects O (ObsEq C O) := by
  intro s p hp x y h
  exact h s id (C.id_mem s) p hp

theorem ObsEq_maximal (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (K : ∀ s, A s → A s → Prop)
    (hs : Stable C K) (hr : Reflects O K) :
    Below K (ObsEq C O) := by
  intro s x y h t f hf p hp
  exact hr t p hp _ _ (hs s t f hf x y h)

theorem reflects_iff_below (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (K : ∀ s, A s → A s → Prop) (hs : Stable C K) :
    Reflects O K ↔ Below K (ObsEq C O) := by
  constructor
  · exact ObsEq_maximal C O K hs
  · intro h s p hp x y hxy
    exact ObsEq_reflects C O s p hp x y (h s x y hxy)

theorem ObsEq_union (C : Contexts A) (O P : ∀ s, Set (A s → Prop))
    (s : S) (x y : A s) :
    ObsEq C (fun t => O t ∪ P t) s x y ↔ ObsEq C O s x y ∧ ObsEq C P s x y := by
  constructor
  · intro h
    exact ⟨fun t f hf p hp => h t f hf p (Or.inl hp),
      fun t f hf p hp => h t f hf p (Or.inr hp)⟩
  · rintro ⟨hO, hP⟩ t f hf p (hp | hp)
    · exact hO t f hf p hp
    · exact hP t f hf p hp

def UpperObs (U : ∀ s, A s → A s → Prop) (s : S) : Set (A s → Prop) :=
  {p | ∃ a : A s, p = U s a}

theorem UpperObs_reflect (U K : ∀ s, A s → A s → Prop)
    (hU : ∀ s, Equivalence (U s)) :
    Reflects (UpperObs U) K ↔ Below K U := by
  constructor
  · intro h s x y hk
    exact (h s (U s x) ⟨x, rfl⟩ x y hk).mp ((hU s).refl x)
  · intro h s p hp x y hk
    rcases hp with ⟨a, rfl⟩
    have hv := h s x y hk
    exact ⟨fun hax => (hU s).trans hax hv,
      fun hay => (hU s).trans hay ((hU s).symm hv)⟩

def Edge (C : Contexts A) (L : ∀ s, A s → A s → Prop)
    (t : S) (x y : A t) : Prop :=
  ∃ (s : S) (a b : A s) (f : A s → A t),
    L s a b ∧ f ∈ C.maps s t ∧ f a = x ∧ f b = y

def Forced (C : Contexts A) (L : ∀ s, A s → A s → Prop)
    (s : S) : A s → A s → Prop := Relation.EqvGen (Edge C L s)

theorem Forced_equiv (C : Contexts A) (L : ∀ s, A s → A s → Prop) (s : S) :
    Equivalence (Forced C L s) := by
  constructor
  · exact Relation.EqvGen.refl
  · intro x y h
    exact Relation.EqvGen.symm x y h
  · intro x y z hxy hyz
    exact Relation.EqvGen.trans x y z hxy hyz

theorem Forced_contains (C : Contexts A) (L : ∀ s, A s → A s → Prop) :
    Below L (Forced C L) := by
  intro s x y h
  exact Relation.EqvGen.rel x y ⟨s, x, y, id, h, C.id_mem s, rfl, rfl⟩

theorem Edge_stable (C : Contexts A) (L : ∀ s, A s → A s → Prop) :
    Stable C (Edge C L) := by
  intro s t f hf x y h
  rcases h with ⟨r, a, b, g, hL, hg, rfl, rfl⟩
  exact ⟨r, a, b, f ∘ g, hL, C.comp_mem r s t g f hg hf, rfl, rfl⟩

theorem Forced_stable (C : Contexts A) (L : ∀ s, A s → A s → Prop) :
    Stable C (Forced C L) := by
  intro s t f hf x y h
  induction h with
  | rel x y he => exact Relation.EqvGen.rel _ _ (Edge_stable C L s t f hf _ _ he)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem Forced_minimal (C : Contexts A) (L K : ∀ s, A s → A s → Prop)
    (hK : ∀ s, Equivalence (K s)) (hs : Stable C K) (hL : Below L K) :
    Below (Forced C L) K := by
  intro s x y h
  induction h with
  | rel x y he =>
    rcases he with ⟨t, a, b, f, hl, hf, rfl, rfl⟩
    exact hs t s f hf a b (hL t a b hl)
  | refl x => exact (hK s).refl x
  | symm x y h ih => exact (hK s).symm ih
  | trans x y z hxy hyz ih1 ih2 => exact (hK s).trans ih1 ih2

theorem native_quotient_exists (C : Contexts A) (L : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) :
    (∃ K : ∀ s, A s → A s → Prop,
       (∀ s, Equivalence (K s)) ∧ Stable C K ∧ Below L K ∧ Reflects O K) ↔
      Below L (ObsEq C O) := by
  constructor
  · rintro ⟨K, hk, hs, hl, hr⟩ s x y hxy
    exact ObsEq_maximal C O K hs hr s x y (hl s x y hxy)
  · intro h
    exact ⟨ObsEq C O, ObsEq_equiv C O, ObsEq_stable C O, h, ObsEq_reflects C O⟩

theorem native_quotient_interval (C : Contexts A) (L K : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) (hk : ∀ s, Equivalence (K s))
    (hs : Stable C K) :
    (Below L K ∧ Reflects O K) ↔
      Below (Forced C L) K ∧ Below K (ObsEq C O) := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨Forced_minimal C L K hk hs hl, ObsEq_maximal C O K hs hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨fun s x y h => hl s x y (Forced_contains C L s x y h),
      (reflects_iff_below C O K hs).mpr hr⟩

theorem forced_admissible_iff (C : Contexts A) (L : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) :
    Reflects O (Forced C L) ↔ Below L (ObsEq C O) := by
  constructor
  · intro h s x y hxy
    exact ObsEq_maximal C O (Forced C L) (Forced_stable C L) h s x y
      (Forced_contains C L s x y hxy)
  · intro h
    exact (reflects_iff_below C O (Forced C L) (Forced_stable C L)).mpr
      (Forced_minimal C L (ObsEq C O) (ObsEq_equiv C O) (ObsEq_stable C O) h)

theorem single_seed_obstruction (C : Contexts A) (L : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) :
    ¬ Below L (ObsEq C O) ↔
      ∃ (s : S) (x y : A s), L s x y ∧ ∃ (t : S) (f : A s → A t), f ∈ C.maps s t ∧
        ∃ p : A t → Prop, p ∈ O t ∧ ¬ (p (f x) ↔ p (f y)) := by
  classical
  simp only [Below, ObsEq, not_forall]
  simp

theorem Forced_mono (C : Contexts A) (L M : ∀ s, A s → A s → Prop)
    (h : Below L M) :
    Below (Forced C L) (Forced C M) := by
  exact Forced_minimal C L (Forced C M) (Forced_equiv C M) (Forced_stable C M)
    (fun s x y hl => Forced_contains C M s x y (h s x y hl))

theorem disjunctive_seeds (C : Contexts A) (L M : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) :
    Reflects O (Forced C (fun s x y => L s x y ∨ M s x y)) ↔
      Reflects O (Forced C L) ∧ Reflects O (Forced C M) := by
  simp only [forced_admissible_iff, Below]
  constructor
  · intro h
    exact ⟨fun s x y hl => h s x y (Or.inl hl),
      fun s x y hm => h s x y (Or.inr hm)⟩
  · rintro ⟨hl, hm⟩ s x y (h | h)
    · exact hl s x y h
    · exact hm s x y h

def quotientSetoid (C : Contexts A) (O : ∀ s, Set (A s → Prop)) (s : S) :
    Setoid (A s) where
  r := ObsEq C O s
  iseqv := ObsEq_equiv C O s

def quotMap (C : Contexts A) (O : ∀ s, Set (A s → Prop)) (s : S) :
    A s → Quotient (quotientSetoid C O s) := Quotient.mk _

theorem quotMap_eq_iff (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s : S) (x y : A s) :
    quotMap C O s x = quotMap C O s y ↔ ObsEq C O s x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact @Quotient.sound _ (quotientSetoid C O s) x y h

def descMap (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s t : S) (f : A s → A t) (hf : f ∈ C.maps s t) :
    Quotient (quotientSetoid C O s) → Quotient (quotientSetoid C O t) :=
  Quotient.lift (fun x => quotMap C O t (f x))
    (fun x y h => Quotient.sound (ObsEq_stable C O s t f hf x y h))

theorem descMap_actual (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s t : S) (f : A s → A t) (hf : f ∈ C.maps s t) (x : A s) :
    descMap C O s t f hf (quotMap C O s x) = quotMap C O t (f x) := rfl

theorem descMap_comp (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s t r : S) (f : A s → A t) (g : A t → A r)
    (hf : f ∈ C.maps s t) (hg : g ∈ C.maps t r) :
    descMap C O s r (g ∘ f) (C.comp_mem s t r f g hf hg) =
      descMap C O t r g hg ∘ descMap C O s t f hf := by
  funext x
  refine Quotient.inductionOn x ?_
  intro a
  rfl

theorem descMap_id (C : Contexts A) (O : ∀ s, Set (A s → Prop)) (s : S) :
    descMap C O s s id (C.id_mem s) = id := by
  funext x
  exact Quotient.inductionOn x (fun _ => rfl)

def descObs (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s : S) (p : A s → Prop) (hp : p ∈ O s) :
    Quotient (quotientSetoid C O s) → Prop :=
  Quotient.lift p (fun x y h => propext (ObsEq_reflects C O s p hp x y h))

theorem descObs_actual (C : Contexts A) (O : ∀ s, Set (A s → Prop))
    (s : S) (p : A s → Prop) (hp : p ∈ O s) (x : A s) :
    descObs C O s p hp (quotMap C O s x) ↔ p x := Iff.rfl

end EqualityStrata
namespace EqualityStrata
universe u v w
variable {S : Type u} {A : S → Type v}

def Separates (N K : ∀ s, A s → A s → Prop) : Prop :=
  ∀ s x y, N s x y → ¬ K s x y

theorem separates_down (N K L : ∀ s, A s → A s → Prop)
    (hs : Separates N L) (h : Below K L) :
    Separates N K := by
  intro s x y hn hk
  exact hs s x y hn (h s x y hk)

theorem marked_quotient_exists (C : Contexts A) (L N : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) :
    (∃ K : ∀ s, A s → A s → Prop,
      (∀ s, Equivalence (K s)) ∧ Stable C K ∧ Below L K ∧
        Reflects O K ∧ Separates N K) ↔
      Below L (ObsEq C O) ∧ Separates N (Forced C L) := by
  constructor
  · rintro ⟨K, he, hs, hl, hr, hn⟩
    exact ⟨fun s x y h => ObsEq_maximal C O K hs hr s x y (hl s x y h),
      separates_down N _ K hn (Forced_minimal C L K he hs hl)⟩
  · rintro ⟨hl, hn⟩
    exact ⟨Forced C L, Forced_equiv C L, Forced_stable C L, Forced_contains C L,
      (forced_admissible_iff C L O).mpr hl, hn⟩

theorem exact_strata_exists (C : Contexts A)
    (L U : ∀ s, A s → A s → Prop)
    (O : ∀ s, Set (A s → Prop)) (hu : ∀ s, Equivalence (U s)) :
    (∃ K : ∀ s, A s → A s → Prop,
      (∀ s, Equivalence (K s)) ∧ Stable C K ∧ Below L K ∧
        Below K U ∧ Reflects O K) ↔
      Below L (ObsEq C (fun t => UpperObs U t ∪ O t)) := by
  rw [← native_quotient_exists C L (fun t => UpperObs U t ∪ O t)]
  constructor
  · rintro ⟨K, he, hs, hl, hu', hr⟩
    have hU := (UpperObs_reflect U K hu).mpr hu'
    exact ⟨K, he, hs, hl, fun s p hp x y hk =>
      Or.elim hp (fun h => hU s p h x y hk) (fun h => hr s p h x y hk)⟩
  · rintro ⟨K, he, hs, hl, hr⟩
    exact ⟨K, he, hs, hl, (UpperObs_reflect U K hu).mp
      (fun s p hp x y hk => hr s p (Or.inl hp) x y hk),
      fun s p hp x y hk => hr s p (Or.inr hp) x y hk⟩

theorem same_literal_equality {X : Type u} {Y : Type v}
    (q : X → Y) (E F : X → X → Prop)
    (he : ∀ x y, E x y ↔ q x = q y) (hf : ∀ x y, F x y ↔ q x = q y) :
    ∀ x y, E x y ↔ F x y := by
  intro x y
  exact (he x y).trans (hf x y).symm

theorem meet_profile {I : Type u} {X : Type v} {Y : I → Type w}
    (q : ∀ i, X → Y i) (x y : X) :
    (fun i => q i x) = (fun i => q i y) ↔ ∀ i, q i x = q i y := by
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem exact_transport {X : Type u} {Y : Type v} {Z : Type w}
    (a : X → Y) (q : Y → Z) (E : X → X → Prop)
    (h : ∀ x y, E x y ↔ q (a x) = q (a y)) :
    ∀ x y, a x = a y → E x y := by
  intro x y hxy
  exact (h x y).mpr (congrArg q hxy)

theorem relation_descends {X : Type u} {Y : Type v} (q : X → Y)
    (P : X → Prop) :
    (∃ R : Y → Prop, ∀ x, R (q x) ↔ P x) ↔
      ∀ x y, q x = q y → (P x ↔ P y) := by
  constructor
  · rintro ⟨R, h⟩ x y hxy
    exact (h x).symm.trans ((congrArg R hxy).to_iff.trans (h y))
  · intro h
    refine ⟨fun y => ∃ x : X, q x = y ∧ P x, ?_⟩
    intro x
    exact ⟨fun ⟨z, hz, hp⟩ => (h z x hz).mp hp, fun hp => ⟨x, rfl, hp⟩⟩

theorem relation_reflection_conflict {X : Type u} {Y : Type v}
    (q : X → Y) (P : X → Prop) (x y : X)
    (h : q x = q y) (px : P x) (py : ¬ P y) :
    ¬ ∃ R : Y → Prop, ∀ x, R (q x) ↔ P x := by
  intro hR
  exact py (((relation_descends q P).mp hR x y h).mp px)

def LeftEdge (x y : Fin 3) : Prop := x = y ∨ (x.val ≤ 1 ∧ y.val ≤ 1)
def RightEdge (x y : Fin 3) : Prop := x = y ∨ (1 ≤ x.val ∧ 1 ≤ y.val)

theorem LeftEdge_equiv : Equivalence LeftEdge := by
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y h
    rcases h with h | ⟨hx, hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    rcases hyz with rfl | ⟨hy', hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

theorem RightEdge_equiv : Equivalence RightEdge := by
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y h
    rcases h with h | ⟨hx, hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    rcases hyz with rfl | ⟨hy', hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

theorem separate_left_right : ¬ LeftEdge 0 2 ∧ ¬ RightEdge 0 2 := by
  constructor
  · simp [LeftEdge]
  · simp [RightEdge]

theorem joined_edges_collapse :
    Relation.EqvGen (fun x y : Fin 3 => LeftEdge x y ∨ RightEdge x y) 0 2 := by
  apply Relation.EqvGen.trans 0 1 2
  · exact Relation.EqvGen.rel 0 1 (Or.inl (Or.inr (by decide)))
  · exact Relation.EqvGen.rel 1 2 (Or.inr (Or.inr (by decide)))

theorem no_greatest_pair_safe (K : Fin 3 → Fin 3 → Prop)
    (he : Equivalence K)
    (hL : ∀ x y, LeftEdge x y → K x y)
    (hR : ∀ x y, RightEdge x y → K x y) :
    K 0 2 := by
  exact he.trans (hL 0 1 (Or.inr (by decide))) (hR 1 2 (Or.inr (by decide)))

def RowEq {X : Type u} {Y : Type v} (a b : X × Y) : Prop := a.1 = b.1
def ColEq {X : Type u} {Y : Type v} (a b : X × Y) : Prop := a.2 = b.2

theorem grid_meet_identity {X : Type u} {Y : Type v} (a b : X × Y) :
    RowEq a b ∧ ColEq a b ↔ a = b := by
  constructor
  · rintro ⟨hr,hc⟩
    exact Prod.ext hr hc
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem grid_commuting_full {X : Type u} {Y : Type v} (a b : X × Y) :
    (∃ c, RowEq a c ∧ ColEq c b) ∧ (∃ c, ColEq a c ∧ RowEq c b) := by
  exact ⟨⟨(a.1,b.2),rfl,rfl⟩,⟨(b.1,a.2),rfl,rfl⟩⟩

theorem grid_join_full {X : Type u} {Y : Type v} (a b : X × Y) :
    Relation.EqvGen (fun x y : X × Y => RowEq x y ∨ ColEq x y) a b := by
  exact Relation.EqvGen.trans a (a.1,b.2) b
    (Relation.EqvGen.rel _ _ (Or.inl rfl))
    (Relation.EqvGen.rel _ _ (Or.inr rfl))

theorem grid_native_witness {X : Type u} {Y : Type v} (x : X) (y : Y) :
    ∃! p : X × Y, p.1 = x ∧ p.2 = y := by
  refine ⟨(x,y), ⟨rfl,rfl⟩, ?_⟩
  intro p hp
  exact Prod.ext hp.1 hp.2

theorem grid_cycle_rank (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    m*n + 1 - (m+n) = (m-1)*(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
  have h : (m+1)*(n+1) = m*n + m + n + 1 := by ring
  rw [h]
  omega

theorem grid_mixed_generator_nontrivial (m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    ∃ g : FreeGroup (Fin (m-1) × Fin (n-1)), g ≠ 1 := by
  exact ⟨FreeGroup.of (⟨0,by omega⟩,⟨0,by omega⟩), FreeGroup.of_ne_one _⟩

theorem mixed_generators_distinct {X : Type u} (x y : X) (h : x ≠ y) :
    (FreeGroup.of x : FreeGroup X) ≠ FreeGroup.of y := by
  intro he
  exact h (FreeGroup.of_injective he)

theorem marked_relator_exact {G : Type u} [Group G] (R : Set G) (f g : G) :
    (QuotientGroup.mk f : G ⧸ Subgroup.normalClosure R) = QuotientGroup.mk g ↔
      f⁻¹ * g ∈ Subgroup.normalClosure R := QuotientGroup.eq

theorem relator_forced {G : Type u} [Group G] (R : Set G) (f : G) (hf : f ∈ R) :
    (QuotientGroup.mk f : G ⧸ Subgroup.normalClosure R) = 1 := by
  exact (QuotientGroup.eq_one_iff f).mpr (Subgroup.subset_normalClosure hf)

theorem relator_transport {G : Type u} {H : Type v} [Group G] [Group H]
    (R : Set G) (p : G →* H) (hR : ∀ r ∈ R, p r = 1) (f g : G)
    (h : (QuotientGroup.mk f : G ⧸ Subgroup.normalClosure R) = QuotientGroup.mk g) :
    p f = p g := by
  have hK : Subgroup.normalClosure R ≤ p.ker :=
    Subgroup.normalClosure_le_normal (fun r hr => MonoidHom.mem_ker.mpr (hR r hr))
  have hq := congrArg (QuotientGroup.lift (Subgroup.normalClosure R) p hK) h
  simpa using hq

theorem no_marked_collapse_in_any_realization {G : Type u} [Group G]
    (R : Set G) (f g : G) :
    (∀ (H : Type (max u v)) [Group H] (p : G →* H),
      (∀ r ∈ R, p r = 1) → p f = p g) ↔
    f⁻¹ * g ∈ Subgroup.normalClosure R := by
  constructor
  · intro h
    let K := Subgroup.normalClosure R
    -- quotient type is lifted to the larger universe if necessary below
    let p : G →* ULift.{v} (G ⧸ K) := (MulEquiv.ulift.symm.toMonoidHom).comp (QuotientGroup.mk' K)
    have hp : ∀ r ∈ R, p r = 1 := by
      intro r hr
      apply ULift.ext
      exact relator_forced R r hr
    have he := h (ULift.{v} (G ⧸ K)) p hp
    exact (marked_relator_exact R f g).mp (congrArg ULift.down he)
  · intro h H _ p hp
    exact relator_transport R p hp f g ((marked_relator_exact R f g).mpr h)

end EqualityStrata
namespace EqualityStrata
universe u v
variable {G : Type u} [Group G]

def WordCoset (N : Subgroup G) (a : G) : Set G := {x | a⁻¹ * x ∈ N}

theorem wordCoset_self (N : Subgroup G) (a : G) : a ∈ WordCoset N a := by
  simp [WordCoset]

theorem wordCoset_eq_of_mem (N : Subgroup G) (a b : G)
    (hb : b ∈ WordCoset N a) : WordCoset N a = WordCoset N b := by
  ext x
  change a⁻¹ * x ∈ N ↔ b⁻¹ * x ∈ N
  change a⁻¹ * b ∈ N at hb
  constructor
  · intro hx
    have h := N.mul_mem (N.inv_mem hb) hx
    simpa [mul_assoc] using h
  · intro hx
    have h := N.mul_mem hb hx
    simpa [mul_assoc] using h

theorem wordCoset_inter_iff (N M : Subgroup G) (a b : G) :
    (WordCoset N a ∩ WordCoset M b).Nonempty ↔
      ∃ n ∈ N, ∃ m ∈ M, a⁻¹ * b = n * m := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    change a⁻¹ * x ∈ N at hx
    change b⁻¹ * x ∈ M at hx'
    refine ⟨a⁻¹*x,hx,(b⁻¹*x)⁻¹,M.inv_mem hx',?_⟩
    group
  · rintro ⟨n,hn,m,hm,h⟩
    refine ⟨a*n,?_⟩
    constructor
    · change a⁻¹ * (a*n) ∈ N
      simpa using hn
    · change b⁻¹ * (a*n) ∈ M
      have hb : b = a*n*m := by
        calc b = a*(a⁻¹*b) := by group
          _ = a*n*m := by rw [h, mul_assoc]
      rw [hb]
      have hh : (a*n*m)⁻¹*(a*n) = m⁻¹ := by group
      rw [hh]
      exact M.inv_mem hm

theorem wordCoset_joint_kernel {I : Type v} (N : I → Subgroup G)
    (a : I → G) (x : G) (hx : ∀ i, x ∈ WordCoset (N i) (a i)) :
    (∀ i, y ∈ WordCoset (N i) (a i)) ↔
      ∀ i, x⁻¹*y ∈ N i := by
  constructor
  · intro h i
    have he := wordCoset_eq_of_mem (N i) (a i) x (hx i)
    change y ∈ WordCoset (N i) x
    rw [← he]
    exact h i
  · intro h i
    rw [wordCoset_eq_of_mem (N i) (a i) x (hx i)]
    exact h i

theorem wordCoset_joint_fibre {I : Type v} (N : I → Subgroup G)
    (a : I → G) (x y : G) (hx : ∀ i, x ∈ WordCoset (N i) (a i)) :
    (∀ i, y ∈ WordCoset (N i) (a i)) ↔ x⁻¹*y ∈ iInf N := by
  rw [Subgroup.mem_iInf]
  exact wordCoset_joint_kernel N a x hx

theorem relator_group_collapse_iff (N M : Subgroup G) [N.Normal] [M.Normal]
    (a b : G) :
    (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk b ∧
    (QuotientGroup.mk a : G ⧸ M) = QuotientGroup.mk b ↔
    a⁻¹*b ∈ N ⊓ M := by
  simp only [QuotientGroup.eq, Subgroup.mem_inf]

theorem exact_kernel_meet (N M K : Subgroup G) [N.Normal] [M.Normal] [K.Normal]
    (h : K ≤ N ⊓ M) :
    (∀ a b : G,
      (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk b →
      (QuotientGroup.mk a : G ⧸ M) = QuotientGroup.mk b →
      (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk b) ↔ K = N ⊓ M := by
  constructor
  · intro hh
    apply le_antisymm h
    intro x hx
    have hn : x ∈ N := hx.1
    have hm : x ∈ M := hx.2
    have hq := hh 1 x (QuotientGroup.eq.mpr (by simpa using hn))
      (QuotientGroup.eq.mpr (by simpa using hm))
    simpa using (QuotientGroup.eq.mp hq)
  · intro he a b ha hb
    rw [he, QuotientGroup.eq]
    exact (relator_group_collapse_iff N M a b).mp ⟨ha,hb⟩

theorem all_true_predicate_pair {X : Type u} {Y : Type v}
    (q : X → Y) (P : X → Prop) :
    (∀ x y, q x = q y → P x → P y) ↔
      ∃ R : Y → Prop, ∀ x, R (q x) ↔ P x := by
  rw [relation_descends]
  constructor
  · intro h x y he
    exact ⟨h x y he, h y x he.symm⟩
  · intro h x y he
    exact (h x y he).mp

theorem parity_three_obstruction :
    (∀ i j : ZMod 2, ∃ x y : ZMod 2, x = i ∧ y = j) ∧
    (∀ i k : ZMod 2, ∃ x y : ZMod 2, x = i ∧ x+y = k) ∧
    (∀ j k : ZMod 2, ∃ x y : ZMod 2, y = j ∧ x+y = k) ∧
    ¬ ∃ x y : ZMod 2, x = 0 ∧ y = 0 ∧ x+y = 1 := by
  refine ⟨fun i j => ⟨i,j,rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro i k
    exact ⟨i,k-i,rfl,by ring⟩
  · intro j k
    exact ⟨k-j,j,rfl,by ring⟩
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (by simpa using h)

end EqualityStrata
namespace EqualityStrata
universe u v w
variable {X : Type u} {Ar : Type v} {I : Type w}

def Aligned (E : X → X → Prop) (src tgt : Ar → X) : List Ar → Prop
  | [] => True
  | [_] => True
  | a::b::rest => E (tgt a) (src b) ∧ Aligned E src tgt (b::rest)

def Reduced (src tgt : Ar → X) (nonId : Ar → Prop) (l : List Ar) : Prop :=
  (∀ a ∈ l, nonId a) ∧ Aligned (fun x y => x ≠ y) src tgt l

def WordOK (E : X → X → Prop) (src tgt : Ar → X)
    (nonId : Ar → Prop) (l : List Ar) : Prop :=
  Reduced src tgt nonId l ∧ Aligned E src tgt l

theorem aligned_mono (E F : X → X → Prop) (src tgt : Ar → X)
    (h : ∀ x y, E x y → F x y) (l : List Ar) :
    Aligned E src tgt l → Aligned F src tgt l := by
  induction l with
  | nil => simp [Aligned]
  | cons a l ih =>
    cases l with
    | nil => simp [Aligned]
    | cons b l =>
      intro hl
      exact ⟨h _ _ hl.1, ih hl.2⟩

theorem aligned_meet (E : I → X → X → Prop) (src tgt : Ar → X)
    (l : List Ar) :
    Aligned (fun x y => ∀ i, E i x y) src tgt l ↔
      ∀ i, Aligned (E i) src tgt l := by
  induction l with
  | nil => simp [Aligned]
  | cons a l ih =>
    cases l with
    | nil => simp [Aligned]
    | cons b l =>
      change ((∀ i, E i (tgt a) (src b)) ∧
              Aligned (fun x y => ∀ i, E i x y) src tgt (b::l)) ↔
        ∀ i, E i (tgt a) (src b) ∧ Aligned (E i) src tgt (b::l)
      rw [ih]
      exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,
        fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem reduced_word_meet [Nonempty I] (E : I → X → X → Prop)
    (src tgt : Ar → X) (nonId : Ar → Prop) (l : List Ar) :
    WordOK (fun x y => ∀ i, E i x y) src tgt nonId l ↔
      ∀ i, WordOK (E i) src tgt nonId l := by
  rw [WordOK, aligned_meet]
  constructor
  · intro h i
    exact ⟨h.1,h.2 i⟩
  · intro h
    have ⟨i⟩ := ‹Nonempty I›
    exact ⟨(h i).1,fun j => (h j).2⟩

theorem reduced_word_transport (E F : X → X → Prop)
    (h : ∀ x y, E x y → F x y) (src tgt : Ar → X)
    (nonId : Ar → Prop) (l : List Ar) :
    WordOK E src tgt nonId l → WordOK F src tgt nonId l := by
  intro h'
  exact ⟨h'.1, aligned_mono E F src tgt h l h'.2⟩

theorem connected_word_equality (J : I → I → Prop) (words : I → List Ar)
    (h : ∀ i j, J i j → words i = words j)
    (i j : I) (hij : Relation.EqvGen J i j) :
    words i = words j := by
  induction hij with
  | rel i j h' => exact h i j h'
  | refl i => rfl
  | symm i j h ih => exact ih.symm
  | trans i j k h h' ih ih' => exact ih.trans ih'

theorem connected_equal_reduced_word [Nonempty I] (J : I → I → Prop)
    (E : I → X → X → Prop) (words : I → List Ar)
    (src tgt : Ar → X) (nonId : Ar → Prop)
    (hJ : ∀ i j, Relation.EqvGen J i j)
    (he : ∀ i j, J i j → words i = words j)
    (hv : ∀ i, WordOK (E i) src tgt nonId (words i))
    (i : I) :
    WordOK (fun x y => ∀ i, E i x y) src tgt nonId (words i) := by
  apply (reduced_word_meet E src tgt nonId (words i)).mpr
  intro j
  rw [connected_word_equality J words he i j (hJ i j)]
  exact hv j

theorem actual_endpoint_of_matching_nonidentity
    {Y : I → Type v} {y : ∀ i, Y i} (q : ∀ i, X → Y i)
    (J : I → I → Prop) (hJ : ∀ i j, Relation.EqvGen J i j)
    (words : I → List Ar) (src : Ar → X)
    (he : ∀ i j, J i j → words i = words j)
    (hstart : ∀ i a rest, words i = a::rest → q i (src a) = y i)
    (i : I) (a : Ar) (rest : List Ar) (hw : words i = a::rest) :
    ∃ x : X, ∀ j, q j x = y j := by
  refine ⟨src a,?_⟩
  intro j
  exact hstart j a rest ((connected_word_equality J words he j i (hJ j i)).trans hw)

theorem no_common_object_no_word
    {Y : I → Type v} {y : ∀ i, Y i} (q : ∀ i, X → Y i)
    (J : I → I → Prop) (hJ : ∀ i j, Relation.EqvGen J i j)
    (words : I → List Ar) (src : Ar → X)
    (he : ∀ i j, J i j → words i = words j)
    (hstart : ∀ i a rest, words i = a::rest → q i (src a) = y i)
    (hNo : ¬ ∃ x : X, ∀ j, q j x = y j) :
    ∀ i, words i = [] := by
  intro i
  cases hw : words i with
  | nil => rfl
  | cons a rest =>
    exfalso
    exact hNo (actual_endpoint_of_matching_nonidentity q J hJ words src he hstart i a rest hw)

theorem singleton_native_word_valid (E : X → X → Prop)
    (src tgt : Ar → X) (nonId : Ar → Prop) (a : Ar) :
    WordOK E src tgt nonId [a] ↔ nonId a := by
  simp [WordOK,Reduced,Aligned]

theorem newly_composable_two_word (E : X → X → Prop)
    (src tgt : Ar → X) (nonId : Ar → Prop) (a b : Ar)
    (ha : nonId a) (hb : nonId b) (hab : E (tgt a) (src b))
    (hneq : tgt a ≠ src b) :
    WordOK E src tgt nonId [a,b] ∧ ∀ c : Ar, [a,b] ≠ [c] := by
  constructor
  · simp [WordOK, Reduced, Aligned, ha, hb, hab, hneq]
  · intro c h
    have hh := congrArg List.length h
    simp at hh

end EqualityStrata
namespace EqualityStrata
universe u
variable {P : Type u}

inductive HornDerive (B : P → Prop) (R : List P → P → Prop) : P → Prop
  | seed (p : P) : B p → HornDerive B R p
  | rule (l : List P) (p : P) : R l p →
      (∀ q ∈ l, HornDerive B R q) → HornDerive B R p

def ClosedRules (R : List P → P → Prop) (K : P → Prop) : Prop :=
  ∀ l p, R l p → (∀ q ∈ l, K q) → K p

def Avoids (N : List P → Prop) (K : P → Prop) : Prop :=
  ∀ l, N l → ¬ ∀ q ∈ l, K q

theorem horn_closed (B : P → Prop) (R : List P → P → Prop) :
    ClosedRules R (HornDerive B R) := by
  intro l p h hp
  exact HornDerive.rule l p h hp

theorem horn_minimal (B : P → Prop) (R : List P → P → Prop)
    (K : P → Prop) (hb : ∀ p, B p → K p) (hr : ClosedRules R K) :
    ∀ p, HornDerive B R p → K p := by
  intro p hp
  induction hp with
  | seed p hp => exact hb p hp
  | rule l p h hp ih => exact hr l p h ih

theorem sparse_horn_quotient_exists (B : P → Prop) (R : List P → P → Prop)
    (N : List P → Prop) :
    (∃ K : P → Prop, (∀ p, B p → K p) ∧ ClosedRules R K ∧ Avoids N K) ↔
      Avoids N (HornDerive B R) := by
  constructor
  · rintro ⟨K,hb,hr,hn⟩ l h hl
    exact hn l h (fun p hp => horn_minimal B R K hb hr p (hl p hp))
  · intro hn
    exact ⟨_,HornDerive.seed, horn_closed B R,hn⟩

theorem sparse_horn_conflict (B : P → Prop) (R : List P → P → Prop)
    (N : List P → Prop) :
    ¬ (∃ K : P → Prop, (∀ p, B p → K p) ∧ ClosedRules R K ∧ Avoids N K) ↔
      ∃ l, N l ∧ ∀ q ∈ l, HornDerive B R q := by
  classical
  rw [sparse_horn_quotient_exists, Avoids]
  push_neg
  rfl

theorem sparse_horn_monotone (B C : P → Prop) (R : List P → P → Prop)
    (h : ∀ p, B p → C p) :
    ∀ p, HornDerive B R p → HornDerive C R p := by
  exact horn_minimal B R _ (fun p hp => HornDerive.seed p (h p hp))
    (horn_closed C R)


end EqualityStrata
