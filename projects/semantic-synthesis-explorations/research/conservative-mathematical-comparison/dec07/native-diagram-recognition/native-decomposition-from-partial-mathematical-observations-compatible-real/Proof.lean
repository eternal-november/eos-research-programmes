import Mathlib
set_option autoImplicit false
namespace ObservedDecomposition
universe u v w
variable {A : Type u}

def Closed (R : Set (List A × A)) (X : Set A) : Prop :=
  ∀ l a, (l,a) ∈ R → (∀ p ∈ l, p ∈ X) → a ∈ X

def Consistent (N : Set (List A)) (X : Set A) : Prop :=
  ∀ l ∈ N, ¬ ∀ p ∈ l, p ∈ X

def Model (R : Set (List A × A)) (S : Set A) (N : Set (List A)) (X : Set A) : Prop :=
  S ⊆ X ∧ Closed R X ∧ Consistent N X

inductive Deriv (R : Set (List A × A)) (S : Set A) : A → Prop
  | seed {a : A} : a ∈ S → Deriv R S a
  | rule {l : List A} {a : A} : (l,a) ∈ R → (∀ p ∈ l, Deriv R S p) → Deriv R S a

def Hull (R : Set (List A × A)) (S : Set A) : Set A := {a | Deriv R S a}

theorem hull_extends (R : Set (List A × A)) (S : Set A) : S ⊆ Hull R S := by
  intro a h
  exact Deriv.seed h

theorem hull_closed (R : Set (List A × A)) (S : Set A) : Closed R (Hull R S) := by
  intro l a h h'
  exact Deriv.rule h h'

theorem hull_least {R : Set (List A × A)} {S X : Set A} (hS : S ⊆ X) (hX : Closed R X) : Hull R S ⊆ X := by
  intro a h
  induction h with
  | seed ha => exact hS ha
  | rule hr hp ih => exact hX _ _ hr ih

theorem hull_mono {R : Set (List A × A)} {S T : Set A} (h : S ⊆ T) : Hull R S ⊆ Hull R T := by
  exact hull_least (h.trans (hull_extends R T)) (hull_closed R T)

theorem hull_idempotent (R : Set (List A × A)) (S : Set A) : Hull R (Hull R S) = Hull R S := by
  exact Set.Subset.antisymm (hull_least (by rfl) (hull_closed R S)) (hull_extends R _)

theorem consistent_down {N : Set (List A)} {X Y : Set A} (h : X ⊆ Y) (hy : Consistent N Y) : Consistent N X := by
  intro l hl hf
  exact hy l hl (fun p hp => h (hf p hp))

theorem model_iff_hull {R : Set (List A × A)} {S : Set A} {N : Set (List A)} : (∃ X, Model R S N X) ↔ Consistent N (Hull R S) := by
  constructor
  · rintro ⟨X,hS,hC,hN⟩
    exact consistent_down (hull_least hS hC) hN
  · intro h
    exact ⟨Hull R S, hull_extends R S, hull_closed R S,h⟩

theorem forced_positive {R : Set (List A × A)} {S : Set A} {N : Set (List A)} (h : ∃ X, Model R S N X) (a : A) : (∀ X, Model R S N X → a ∈ X) ↔ a ∈ Hull R S := by
  constructor
  · intro hf
    have hN := model_iff_hull.mp h
    exact hf (Hull R S) ⟨hull_extends R S,hull_closed R S,hN⟩
  · intro ha X hX
    exact hull_least hX.1 hX.2.1 ha

theorem enlarged_iff {R : Set (List A × A)} {S T X : Set A} {N : Set (List A)} : Model R (S ∪ T) N X ↔ Model R S N X ∧ T ⊆ X := by
  unfold Model
  constructor
  · rintro ⟨hS,hC,hN⟩
    exact ⟨⟨fun p hp => hS (Or.inl hp),hC,hN⟩,fun p hp => hS (Or.inr hp)⟩
  · rintro ⟨⟨hs,hc,hn⟩,ht⟩
    exact ⟨fun _ hp => hp.elim (@hs _) (@ht _),hc,hn⟩

theorem forced_negative {R : Set (List A × A)} {S T : Set A} {N : Set (List A)} : (∀ X, Model R S N X → ¬ T ⊆ X) ↔ ¬ Consistent N (Hull R (S ∪ T)) := by
  rw [← model_iff_hull]
  constructor
  · intro h ⟨X,hX⟩
    obtain ⟨hm,ht⟩ := enlarged_iff.mp hX
    exact h X hm ht
  · intro h X hX ht
    exact h ⟨X,enlarged_iff.mpr ⟨hX,ht⟩⟩

theorem finite_proof_support {R : Set (List A × A)} {S : Set A} {a : A} (h : a ∈ Hull R S) : ∃ T : Finset A, (↑T : Set A) ⊆ S ∧ a ∈ Hull R (T : Set A) := by
  classical
  induction h with
  | @seed b ha =>
    refine ⟨{b}, ?_, ?_⟩
    · simpa
    · exact Deriv.seed (by simp)
  | @rule l a hr hp ih =>
    let T : Finset A := l.toFinset.biUnion (fun p => if h : p ∈ l then Classical.choose (ih p h) else ∅)
    refine ⟨T, ?_, Deriv.rule hr ?_⟩
    · intro p hpT
      change p ∈ T at hpT
      rw [Finset.mem_biUnion] at hpT
      obtain ⟨q,hq,hp⟩ := hpT
      have hq' : q ∈ l := List.mem_toFinset.mp hq
      simp only [dif_pos hq'] at hp
      exact (Classical.choose_spec (ih q hq')).1 hp
    · intro p hp
      have sub : (↑(Classical.choose (ih p hp)) : Set A) ⊆ (T : Set A) := by
        intro q hq
        change q ∈ T
        rw [Finset.mem_biUnion]
        refine ⟨p,List.mem_toFinset.mpr hp, ?_⟩
        simpa only [dif_pos hp] using hq
      exact hull_mono sub (Classical.choose_spec (ih p hp)).2

theorem closed_intersection {I : Type v} (R : Set (List A × A)) (X : I → Set A) (h : ∀ i, Closed R (X i)) : Closed R {a | ∀ i, a ∈ X i} := by
  intro l a hr hp i
  exact h i l a hr (fun p hm => hp p hm i)

theorem witness_negative_clause {R : Set (List A × A)} {S : Set A} {N : Set (List A)} (h : ¬ ∃ X, Model R S N X) : ∃ l ∈ N, ∀ p ∈ l, p ∈ Hull R S := by
  classical
  rw [model_iff_hull] at h
  unfold Consistent at h
  push_neg at h
  exact h

theorem model_intersection {I : Type v} [Nonempty I] {R : Set (List A × A)} {S : Set A} {N : Set (List A)} (X : I → Set A) (h : ∀ i, Model R S N (X i)) : Model R S N {a | ∀ i, a ∈ X i} := by
  refine ⟨fun a ha i => (h i).1 ha, closed_intersection R X (fun i => (h i).2.1), ?_⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact consistent_down (fun a ha => ha i) (h i).2.2

theorem positive_clause_forced {R : Set (List A × A)} {S : Set A} {N : Set (List A)} (h : ∃ X, Model R S N X) (T : Set A) : (∀ X, Model R S N X → T ⊆ X) ↔ T ⊆ Hull R S := by
  constructor
  · intro hf a ha
    exact (forced_positive h a).1 (fun X hX => hf X hX ha)
  · intro ht X hX
    exact ht.trans (hull_least hX.1 hX.2.1)

section ContextGeneration
variable {X : Type u}
inductive CongGen (C : Set (X → X)) (R : X → X → Prop) : X → X → Prop
  | refl (a : X) : CongGen C R a a
  | base {a b : X} (h : R a b) : CongGen C R a b
  | symm {a b : X} : CongGen C R a b → CongGen C R b a
  | trans {a b c : X} : CongGen C R a b → CongGen C R b c → CongGen C R a c
  | ctx {a b : X} {f : X → X} : f ∈ C → CongGen C R a b → CongGen C R (f a) (f b)

def IsCong (C : Set (X → X)) (E : X → X → Prop) : Prop :=
  (∀ a, E a a) ∧ (∀ a b, E a b → E b a) ∧ (∀ a b c, E a b → E b c → E a c) ∧
    (∀ f ∈ C, ∀ a b, E a b → E (f a) (f b))

def Principal (C : Set (X → X)) (p : X × X) : X → X → Prop :=
  CongGen C (fun a b => (a,b) = p)

def Detects (C : Set (X → X)) (M N : Set (X × X)) : Prop :=
  ∀ p ∈ M, ∃ q ∈ N, Principal C p q.1 q.2

def PreservesNe (N : Set (X × X)) (E : X → X → Prop) : Prop :=
  ∀ q ∈ N, ¬ E q.1 q.2


def MinGenerator (C : Set (X → X)) (M : Set (X × X)) (p : X × X) : Prop :=
  p ∈ M ∧ ∀ q ∈ M, Principal C p q.1 q.2 → Principal C q p.1 p.2

def SamePrincipal (C : Set (X → X)) (p q : X × X) : Prop :=
  Principal C p q.1 q.2 ∧ Principal C q p.1 p.2
theorem congr_gen_is_cong {X : Type u} (C : Set (X → X)) (R : X → X → Prop) : IsCong C (CongGen C R) := by
  exact ⟨CongGen.refl,fun _ _ => CongGen.symm,fun _ _ _ => CongGen.trans,fun _ hf _ _ => CongGen.ctx hf⟩

theorem congr_gen_least {X : Type u} {C : Set (X → X)} {R E : X → X → Prop} (hE : IsCong C E) (hR : ∀ a b, R a b → E a b) {a b : X} : CongGen C R a b → E a b := by
  intro h
  induction h with
  | refl a => exact hE.1 a
  | base h => exact hR _ _ h
  | symm h ih => exact hE.2.1 _ _ ih
  | trans h h' ih ih' => exact hE.2.2.1 _ _ _ ih ih'
  | ctx hf h ih => exact hE.2.2.2 _ hf _ _ ih

theorem congr_gen_grade {X : Type u} {C : Set (X → X)} {R : X → X → Prop} {Y : Type v} (d : X → Y) (hR : ∀ a b, R a b → d a = d b) (hC : ∀ f ∈ C, ∀ a b, d a = d b → d (f a) = d (f b)) {a b : X} : CongGen C R a b → d a = d b := by
  apply congr_gen_least
  · exact ⟨fun _ => rfl,fun _ _ h => h.symm,fun _ _ _ h h' => h.trans h',hC⟩
  · exact hR

theorem congr_gen_no_low {X : Type u} {C : Set (X → X)} {R : X → X → Prop} (d : X → ℕ) (n : ℕ) (hR : ∀ a b, R a b → a=b ∨ (n ≤ d a ∧ n ≤ d b)) (hC : ∀ f ∈ C, ∀ a, d a ≤ d (f a)) {a b : X} : CongGen C R a b → a=b ∨ (n ≤ d a ∧ n ≤ d b) := by
  apply congr_gen_least
  · refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
    · intro a b h
      exact h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2,h.1⟩)
    · intro a b c h j
      rcases h with rfl | h
      · exact j
      rcases j with rfl | j
      · exact Or.inr h
      · exact Or.inr ⟨h.1,j.2⟩
    · intro f hf a b h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨h.1.trans (hC f hf a),h.2.trans (hC f hf b)⟩
  · exact hR

theorem congr_gen_avoids {X : Type u} {C : Set (X → X)} {R : X → X → Prop} (P : X → Prop) (hR : ∀ a b, R a b → a=b ∨ (P a ∧ P b)) (hC : ∀ f ∈ C, ∀ a, P a → P (f a)) {a b : X} : CongGen C R a b → a=b ∨ (P a ∧ P b) := by
  apply congr_gen_least
  · refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
    · intro a b h
      exact h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2,h.1⟩)
    · intro a b c h j
      rcases h with rfl | h
      · exact j
      rcases j with rfl | j
      · exact Or.inr h
      · exact Or.inr ⟨h.1,j.2⟩
    · intro f hf a b h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hC f hf a h.1,hC f hf b h.2⟩
  · exact hR

theorem principal_self {X : Type u} (C : Set (X → X)) (p : X × X) : Principal C p p.1 p.2 := by
  exact CongGen.base rfl

theorem principal_contained {X : Type u} {C : Set (X → X)} {p q : X × X} (h : Principal C p q.1 q.2) {a b : X} : Principal C q a b → Principal C p a b := by
  apply congr_gen_least (hE := congr_gen_is_cong _ _)
  intro a b e
  change (a,b) = q at e
  cases q
  cases e
  exact h

theorem detection_iff {X : Type u} (C : Set (X → X)) (M N : Set (X × X)) : Detects C M N ↔ ∀ E, IsCong C E → PreservesNe N E → ∀ p ∈ M, ¬ E p.1 p.2 := by
  constructor
  · intro h E hE hn p hp he
    obtain ⟨q,hq,hpq⟩ := h p hp
    apply hn q hq
    exact congr_gen_least hE (fun a b e => by
      change (a,b)=p at e
      cases p
      cases e
      exact he) hpq
  · intro h p hp
    by_contra! h'
    exact h (Principal C p) (congr_gen_is_cong _ _) h' p hp (principal_self C p)

theorem high_pair_invisible {X : Type u} {C : Set (X → X)} (d : X → ℕ) (mono : ∀ f ∈ C, ∀ a, d a ≤ d (f a)) (p : X × X) (n : ℕ) (h : n ≤ d p.1 ∧ n ≤ d p.2) {q : X × X} (hq : d q.1 < n) (ne : q.1 ≠ q.2) : ¬ Principal C p q.1 q.2 := by
  intro hp
  have m := congr_gen_no_low d n (R := fun a b => (a,b)=p) (C := C)
    (fun a b e => by
      change (a,b)=p at e
      cases p
      cases e
      exact Or.inr h) mono hp
  exact m.elim ne (fun hh => (Nat.not_le_of_gt hq) hh.1)

theorem mixed_pair_no_pure {X : Type u} {C : Set (X → X)} (P : X → Prop) (hC : ∀ f ∈ C, ∀ a, P a → P (f a)) (p : X × X) (hp : P p.1 ∧ P p.2) {a b : X} (ha : ¬ P a) (h : Principal C p a b) : a = b := by
  have m := congr_gen_avoids P (C := C) (R := fun a b => (a,b)=p)
    (fun x y e => by
      change (x,y)=p at e
      cases p
      cases e
      exact Or.inr hp) hC h
  exact m.elim id (fun h => (ha h.1).elim)

theorem min_probe_same_principal {X : Type u} {C : Set (X → X)} {M : Set (X × X)} {p q : X × X} (hp : MinGenerator C M p) (hq : q ∈ M) (h : Principal C p q.1 q.2) : SamePrincipal C p q := by
  exact ⟨h,hp.2 q hq h⟩

theorem min_distinct_cannot_share_probe {X : Type u} {C : Set (X → X)} {M : Set (X × X)} {p p' q : X × X} (hp : MinGenerator C M p) (hp' : MinGenerator C M p') (hq : q ∈ M) (hneq : ¬ SamePrincipal C p p') (h : Principal C p q.1 q.2) : ¬ Principal C p' q.1 q.2 := by
  intro h'
  apply hneq
  exact ⟨principal_contained h (hp'.2 q hq h'),principal_contained h' (hp.2 q hq h)⟩

theorem minimal_representatives_suffice {X : Type u} {C : Set (X → X)} {M N : Set (X × X)} (hM : ∀ p ∈ M, ∃ r, MinGenerator C M r ∧ Principal C p r.1 r.2) (hN : ∀ r, MinGenerator C M r → ∃ q ∈ N, SamePrincipal C r q) : Detects C M N := by
  intro p hp
  obtain ⟨r,hr,hpr⟩ := hM p hp
  obtain ⟨q,hq,hrq⟩ := hN r hr
  exact ⟨q,hq,principal_contained hpr hrq.1⟩

theorem finite_probe_lower_bound {X : Type u} {I J : Type v} [Fintype I] [Fintype J] {C : Set (X → X)} {M : Set (X × X)} (p : I → X × X) (q : J → X × X) (hp : ∀ i, MinGenerator C M (p i)) (hq : ∀ j, q j ∈ M) (dist : ∀ i i', i ≠ i' → ¬ SamePrincipal C (p i) (p i')) (hits : ∀ i, ∃ j, Principal C (p i) (q j).1 (q j).2) : Fintype.card I ≤ Fintype.card J := by
  classical
  choose f hf using hits
  apply Fintype.card_le_of_injective f
  intro i i' heq
  by_contra hn
  apply min_distinct_cannot_share_probe (hp i) (hp i') (hq (f i)) (dist i i' hn) (hf i)
  simpa only [heq] using hf i'
end ContextGeneration
end ObservedDecomposition
