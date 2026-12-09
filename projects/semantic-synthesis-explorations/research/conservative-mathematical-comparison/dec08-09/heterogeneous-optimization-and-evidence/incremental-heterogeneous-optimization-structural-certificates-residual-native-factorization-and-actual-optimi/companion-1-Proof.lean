import Mathlib
open Set
namespace IncrementalNative

section Partitions
variable {I : Type*}

def Refines (P Q : Setoid I) : Prop := ∀ i j, P i j → Q i j

theorem refines_refl (P : Setoid I) : Refines P P := fun _ _ h => h

theorem refines_trans {P Q R : Setoid I} (h : Refines P Q) (k : Refines Q R) :
    Refines P R := fun i j hij => k i j (h i j hij)

theorem refines_antisymm {P Q : Setoid I} (h : Refines P Q) (k : Refines Q P) :
    P = Q := Setoid.ext (fun i j => ⟨h i j,k i j⟩)

def PartMeet (P Q : Setoid I) : Setoid I where
  r := fun i j => P i j ∧ Q i j
  iseqv := ⟨fun i => ⟨P.iseqv.refl i,Q.iseqv.refl i⟩,
    fun h => ⟨P.iseqv.symm h.1,Q.iseqv.symm h.2⟩,
    fun h k => ⟨P.iseqv.trans h.1 k.1,Q.iseqv.trans h.2 k.2⟩⟩

theorem meet_refines_left (P Q : Setoid I) : Refines (PartMeet P Q) P :=
  fun _ _ h => h.1

theorem meet_refines_right (P Q : Setoid I) : Refines (PartMeet P Q) Q :=
  fun _ _ h => h.2

theorem refines_meet {P Q R : Setoid I} (h : Refines P Q) (k : Refines P R) :
    Refines P (PartMeet Q R) := fun i j hij => ⟨h i j hij,k i j hij⟩

def PairMerge (P : Setoid I) (a b : I) : Setoid I where
  r := Relation.EqvGen (fun x y => P x y ∨ (x = a ∧ y = b))
  iseqv := ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _, Relation.EqvGen.trans _ _ _⟩

theorem merge_refines (P : Setoid I) (a b : I) : Refines P (PairMerge P a b) :=
  fun i j h => Relation.EqvGen.rel i j (Or.inl h)

theorem merged_pair (P : Setoid I) (a b : I) : PairMerge P a b a b :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨rfl,rfl⟩)

theorem merge_refines_of_pair {P Q : Setoid I} {a b : I}
    (h : Refines P Q) (hab : Q a b) : Refines (PairMerge P a b) Q := by
  intro i j hj
  change Relation.EqvGen _ i j at hj
  induction hj with
  | rel x y hxy =>
    rcases hxy with hxy | ⟨rfl,rfl⟩
    · exact h x y hxy
    · exact hab
  | refl x => exact Q.iseqv.refl x
  | symm x y _ ih => exact Q.iseqv.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact Q.iseqv.trans ih₁ ih₂

def PartMap {P Q : Setoid I} (h : Refines P Q) : Quotient P → Quotient Q :=
  Quotient.map' id h

theorem partMap_surj {P Q : Setoid I} (h : Refines P Q) :
    Function.Surjective (PartMap h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk P x,rfl⟩

theorem partMap_not_inj {P Q : Setoid I} (h : Refines P Q)
    (i j : I) (hP : ¬P i j) (hQ : Q i j) :
    ¬Function.Injective (PartMap h) := by
  intro hi
  apply hP
  apply Quotient.exact
  apply hi
  exact Quotient.sound hQ

noncomputable def Blocks (P : Setoid I) : ℕ := Nat.card (Quotient P)

theorem blocks_antitone [Finite I] {P Q : Setoid I} (h : Refines P Q) :
    Blocks Q ≤ Blocks P := Nat.card_le_card_of_surjective (PartMap h) (partMap_surj h)

theorem blocks_strict [Finite I] {P Q : Setoid I} (h : Refines P Q)
    (i j : I) (hP : ¬P i j) (hQ : Q i j) :
    Blocks Q < Blocks P := by
  letI : Fintype (Quotient P) := Fintype.ofFinite _
  letI : Fintype (Quotient Q) := Fintype.ofFinite _
  simpa [Blocks,Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective (PartMap h) (partMap_surj h)
      (partMap_not_inj h i j hP hQ)

theorem unresolved_pair {L U : Setoid I} (h : Refines L U) (hne : L ≠ U) :
    ∃ i j, U i j ∧ ¬ L i j := by
  classical
  by_contra hn
  apply hne
  apply refines_antisymm h
  intro i j hij
  by_contra hnL
  exact hn ⟨i,j,hij,hnL⟩

theorem block_equal_partition [Finite I] {L U : Setoid I}
    (h : Refines L U) (he : Blocks L = Blocks U) : L = U := by
  by_contra hn
  obtain ⟨i,j,hu,hl⟩ := unresolved_pair h hn
  have hh := blocks_strict h i j hl hu
  omega

noncomputable def Gap (L U : Setoid I) : ℕ := Blocks L - Blocks U

theorem positive_step_decreases [Finite I] {L U Q P : Setoid I} {i j : I}
    (hLP : Refines L P) (hPU : Refines P U) (hPQ : Refines P Q)
    (hU : U i j) (hQ : ¬Q i j) :
    Gap L (PartMeet U Q) < Gap L U := by
  have href := refines_trans hLP (refines_meet hPU hPQ)
  have hcard := blocks_antitone href
  have hlt := blocks_strict (meet_refines_left U Q) i j (fun h => hQ h.2) hU
  unfold Gap
  omega

theorem negative_step_decreases [Finite I] {L U P : Setoid I} {i j : I}
    (hLP : Refines L P) (hPU : Refines P U) (hL : ¬L i j) (hP : P i j) :
    Gap (PairMerge L i j) U < Gap L U := by
  have href := refines_trans (merge_refines_of_pair hLP hP) hPU
  have hcard := blocks_antitone href
  have hlt := blocks_strict (merge_refines L i j) i j hL (merged_pair L i j)
  unfold Gap
  omega

def AdmittedMeet (F : Set (Setoid I)) : Prop :=
  ∀ P ∈ F, ∀ Q ∈ F, PartMeet P Q ∈ F

def Finest (F : Set (Setoid I)) (P : Setoid I) : Prop :=
  P ∈ F ∧ ∀ Q ∈ F, Refines P Q

inductive RepairStep (F : Set (Setoid I)) :
    (Setoid I × Setoid I) → (Setoid I × Setoid I) → Prop
  | positive {L U Q : Setoid I} {i j : I} :
      U i j → ¬L i j → Q ∈ F → ¬Q i j →
      RepairStep F (L,U) (L,PartMeet U Q)
  | negative {L U : Setoid I} {i j : I} :
      U i j → ¬L i j → (∀ Q ∈ F, Q i j) →
      RepairStep F (L,U) (PairMerge L i j,U)

inductive RepairTrace (F : Set (Setoid I)) :
    ℕ → (Setoid I × Setoid I) → (Setoid I × Setoid I) → Prop
  | nil (p) : RepairTrace F 0 p p
  | cons {n p q r} : RepairStep F p q →
      RepairTrace F n q r → RepairTrace F (n+1) p r

theorem recover_finest_gap [Finite I] (F : Set (Setoid I)) (P : Setoid I)
    (hF : AdmittedMeet F) (hP : Finest F P) :
    ∀ n L U, Gap L U = n → Refines L P → Refines P U → U ∈ F →
      ∃ k ≤ n, RepairTrace F k (L,U) (P,P) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L U hg hlp hpu hu
    by_cases he : L = U
    · have hEq : L = P := refines_antisymm hlp (he.symm ▸ hpu)
      subst U
      subst L
      exact ⟨0,Nat.zero_le _,RepairTrace.nil _⟩
    · obtain ⟨i,j,huij,hnlij⟩ := unresolved_pair (refines_trans hlp hpu) he
      by_cases hq : ∃ Q ∈ F, ¬ Q i j
      · obtain ⟨Q,hQ,hnQ⟩ := hq
        have hPQ := hP.2 Q hQ
        have huc := hF U hu Q hQ
        have hlt : Gap L (PartMeet U Q) < n := by
          rw [← hg]
          exact positive_step_decreases hlp hpu hPQ huij hnQ
        obtain ⟨k,hk,htr⟩ := ih _ hlt L (PartMeet U Q) rfl hlp (refines_meet hpu hPQ) huc
        exact ⟨k+1,by omega,RepairTrace.cons
          (RepairStep.positive huij hnlij hQ hnQ) htr⟩
      · have hc : ∀ Q ∈ F, Q i j := by
          intro Q hQ
          by_contra hn
          exact hq ⟨Q,hQ,hn⟩
        have hPij := hc P hP.1
        have hlt : Gap (PairMerge L i j) U < n := by
          rw [← hg]
          exact negative_step_decreases hlp hpu hnlij hPij
        obtain ⟨k,hk,htr⟩ := ih _ hlt (PairMerge L i j) U rfl
          (merge_refines_of_pair hlp hPij) hpu hu
        exact ⟨k+1,by omega,RepairTrace.cons
          (RepairStep.negative huij hnlij hc) htr⟩

end Partitions
end IncrementalNative



namespace IncrementalNative

section GuardDelta
variable {C E I : Type*}

theorem affected_delta_exact (old new D : Set C)
    (h : ∀ c, c ∉ D → (c ∈ old ↔ c ∈ new)) :
    new = (old \ D) ∪ (new ∩ D) := by
  ext c
  by_cases hc : c ∈ D
  · simp [hc]
  · simp [hc,h c hc]

theorem affected_delta_disjoint (old new D : Set C) :
    Disjoint (old \ D) (new ∩ D) := by
  rw [Set.disjoint_left]
  intro c hc hn
  exact hc.2 hn.2

theorem unaffected_consequent_kept (old new D : Set C) (e : C → E)
    (h : ∀ c, c ∉ D → (c ∈ old ↔ c ∈ new))
    {x : E} (hw : ∃ c ∈ old \ D, e c = x) :
    x ∈ e '' new := by
  obtain ⟨c,hc,rfl⟩ := hw
  exact ⟨c,(h c hc.2).mp hc.1,rfl⟩

def Hits (H : Set (Set I)) (B : Set I) : Prop :=
  ∀ e ∈ H, (B ∩ e).Nonempty

theorem hits_mono {H : Set (Set I)} {A B : Set I} (h : A ⊆ B) (ha : Hits H A) :
    Hits H B := fun e he => (ha e he).mono (Set.inter_subset_inter_left e h)

theorem separator_minimal_iff (H : Set (Set I)) (B : Set I) (hb : Hits H B) :
    (∀ A ⊆ B, Hits H A → A = B) ↔
      ∀ b ∈ B, ∃ e ∈ H, B ∩ e = {b} := by
  classical
  constructor
  · intro h b hB
    by_contra hn
    have hhit : Hits H (B \ {b}) := by
      intro e he
      by_contra hnone
      apply hn
      refine ⟨e,he,?_⟩
      ext x
      constructor
      · intro hx
        by_contra hne
        apply hnone
        exact ⟨x,⟨hx.1,hne⟩,hx.2⟩
      · intro hx
        have hnon := hb e he
        obtain ⟨z,hz⟩ := hnon
        by_cases hz' : z = b
        · simpa [mem_singleton_iff.mp hx,hz'] using hz
        · exact False.elim (hnone ⟨z,⟨hz.1,hz'⟩,hz.2⟩)
    have he := h (B \ {b}) Set.diff_subset hhit
    have hbad : b ∈ B \ {b} := he.symm ▸ hB
    exact hbad.2 (mem_singleton b)
  · intro h A hAB hA
    apply subset_antisymm hAB
    intro b hbB
    obtain ⟨e,he,hbe⟩ := h b hbB
    obtain ⟨x,hxA,hxe⟩ := hA e he
    have hxB : x ∈ B ∩ e := ⟨hAB hxA,hxe⟩
    rw [hbe] at hxB
    rwa [mem_singleton_iff.mp hxB] at hxA

theorem adding_edge_transversal (H : Set (Set I)) (e B : Set I) :
    Hits (insert e H) B ↔ Hits H B ∧ (B ∩ e).Nonempty := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (mem_insert_of_mem _ hf),h e (mem_insert _ _)⟩
  · rintro ⟨h,h'⟩ f hf
    rcases mem_insert_iff.mp hf with rfl | hf'
    · exact h'
    · exact h f hf'

theorem adding_edge_extend_hit (H : Set (Set I)) (e B : Set I)
    {b : I} (h : Hits H B) (hb : b ∈ e) :
    Hits (insert e H) (insert b B) := by
  rw [adding_edge_transversal]
  exact ⟨hits_mono (subset_insert _ _) h,⟨b,mem_insert _ _,hb⟩⟩

end GuardDelta

section RuleRepair
variable {A : Type*}

structure Rule (A : Type*) where
  prem : Finset A
  concl : A

inductive Derives (B : Set A) (R : Set (Rule A)) : A → Prop
  | base {a} : a ∈ B → Derives B R a
  | step (r : Rule A) : r ∈ R →
      (∀ p ∈ r.prem, Derives B R p) → Derives B R r.concl

theorem derives_least (B : Set A) (R : Set (Rule A)) (S : Set A)
    (hb : B ⊆ S)
    (hc : ∀ r ∈ R, (∀ p ∈ r.prem, p ∈ S) → r.concl ∈ S) :
    ∀ a, Derives B R a → a ∈ S := by
  intro a hd
  induction hd with
  | base h => exact hb h
  | step r hr _ ih => exact hc r hr ih

theorem derive_mono {B B' : Set A} {R R' : Set (Rule A)}
    (hb : B ⊆ B') (hr : R ⊆ R') {a : A} (h : Derives B R a) :
    Derives B' R' a :=
  derives_least B R {x | Derives B' R' x} (fun _ hx => Derives.base (hb hx))
    (fun r hR hs => Derives.step r (hr hR) hs) a h

def ForwardClosed (D : Set A) (R : Set (Rule A)) : Prop :=
  ∀ r ∈ R, ∀ p ∈ r.prem, p ∈ D → r.concl ∈ D

theorem outside_premise (D : Set A) (R : Set (Rule A)) (hc : ForwardClosed D R)
    (r : Rule A) (hr : r ∈ R) (hout : r.concl ∉ D) :
    ∀ p ∈ r.prem, p ∉ D := fun p hp hD => hout (hc r hr p hp hD)

theorem outside_proof_transfer {B B' : Set A} {R R' : Set (Rule A)}
    (D : Set A) (hB : ∀ a ∉ D, a ∈ B → a ∈ B')
    (hR : ∀ r : Rule A, r.concl ∉ D → r ∈ R → r ∈ R')
    (hc : ForwardClosed D R) :
    ∀ a ∉ D, Derives B R a → Derives B' R' a := by
  intro a ha h
  induction h with
  | base hb => exact Derives.base (hB _ ha hb)
  | step r hr hd ih =>
    exact Derives.step r (hR r ha hr)
      (fun p hp => ih p hp (outside_premise D R hc r hr ha p hp))

theorem unchanged_outside_iff {B B' : Set A} {R R' : Set (Rule A)}
    (D : Set A) (hB : ∀ a ∉ D, a ∈ B ↔ a ∈ B')
    (hR : ∀ r : Rule A, r.concl ∉ D → (r ∈ R ↔ r ∈ R'))
    (hc : ForwardClosed D (R ∪ R')) :
    ∀ a ∉ D, Derives B R a ↔ Derives B' R' a := by
  intro a ha
  constructor
  · exact outside_proof_transfer D (fun x hx => (hB x hx).mp)
      (fun r hr => (hR r hr).mp)
      (fun r hr => hc r (Or.inl hr)) a ha
  · exact outside_proof_transfer D (fun x hx => (hB x hx).mpr)
      (fun r hr => (hR r hr).mpr)
      (fun r hr => hc r (Or.inr hr)) a ha

noncomputable def restrictRule (D : Set A) (r : Rule A) : Rule A := by
  classical exact ⟨r.prem.filter (fun a => a ∈ D),r.concl⟩

def Reduced (D : Set A) (S : Set A) (R : Set (Rule A)) : Set (Rule A) :=
  {q | ∃ r ∈ R, r.concl ∈ D ∧ (∀ p ∈ r.prem, p ∉ D → p ∈ S) ∧
    q = restrictRule D r}

theorem restrict_concl (D : Set A) (r : Rule A) : (restrictRule D r).concl = r.concl := by
  classical rfl

theorem restrict_prem (D : Set A) (r : Rule A) (a : A) :
    a ∈ (restrictRule D r).prem ↔ a ∈ r.prem ∧ a ∈ D := by
  classical
  simp [restrictRule]

theorem reduced_proof_lift (D S B : Set A) (R : Set (Rule A))
    (hS : ∀ a ∈ S, Derives B R a) :
    ∀ a, Derives (B ∩ D) (Reduced D S R) a → Derives B R a := by
  intro a h
  induction h with
  | base hb => exact Derives.base hb.1
  | step q hq hd ih =>
    obtain ⟨r,hr,hD,hExt,rfl⟩ := hq
    rw [restrict_concl]
    apply Derives.step r hr
    intro p hp
    by_cases h : p ∈ D
    · exact ih p ((restrict_prem D r p).mpr ⟨hp,h⟩)
    · exact hS _ (hExt p hp h)

theorem proof_restrict (D B : Set A) (R : Set (Rule A))
    (S : Set A) (hS : ∀ a ∉ D, Derives B R a → a ∈ S) :
    ∀ a ∈ D, Derives B R a → Derives (B ∩ D) (Reduced D S R) a := by
  intro a ha h
  induction h with
  | base hb => exact Derives.base ⟨hb,ha⟩
  | step r hr hd ih =>
    rw [← restrict_concl D r]
    refine Derives.step (restrictRule D r) ?_ ?_
    · exact ⟨r,hr,ha,fun p hp hn => hS p hn (hd p hp),rfl⟩
    · intro p hp
      have hp' := (restrict_prem D r p).mp hp
      exact ih p hp'.1 hp'.2

theorem local_rederivation_exact {B B' : Set A} {R R' : Set (Rule A)}
    (D : Set A) (hB : ∀ a ∉ D, a ∈ B ↔ a ∈ B')
    (hR : ∀ r : Rule A, r.concl ∉ D → (r ∈ R ↔ r ∈ R'))
    (hc : ForwardClosed D (R ∪ R')) :
    ∀ a, Derives B' R' a ↔
      (a ∉ D ∧ Derives B R a) ∨
      Derives (B' ∩ D) (Reduced D {x | x ∉ D ∧ Derives B R x} R') a := by
  intro a
  have hout := unchanged_outside_iff D hB hR hc
  constructor
  · intro hd
    by_cases ha : a ∈ D
    · exact Or.inr (proof_restrict D B' R' {x | x ∉ D ∧ Derives B R x} (fun x hx hdx => ⟨hx,(hout x hx).mpr hdx⟩) a ha hd)
    · exact Or.inl ⟨ha,(hout a ha).mpr hd⟩
  · rintro (⟨ha,hd⟩ | hd)
    · exact (hout a ha).mp hd
    · exact reduced_proof_lift D _ B' R' (fun x hx => (hout x hx.1).mp hx.2) a hd

theorem derive_empty_no_base (R : Set (Rule A))
    (hn : ∀ r ∈ R, r.prem.Nonempty) :
    ∀ a, ¬ Derives ∅ R a := by
  intro a hd
  induction hd with
  | base h => exact h.elim
  | step r hr _ ih =>
    obtain ⟨p,hp⟩ := hn r hr
    exact ih p hp

end RuleRepair
end IncrementalNative


namespace IncrementalNative

section ActualCut
universe u v w
variable {X : Type u} {Z : Type v} {B : Type w} {C : Type*}

def MatchJoin (A : Set X) (E : Set Z) (q : X → C) (r : Z → C) : Set (X × Z) :=
  {p | p.1 ∈ A ∧ p.2 ∈ E ∧ q p.1 = r p.2}

def Residual (A : Set X) (E : Set Z) (q : X → C) (r : Z → C) : Set Z :=
  {z | z ∈ E ∧ r z ∈ q '' A}

theorem residual_exact (A : Set X) (E : Set Z) (q : X → C) (r : Z → C) :
    Prod.snd '' MatchJoin A E q r = Residual A E q r := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy,hq⟩,rfl⟩
    exact ⟨hy,x,hx,hq⟩
  · rintro ⟨hz,x,hx,hq⟩
    exact ⟨(x,z),⟨hx,hz,hq⟩,rfl⟩

theorem cached_cut_projection (A : Set X) (q : X → B) (p : B → C) :
    p '' (q '' A) = (p ∘ q) '' A := by rw [Set.image_image]; rfl

theorem cached_cut_residual (A : Set X) (E : Set Z) (q : X → B) (p : B → C)
    (r : Z → C) :
    Prod.snd '' MatchJoin A E (p ∘ q) r =
      {z | z ∈ E ∧ r z ∈ p '' (q '' A)} := by
  rw [residual_exact,cached_cut_projection]
  rfl

def ActualFibres (A : Set X) (q : X → C) (c : C) : Set X :=
  {x | x ∈ A ∧ q x = c}

def match_fibre_equiv (A : Set X) (E : Set Z) (q : X → C) (r : Z → C) :
    {p // p ∈ MatchJoin A E q r} ≃
      (Σ z : {z // z ∈ Residual A E q r}, {x // x ∈ ActualFibres A q (r z.1)}) where
  toFun p :=
    ⟨⟨p.1.2,p.2.2.1,p.1.1,p.2.1,p.2.2.2⟩,⟨p.1.1,p.2.1,p.2.2.2⟩⟩
  invFun p := ⟨(p.2.1,p.1.1),p.2.2.1,p.1.2.1,p.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def reindex_actual_fibre (A : Set X) (q : X → B) (p : B → C) (c : C) :
    {x // x ∈ ActualFibres A (p ∘ q) c} ≃
      (Σ b : {b // b ∈ q '' A ∧ p b = c}, {x // x ∈ ActualFibres A q b.1}) where
  toFun x := ⟨⟨q x.1,⟨x.1,x.2.1,rfl⟩,x.2.2⟩,⟨x.1,x.2.1,rfl⟩⟩
  invFun p' := ⟨p'.2.1,p'.2.2.1,by
    change p (q p'.2.1) = c
    rw [p'.2.2.2]
    exact p'.1.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p' := by
    rcases p' with ⟨⟨b,hb⟩,⟨x,hx,hqx⟩⟩
    change q x = b at hqx
    subst b
    rfl

theorem exact_cached_witness_projection (A : Set X) (E : Set Z) (q : X → B)
    (p : B → C) (r : Z → C) (T : Set Z) :
    {j ∈ MatchJoin A E (p ∘ q) r | j.2 ∈ T} =
      {j | j.2 ∈ Residual A E (p ∘ q) r ∩ T ∧
        j.1 ∈ ActualFibres A (p ∘ q) (r j.2)} := by
  ext j
  constructor
  · rintro ⟨⟨ha,he,hq⟩,ht⟩
    exact ⟨⟨⟨he,j.1,ha,hq⟩,ht⟩,ha,hq⟩
  · rintro ⟨⟨⟨he,_⟩,ht⟩,ha,hq⟩
    exact ⟨⟨ha,he,hq⟩,ht⟩

end ActualCut

section MultiCut
variable {I Z : Type*} {X C : I → Type*}

def MultiResidual (A : ∀ i, Set (X i)) (E : Set Z)
    (q : ∀ i, X i → C i) (r : ∀ i, Z → C i) : Set Z :=
  {z | z ∈ E ∧ ∀ i, r i z ∈ q i '' A i}

def MultiJoin (A : ∀ i, Set (X i)) (E : Set Z)
    (q : ∀ i, X i → C i) (r : ∀ i, Z → C i) : Set ((∀ i, X i) × Z) :=
  {p | p.2 ∈ E ∧ ∀ i, p.1 i ∈ A i ∧ q i (p.1 i) = r i p.2}

theorem multi_cut_projection_exact (A : ∀ i, Set (X i)) (E : Set Z)
    (q : ∀ i, X i → C i) (r : ∀ i, Z → C i) :
    Prod.snd '' MultiJoin A E q r = MultiResidual A E q r := by
  classical
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hy,hx⟩,rfl⟩
    exact ⟨hy,fun i => ⟨x i,(hx i).1,(hx i).2⟩⟩
  · rintro ⟨hz,hq⟩
    choose x hx hqx using hq
    exact ⟨(x,z),⟨hz,fun i => ⟨hx i,hqx i⟩⟩,rfl⟩

def multi_cut_all_fibres (A : ∀ i, Set (X i)) (E : Set Z)
    (q : ∀ i, X i → C i) (r : ∀ i, Z → C i) :
    {p // p ∈ MultiJoin A E q r} ≃
      (Σ z : {z // z ∈ MultiResidual A E q r},
        ∀ i, {x // x ∈ ActualFibres (A i) (q i) (r i z.1)}) where
  toFun p := ⟨⟨p.1.2,p.2.1,fun i =>
      ⟨p.1.1 i,(p.2.2 i).1,(p.2.2 i).2⟩⟩,fun i =>
      ⟨p.1.1 i,(p.2.2 i).1,(p.2.2 i).2⟩⟩
  invFun p := ⟨(fun i => (p.2 i).1,p.1.1),p.1.2.1,fun i => (p.2 i).2⟩
  left_inv p := by
    rcases p with ⟨⟨x,z⟩,h⟩
    rfl
  right_inv p := by
    rcases p with ⟨z,x⟩
    rfl

end MultiCut

section ScopeCut
variable {F I : Type*}

def ScopeUnion (S : F → Set I) (A : Set F) : Set I :=
  {i | ∃ f ∈ A, i ∈ S f}

def Cut (S : F → Set I) (Fset A : Set F) (Q : Set I) : Set I :=
  ScopeUnion S A ∩ (Q ∪ ScopeUnion S (Fset \ A))

theorem cross_scope_in_cut (S : F → Set I) (Fset A : Set F) (Q : Set I)
    {f g : F} {i : I} (hf : f ∈ A) (hg : g ∈ Fset \ A)
    (hi : i ∈ S f) (hj : i ∈ S g) :
    i ∈ Cut S Fset A Q := ⟨⟨f,hf,hi⟩,Or.inr ⟨g,hg,hj⟩⟩

theorem cut_output_pins (S : F → Set I) (Fset A : Set F) (Q : Set I)
    {f : F} {i : I} (hf : f ∈ A) (hi : i ∈ S f) (hq : i ∈ Q) :
    i ∈ Cut S Fset A Q := ⟨⟨f,hf,hi⟩,Or.inl hq⟩

theorem covered_cut_preserves_overlap (S : F → Set I) (Fset A : Set F) (Q B : Set I)
    (h : Cut S Fset A Q ⊆ B)
    {O : I → Type*} (x y : ∀ i, O i) (hB : ∀ i ∈ B, x i = y i) :
    ∀ f ∈ A, ∀ g ∈ Fset \ A, ∀ i ∈ S f ∩ S g, x i = y i :=
  fun _ hf _ hg i hi => hB i (h (cross_scope_in_cut S Fset A Q hf hg hi.1 hi.2))

end ScopeCut
end IncrementalNative



namespace IncrementalNative
section SparseCut
variable {F I : Type*}

noncomputable def Incid (S : F → Set I) (A : Finset F) (i : I) : Finset F := by
  classical exact A.filter (fun f => i ∈ S f)

theorem mem_incid (S : F → Set I) (A : Finset F) (i : I) (f : F) :
    f ∈ Incid S A i ↔ f ∈ A ∧ i ∈ S f := by
  classical simp [Incid]

theorem incid_mono (S : F → Set I) {A T : Finset F} (h : A ⊆ T) (i : I) :
    Incid S A i ⊆ Incid S T i := by
  intro f hf
  rcases (mem_incid S A i f).mp hf with ⟨hA,hi⟩
  exact (mem_incid S T i f).mpr ⟨h hA,hi⟩

theorem incidence_outside_iff (S : F → Set I) (A T : Finset F)
    (hA : A ⊆ T) (i : I) :
    (∃ f ∈ T, f ∉ A ∧ i ∈ S f) ↔ (Incid S A i).card < (Incid S T i).card := by
  constructor
  · rintro ⟨f,hf,hn,hi⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨incid_mono S hA i,?_⟩
    intro he
    have hf' := (mem_incid S T i f).mpr ⟨hf,hi⟩
    rw [← he] at hf'
    exact hn ((mem_incid S A i f).mp hf').1
  · intro hl
    have hnot : ¬ Incid S T i ⊆ Incid S A i := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨f,hf,hn⟩ := Finset.not_subset.mp hnot
    obtain ⟨hT,hs⟩ := (mem_incid S T i f).mp hf
    exact ⟨f,hT,fun ha => hn ((mem_incid S A i f).mpr ⟨ha,hs⟩),hs⟩

theorem unchanged_region_incidence (S S' : F → Set I) (A : Finset F)
    (hscope : ∀ f ∈ A, S f = S' f) (i : I) :
    Incid S A i = Incid S' A i := by
  ext f
  rw [mem_incid,mem_incid]
  constructor
  · rintro ⟨hf,hi⟩
    exact ⟨hf,hscope f hf ▸ hi⟩
  · rintro ⟨hf,hi⟩
    exact ⟨hf,(hscope f hf).symm ▸ hi⟩

theorem hidden_old_all_in_region (S : F → Set I) (A T : Finset F)
    (hA : A ⊆ T) (Q B : Set I)
    (hcover : Cut S (T : Set F) (A : Set F) Q ⊆ B)
    (i : I) (hi : i ∈ ScopeUnion S (A : Set F)) (hn : i ∉ B) :
    Incid S A i = Incid S T i ∧ i ∉ Q := by
  refine ⟨?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le (incid_mono S hA i)
    apply le_of_not_gt
    intro hlt
    obtain ⟨f,hf,hna,hsi⟩ := (incidence_outside_iff S A T hA i).mpr hlt
    exact hn (hcover ⟨hi,Or.inr ⟨f,⟨hf,hna⟩,hsi⟩⟩)
  · intro hq
    exact hn (hcover ⟨hi,Or.inl hq⟩)

theorem scope_union_unchanged (S S' : F → Set I) (A : Finset F)
    (hscope : ∀ f ∈ A, S f = S' f) :
    ScopeUnion S (A : Set F) = ScopeUnion S' (A : Set F) := by
  ext i
  constructor <;> rintro ⟨f,hf,hi⟩
  · exact ⟨f,hf,hscope f hf ▸ hi⟩
  · exact ⟨f,hf,(hscope f hf).symm ▸ hi⟩

def NewDemand (S S' : F → Set I) (T T' : Finset F) (Q Q' : Set I) : Set I :=
  {i | (Incid S T i).card < (Incid S' T' i).card ∨ i ∈ Q' \ Q}

theorem hidden_new_cut_iff (S S' : F → Set I) (A T T' : Finset F)
    (hA : A ⊆ T) (hA' : A ⊆ T') (hscope : ∀ f ∈ A, S f = S' f)
    (Q Q' B : Set I) (hcover : Cut S (T : Set F) (A : Set F) Q ⊆ B)
    (i : I) (hi : i ∈ ScopeUnion S (A : Set F)) (hn : i ∉ B) :
    i ∈ Cut S' (T' : Set F) (A : Set F) Q' ↔ i ∈ NewDemand S S' T T' Q Q' := by
  obtain ⟨he,hQ⟩ := hidden_old_all_in_region S A T hA Q B hcover i hi hn
  have he' : Incid S' A i = Incid S T i := (unchanged_region_incidence S S' A hscope i).symm.trans he
  have hs' : i ∈ ScopeUnion S' (A : Set F) := (scope_union_unchanged S S' A hscope) ▸ hi
  constructor
  · rintro ⟨_,hq | hout⟩
    · exact Or.inr ⟨hq,hQ⟩
    · obtain ⟨f,hf,hs⟩ := hout
      have hl := (incidence_outside_iff S' A T' hA' i).mp ⟨f,hf.1,hf.2,hs⟩
      rw [he'] at hl
      exact Or.inl hl
  · intro h
    refine ⟨hs',?_⟩
    rcases h with hl | hq
    · have hl' : (Incid S' A i).card < (Incid S' T' i).card := by rw [he']; exact hl
      obtain ⟨f,hf,hnA,hs⟩ := (incidence_outside_iff S' A T' hA' i).mpr hl'
      exact Or.inr ⟨f,⟨hf,hnA⟩,hs⟩
    · exact Or.inl hq.1

theorem sparse_cut_valid_iff (S S' : F → Set I) (A T T' : Finset F)
    (hA : A ⊆ T) (hA' : A ⊆ T') (hscope : ∀ f ∈ A, S f = S' f)
    (Q Q' B : Set I) (hcover : Cut S (T : Set F) (A : Set F) Q ⊆ B) :
    Cut S' (T' : Set F) (A : Set F) Q' ⊆ B ↔
      Disjoint (ScopeUnion S (A : Set F) \ B) (NewDemand S S' T T' Q Q') := by
  rw [Set.disjoint_left]
  constructor
  · intro h i hi hnew
    exact hi.2 (h ((hidden_new_cut_iff S S' A T T' hA hA' hscope Q Q' B hcover i hi.1 hi.2).mpr hnew))
  · intro h i hi
    by_contra hn
    have hs : i ∈ ScopeUnion S (A : Set F) := (scope_union_unchanged S S' A hscope).symm ▸ hi.1
    exact h ⟨hs,hn⟩
      ((hidden_new_cut_iff S S' A T T' hA hA' hscope Q Q' B hcover i hs hn).mp hi)

end SparseCut

section Frontier
variable {F : Type*}

def Laminar (L : Set (Set F)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def MaxFrontier (E : Set (Set F)) : Set (Set F) :=
  {A | Maximal (fun B => B ∈ E) A}

theorem every_eligible_covered (E : Set (Set F)) (hFin : E.Finite) {A : Set F} (ha : A ∈ E) :
    ∃ B ∈ MaxFrontier E, A ⊆ B := by
  obtain ⟨B,hsub,hmax⟩ := hFin.exists_le_maximal ha
  exact ⟨B,hmax,hsub⟩

theorem maximal_frontier_disjoint (E : Set (Set F)) (hL : Laminar E) :
    (MaxFrontier E).Pairwise Disjoint := by
  intro A ha B hb hne
  rcases hL A ha.prop B hb.prop with hAB | hBA | hd
  · exact False.elim (hne (subset_antisymm hAB (ha.le_of_ge hb.prop hAB)))
  · exact False.elim (hne (subset_antisymm (hb.le_of_ge ha.prop hBA) hBA))
  · exact hd

theorem frontier_covers_all (E : Set (Set F)) (hFin : E.Finite) :
    ⋃₀ (MaxFrontier E) = ⋃₀ E := by
  apply subset_antisymm
  · intro f hf
    obtain ⟨A,ha,hfA⟩ := mem_sUnion.mp hf
    exact mem_sUnion.mpr ⟨A,ha.prop,hfA⟩
  · intro f hf
    obtain ⟨A,ha,hfA⟩ := mem_sUnion.mp hf
    obtain ⟨B,hb,hAB⟩ := every_eligible_covered E hFin ha
    exact mem_sUnion.mpr ⟨B,hb,hAB hfA⟩

theorem any_packing_refines_frontier (E P : Set (Set F)) (hFin : E.Finite)
    (hP : P ⊆ E) : ∀ A ∈ P, ∃ B ∈ MaxFrontier E, A ⊆ B :=
  fun _ ha => every_eligible_covered E hFin (hP ha)

end Frontier
end IncrementalNative



namespace IncrementalNative
section ChallengeTransport
variable {X Y : Type*}

def Containing (T : Set (Set X)) (A : Set X) : Set (Set X) := {U | U ∈ T ∧ A ⊆ U}

def Hull (T : Set (Set X)) (A : Set X) : Set X := {x | ∀ U ∈ Containing T A, x ∈ U}

theorem hull_inflationary (T : Set (Set X)) (A : Set X) : A ⊆ Hull T A :=
  fun _ ha _ hU => hU.2 ha

theorem hull_mono (T : Set (Set X)) {A B : Set X} (h : A ⊆ B) :
    Hull T A ⊆ Hull T B :=
  fun _ hx U hU => hx U ⟨hU.1,h.trans hU.2⟩

theorem hull_same_summary (T : Set (Set X)) (A : Set X) :
    Containing T (Hull T A) = Containing T A := by
  ext U
  constructor
  · intro h
    exact ⟨h.1,(hull_inflationary T A).trans h.2⟩
  · intro h
    exact ⟨h.1,fun _ hx => hx U h⟩

theorem equal_summary_equal_hull (T : Set (Set X)) {A B : Set X}
    (h : Containing T A = Containing T B) : Hull T A = Hull T B := by
  unfold Hull
  rw [h]

def ImageR (E : X → Y → Prop) (A : Set X) : Set Y := {y | ∃ x ∈ A, E x y}

def AllPred (E : X → Y → Prop) (V : Set Y) : Set X := {x | ∀ y, E x y → y ∈ V}

def Edited (E : X → Y → Prop) (A : Set X) (B : Set Y) : Set Y := ImageR E A ∪ B

theorem edit_challenge_exact (E : X → Y → Prop) (A : Set X) (B V : Set Y) :
    Edited E A B ⊆ V ↔ B ⊆ V ∧ A ⊆ AllPred E V := by
  constructor
  · intro h
    refine ⟨fun _ hy => h (Or.inr hy),?_⟩
    intro x hx y he
    exact h (Or.inl ⟨x,hx,he⟩)
  · rintro ⟨hB,hA⟩ y (⟨x,hx,he⟩ | hy)
    · exact hA hx y he
    · exact hB hy

theorem old_summary_replacement_suff (T : Set (Set X)) (V : Set X)
    (hV : Hull T V ⊆ V) (A : Set X) :
    A ⊆ V ↔ Hull T A ⊆ V :=
  ⟨fun h => (hull_mono T h).trans hV,fun h => (hull_inflationary T A).trans h⟩

theorem summary_transport_characterization (T : Set (Set X))
    (E : X → Y → Prop) (B V : Set Y) :
    (∀ A A' : Set X, A.Nonempty → A'.Nonempty →
      Containing T A = Containing T A' →
        (Edited E A B ⊆ V ↔ Edited E A' B ⊆ V)) ↔
    ¬ B ⊆ V ∨ AllPred E V = ∅ ∨ Hull T (AllPred E V) ⊆ AllPred E V := by
  classical
  constructor
  · intro h
    by_cases hb : B ⊆ V
    · right
      by_cases hem : AllPred E V = ∅
      · exact Or.inl hem
      · right
        have hn : (AllPred E V).Nonempty := Set.nonempty_iff_ne_empty.mpr hem
        have hn' := hn.mono (hull_inflationary T (AllPred E V))
        have hEq := h _ _ hn hn' (hull_same_summary T (AllPred E V)).symm
        have hp : Edited E (AllPred E V) B ⊆ V :=
          (edit_challenge_exact E _ _ _).mpr ⟨hb,subset_rfl⟩
        exact ((edit_challenge_exact E _ _ _).mp (hEq.mp hp)).2
    · exact Or.inl hb
  · intro h A A' ha ha' hs
    rw [edit_challenge_exact,edit_challenge_exact]
    rcases h with hB | hE | hC
    · simp [hB]
    · rw [hE]
      have hn : ¬ A ⊆ ∅ := fun h => (Set.not_nonempty_empty (ha.mono h))
      have hn' : ¬ A' ⊆ ∅ := fun h => (Set.not_nonempty_empty (ha'.mono h))
      simp [hn,hn']
    · rw [old_summary_replacement_suff T _ hC A,
        old_summary_replacement_suff T _ hC A',equal_summary_equal_hull T hs]

theorem no_birth_edit_empty_iff (E : X → Y → Prop) (A : Set X) :
    Edited E A ∅ = ∅ ↔ A ⊆ AllPred E ∅ := by
  rw [← Set.subset_empty_iff,edit_challenge_exact]
  simp

theorem edited_menu_all_literal_witnesses (E : X → Y → Prop) (A : Set X)
    (B : Set Y) (y : Y) :
    y ∈ Edited E A B ↔ (∃ x ∈ A, E x y) ∨ y ∈ B := Iff.rfl

end ChallengeTransport

section OptimizerResidual
variable {X Y W : Type*}

def Winners (A : Set X) (D : Set Y) (R : X → Y → Prop) : Set X :=
  {a | a ∈ A ∧ ∀ b ∈ D, R a b}

def Defeat (A : Set X) (D : Set Y) (R : X → Y → Prop) : Set (X × Y) :=
  {p | p.1 ∈ A ∧ p.2 ∈ D ∧ ¬ R p.1 p.2}

theorem sound_candidate_filter (A : Set X) (D : Set Y) (R : X → Y → Prop)
    (T : Set X) (hT : ∀ a ∈ A, a ∉ T → ∃ b ∈ D, ¬R a b) :
    Winners A D R ⊆ T := by
  intro a ha
  by_contra hn
  obtain ⟨b,hb,hbad⟩ := hT a ha.1 hn
  exact hbad (ha.2 b hb)

theorem defeat_projection_exact (A : Set X) (D : Set Y) (R : X → Y → Prop) :
    Winners A D R = A \ Prod.fst '' Defeat A D R := by
  classical
  ext a
  constructor
  · rintro ⟨ha,hR⟩
    refine ⟨ha,?_⟩
    rintro ⟨⟨x,b⟩,⟨_,hb,hn⟩,rfl⟩
    exact hn (hR b hb)
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    intro b hb
    by_contra hR
    exact hn ⟨(a,b),⟨ha,hb,hR⟩,rfl⟩

theorem filtered_defeat_exact (A : Set X) (D : Set Y) (R : X → Y → Prop)
    (T : Set X) (hT : ∀ a ∈ A, a ∉ T → ∃ b ∈ D, ¬R a b) :
    Winners A D R = (A ∩ T) \ Prod.fst '' Defeat (A ∩ T) D R := by
  rw [← defeat_projection_exact]
  ext a
  constructor
  · intro h
    exact ⟨⟨h.1,sound_candidate_filter A D R T hT h⟩,h.2⟩
  · rintro ⟨⟨ha,_⟩,h⟩
    exact ⟨ha,h⟩

theorem all_tests_filter_exact (A : Set X) (D : Set Y) (R : X → Y → Prop)
    (J : Type*) (T : J → Set X)
    (hT : ∀ j, ∀ a ∈ A, a ∉ T j → ∃ b ∈ D, ¬R a b) :
    Winners A D R = (A ∩ ⋂ j, T j) \ Prod.fst '' Defeat (A ∩ ⋂ j, T j) D R := by
  apply filtered_defeat_exact
  intro a ha hn
  classical
  simp only [mem_iInter,not_forall] at hn
  obtain ⟨j,hj⟩ := hn
  exact hT j a ha hj

theorem actual_native_all_witness_reconstruct (A : Set W) (D : Set Y)
    (q : W → X) (R : X → Y → Prop) :
    Winners A D (fun a b => R (q a) b) =
      {a ∈ A | q a ∈ Winners (q '' A) D R} := by
  ext a
  constructor
  · rintro ⟨ha,hR⟩
    exact ⟨ha,⟨⟨a,ha,rfl⟩,hR⟩⟩
  · rintro ⟨ha,_,hR⟩
    exact ⟨ha,hR⟩

theorem actual_native_optimizer_image (A : Set W) (D : Set Y)
    (q : W → X) (R : X → Y → Prop) :
    q '' Winners A D (fun a b => R (q a) b) = Winners (q '' A) D R := by
  ext x
  constructor
  · rintro ⟨a,⟨ha,hR⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hR⟩
  · rintro ⟨⟨a,ha,rfl⟩,hR⟩
    exact ⟨a,⟨ha,hR⟩,rfl⟩

theorem optimizer_rival_image_exact (A : Set X) (B : Set W)
    (q : W → Y) (R : X → Y → Prop) :
    Winners A B (fun a b => R a (q b)) = Winners A (q '' B) R := by
  ext a
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact h b hb
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun b hb => h (q b) ⟨b,hb,rfl⟩⟩

end OptimizerResidual
end IncrementalNative



namespace IncrementalNative
section Examples

abbrev Bits := Fin 3 → Bool

def x0 : Bits := ![true,false,false]
def y0 : Bits := ![false,true,false]
def x1 : Bits := ![true,false,true]
def y1 : Bits := ![false,true,true]

def CubeR (x y : Bits) : Prop :=
  (∀ i, x i = false ∨ y i = true) ∨ (x=x0 ∧ y=y0)

def MixOne (i : Fin 3) (x y : Bits) : Bits :=
  fun j => if j=i then y j else x j

theorem cube_reflexive : Reflexive CubeR := by
  intro x
  apply Or.inl
  intro i
  cases x i <;> simp

theorem cube_local_law :
    ∀ (x y : Bits) (i : Fin 3), CubeR x (MixOne i x y) ↔
      (x i = false ∨ y i = true) := by
  unfold CubeR MixOne x0 y0
  decide

theorem cube_joint_survival :
    ∀ x y : Bits, (∀ i, CubeR x (MixOne i x y)) → CubeR x y := by
  intro x y h
  exact Or.inl (fun i => (cube_local_law x y i).mp (h i))

theorem cube_coarsened_portability_fails :
    CubeR x0 y0 ∧ ¬ CubeR x1 y1 ∧
    x0 0=x1 0 ∧ x0 1=x1 1 ∧ y0 0=y1 0 ∧ y0 1=y1 1 ∧
    x0 2=y0 2 ∧ x1 2=y1 2 := by
  unfold CubeR x0 y0 x1 y1
  decide

theorem unexported_cut_obstruction :
    (fun _ : Bool => ()) '' ({false} : Set Bool) =
      (fun _ : Bool => ()) '' ({true} : Set Bool) ∧
    ({false} : Set Bool) ∩ {true} = ∅ ∧
    (({true} : Set Bool) ∩ {true}).Nonempty := by
  refine ⟨?_,?_,?_⟩
  · simp
  · ext b
    cases b <;> simp
  · exact ⟨true,by simp⟩

def BoolLe (x y : Bool) : Prop := x=false ∨ y=true

theorem stale_optimizer_mask :
    Winners (univ : Set Bool) univ BoolLe = {false} ∧
    Winners ({true} : Set Bool) {true} BoolLe = {true} := by
  constructor
  · ext b
    cases b
    · simp [Winners,BoolLe]
    · constructor
      · intro hb
        have h := hb.2 false (mem_univ false)
        simp [BoolLe] at h
      · simp
  · ext b
    cases b <;> simp [Winners,BoolLe]

end Examples
end IncrementalNative
