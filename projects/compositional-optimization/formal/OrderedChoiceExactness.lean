import Mathlib

/- Heterogeneous ordered grade core. Actual lower-set relations, genuine
   shared vs independent finite occurrence arguments, and ideal repair.
   The source chart, categorical/nonthin proof transport and original
   candidate qualification remain separately stated written obligations. -/

namespace Confluence.Heterogeneous
noncomputable section
open Set
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

def Lower {P : Type*} [Preorder P] (A : Set P) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ≤ a → b ∈ A

def Upper {P : Type*} [Preorder P] (A : Set P) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → a ≤ b → b ∈ A

def Dir {P : Type*} [Preorder P] (A : Set P) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, a ≤ c ∧ b ≤ c

def down {P : Type*} [Preorder P] (A : Set P) : Set P :=
  {x | ∃ a ∈ A, x ≤ a}

theorem down_lower {P : Type*} [Preorder P] (A : Set P) : Lower (down A) := by
  rintro a b ⟨c,hc,hac⟩ hba
  exact ⟨c,hc,hba.trans hac⟩

theorem subset_down {P : Type*} [Preorder P] (A : Set P) : A ⊆ down A :=
  fun a ha => ⟨a,ha,le_rfl⟩

theorem down_eq {P : Type*} [Preorder P] {A : Set P} (h : Lower A) : down A = A := by
  apply Subset.antisymm
  · rintro a ⟨b,hb,hab⟩
    exact h hb hab
  · exact subset_down A

structure LowerMap (P Q : Type*) [Preorder P] [Preorder Q] where
  run : P → Set Q
  lower : ∀ p, Lower (run p)
  mono : Monotone run

namespace LowerMap
variable {P Q T U : Type*} [Preorder P] [Preorder Q] [Preorder T] [Preorder U]

@[ext] theorem ext_run {R S : LowerMap P Q} (h : ∀ p, R.run p = S.run p) : R = S := by
  cases R with
  | mk r rl rm =>
    cases S with
    | mk s sl sm =>
      have he : r = s := funext h
      subst s
      rfl

def idMap (P : Type*) [Preorder P] : LowerMap P P where
  run p := Iic p
  lower _ := fun _ _ h h' => h'.trans h
  mono := fun _ _ h _ ha => ha.trans h

def graph (f : P → Q) (hf : Monotone f) : LowerMap P Q where
  run p := Iic (f p)
  lower _ := fun _ _ h h' => h'.trans h
  mono := fun _ _ h _ ha => ha.trans (hf h)

def comp (R : LowerMap P Q) (S : LowerMap Q T) : LowerMap P T where
  run p := {t | ∃ q ∈ R.run p, t ∈ S.run q}
  lower := by
    rintro p t t' ⟨q,hq,ht⟩ hle
    exact ⟨q,hq,S.lower q ht hle⟩
  mono := by
    rintro p p' hp t ⟨q,hq,ht⟩
    exact ⟨q,R.mono hp hq,ht⟩

def tensor (R : LowerMap P Q) (S : LowerMap T U) :
    LowerMap (P × T) (Q × U) where
  run p := R.run p.1 ×ˢ S.run p.2
  lower := by
    rintro p a b ⟨ha,hb⟩ hab
    exact ⟨R.lower _ ha hab.1,S.lower _ hb hab.2⟩
  mono := by
    rintro p q hp a ⟨ha,hb⟩
    exact ⟨R.mono hp.1 ha,S.mono hp.2 hb⟩

def diagonal (P : Type*) [Preorder P] : LowerMap P (P × P) :=
  graph (fun p => (p,p)) (fun _ _ h => ⟨h,h⟩)

def discard (P : Type*) [Preorder P] : LowerMap P Unit :=
  graph (fun _ => ()) (fun _ _ _ => le_rfl)

def Total (R : LowerMap P Q) : Prop := ∀ p, (R.run p).Nonempty
def Directed (R : LowerMap P Q) : Prop := ∀ p, Dir (R.run p)

theorem id_comp (R : LowerMap P Q) : comp (idMap P) R = R := by
  ext p q
  change (∃ p' ≤ p, q ∈ R.run p') ↔ q ∈ R.run p
  exact ⟨fun ⟨p',hp,hq⟩ => R.mono hp hq,fun hq => ⟨p,le_rfl,hq⟩⟩

theorem comp_id (R : LowerMap P Q) : comp R (idMap Q) = R := by
  ext p q
  change (∃ q' ∈ R.run p, q ≤ q') ↔ q ∈ R.run p
  exact ⟨fun ⟨q',hq,hle⟩ => R.lower p hq hle,fun hq => ⟨q,hq,le_rfl⟩⟩

theorem comp_assoc (R : LowerMap P Q) (S : LowerMap Q T) (V : LowerMap T U) :
    comp (comp R S) V = comp R (comp S V) := by
  ext p u
  change (∃ t, (∃ q ∈ R.run p, t ∈ S.run q) ∧ u ∈ V.run t) ↔
    (∃ q ∈ R.run p, ∃ t ∈ S.run q, u ∈ V.run t)
  constructor
  · rintro ⟨t,⟨q,hq,ht⟩,hu⟩
    exact ⟨q,hq,t,ht,hu⟩
  · rintro ⟨q,hq,t,ht,hu⟩
    exact ⟨t,⟨q,hq,ht⟩,hu⟩

/-- Exact copy-law classification over the actual heterogeneous posets. -/
theorem diagonal_natural_iff (R : LowerMap P Q) :
    comp R (diagonal Q) = comp (diagonal P) (tensor R R) ↔ Directed R := by
  constructor
  · intro h p a ha b hb
    have hr : (a,b) ∈ (comp (diagonal P) (tensor R R)).run p := by
      exact ⟨(p,p),⟨le_rfl,le_rfl⟩,⟨ha,hb⟩⟩
    rw [← h] at hr
    exact hr
  · intro h
    ext p w
    change (∃ q ∈ R.run p, w.1 ≤ q ∧ w.2 ≤ q) ↔
      (∃ r : P × P, (r.1 ≤ p ∧ r.2 ≤ p) ∧
        w.1 ∈ R.run r.1 ∧ w.2 ∈ R.run r.2)
    constructor
    · rintro ⟨q,hq,h1,h2⟩
      exact ⟨(p,p),⟨le_rfl,le_rfl⟩,R.lower p hq h1,R.lower p hq h2⟩
    · rintro ⟨r,⟨hr1,hr2⟩,h1,h2⟩
      exact h p w.1 (R.mono hr1 h1) w.2 (R.mono hr2 h2)

/-- Exact discard distinguishes no choice from a chosen grade. -/
theorem discard_natural_iff (R : LowerMap P Q) :
    comp R (discard Q) = discard P ↔ Total R := by
  constructor
  · intro h p
    have hu : () ∈ (comp R (discard Q)).run p := by
      rw [h]
      change () ≤ ()
      exact le_rfl
    obtain ⟨q,hq,_⟩ := hu
    exact ⟨q,hq⟩
  · intro h
    ext p u
    cases u
    constructor
    · intro _
      change () ≤ ()
      exact le_rfl
    · intro _
      obtain ⟨q,hq⟩ := h p
      refine ⟨q,hq,?_⟩
      change () ≤ ()
      exact le_rfl

theorem comp_total (R : LowerMap P Q) (S : LowerMap Q T) (hr : Total R) (hs : Total S) :
    Total (comp R S) := by
  intro p
  obtain ⟨q,hq⟩ := hr p
  obtain ⟨t,ht⟩ := hs q
  exact ⟨t,q,hq,ht⟩

theorem comp_directed (R : LowerMap P Q) (S : LowerMap Q T)
    (hr : Directed R) (hs : Directed S) : Directed (comp R S) := by
  rintro p a ⟨q,hq,ha⟩ b ⟨q',hq',hb⟩
  obtain ⟨r,hr0,hr1,hr2⟩ := hr p q hq q' hq'
  obtain ⟨c,hc,h1,h2⟩ := hs r a (S.mono hr1 ha) b (S.mono hr2 hb)
  exact ⟨c,⟨r,hr0,hc⟩,h1,h2⟩

theorem tensor_total (R : LowerMap P Q) (S : LowerMap T U) (hr : Total R) (hs : Total S) :
    Total (tensor R S) := by
  intro p
  obtain ⟨q,hq⟩ := hr p.1
  obtain ⟨u,hu⟩ := hs p.2
  exact ⟨(q,u),hq,hu⟩

theorem tensor_directed (R : LowerMap P Q) (S : LowerMap T U)
    (hr : Directed R) (hs : Directed S) : Directed (tensor R S) := by
  rintro p a ⟨ha1,ha2⟩ b ⟨hb1,hb2⟩
  obtain ⟨q,hq,hqa,hqb⟩ := hr p.1 a.1 ha1 b.1 hb1
  obtain ⟨u,hu,hua,hub⟩ := hs p.2 a.2 ha2 b.2 hb2
  exact ⟨(q,u),⟨hq,hu⟩,⟨hqa,hua⟩,⟨hqb,hub⟩⟩

def proj1 (Q T : Type*) [Preorder Q] [Preorder T] : LowerMap (Q × T) Q :=
  graph Prod.fst (fun _ _ h => h.1)

def proj2 (Q T : Type*) [Preorder Q] [Preorder T] : LowerMap (Q × T) T :=
  graph Prod.snd (fun _ _ h => h.2)

def pairMap (R : LowerMap P Q) (S : LowerMap P T) : LowerMap P (Q × T) where
  run p := R.run p ×ˢ S.run p
  lower := by
    rintro p a b ⟨ha,hb⟩ h
    exact ⟨R.lower p ha h.1,S.lower p hb h.2⟩
  mono := by
    rintro p p' h a ⟨ha,hb⟩
    exact ⟨R.mono h ha,S.mono h hb⟩

theorem pair_total (R : LowerMap P Q) (S : LowerMap P T)
    (hr : Total R) (hs : Total S) : Total (pairMap R S) := by
  intro p
  obtain ⟨a,ha⟩ := hr p
  obtain ⟨b,hb⟩ := hs p
  exact ⟨(a,b),ha,hb⟩

theorem pair_directed (R : LowerMap P Q) (S : LowerMap P T)
    (hr : Directed R) (hs : Directed S) : Directed (pairMap R S) := by
  rintro p a ⟨ha1,ha2⟩ b ⟨hb1,hb2⟩
  obtain ⟨q,hq,hqa,hqb⟩ := hr p a.1 ha1 b.1 hb1
  obtain ⟨t,ht,hta,htb⟩ := hs p a.2 ha2 b.2 hb2
  exact ⟨(q,t),⟨hq,ht⟩,⟨hqa,hta⟩,⟨hqb,htb⟩⟩

theorem pair_proj1 (R : LowerMap P Q) (S : LowerMap P T) (hs : Total S) :
    comp (pairMap R S) (proj1 Q T) = R := by
  ext p q
  change (∃ w : Q × T, (w.1 ∈ R.run p ∧ w.2 ∈ S.run p) ∧ q ≤ w.1) ↔ _
  constructor
  · rintro ⟨w,⟨h1,h2⟩,hq⟩
    exact R.lower p h1 hq
  · intro hq
    obtain ⟨t,ht⟩ := hs p
    exact ⟨(q,t),⟨hq,ht⟩,le_rfl⟩

theorem pair_proj2 (R : LowerMap P Q) (S : LowerMap P T) (hr : Total R) :
    comp (pairMap R S) (proj2 Q T) = S := by
  ext p t
  change (∃ w : Q × T, (w.1 ∈ R.run p ∧ w.2 ∈ S.run p) ∧ t ≤ w.2) ↔ _
  constructor
  · rintro ⟨w,⟨h1,h2⟩,ht⟩
    exact S.lower p h2 ht
  · intro ht
    obtain ⟨q,hq⟩ := hr p
    exact ⟨(q,t),⟨hq,ht⟩,le_rfl⟩

/-- Universal pairing is exact, not a marginal-product assumption:
directedness of the actual joint fibre supplies the common upper pair. -/
theorem joint_eq_pair_of_projections (R : LowerMap P (Q × T)) (hr : Directed R) :
    pairMap (comp R (proj1 Q T)) (comp R (proj2 Q T)) = R := by
  ext p w
  change ((∃ a ∈ R.run p, w.1 ≤ a.1) ∧ (∃ b ∈ R.run p, w.2 ≤ b.2)) ↔ _
  constructor
  · rintro ⟨⟨a,ha,hwa⟩,⟨b,hb,hwb⟩⟩
    obtain ⟨c,hc,hac,hbc⟩ := hr p a ha b hb
    exact R.lower p hc ⟨hwa.trans hac.1,hwb.trans hbc.2⟩
  · intro hw
    exact ⟨⟨w,hw,le_rfl⟩,⟨w,hw,le_rfl⟩⟩

theorem universal_pair (R : LowerMap P Q) (S : LowerMap P T)
    (hr : Total R) (hs : Total S) (hdr : Directed R) (hds : Directed S) :
    ∃! V : LowerMap P (Q × T),
      Total V ∧ Directed V ∧ comp V (proj1 Q T) = R ∧ comp V (proj2 Q T) = S := by
  refine ⟨pairMap R S,⟨pair_total R S hr hs,pair_directed R S hdr hds,
    pair_proj1 R S hs,pair_proj2 R S hr⟩,?_⟩
  rintro V ⟨ht,hd,h1,h2⟩
  have he := joint_eq_pair_of_projections V hd
  rw [h1,h2] at he
  exact he.symm

theorem terminal_unique (R : LowerMap P Unit) (h : Total R) : R = discard P := by
  ext p u
  cases u
  constructor
  · intro _
    change () ≤ ()
    exact le_rfl
  · intro _
    obtain ⟨v,hv⟩ := h p
    simpa using hv

end LowerMap

section Hull
variable {P Q T : Type*} [SemilatticeSup P] [SemilatticeSup Q] [SemilatticeSup T]
open LowerMap

def hull (A : Set P) : Set P :=
  {x | ∃ F : Finset P, ∃ hF : F.Nonempty, (↑F : Set P) ⊆ A ∧ x ≤ F.sup' hF id}

theorem hull_lower (A : Set P) : Lower (hull A) := by
  rintro a b ⟨F,hF,hsub,ha⟩ hba
  exact ⟨F,hF,hsub,hba.trans ha⟩

theorem hull_mono {A B : Set P} (h : A ⊆ B) : hull A ⊆ hull B := by
  rintro x ⟨F,hF,hsub,hx⟩
  exact ⟨F,hF,hsub.trans h,hx⟩

theorem hull_contains (A : Set P) : A ⊆ hull A := by
  classical
  intro x hx
  refine ⟨{x},⟨x,by simp⟩,?_ ,?_⟩
  · intro y hy
    simpa using (show y = x by simpa using hy) ▸ hx
  · simp

theorem hull_nonempty {A : Set P} (h : A.Nonempty) : (hull A).Nonempty :=
  h.mono (hull_contains A)

theorem hull_empty : hull (∅ : Set P) = ∅ := by
  ext x
  constructor
  · rintro ⟨F,hF,hs,_⟩
    obtain ⟨p,hp⟩ := hF
    exact @hs p hp
  · intro h
    exact h.elim

theorem hull_directed (A : Set P) : Dir (hull A) := by
  classical
  rintro a ⟨F,hF,hFs,ha⟩ b ⟨G,hG,hGs,hb⟩
  have hFG : (F ∪ G).Nonempty := hF.mono Finset.subset_union_left
  let c := (F ∪ G).sup' hFG id
  refine ⟨c,⟨F ∪ G,hFG,?_ ,le_rfl⟩,?_ ,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hFs h
    · exact hGs h
  · exact ha.trans (Finset.sup'_mono id Finset.subset_union_left hF)
  · exact hb.trans (Finset.sup'_mono id Finset.subset_union_right hG)

theorem directed_sup_mem {A : Set P} (hl : Lower A) (hd : Dir A)
    (F : Finset P) (hF : F.Nonempty) (hsub : (↑F : Set P) ⊆ A) :
    F.sup' hF id ∈ A := by
  have hcl : ∀ a ∈ A, ∀ b ∈ A, a ⊔ b ∈ A := by
    intro a ha b hb
    obtain ⟨c,hc,h1,h2⟩ := hd a ha b hb
    exact hl hc (sup_le h1 h2)
  exact Finset.sup'_mem A hcl F hF id (fun x hx => hsub hx)

theorem hull_least {A B : Set P} (hl : Lower B) (hd : Dir B) (h : A ⊆ B) :
    hull A ⊆ B := by
  rintro x ⟨F,hF,hsub,hx⟩
  exact hl (directed_sup_mem hl hd F hF (hsub.trans h)) hx

theorem hull_eq_iff_directed {A : Set P} (hl : Lower A) : hull A = A ↔ Dir A := by
  constructor
  · intro h
    rw [← h]
    exact hull_directed A
  · intro hd
    exact Subset.antisymm (hull_least hl hd Subset.rfl) (hull_contains A)

theorem hull_idem (A : Set P) : hull (hull A) = hull A :=
  (hull_eq_iff_directed (hull_lower A)).mpr (hull_directed A)

theorem hull_same_upper_bounds (A : Set P) (u : P) :
    (∀ x ∈ hull A, x ≤ u) ↔ ∀ x ∈ A, x ≤ u := by
  constructor
  · intro h x hx
    exact h x (hull_contains A hx)
  · rintro h x ⟨F,hF,hs,hx⟩
    exact hx.trans (Finset.sup'_le hF id (fun a ha => h a (hs ha)))

theorem hull_principal (a : P) : hull (Iic a) = Iic a :=
  (hull_eq_iff_directed (fun _ _ h h' => h'.trans h)).mpr
    (fun x hx y hy => ⟨a,le_rfl,hx,hy⟩)

theorem hull_down_finset (F : Finset P) (hF : F.Nonempty) :
    hull (down (↑F : Set P)) = Iic (F.sup' hF id) := by
  apply Subset.antisymm
  · have h : down (↑F : Set P) ⊆ Iic (F.sup' hF id) := by
      rintro x ⟨f,hf,hx⟩
      exact hx.trans (Finset.le_sup' id hf)
    exact (hull_mono h).trans (le_of_eq (hull_principal _))
  · intro x hx
    exact ⟨F,hF,subset_down _,hx⟩

def JoinPrimeDemand (D : Set P) : Prop :=
  ∀ F : Finset P, ∀ hF : F.Nonempty, F.sup' hF id ∈ D → ∃ x ∈ F, x ∈ D

/-- Exact query grade retained by the least ideal repair. -/
theorem prime_hit_iff (D : Set P) (hd : Upper D) :
    (∀ A : Set P, Lower A → A.Nonempty →
      ((hull A ∩ D).Nonempty ↔ (A ∩ D).Nonempty)) ↔ JoinPrimeDemand D := by
  constructor
  · intro h F hF hj
    let A := down (↑F : Set P)
    have hF0 := hF
    obtain ⟨f,hf⟩ := hF0
    have hne : A.Nonempty := ⟨f,subset_down _ hf⟩
    have hh : (hull A ∩ D).Nonempty := by
      refine ⟨F.sup' hF id,?_ ,hj⟩
      change F.sup' hF id ∈ hull (down (↑F : Set P))
      rw [hull_down_finset F hF]
      exact le_rfl
    obtain ⟨x,hx,hxd⟩ := (h A (down_lower _) hne).mp hh
    obtain ⟨a,ha,hxa⟩ := hx
    exact ⟨a,ha,hd hxd hxa⟩
  · intro hp A hl hne
    constructor
    · rintro ⟨x,⟨F,hF,hs,hx⟩,hxd⟩
      obtain ⟨a,ha,had⟩ := hp F hF (hd hxd hx)
      exact ⟨a,hs ha,had⟩
    · rintro ⟨a,ha,had⟩
      exact ⟨a,hull_contains _ ha,had⟩

def repair (R : LowerMap P Q) : LowerMap P Q where
  run p := hull (R.run p)
  lower := fun _ => hull_lower _
  mono := fun _ _ h => hull_mono (R.mono h)

theorem repair_total (R : LowerMap P Q) (h : R.Total) : (repair R).Total :=
  fun p => hull_nonempty (h p)

theorem repair_directed (R : LowerMap P Q) : (repair R).Directed :=
  fun _ => hull_directed _

def FiniteJoinCompatible (S : LowerMap Q T) : Prop :=
  ∀ F : Finset Q, ∀ hF : F.Nonempty,
    hull (S.run (F.sup' hF id)) = hull {t | ∃ q ∈ F, t ∈ S.run q}

/-- Local finite joins suffice for exact composable ideal repair. -/
theorem repair_comp_eq (R : LowerMap P Q) (S : LowerMap Q T)
    (hR : R.Total) (hS : S.Total) (hc : FiniteJoinCompatible S) :
    comp (repair R) (repair S) = repair (comp R S) := by
  ext p t
  constructor
  · rintro ⟨q,⟨F,hF,hsub,hq⟩,ht⟩
    have hh : t ∈ hull (S.run (F.sup' hF id)) :=
      hull_mono (S.mono hq) ht
    rw [hc F hF] at hh
    exact hull_mono (fun u hu => by
      obtain ⟨r,hr,hu⟩ := hu
      exact ⟨r,hsub hr,hu⟩) hh
  · intro ht
    apply hull_least ((comp (repair R) (repair S)).lower p)
      (comp_directed (repair R) (repair S) (repair_directed R) (repair_directed S) p) _ ht
    rintro u ⟨q,hq,hu⟩
    exact ⟨q,hull_contains _ hq,hull_contains _ hu⟩

/-- A genuine constant-fibre test suffices for the converse; only this
available testing form establishes the uniform downstream requirement. -/
def constantMap (A : Set Q) (hl : Lower A) : LowerMap Unit Q where
  run _ := A
  lower _ := hl
  mono _ _ _ := Subset.rfl

theorem repair_comp_iff_joinCompatible (S : LowerMap Q T) (hS : S.Total) :
    (∀ R : LowerMap Unit Q, R.Total → comp (repair R) (repair S) = repair (comp R S)) ↔
      FiniteJoinCompatible S := by
  constructor
  · intro h F hF
    let A := down (↑F : Set Q)
    let R := constantMap A (down_lower _)
    have hF0 := hF
    obtain ⟨q,hq⟩ := hF0
    have ht : R.Total := fun _ => ⟨q,subset_down _ hq⟩
    have he := congrArg (fun m : LowerMap Unit T => m.run ()) (h R ht)
    change {t | ∃ q ∈ hull A, t ∈ hull (S.run q)} =
      hull {t | ∃ q ∈ A, t ∈ S.run q} at he
    change hull (S.run (F.sup' hF id)) = hull {t | ∃ q ∈ F, t ∈ S.run q}
    have hleft : {t | ∃ q ∈ hull A, t ∈ hull (S.run q)} =
      hull (S.run (F.sup' hF id)) := by
      ext t
      constructor
      · rintro ⟨q,hq,ht⟩
        have hle : q ≤ F.sup' hF id := by
          change q ∈ hull (down (↑F : Set Q)) at hq
          rwa [hull_down_finset F hF] at hq
        exact hull_mono (S.mono hle) ht
      · intro ht
        refine ⟨F.sup' hF id,?_ ,ht⟩
        change F.sup' hF id ∈ hull (down (↑F : Set Q))
        rw [hull_down_finset F hF]
        exact le_rfl
    have hright : {t | ∃ q ∈ A, t ∈ S.run q} =
      {t | ∃ q ∈ F, t ∈ S.run q} := by
      ext t
      constructor
      · rintro ⟨q,⟨r,hr,hqr⟩,ht⟩
        exact ⟨r,hr,S.mono hqr ht⟩
      · rintro ⟨q,hq,ht⟩
        exact ⟨q,subset_down _ hq,ht⟩
    rw [hleft,hright] at he
    exact he
  · intro h R hr
    exact repair_comp_eq R S hr hS h

end Hull


section FiniteOccurrences

variable {K : Type*} {P : K → Type*} [∀ k, Preorder (P k)]
variable {O O' : K → Type*} [∀ k, Fintype (O k)]
variable {Q : Type*} [Preorder Q]

abbrev OccArgs (P : K → Type*) (O : K → Type*) := (k : K) → O k → P k

def diagonalArgs (O : K → Type*) (a : (k : K) → P k) : OccArgs P O :=
  fun k _ => a k

def linearImage (f : OccArgs P O → Q) (A : (k : K) → Set (P k)) : Set Q :=
  {z | ∃ u : OccArgs P O, (∀ k o, u k o ∈ A k) ∧ z ≤ f u}

def diagonalImage (f : OccArgs P O → Q) (A : (k : K) → Set (P k)) : Set Q :=
  {z | ∃ a : (k : K) → P k, (∀ k, a k ∈ A k) ∧ z ≤ f (diagonalArgs O a)}

theorem linearImage_mono (f : OccArgs P O → Q) {A B : (k : K) → Set (P k)}
    (h : ∀ k, A k ⊆ B k) : linearImage f A ⊆ linearImage f B := by
  rintro z ⟨u,hu,hz⟩
  exact ⟨u,fun k o => h k (hu k o),hz⟩

theorem diagonalImage_mono (f : OccArgs P O → Q) {A B : (k : K) → Set (P k)}
    (h : ∀ k, A k ⊆ B k) : diagonalImage f A ⊆ diagonalImage f B := by
  rintro z ⟨u,hu,hz⟩
  exact ⟨u,fun k => h k (hu k),hz⟩

theorem diagonalImage_subset_linear (f : OccArgs P O → Q) (A : (k : K) → Set (P k)) :
    diagonalImage f A ⊆ linearImage f A := by
  rintro z ⟨a,ha,hz⟩
  exact ⟨diagonalArgs O a,fun k _ => ha k,hz⟩

theorem common_upper_finite {A : Set Q} (hA : A.Nonempty) (hd : Dir A)
    (F : Finset Q) (hF : (↑F : Set Q) ⊆ A) :
    ∃ a ∈ A, ∀ x ∈ F, x ≤ a := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := hA
    exact ⟨a,ha,by simp⟩
  | insert x F hx ih =>
    have hxs : x ∈ A := hF (by simp)
    obtain ⟨a,ha,hu⟩ := ih (fun r hr => hF (Finset.mem_insert_of_mem hr))
    obtain ⟨b,hb,hxb,hab⟩ := hd x hxs a ha
    refine ⟨b,hb,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with h|h
    · subst r
      exact hxb
    · exact (hu r h).trans hab

/-- With actual nonempty directed grade fibres, every mixed finite
occurrence value is dominated by one genuinely common choice per label. -/
theorem directed_linear_eq_diagonal (f : OccArgs P O → Q) (hf : Monotone f)
    (A : (k : K) → Set (P k)) (hne : ∀ k, (A k).Nonempty)
    (hd : ∀ k, Dir (A k)) : linearImage f A = diagonalImage f A := by
  classical
  apply Subset.antisymm _ (diagonalImage_subset_linear f A)
  rintro z ⟨u,hu,hz⟩
  have hh : ∀ k, ∃ a ∈ A k, ∀ o : O k, u k o ≤ a := by
    intro k
    let F := Finset.univ.image (u k)
    have hs : (↑F : Set (P k)) ⊆ A k := by
      intro x hx
      obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hx
      exact hu k o
    obtain ⟨a,ha,hup⟩ := common_upper_finite (hne k) (hd k) F hs
    exact ⟨a,ha,fun o => hup _ (Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩)⟩
  choose a ha hup using hh
  exact ⟨a,ha,hz.trans (hf (fun k o => hup k o))⟩

/-- The occurrence multiplicity supplies the finite support bound; an
unused declared variable retains a genuine choice rather than dropping
the source's nonempty domain requirement. -/
theorem exists_small_support (A : (k : K) → Set (P k))
    (hne : ∀ k, (A k).Nonempty) (u : OccArgs P O)
    (hu : ∀ k o, u k o ∈ A k) :
    ∃ F : (k : K) → Finset (P k),
      (∀ k, (F k).Nonempty) ∧
      (∀ k, (F k).card ≤ max 1 (Fintype.card (O k))) ∧
      (∀ k, (↑(F k) : Set (P k)) ⊆ A k) ∧
      ∀ k o, u k o ∈ F k := by
  classical
  have hh : ∀ k, ∃ F : Finset (P k), F.Nonempty ∧
      F.card ≤ max 1 (Fintype.card (O k)) ∧
      (↑F : Set (P k)) ⊆ A k ∧ ∀ o : O k, u k o ∈ F := by
    intro k
    let F := Finset.univ.image (u k)
    by_cases hF : F.Nonempty
    · refine ⟨F,hF,?_ ,?_ ,?_⟩
      · exact (Finset.card_image_le.trans_eq Finset.card_univ).trans (le_max_right _ _)
      · intro x hx
        obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hx
        exact hu k o
      · intro o
        exact Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
    · obtain ⟨a,ha⟩ := hne k
      refine ⟨{a},⟨a,by simp⟩,by simp,?_ ,?_⟩
      · intro x hx
        have he : x = a := by simpa using hx
        exact he ▸ ha
      · intro o
        exfalso
        exact hF ⟨u k o,Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩⟩
  choose F hF using hh
  exact ⟨F,fun k => (hF k).1,fun k => (hF k).2.1,
    fun k => (hF k).2.2.1,fun k => (hF k).2.2.2⟩

theorem small_support_lift_inclusion_iff [∀ k, Fintype (O' k)]
    (f : OccArgs P O → Q) (g : OccArgs P O' → Q) :
    (∀ A : (k : K) → Set (P k), (∀ k, Lower (A k)) →
        (∀ k, (A k).Nonempty) → linearImage f A ⊆ linearImage g A) ↔
    (∀ F : (k : K) → Finset (P k), (∀ k, (F k).Nonempty) →
      (∀ k, (F k).card ≤ max 1 (Fintype.card (O k))) →
        linearImage f (fun k => down (↑(F k) : Set (P k))) ⊆
        linearImage g (fun k => down (↑(F k) : Set (P k)))) := by
  constructor
  · intro h F hn hc
    apply h _ (fun k => down_lower _) _
    intro k
    obtain ⟨a,ha⟩ := hn k
    exact ⟨a,subset_down _ ha⟩
  · intro h A hl hn z hz
    obtain ⟨u,hu,hle⟩ := hz
    obtain ⟨F,hF,hcard,hsub,huF⟩ := exists_small_support A hn u hu
    have hsmall : z ∈ linearImage f (fun k => down (↑(F k) : Set (P k))) :=
      ⟨u,fun k o => subset_down _ (huF k o),hle⟩
    apply linearImage_mono g (A := fun k => down (↑(F k) : Set (P k))) (B := A) _ (h F hF hcard hsmall)
    rintro k a ⟨b,hb,hab⟩
    exact hl k (hsub k hb) hab

theorem small_support_diagonal_iff (f : OccArgs P O → Q) :
    (∀ A : (k : K) → Set (P k), (∀ k, Lower (A k)) →
      (∀ k, (A k).Nonempty) → linearImage f A = diagonalImage f A) ↔
    (∀ F : (k : K) → Finset (P k), (∀ k, (F k).Nonempty) →
      (∀ k, (F k).card ≤ max 1 (Fintype.card (O k))) →
        linearImage f (fun k => down (↑(F k) : Set (P k))) ⊆
        diagonalImage f (fun k => down (↑(F k) : Set (P k)))) := by
  constructor
  · intro h F hF hcard
    have hn : ∀ k, (down (↑(F k) : Set (P k))).Nonempty := by
      intro k
      obtain ⟨a,ha⟩ := hF k
      exact ⟨a,subset_down _ ha⟩
    rw [h _ (fun k => down_lower _) hn]
  · intro h A hl hn
    apply Subset.antisymm _ (diagonalImage_subset_linear f A)
    rintro z ⟨u,hu,hz⟩
    obtain ⟨F,hF,hcard,hsub,huF⟩ := exists_small_support A hn u hu
    have hsmall : z ∈ linearImage f (fun k => down (↑(F k) : Set (P k))) :=
      ⟨u,fun k o => subset_down _ (huF k o),hz⟩
    apply diagonalImage_mono f (A := fun k => down (↑(F k) : Set (P k))) (B := A) _ (h F hF hcard hsmall)
    rintro k a ⟨b,hb,hab⟩
    exact hl k (hsub k hb) hab

end FiniteOccurrences

section IdealOccurrences
variable {K : Type*} [Fintype K] {P : K → Type*} [∀ k, Preorder (P k)]
variable {O : K → Type*} [∀ k, Fintype (O k)]
variable {Q : Type*} [SemilatticeSup Q]

/-- Actual diagonal outputs of a finite original choice bank.
The dependent product has one choice per distinct source variable. -/
def diagonalFinset (f : OccArgs P O → Q) (F : (k : K) → Finset (P k)) : Finset Q := by
  classical
  exact Finset.univ.image
    (fun a : (k : K) → {x : P k // x ∈ F k} =>
      f (diagonalArgs O (fun k => (a k).val)))

theorem mem_diagonalFinset (f : OccArgs P O → Q) (F : (k : K) → Finset (P k)) (q : Q) :
    q ∈ diagonalFinset f F ↔
      ∃ a : (k : K) → P k, (∀ k, a k ∈ F k) ∧ q = f (diagonalArgs O a) := by
  classical
  unfold diagonalFinset
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    exact ⟨fun k => (a k).val,fun k => (a k).property,ha.symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact Finset.mem_image.mpr ⟨fun k => ⟨a k,ha k⟩,Finset.mem_univ _,rfl⟩

theorem diagonalFinset_nonempty (f : OccArgs P O → Q) (F : (k : K) → Finset (P k))
    (hF : ∀ k, (F k).Nonempty) : (diagonalFinset f F).Nonempty := by
  classical
  choose a ha using hF
  exact ⟨f (diagonalArgs O a),(mem_diagonalFinset f F _).mpr ⟨a,ha,rfl⟩⟩

theorem diagonalImage_down_finset (f : OccArgs P O → Q) (hf : Monotone f)
    (F : (k : K) → Finset (P k)) :
    diagonalImage f (fun k => down (↑(F k) : Set (P k))) =
       down (↑(diagonalFinset f F) : Set Q) := by
  ext z
  constructor
  · rintro ⟨a,ha,hz⟩
    have hex : ∀ k, ∃ b ∈ F k, a k ≤ b := ha
    choose b hb hab using hex
    exact ⟨f (diagonalArgs O b),(mem_diagonalFinset f F _).mpr ⟨b,hb,rfl⟩,
      hz.trans (hf (fun k _ => hab k))⟩
  · rintro ⟨q,hq,hz⟩
    obtain ⟨a,ha,rfl⟩ := (mem_diagonalFinset f F q).mp hq
    exact ⟨a,fun k => subset_down _ (ha k),hz⟩

/-- Exact finite mixed-occurrence test for preservation of the ideal hull
of the *true* common-binding evaluation. The bound uses actual occurrence
multiplicities and the join is over genuinely diagonal tuples. -/
theorem ideal_shared_choice_iff_finite_mixed (f : OccArgs P O → Q) (hf : Monotone f) :
    (∀ A : (k : K) → Set (P k), (∀ k, Lower (A k)) →
      (∀ k, (A k).Nonempty) → hull (linearImage f A) = hull (diagonalImage f A)) ↔
    (∀ F : (k : K) → Finset (P k), ∀ hF : ∀ k, (F k).Nonempty,
      (∀ k, (F k).card ≤ max 1 (Fintype.card (O k))) →
      ∀ u : OccArgs P O, (∀ k o, u k o ∈ F k) →
      f u ≤ (diagonalFinset f F).sup' (diagonalFinset_nonempty f F hF) id) := by
  constructor
  · intro h F hF hc u hu
    let A := fun k => down (↑(F k) : Set (P k))
    have hn : ∀ k, (A k).Nonempty := by
      intro k
      obtain ⟨a,ha⟩ := hF k
      exact ⟨a,subset_down _ ha⟩
    have hv : f u ∈ linearImage f A :=
      ⟨u,fun k o => subset_down _ (hu k o),le_rfl⟩
    have hh := hull_contains (linearImage f A) hv
    rw [h A (fun k => down_lower _) hn] at hh
    change f u ∈ hull (diagonalImage f (fun k => down (↑(F k) : Set (P k)))) at hh
    rw [diagonalImage_down_finset f hf, hull_down_finset _ (diagonalFinset_nonempty f F hF)] at hh
    exact hh
  · intro h A hl hn
    apply Subset.antisymm _ (hull_mono (diagonalImage_subset_linear f A))
    apply hull_least (hull_lower _) (hull_directed _)
    rintro z ⟨u,hu,hz⟩
    obtain ⟨F,hF,hcard,hsub,huF⟩ := exists_small_support A hn u hu
    have hh := h F hF hcard u huF
    refine ⟨diagonalFinset f F,diagonalFinset_nonempty f F hF,?_ ,hz.trans hh⟩
    intro w hw
    obtain ⟨a,ha,rfl⟩ := (mem_diagonalFinset f F w).mp hw
    exact ⟨a,fun k => hsub k (ha k),le_rfl⟩

end IdealOccurrences


section IndependentTransport
open LowerMap

variable {P Q : Type*} [Preorder P] [Preorder Q]

def imageMap (R : LowerMap P Q) (A : Set P) : Set Q :=
  {q | ∃ p ∈ A, q ∈ R.run p}

theorem image_principal (R : LowerMap P Q) (p : P) :
    imageMap R (Iic p) = R.run p := by
  ext q
  exact ⟨fun ⟨p',hp,hq⟩ => R.mono hp hq,fun hq => ⟨p,le_rfl,hq⟩⟩

theorem image_down (R : LowerMap P Q) (A : Set P) :
    imageMap R (down A) = imageMap R A := by
  ext q
  constructor
  · rintro ⟨p,⟨a,ha,hpa⟩,hq⟩
    exact ⟨a,ha,R.mono hpa hq⟩
  · rintro ⟨a,ha,hq⟩
    exact ⟨a,subset_down A ha,hq⟩

theorem graph_image_reflects_iff (f : P → Q) (hf : Monotone f) :
    (∀ A B : Set P, Lower A → Lower B →
       imageMap (graph f hf) A ⊆ imageMap (graph f hf) B → A ⊆ B) ↔
    ∀ a b, f a ≤ f b → a ≤ b := by
  constructor
  · intro h a b hab
    have hin : imageMap (graph f hf) (Iic a) ⊆ imageMap (graph f hf) (Iic b) := by
      rw [image_principal,image_principal]
      exact fun q hq => hq.trans hab
    have hle := h (Iic a) (Iic b)
      (fun _ _ h h' => h'.trans h) (fun _ _ h h' => h'.trans h) hin
    exact hle (show a ∈ Iic a from le_rfl)
  · intro h A B hA hB hs a ha
    have hm : f a ∈ imageMap (graph f hf) A := ⟨a,ha,le_rfl⟩
    obtain ⟨b,hb,hab⟩ := hs hm
    exact hB hb (h a b hab)

variable {K : Type*} {Ps Qs : K → Type*}
variable [∀ k, Preorder (Ps k)] [∀ k, Preorder (Qs k)]

def opLift {Rs : K → Type*} [∀ k, Preorder (Rs k)] {T : Type*} [Preorder T]
    (f : ((k : K) → Rs k) → T) (A : (k : K) → Set (Rs k)) : Set T :=
  {z | ∃ a : (k : K) → Rs k, (∀ k, a k ∈ A k) ∧ z ≤ f a}

theorem opLift_principals {Rs : K → Type*} [∀ k, Preorder (Rs k)]
    {T : Type*} [Preorder T] (f : ((k : K) → Rs k) → T) (hf : Monotone f)
    (a : (k : K) → Rs k) :
    opLift f (fun k => Iic (a k)) = Iic (f a) := by
  ext z
  constructor
  · rintro ⟨b,hb,hz⟩
    exact hz.trans (hf hb)
  · intro hz
    exact ⟨a,fun k => le_rfl,hz⟩

/-- Exact typed operation transport is equivalent to the test on local
independent element operands, not an assumed global grade equation. -/
theorem independent_operation_transport_iff
    (f : ((k : K) → Ps k) → P) (hf : Monotone f)
    (g : ((k : K) → Qs k) → Q) (hg : Monotone g)
    (R : (k : K) → LowerMap (Ps k) (Qs k)) (R0 : LowerMap P Q) :
    (∀ A : (k : K) → Set (Ps k),
      imageMap R0 (opLift f A) =
        opLift g (fun k => imageMap (R k) (A k))) ↔
    ∀ a : (k : K) → Ps k, R0.run (f a) = opLift g (fun k => (R k).run (a k)) := by
  constructor
  · intro h a
    have he := h (fun k => Iic (a k))
    rw [opLift_principals f hf,image_principal] at he
    have hEq : (fun k => imageMap (R k) (Iic (a k))) =
        (fun k => (R k).run (a k)) := by
      funext k
      exact image_principal (R k) (a k)
    rwa [hEq] at he
  · intro h A
    ext z
    constructor
    · rintro ⟨p,⟨a,ha,hp⟩,hz⟩
      have h0 := R0.mono hp hz
      rw [h a] at h0
      obtain ⟨b,hb,hzb⟩ := h0
      exact ⟨b,fun k => ⟨a k,ha k,hb k⟩,hzb⟩
    · rintro ⟨b,hb,hzb⟩
      have hex : ∀ k, ∃ a ∈ A k, b k ∈ (R k).run a := hb
      choose a ha hab using hex
      refine ⟨f a,⟨a,ha,le_rfl⟩,?_⟩
      rw [h a]
      exact ⟨b,hab,hzb⟩

end IndependentTransport

section Distributivity
variable {P : Type*} [Preorder P]

def lift2 (f : P → P → P) (A B : Set P) : Set P :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z ≤ f a b}

def Mono2 (f : P → P → P) : Prop :=
  ∀ a a' b b', a ≤ a' → b ≤ b' → f a b ≤ f a' b'

/-- Exact binary criterion for the independent lower-set lift of ordinary
distributivity. The same repeated input is not independently selected at
two sites unless the indicated diagonal domination actually holds. -/
theorem distributivity_lift_iff
    (op mul : P → P → P) (hop : Mono2 op) (hmul : Mono2 mul)
    (hdist : ∀ a b c, mul a (op b c) = op (mul a b) (mul a c)) :
    (∀ A B C : Set P, Lower A → Lower B → Lower C →
      A.Nonempty → B.Nonempty → C.Nonempty →
      lift2 mul A (lift2 op B C) = lift2 op (lift2 mul A B) (lift2 mul A C)) ↔
    ∀ x x' y z : P, op (mul x y) (mul x' z) ≤ mul x (op y z) ∨
                         op (mul x y) (mul x' z) ≤ mul x' (op y z) := by
  constructor
  · intro h x x' y z
    let A := down ({x,x'} : Set P)
    let B := Iic y
    let C := Iic z
    have he := h A B C (down_lower _)
      (fun _ _ h h' => h'.trans h) (fun _ _ h h' => h'.trans h)
      ⟨x,subset_down _ (by simp)⟩ ⟨y,le_rfl⟩ ⟨z,le_rfl⟩
    have hr : op (mul x y) (mul x' z) ∈ lift2 op (lift2 mul A B) (lift2 mul A C) := by
      refine ⟨mul x y,⟨x,subset_down _ (by simp),y,le_rfl,le_rfl⟩,
              mul x' z,⟨x',subset_down _ (by simp),z,le_rfl,le_rfl⟩,le_rfl⟩
    rw [← he] at hr
    obtain ⟨a,⟨b,hb,hab⟩,q,⟨c,hc,d,hd,hq⟩,hval⟩ := hr
    have hb' : b = x ∨ b = x' := by simpa using hb
    have hcd : op c d ≤ op y z := hop c y d z hc hd
    rcases hb' with hbl|hbr
    · subst b
      exact Or.inl (hval.trans (hmul a x q (op y z) hab (hq.trans hcd)))
    · subst b
      exact Or.inr (hval.trans (hmul a x' q (op y z) hab (hq.trans hcd)))
  · intro h A B C hA hB hC hna hnb hnc
    apply Subset.antisymm
    · rintro v ⟨a,ha,q,⟨b,hb,c,hc,hq⟩,hv⟩
      have h1 := hv.trans (hmul a a q (op b c) le_rfl hq)
      rw [hdist] at h1
      exact ⟨mul a b,⟨a,ha,b,hb,le_rfl⟩,mul a c,⟨a,ha,c,hc,le_rfl⟩,h1⟩
    · rintro v ⟨p,⟨a,ha,b,hb,hp⟩,q,⟨a',ha',c,hc,hq⟩,hv⟩
      have h1 := hv.trans (hop p (mul a b) q (mul a' c) hp hq)
      rcases h a a' b c with hl | hr
      · exact ⟨a,ha,op b c,⟨b,hb,c,hc,le_rfl⟩,h1.trans hl⟩
      · exact ⟨a',ha',op b c,⟨b,hb,c,hc,le_rfl⟩,h1.trans hr⟩

end Distributivity

section ActualTags
variable {B I : Type*} {K : B → Type*} {X : (b : B) → K b → Type*}

/-- One original chosen implementation per label; actual raw witnesses
remain distinct at the genuine occurrence addresses. -/
def SharedCarrier (lab : I → B) (K : B → Type*) (X : (b : B) → K b → Type*) :=
  Σ a : (b : B) → K b, (i : I) → X (lab i) (a (lab i))

def IndependentCarrier (lab : I → B) (K : B → Type*) (X : (b : B) → K b → Type*) :=
  (i : I) → Σ k : K (lab i), X (lab i) k

def expandShared (lab : I → B) :
    SharedCarrier lab K X → IndependentCarrier lab K X :=
  fun a i => ⟨a.1 (lab i),a.2 i⟩

/-- Exact image of the real dependent shared-record expansion. -/
theorem expand_image_iff (lab : I → B) (w : IndependentCarrier lab K X) :
    (∃ s : SharedCarrier lab K X, expandShared lab s = w) ↔
      ∃ a : (b : B) → K b, ∀ i, a (lab i) = (w i).1 := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.1,fun i => rfl⟩
  · rintro ⟨a,ha⟩
    let v : (i : I) → X (lab i) (a (lab i)) :=
      fun i => cast (congrArg (X (lab i)) (ha i).symm) (w i).2
    refine ⟨⟨a,v⟩,?_⟩
    funext i
    change (⟨a (lab i),v i⟩ : Sigma (X (lab i))) = w i
    have h := ha i
    cases hwi : w i with
    | mk k x =>
      have hk : a (lab i) = k := by simpa [hwi] using h
      apply Sigma.ext
      · exact hk
      · change HEq (v i) x
        unfold v
        apply HEq.trans (b := (w i).2)
        · exact cast_heq _ _
        · rw [hwi]

theorem expand_no_conflicting_tags (lab : I → B) (w : IndependentCarrier lab K X)
    (i j : I) (h : lab i = lab j)
    (hconflict : HEq (w i).1 (w j).1 → False) :
    ¬ ∃ s : SharedCarrier lab K X, expandShared lab s = w := by
  rintro ⟨s,hs⟩
  obtain ⟨a,ha⟩ := (expand_image_iff lab w).mp ⟨s,hs⟩
  apply hconflict
  rw [← ha i, ← ha j]
  exact h ▸ HEq.rfl

end ActualTags


section JoinConverters
open LowerMap
variable {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q]

theorem graph_finiteJoinCompatible_iff (f : P → Q) (hf : Monotone f) :
    FiniteJoinCompatible (graph f hf) ↔
      ∀ F : Finset P, ∀ hF : F.Nonempty, f (F.sup' hF id) = F.sup' hF f := by
  classical
  have hk : ∀ F : Finset P, ∀ hF : F.Nonempty,
      hull {q | ∃ p ∈ F, q ∈ (graph f hf).run p} = Iic (F.sup' hF f) := by
    intro F hF
    have hne : (F.image f).Nonempty := Finset.image_nonempty.mpr hF
    have he : {q | ∃ p ∈ F, q ∈ (graph f hf).run p} =
        down (↑(F.image f) : Set Q) := by
      ext q
      constructor
      · rintro ⟨p,hp,hq⟩
        exact ⟨f p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,hq⟩
      · rintro ⟨t,ht,hqt⟩
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
        exact ⟨p,hp,hqt⟩
    rw [he,hull_down_finset _ hne,Finset.sup'_image]
    rfl
  constructor
  · intro h F hF
    have hh := h F hF
    change hull (Iic (f (F.sup' hF id))) =
      hull {q | ∃ p ∈ F, q ∈ (graph f hf).run p} at hh
    rw [hull_principal,hk F hF] at hh
    apply le_antisymm
    · have hm : f (F.sup' hF id) ∈ Iic (f (F.sup' hF id)) := le_rfl
      rwa [hh] at hm
    · have hm : F.sup' hF f ∈ Iic (F.sup' hF f) := le_rfl
      rwa [← hh] at hm
  · intro h F hF
    change hull (Iic (f (F.sup' hF id))) =
      hull {q | ∃ p ∈ F, q ∈ (graph f hf).run p}
    rw [hull_principal,hk F hF,h F hF]

/-- Least ideal repair of deterministic grade translation is exactly
finite join preservation, separate from any coefficient homomorphism. -/
theorem graph_image_hull_iff (f : P → Q) (hf : Monotone f) :
    (∀ A : Set P, Lower A → A.Nonempty →
      imageMap (graph f hf) (hull A) = hull (imageMap (graph f hf) A)) ↔
    ∀ F : Finset P, ∀ hF : F.Nonempty, f (F.sup' hF id) = F.sup' hF f := by
  constructor
  · intro h
    apply (graph_finiteJoinCompatible_iff f hf).mp
    apply (repair_comp_iff_joinCompatible (graph f hf)
      (fun x => ⟨f x,le_rfl⟩)).mp
    intro R hR
    ext p q
    have hh := h (R.run p) (R.lower p) (hR p)
    change (∃ z ∈ hull (R.run p), q ∈ hull (Iic (f z))) ↔
      q ∈ hull (imageMap (graph f hf) (R.run p))
    simp_rw [hull_principal]
    exact Set.ext_iff.mp hh q
  · intro h A hl hn
    have hj := (graph_finiteJoinCompatible_iff f hf).mpr h
    let R := constantMap A hl
    have hR : R.Total := fun _ => hn
    have he := repair_comp_eq R (graph f hf) hR (fun x => ⟨f x,le_rfl⟩) hj
    have hh := congrArg (fun m : LowerMap Unit Q => m.run ()) he
    change {q | ∃ z ∈ hull A, q ∈ hull (Iic (f z))} =
      hull (imageMap (graph f hf) A) at hh
    simp_rw [hull_principal] at hh
    exact hh

end JoinConverters

section WitnessBank
variable {P W : Type*} [SemilatticeSup P]

/-- Actual witness extraction from a finite ideal certificate for a prime
upper demand; no arbitrary joined grade is called an original witness. -/
theorem prime_hull_actual_witness (eval : W → P) (D : Set P)
    (hD : Upper D) (hp : JoinPrimeDemand D) (z : P)
    (hz : z ∈ hull (down (Set.range eval))) (hd : z ∈ D) :
    ∃ w : W, eval w ∈ D := by
  obtain ⟨F,hF,hs,hz'⟩ := hz
  obtain ⟨a,ha,had⟩ := hp F hF (hD hd hz')
  obtain ⟨q,⟨w,rfl⟩,haq⟩ := hs ha
  exact ⟨w,hD had haq⟩

theorem prime_bank_same_join (A F : Finset P) (hA : A.Nonempty)
    (hF : F.Nonempty) (hsub : F ⊆ A)
    (hj : F.sup' hF id = A.sup' hA id) (D : Set P) (hD : Upper D)
    (hp : JoinPrimeDemand D) :
    (∃ a ∈ A, a ∈ D) ↔ ∃ f ∈ F, f ∈ D := by
  constructor
  · rintro ⟨a,ha,hd⟩
    have hjd : A.sup' hA id ∈ D := hD hd (Finset.le_sup' id ha)
    rw [← hj] at hjd
    exact hp F hF hjd
  · rintro ⟨f,hf,hd⟩
    exact ⟨f,hsub hf,hd⟩

variable {K : Type*} [Fintype K] {Gs : K → Type*} [∀ k, LinearOrder (Gs k)]

/-- Heterogeneous product-chain coordinate demands: at most one actual
original maximizer per coordinate suffices, regardless of witness type. -/
theorem coordinate_witness_bank (eval : W → (k : K) → Gs k)
    (A : Finset W) (hA : A.Nonempty) :
    ∃ F : Finset W, F ⊆ A ∧ F.card ≤ Fintype.card K ∧
      ∀ k, ∃ w ∈ F, ∀ a ∈ A, eval a k ≤ eval w k := by
  classical
  have hex : ∀ k, ∃ w ∈ A, ∀ a ∈ A, eval a k ≤ eval w k := by
    intro k
    exact Finset.exists_max_image A (fun a => eval a k) hA
  choose w hw hmax using hex
  let F := Finset.univ.image w
  refine ⟨F,?_ ,?_ ,?_⟩
  · intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact hw k
  · exact Finset.card_image_le.trans_eq Finset.card_univ
  · intro k
    exact ⟨w k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,hmax k⟩

/-- Exclusive distinct attained maxima force the full original witness
bank at the coordinate-query grade. -/
theorem coordinate_bank_sharp (eval : W → (k : K) → Gs k)
    (A F : Finset W) (w : K → W) (hsub : F ⊆ A)
    (hw : ∀ k, w k ∈ A) (hinj : Function.Injective w)
    (hunique : ∀ k a, a ∈ A → eval (w k) k ≤ eval a k → a = w k)
    (hbank : ∀ k, ∃ b ∈ F, eval (w k) k ≤ eval b k) :
    Fintype.card K ≤ F.card := by
  classical
  have hinc : ∀ k, w k ∈ F := by
    intro k
    obtain ⟨b,hb,hval⟩ := hbank k
    have he := hunique k b (hsub hb) hval
    simpa [he] using hb
  have hh : Finset.univ.image w ⊆ F := by
    intro a ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact hinc k
  have hcard := Finset.card_le_card hh
  have he : (Finset.univ.image w).card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]
  rwa [he] at hcard

end WitnessBank


section FiniteJoinOperations
variable {K : Type*} [Fintype K] {Gs : K → Type*} [∀ k, SemilatticeSup (Gs k)]
variable {Q : Type*} [SemilatticeSup Q]

/-- Separate nonempty finite-join law for genuinely independent operand
coordinates in a heterogeneous product. -/
def SeparateJoin (f : ((k : K) → Gs k) → Q) : Prop :=
  ∀ a k [DecidableEq K], ∀ F : Finset (Gs k), ∀ hF : F.Nonempty,
    f (Function.update a k (F.sup' hF id)) =
      F.sup' hF (fun x => f (Function.update a k x))

theorem opLift_lower (f : ((k : K) → Gs k) → Q) (A : (k : K) → Set (Gs k)) :
    Lower (opLift f A) := by
  rintro a b ⟨u,hu,ha⟩ h
  exact ⟨u,hu,h.trans ha⟩

theorem opLift_directed (f : ((k : K) → Gs k) → Q) (hf : Monotone f)
    (A : (k : K) → Set (Gs k)) (hd : ∀ k, Dir (A k)) : Dir (opLift f A) := by
  rintro a ⟨u,hu,ha⟩ b ⟨v,hv,hb⟩
  have hex : ∀ k, ∃ z ∈ A k, u k ≤ z ∧ v k ≤ z :=
    fun k => hd k (u k) (hu k) (v k) (hv k)
  choose z hz hu' hv' using hex
  exact ⟨f z,⟨z,hz,le_rfl⟩,ha.trans (hf hu'),hb.trans (hf hv')⟩

/-- Exact ideal-image equality is derived by introducing one independent
synthetic-join coordinate at a time, preserving actual other operands. -/
theorem opLift_hull_of_separateJoin (f : ((k : K) → Gs k) → Q)
    (hf : Monotone f) (hs : SeparateJoin f) (A : (k : K) → Set (Gs k)) :
    opLift f (fun k => hull (A k)) = hull (opLift f A) := by
  classical
  apply Subset.antisymm
  · have aux (S : Finset K) :
        ∀ u : (k : K) → Gs k,
        (∀ k, k ∈ S → u k ∈ hull (A k)) →
        (∀ k, k ∉ S → u k ∈ A k) → f u ∈ hull (opLift f A) := by
      induction S using Finset.induction_on with
      | empty =>
        intro u h1 h2
        exact hull_contains _ ⟨u,fun k => h2 k (by simp),le_rfl⟩
      | insert k S hk ih =>
        intro u hu hv
        obtain ⟨F,hF,hsub,huk⟩ := hu k (Finset.mem_insert_self _ _)
        have hFval : ∀ x ∈ F, f (Function.update u k x) ∈ hull (opLift f A) := by
          intro x hx
          apply ih (Function.update u k x)
          · intro j hj
            have hne : j ≠ k := fun h => hk (h ▸ hj)
            simp only [Function.update_of_ne hne]
            exact hu j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases h : j = k
            · subst j
              simpa using hsub hx
            · rw [Function.update_of_ne h]
              exact hv j (by
                intro hmem
                rcases Finset.mem_insert.mp hmem with he|he
                · exact h he
                · exact hj he)
        have hsup : F.sup' hF (fun x => f (Function.update u k x)) ∈ hull (opLift f A) := by
          apply Finset.sup'_mem _ _ F hF _ hFval
          intro a ha b hb
          obtain ⟨c,hc,hac,hbc⟩ := hull_directed (opLift f A) a ha b hb
          exact hull_lower _ hc (sup_le hac hbc)
        have hle : u ≤ Function.update u k (F.sup' hF id) := by
          intro j
          by_cases h : j = k
          · subst j
            simpa using huk
          · rw [Function.update_of_ne h]
        apply hull_lower _ _ (hf hle)
        rw [hs u k F hF]
        exact hsup
    rintro z ⟨u,hu,hz⟩
    have hh := aux Finset.univ u (fun k _ => hu k) (fun k hn => (hn (Finset.mem_univ k)).elim)
    exact hull_lower _ hh hz
  · apply hull_least (opLift_lower _ _) (opLift_directed _ hf _ (fun k => hull_directed _))
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,fun k => hull_contains _ (hu k),hz⟩

theorem separateJoin_of_opLift_hull (f : ((k : K) → Gs k) → Q)
    (hf : Monotone f)
    (h : ∀ A : (k : K) → Set (Gs k), (∀ k, Lower (A k)) →
        (∀ k, (A k).Nonempty) → opLift f (fun k => hull (A k)) = hull (opLift f A)) :
    SeparateJoin f := by
  intro a k _ F hF
  let A : (j : K) → Set (Gs j) :=
    Function.update (fun j => Iic (a j)) k (down (↑F : Set (Gs k)))
  have hlow : ∀ j, Lower (A j) := by
    intro j
    by_cases he : j = k
    · subst j
      simpa [A] using down_lower (↑F : Set (Gs k))
    · simp only [A,Function.update_of_ne he]
      exact fun _ _ h h' => h'.trans h
  have hne : ∀ j, (A j).Nonempty := by
    intro j
    by_cases he : j = k
    · subst j
      have hh := hF
      obtain ⟨x,hx⟩ := hh
      exact ⟨x,by simpa [A] using subset_down (↑F : Set (Gs k)) hx⟩
    · simp only [A,Function.update_of_ne he]
      exact ⟨a j,le_rfl⟩
  let b := Function.update a k (F.sup' hF id)
  have hLeft : (fun j => hull (A j)) = (fun j => Iic (b j)) := by
    funext j
    by_cases he : j = k
    · subst j
      simp only [A,b,Function.update_self]
      exact hull_down_finset F hF
    · simp only [A,b,Function.update_of_ne he,hull_principal]
  have hRight : opLift f A =
      down (Set.range (fun x : {v : Gs k // v ∈ F} => f (Function.update a k x.val))) := by
    ext z
    constructor
    · rintro ⟨u,hu,hz⟩
      have hk : u k ∈ down (↑F : Set (Gs k)) := by simpa [A] using hu k
      obtain ⟨x,hx,hux⟩ := hk
      have hle : u ≤ Function.update a k x := by
        intro j
        by_cases he : j = k
        · subst j
          simpa using hux
        · simp only [Function.update_of_ne he]
          simpa [A,Function.update_of_ne he] using hu j
      exact ⟨f (Function.update a k x),⟨⟨x,hx⟩,rfl⟩,hz.trans (hf hle)⟩
    · rintro ⟨v,⟨x,rfl⟩,hz⟩
      refine ⟨Function.update a k x.val,?_ ,hz⟩
      intro j
      by_cases he : j = k
      · subst j
        simp only [A,Function.update_self]
        exact subset_down _ x.property
      · simp only [A,Function.update_of_ne he]
        exact le_rfl
  classical
  let G := F.image (fun x => f (Function.update a k x))
  have hG : G.Nonempty := Finset.image_nonempty.mpr hF
  have hrange : (Set.range (fun x : {v : Gs k // v ∈ F} => f (Function.update a k x.val))) =
      (↑G : Set Q) := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      exact Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩
    · intro hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨⟨x,hx⟩,rfl⟩
  have he := h A hlow hne
  rw [hLeft,opLift_principals f hf,hRight,hrange,hull_down_finset G hG] at he
  have hi : G.sup' hG id = F.sup' hF (fun x => f (Function.update a k x)) := by
    unfold G
    rw [Finset.sup'_image]
    rfl
  rw [hi] at he
  apply le_antisymm
  · have hh : f b ∈ Iic (f b) := le_rfl
    rwa [he] at hh
  · have hh : F.sup' hF (fun x => f (Function.update a k x)) ∈
        Iic (F.sup' hF (fun x => f (Function.update a k x))) := le_rfl
    rwa [← he] at hh

theorem opLift_hull_iff_separateJoin (f : ((k : K) → Gs k) → Q) (hf : Monotone f) :
    (∀ A : (k : K) → Set (Gs k), (∀ k, Lower (A k)) →
        (∀ k, (A k).Nonempty) → opLift f (fun k => hull (A k)) = hull (opLift f A)) ↔
    SeparateJoin f := by
  constructor
  · exact separateJoin_of_opLift_hull f hf
  · intro hs A _ _
    exact opLift_hull_of_separateJoin f hf hs A

end FiniteJoinOperations


section TermIdealBridge
variable {K : Type*} [Fintype K] {Gs : K → Type*} [∀ k, SemilatticeSup (Gs k)]
variable {O : K → Type*} [∀ k, Fintype (O k)]
variable {Q : Type*} [SemilatticeSup Q]

def flattenTerm (f : OccArgs Gs O → Q) :
    ((i : Sigma O) → Gs i.1) → Q :=
  fun u => f (fun k o => u ⟨k,o⟩)

def diagonalTerm (f : OccArgs Gs O → Q) : ((k : K) → Gs k) → Q :=
  fun a => f (diagonalArgs O a)

theorem flattenTerm_mono (f : OccArgs Gs O → Q) (hf : Monotone f) :
    Monotone (flattenTerm f) :=
  fun _ _ h => hf (fun k o => h ⟨k,o⟩)

theorem diagonalTerm_mono (f : OccArgs Gs O → Q) (hf : Monotone f) :
    Monotone (diagonalTerm f) :=
  fun _ _ h => hf (fun k _ => h k)

theorem linearImage_flattenTerm (f : OccArgs Gs O → Q) (A : (k : K) → Set (Gs k)) :
    linearImage f A = opLift (flattenTerm f) (fun i : Sigma O => A i.1) := by
  ext z
  constructor
  · rintro ⟨u,hu,hz⟩
    exact ⟨fun i => u i.1 i.2,fun i => hu i.1 i.2,hz⟩
  · rintro ⟨u,hu,hz⟩
    exact ⟨fun k o => u ⟨k,o⟩,fun k o => hu ⟨k,o⟩,hz⟩

theorem diagonalImage_term (f : OccArgs Gs O → Q) (A : (k : K) → Set (Gs k)) :
    diagonalImage f A = opLift (diagonalTerm f) A := rfl

/-- Actual occurrencewise idealization is exact for its independent
linearization, under the separately supplied finite-join law on those
distinct occurrence arguments. -/
theorem linearized_ideal_eval (f : OccArgs Gs O → Q) (hf : Monotone f)
    (hs : SeparateJoin (flattenTerm f)) (A : (k : K) → Set (Gs k)) :
    linearImage f (fun k => hull (A k)) = hull (linearImage f A) := by
  rw [linearImage_flattenTerm,linearImage_flattenTerm]
  exact opLift_hull_of_separateJoin (flattenTerm f) (flattenTerm_mono f hf) hs
    (fun i : Sigma O => A i.1)

/-- The decisive additional condition concerns the diagonal term over
one original choice per distinct slot, not only independently linearized
operation laws. -/
theorem ideal_shared_choice_iff_diagonal_joins (f : OccArgs Gs O → Q) (hf : Monotone f)
    (hs : SeparateJoin (flattenTerm f)) :
    (∀ A : (k : K) → Set (Gs k), (∀ k, Lower (A k)) →
      (∀ k, (A k).Nonempty) → hull (linearImage f A) = hull (diagonalImage f A)) ↔
    SeparateJoin (diagonalTerm f) := by
  have he (A : (k : K) → Set (Gs k)) (hn : ∀ k, (A k).Nonempty) :
      opLift (diagonalTerm f) (fun k => hull (A k)) = hull (linearImage f A) := by
    rw [← diagonalImage_term, ← directed_linear_eq_diagonal f hf
      (fun k => hull (A k)) (fun k => hull_nonempty (hn k)) (fun k => hull_directed _)]
    exact linearized_ideal_eval f hf hs A
  constructor
  · intro h
    apply (opLift_hull_iff_separateJoin (diagonalTerm f) (diagonalTerm_mono f hf)).mp
    intro A hl hn
    rw [he A hn,h A hl hn,diagonalImage_term]
  · intro h A hl hn
    rw [← he A hn, opLift_hull_of_separateJoin (diagonalTerm f) (diagonalTerm_mono f hf) h,
        ← diagonalImage_term]

end TermIdealBridge

end
end Confluence.Heterogeneous
