import Mathlib
namespace O8Integrated
set_option linter.unusedSectionVars false

section FiniteRadius
variable {J Y Z : Type*} [PseudoMetricSpace Z]

theorem finite_positive_bound (F : Finset J) (P : J → ℝ → Prop)
    (hm : ∀ j, ∀ {a b : ℝ}, 0 < a → a ≤ b → P j b → P j a)
    (he : ∀ j ∈ F, ∃ d > 0, P j d) :
    ∃ d > 0, ∀ j ∈ F, P j d := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert j F hj ih =>
    obtain ⟨a,ha,hpa⟩ := he j (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,hpb⟩ := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · subst i
      exact hm _ (lt_min ha hb) (min_le_left _ _) hpa
    · exact hm _ (lt_min ha hb) (min_le_right _ _) (hpb _ h)

def Near (K : Set Z) (z : Z) (e : ℝ) : Prop :=
  ∃ y ∈ K, dist y z ≤ e

theorem near_mono (K : Set Z) (z : Z) {a b : ℝ} (h : a ≤ b)
    (ha : Near K z a) : Near K z b := by
  obtain ⟨y,hy,hd⟩ := ha
  exact ⟨y,hy,hd.trans h⟩

theorem exact_near (K : Set Z) (z : Z) (h : z ∈ K) {e : ℝ} (he : 0 ≤ e) :
    Near K z e := ⟨z,h,by simpa using he⟩

theorem closed_exclusion (K : Set Z) (z : Z) (hK : IsClosed K) (hz : z ∉ K) :
    ∃ d > 0, ∀ e ≤ d, ¬ Near K z e := by
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  refine ⟨a/2,by positivity,?_⟩
  intro e he hn
  obtain ⟨y,hy,hd⟩ := hn
  have hmem : y ∈ Metric.ball z a := Metric.mem_ball.mpr (by linarith)
  exact (hball hmem) hy

def OptionGood (K : J → Set Z) (c : J → ℝ) (z : Z)
    (b e : ℝ) (j : J) : Prop := c j ≤ b ∧ Near (K j) z e

theorem option_stable (K : J → Set Z) (c : J → ℝ) (z : Z)
    (b : ℝ) (j : J) (hK : IsClosed (K j)) :
    ∃ d > 0, ∀ b' e, b ≤ b' → b' ≤ b+d → 0 ≤ e → e ≤ d →
    (OptionGood K c z b' e j ↔ c j ≤ b ∧ z ∈ K j) := by
  by_cases h : c j ≤ b
  · by_cases hz : z ∈ K j
    · refine ⟨1,by norm_num,?_⟩
      intro b' e hb _ he _
      exact ⟨fun _ => ⟨h,hz⟩,fun _ => ⟨h.trans hb,exact_near _ _ hz he⟩⟩
    · obtain ⟨d,hd,hnear⟩ := closed_exclusion _ _ hK hz
      refine ⟨d,hd,?_⟩
      intro b' e hb hb' he he'
      exact ⟨fun hp => False.elim (hnear e he' hp.2),fun hp => False.elim (hz hp.2)⟩
  · have hh : 0 < c j-b := by linarith
    refine ⟨(c j-b)/2,by positivity,?_⟩
    intro b' e hb hb' he he'
    exact ⟨fun hp => False.elim (by have := hp.1; linarith),fun hp => False.elim (h hp.1)⟩

def OptionRegion (F : Finset J) (C : J → Set Y) (K : J → Set Z)
    (c : J → ℝ) (z : Z) (b e : ℝ) : Set Y :=
    {p | ∃ j ∈ F, p ∈ C j ∧ OptionGood K c z b e j}

def ExactRegion (F : Finset J) (C : J → Set Y) (K : J → Set Z)
    (c : J → ℝ) (z : Z) (b : ℝ) : Set Y :=
    {p | ∃ j ∈ F, p ∈ C j ∧ c j ≤ b ∧ z ∈ K j}

theorem finite_options_plateau (F : Finset J) (C : J → Set Y) (K : J → Set Z)
    (c : J → ℝ) (z : Z) (b : ℝ) (hK : ∀ j ∈ F, IsClosed (K j)) :
    ∃ d > 0, ∀ b' e, b ≤ b' → b' ≤ b+d → 0 ≤ e → e ≤ d →
      OptionRegion F C K c z b' e = ExactRegion F C K c z b := by
  let P := fun j d => ∀ b' e, b ≤ b' → b' ≤ b+d → 0 ≤ e → e ≤ d →
    (OptionGood K c z b' e j ↔ c j ≤ b ∧ z ∈ K j)
  have hm : ∀ j, ∀ {a b : ℝ}, 0 < a → a ≤ b → P j b → P j a := by
    intro j a d ha had hP b' e hb hbd he he'
    exact hP b' e hb (by linarith) he (he'.trans had)
  obtain ⟨d,hd,hP⟩ := finite_positive_bound F P hm
    (fun j hj => option_stable K c z b j (hK j hj))
  refine ⟨d,hd,?_⟩
  intro b' e hb hb' he he'
  ext p
  constructor
  · rintro ⟨j,hj,hC,hG⟩
    exact ⟨j,hj,hC,(hP j hj b' e hb hb' he he').mp hG⟩
  · rintro ⟨j,hj,hC,hG⟩
    exact ⟨j,hj,hC,(hP j hj b' e hb hb' he he').mpr hG⟩

theorem exact_options_closed [TopologicalSpace Y] (F : Finset J) (C : J → Set Y)
    (K : J → Set Z) (c : J → ℝ) (z : Z) (b : ℝ)
    (hC : ∀ j ∈ F, IsClosed (C j)) :
    IsClosed (ExactRegion F C K c z b) := by
  classical
  let G : Finset J := F.filter (fun j => c j ≤ b ∧ z ∈ K j)
  have he : ExactRegion F C K c z b = ⋃ j ∈ G, C j := by
    ext p
    simp only [ExactRegion,Set.mem_setOf_eq,Set.mem_iUnion,G,Finset.mem_filter]
    constructor
    · rintro ⟨j,hj,hc,hb,hz⟩
      exact ⟨j,⟨hj,hb,hz⟩,hc⟩
    · rintro ⟨j,⟨hj,hb,hz⟩,hc⟩
      exact ⟨j,hj,hc,hb,hz⟩
  rw [he]
  exact G.finite_toSet.isClosed_biUnion (fun j hj => hC j (Finset.mem_filter.mp hj).1)

end FiniteRadius

section Groups
variable {Y T I : Type*} [Finite I]
variable (A : Set Y) (E : T → ℝ → ℝ → Set Y)

def Family : Set (I → Y) := {p | ∀ i, p i ∈ A}

def Group (S : Set T) (r e : ℝ) : Set (I → Y) :=
  {p | ∃ i, ∀ t ∈ S, p i ∈ E t r e}

def Valid (G : Set (Set T)) (r e : ℝ) : Prop :=
  ∃ p ∈ Family (I := I) A, ∀ S ∈ G, p ∈ Group E S r e

def SmallGroups (G : Set (Set T)) : Set (Finset T) :=
  {F | ∃ S ∈ G, (↑F : Set T) ⊆ S}

theorem group_mono_tests {S U : Set T} (h : S ⊆ U) (r e : ℝ) :
    Group (I := I) E U r e ⊆ Group E S r e := by
  rintro p ⟨i,hi⟩
  exact ⟨i,fun t ht => hi t (h ht)⟩

theorem group_finite_iff (S : Set T) (r e : ℝ) (p : I → Y) :
    p ∈ Group E S r e ↔
      ∀ F : Finset T, (↑F : Set T) ⊆ S → p ∈ Group E F r e := by
  classical
  constructor
  · intro h F hF
    exact group_mono_tests E hF r e h
  · intro h
    by_contra hn
    change ¬ ∃ i, ∀ t ∈ S, p i ∈ E t r e at hn
    have hbad : ∀ i, ∃ t ∈ S, p i ∉ E t r e := by
      intro i
      by_contra hi
      apply hn
      refine ⟨i,?_⟩
      intro t ht
      by_contra htt
      exact hi ⟨t,ht,htt⟩
    choose bad hS hE using hbad
    letI : Fintype I := Fintype.ofFinite I
    let F := Finset.univ.image bad
    have hF : (↑F : Set T) ⊆ S := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact hS i
    obtain ⟨i,hi⟩ := h F hF
    exact hE i (hi (bad i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem valid_mono_groups {G H : Set (Set T)} (h : G ⊆ H) (r e : ℝ)
    (hp : Valid (I := I) A E H r e) : Valid (I := I) A E G r e := by
  obtain ⟨p,hp,hH⟩ := hp
  exact ⟨p,hp,fun S hS => hH S (h hS)⟩

theorem valid_iff_small (G : Set (Set T)) (r e : ℝ) :
    Valid (I := I) A E G r e ↔
    ∃ p ∈ Family (I := I) A, ∀ F ∈ SmallGroups G, p ∈ Group E F r e := by
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨p,hp,?_⟩
    rintro F ⟨S,hS,hF⟩
    exact group_mono_tests E hF r e (h S hS)
  · rintro ⟨p,hp,h⟩
    refine ⟨p,hp,?_⟩
    intro S hS
    exact (group_finite_iff E S r e p).mpr (fun F hF => h F ⟨S,hS,hF⟩)

variable [TopologicalSpace Y]

theorem family_compact (hA : IsCompact A) : IsCompact (Family (I := I) A) :=
  isCompact_pi_infinite (fun _ => hA)

theorem group_closed (S : Set T) (r e : ℝ) (hE : ∀ t ∈ S, IsClosed (E t r e)) :
    IsClosed (Group (I := I) E S r e) := by
  have he : Group (I := I) E S r e =
      ⋃ i : I, ⋂ t ∈ S, (fun p : I → Y => p i) ⁻¹' E t r e := by
    ext p
    simp [Group]
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => isClosed_biInter
    (fun t ht => (hE t ht).preimage (continuous_apply i)))

theorem valid_compact_finite (hA : IsCompact A) (G : Set (Set T)) (r e : ℝ)
    (hE : ∀ t, IsClosed (E t r e))
    (h : ∀ H : Finset (Set T), (↑H : Set (Set T)) ⊆ G →
        Valid (I := I) A E H r e) :
    Valid (I := I) A E G r e := by
  classical
  have hf : ∀ H : Finset G,
       (Family (I := I) A ∩ ⋂ S ∈ H, Group E S.val r e).Nonempty := by
    intro H
    let H' := H.image Subtype.val
    have he : (↑H' : Set (Set T)) ⊆ G := by
      intro S hS
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hS
      exact s.property
    obtain ⟨p,hp,hh⟩ := h H' he
    refine ⟨p,hp,?_⟩
    simp only [Set.mem_iInter]
    exact fun S hs => hh S.val (Finset.mem_image.mpr ⟨S,hs,rfl⟩)
  obtain ⟨p,hp,hh⟩ := (family_compact (I := I) A hA).inter_iInter_nonempty
    (fun S : G => Group E S.val r e)
    (fun S => group_closed E S.val r e (fun t _ => hE t)) hf
  exact ⟨p,hp,fun S hS => Set.mem_iInter.mp hh ⟨S,hS⟩⟩

theorem valid_small_compact (hA : IsCompact A) (G : Set (Set T)) (r e : ℝ)
    (hE : ∀ t, IsClosed (E t r e))
    (h : ∀ H : Finset (Finset T), (↑H : Set (Finset T)) ⊆ SmallGroups G →
        ∃ p ∈ Family (I := I) A, ∀ F ∈ H, p ∈ Group E F r e) :
    Valid (I := I) A E G r e := by
  classical
  have hf : ∀ H : Finset (SmallGroups G),
       (Family (I := I) A ∩ ⋂ F ∈ H, Group E F.val r e).Nonempty := by
    intro H
    let H' := H.image Subtype.val
    have he : (↑H' : Set (Finset T)) ⊆ SmallGroups G := by
      intro F hF
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hF
      exact f.property
    obtain ⟨p,hp,hh⟩ := h H' he
    refine ⟨p,hp,?_⟩
    simp only [Set.mem_iInter]
    exact fun F hf => hh F.val (Finset.mem_image.mpr ⟨F,hf,rfl⟩)
  obtain ⟨p,hp,hh⟩ := (family_compact (I := I) A hA).inter_iInter_nonempty
    (fun F : SmallGroups G => Group E F.val r e)
    (fun F => group_closed E F.val r e (fun t _ => hE t)) hf
  exact (valid_iff_small A E G r e).mpr
    ⟨p,hp,fun F hF => Set.mem_iInter.mp hh ⟨F,hF⟩⟩

theorem finite_group_obstruction (hA : IsCompact A) (G : Set (Set T)) (r e : ℝ)
    (hE : ∀ t, IsClosed (E t r e))
    (h : ¬ Valid (I := I) A E G r e) :
    ∃ H : Finset (Finset T), (↑H : Set (Finset T)) ⊆ SmallGroups G ∧
       ¬ (∃ p ∈ Family (I := I) A, ∀ F ∈ H, p ∈ Group E F r e) := by
  classical
  by_contra hn
  apply h
  apply valid_small_compact A E hA G r e hE
  intro H hH
  by_contra hh
  exact hn ⟨H,hH,hh⟩

def Plateau : Prop :=
  ∀ t r, ∃ d > 0, ∀ s e, r ≤ s → s ≤ r+d → 0 ≤ e → e ≤ d →
    E t s e = E t r 0

theorem finite_test_plateau (hP : Plateau E) (F : Finset T) (r : ℝ) :
    ∃ d > 0, ∀ t ∈ F, ∀ s e, r ≤ s → s ≤ r+d → 0 ≤ e → e ≤ d →
      E t s e = E t r 0 := by
  let P := fun t d => ∀ s e, r ≤ s → s ≤ r+d → 0 ≤ e → e ≤ d →
    E t s e = E t r 0
  have hm : ∀ t, ∀ {a b : ℝ}, 0 < a → a ≤ b → P t b → P t a := by
    intro t a b ha hab h s e hrs hsb hze hed
    exact h s e hrs (by linarith) hze (hed.trans hab)
  exact finite_positive_bound F P hm (fun t _ => hP t r)

theorem group_at_plateau {F : Finset T} {s r e : ℝ}
    (h : ∀ t ∈ F, E t s e = E t r 0) :
    Group (I := I) E F s e = Group E F r 0 := by
  ext p
  constructor <;> rintro ⟨i,hi⟩ <;> refine ⟨i,?_⟩ <;> intro t ht
  · rw [← h t ht]
    exact hi t ht
  · rw [h t ht]
    exact hi t ht

theorem near_valid_limit (hA : IsCompact A) (G : Set (Set T)) (r : ℝ)
    (hE : ∀ t, IsClosed (E t r 0))
    (hP : Plateau E)
    (hnear : ∀ d > 0, ∃ s e, r ≤ s ∧ s ≤ r+d ∧ 0 ≤ e ∧ e ≤ d ∧
      Valid (I := I) A E G s e) :
    Valid (I := I) A E G r 0 := by
  classical
  apply valid_small_compact A E hA G r 0 hE
  intro H hH
  let F := H.biUnion id
  obtain ⟨d,hd,hF⟩ := finite_test_plateau E hP F r
  obtain ⟨s,e,hrs,hsd,hze,hed,hv⟩ := hnear d hd
  obtain ⟨p,hp,hv⟩ := (valid_iff_small A E G s e).mp hv
  refine ⟨p,hp,?_⟩
  intro W hW
  have hg : Group (I := I) E W s e = Group E W r 0 :=
    group_at_plateau E (fun t ht => hF t (Finset.mem_biUnion.mpr ⟨W,hW,ht⟩)
      s e hrs hsd hze hed)
  rw [← hg]
  exact hv W (hH hW)

theorem limit_iff_near_valid (hA : IsCompact A) (G : Set (Set T)) (r : ℝ)
    (hE : ∀ t, IsClosed (E t r 0)) (hP : Plateau E) :
    Valid (I := I) A E G r 0 ↔
      ∀ d > 0, ∃ s e, r ≤ s ∧ s ≤ r+d ∧ 0 ≤ e ∧ e ≤ d ∧
        Valid (I := I) A E G s e := by
  constructor
  · intro h d hd
    exact ⟨r,0,le_rfl,by linarith,le_rfl,hd.le,h⟩
  · exact near_valid_limit A E hA G r hE hP

end Groups

section ResourceNames
variable {R : Type*} [DecidableEq R]

def Charge (w : R → ℝ) (U S : Finset R) : ℝ := ∑ r ∈ S \ U, w r

theorem support_single_bound (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (U S : Finset R) (b : ℝ) (hS : Charge w U S ≤ b) (r : R) (hr : r ∈ S) :
    r ∈ U ∨ w r ≤ b := by
  by_cases hu : r ∈ U
  · exact Or.inl hu
  · have hmem : r ∈ S \ U := Finset.mem_sdiff.mpr ⟨hr,hu⟩
    have hle : w r ≤ Charge w U S := Finset.single_le_sum (fun a _ => hw a) hmem
    exact Or.inr (hle.trans hS)

theorem affordable_subsets_finite (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (U : Finset R) (b : ℝ) (h : {r | r ∈ U ∨ w r ≤ b}.Finite) :
    {S : Finset R | Charge w U S ≤ b}.Finite := by
  classical
  apply (h.toFinset.powerset.finite_toSet).subset
  intro S hS
  apply Finset.mem_powerset.mpr
  intro r hr
  exact h.mem_toFinset.mpr (support_single_bound w hw U S b hS r hr)

end ResourceNames

section Transfer
variable {P Q R T : Type*}

def Dominates (A : P → T → ℝ → Prop) (B : Q → T → ℝ → Prop)
    (p : P) (q : Q) (r : ℝ) : Prop :=
  ∀ t d, A p t d → B q t (d+r)

theorem dominance_trans (A : P → T → ℝ → Prop) (B : Q → T → ℝ → Prop)
    (C : R → T → ℝ → Prop) (p : P) (q : Q) (v : R) (r s : ℝ)
    (h : Dominates A B p q r) (hk : Dominates B C q v s) :
    Dominates A C p v (r+s) := by
  intro t d ht
  simpa only [add_assoc] using hk t (d+r) (h t d ht)

def CofinalTransfer {I : Type*} (A : P → T → ℝ → Prop) (B : Q → T → ℝ → Prop)
    (q : I → Q) (r : ℝ) : Prop := ∀ p, ∃ i, Dominates A B p (q i) r

def SelectiveTransfer {I : Type*} (A : P → T → ℝ → Prop) (B : Q → T → ℝ → Prop)
    (q : I → Q) (r : ℝ) : Prop := ∀ p t d, A p t d → ∃ i, B (q i) t (d+r)

theorem cofinal_implies_selective {I : Type*} (A : P → T → ℝ → Prop)
    (B : Q → T → ℝ → Prop) (q : I → Q) (r : ℝ)
    (h : CofinalTransfer A B q r) : SelectiveTransfer A B q r := by
  intro p t d hd
  obtain ⟨i,hi⟩ := h p
  exact ⟨i,hi t d hd⟩

theorem cofinal_transfer_trans {I J : Type*} (A : P → T → ℝ → Prop)
    (B : Q → T → ℝ → Prop) (C : R → T → ℝ → Prop) (q : I → Q) (v : J → R)
    (r s : ℝ) (h : CofinalTransfer A B q r) (hk : CofinalTransfer B C v s) :
    CofinalTransfer A C v (r+s) := by
  intro p
  obtain ⟨i,hi⟩ := h p
  obtain ⟨j,hj⟩ := hk (q i)
  exact ⟨j,dominance_trans A B C _ _ _ r s hi hj⟩

theorem selective_transfer_trans {I J : Type*} (A : P → T → ℝ → Prop)
    (B : Q → T → ℝ → Prop) (C : R → T → ℝ → Prop) (q : I → Q) (v : J → R)
    (r s : ℝ) (h : SelectiveTransfer A B q r) (hk : SelectiveTransfer B C v s) :
    SelectiveTransfer A C v (r+s) := by
  intro p t d ht
  obtain ⟨i,hi⟩ := h p t d ht
  obtain ⟨j,hj⟩ := hk (q i) t (d+r) hi
  exact ⟨j,by simpa only [add_assoc] using hj⟩

end Transfer

section NativeMenu
variable {R J Y Z : Type*} [DecidableEq R] [MetricSpace Z]

def Eligible (w : R → ℝ) (U : Finset R) (W : Finset R → Set J) (b : ℝ) :
    Set (Finset R × J) := {p | Charge w U p.1 ≤ b ∧ p.2 ∈ W p.1}

theorem eligible_finite (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (U : Finset R) (W : Finset R → Set J) (b : ℝ)
    (hNames : {r | r ∈ U ∨ w r ≤ b}.Finite)
    (hW : ∀ S, (W S).Finite) : (Eligible w U W b).Finite := by
  have hS := affordable_subsets_finite w hw U b hNames
  let F : Finset R → Set (Finset R × J) := fun S => (fun j => (S,j)) '' W S
  have hf : (⋃ S ∈ {S : Finset R | Charge w U S ≤ b}, F S).Finite :=
    hS.biUnion (fun S _ => (hW S).image _)
  apply hf.subset
  rintro ⟨S,j⟩ ⟨hs,hj⟩
  exact Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨hs,⟨j,hj,rfl⟩⟩⟩

def NativeRegion (w : R → ℝ) (U : Finset R) (W : Finset R → Set J)
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z)
    (z : Z) (b e : ℝ) : Set Y :=
  {p | ∃ q ∈ Eligible w U W b, p ∈ C q ∧ Near (K q) z e}

theorem region_eq_finite_options (w : R → ℝ) (U : Finset R) (W : Finset R → Set J)
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z) (z : Z)
    (b b' e : ℝ) (hb : b' ≤ b) (hf : (Eligible w U W b).Finite) :
    NativeRegion w U W C K z b' e =
      OptionRegion hf.toFinset C K (fun q => Charge w U q.1) z b' e := by
  ext p
  constructor
  · rintro ⟨q,⟨hq,hW⟩,hc,hn⟩
    exact ⟨q,hf.mem_toFinset.mpr ⟨hq.trans hb,hW⟩,hc,hq,hn⟩
  · rintro ⟨q,hq,hc,hq',hn⟩
    have hh := hf.mem_toFinset.mp hq
    exact ⟨q,⟨hq',hh.2⟩,hc,hn⟩

theorem metric_near_zero (K : Set Z) (z : Z) :
    Near K z 0 ↔ z ∈ K := by
  constructor
  · rintro ⟨y,hy,hd⟩
    have he : dist y z = 0 := le_antisymm hd dist_nonneg
    rwa [dist_eq_zero.mp he] at hy
  · intro h
    exact exact_near _ _ h le_rfl

theorem exact_region_finite_eq (F : Finset (Finset R × J))
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z)
    (c : Finset R × J → ℝ) (z : Z) (b : ℝ) :
    OptionRegion F C K c z b 0 = ExactRegion F C K c z b := by
  ext p
  constructor
  · rintro ⟨q,hq,hc,hb,hn⟩
    exact ⟨q,hq,hc,hb,(metric_near_zero _ _).mp hn⟩
  · rintro ⟨q,hq,hc,hb,hz⟩
    exact ⟨q,hq,hc,hb,(metric_near_zero _ _).mpr hz⟩

theorem native_exact_closed [TopologicalSpace Y]
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (U : Finset R) (W : Finset R → Set J)
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z)
    (z : Z) (b : ℝ) (hNames : {r | r ∈ U ∨ w r ≤ b}.Finite)
    (hW : ∀ S, (W S).Finite) (hC : ∀ q, IsClosed (C q)) :
    IsClosed (NativeRegion w U W C K z b 0) := by
  have hf := eligible_finite w hw U W b hNames hW
  rw [region_eq_finite_options w U W C K z b b 0 le_rfl hf,exact_region_finite_eq]
  exact exact_options_closed _ _ _ _ _ _ (fun q _ => hC q)

theorem native_uniform_plateau (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (U : Finset R) (W : Finset R → Set J)
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z)
    (z : Z) (b : ℝ) (hNames : {r | r ∈ U ∨ w r ≤ b+1}.Finite)
    (hW : ∀ S, (W S).Finite) (hK : ∀ q, IsClosed (K q)) :
    ∃ d > 0, ∀ b' e, b ≤ b' → b' ≤ b+d → 0 ≤ e → e ≤ d →
      NativeRegion w U W C K z b' e = NativeRegion w U W C K z b 0 := by
  have hf := eligible_finite w hw U W (b+1) hNames hW
  obtain ⟨a,ha,hs⟩ := finite_options_plateau hf.toFinset C K
    (fun q => Charge w U q.1) z b (fun q _ => hK q)
  refine ⟨min a 1,lt_min ha (by norm_num),?_⟩
  intro b' e hb hb' he he'
  have hb1 : b' ≤ b+1 := by linarith [min_le_right a (1:ℝ)]
  have hba : b' ≤ b+a := by linarith [min_le_left a (1:ℝ)]
  rw [region_eq_finite_options w U W C K z (b+1) b' e hb1 hf,
      region_eq_finite_options w U W C K z (b+1) b 0 (by linarith) hf,
      exact_region_finite_eq]
  exact hs b' e hb hba he (he'.trans (min_le_left _ _))

theorem native_region_mono (w : R → ℝ) (U : Finset R) (W : Finset R → Set J)
    (C : Finset R × J → Set Y) (K : Finset R × J → Set Z)
    (z : Z) {b b' e e' : ℝ} (hb : b ≤ b') (he : e ≤ e') :
    NativeRegion w U W C K z b e ⊆ NativeRegion w U W C K z b' e' := by
  rintro p ⟨q,⟨hq,hW⟩,hc,hn⟩
  exact ⟨q,⟨hq.trans hb,hW⟩,hc,near_mono _ _ he hn⟩

end NativeMenu

section Infima
variable {Y T I : Type*} [Finite I] [TopologicalSpace Y]
variable (A : Set Y) (E : T → ℝ → ℝ → Set Y)

def FeasibleSurcharge (G : Set (Set T)) (e : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ Valid (I := I) A E G r e}

theorem surcharges_bdd_below (G : Set (Set T)) (e : ℝ) :
    BddBelow (FeasibleSurcharge (I := I) A E G e) :=
  ⟨0,fun _ h => h.1⟩

theorem inf_surcharge_nonneg (G : Set (Set T)) (e : ℝ)
    (h : (FeasibleSurcharge (I := I) A E G e).Nonempty) :
    0 ≤ sInf (FeasibleSurcharge (I := I) A E G e) :=
  le_csInf h (fun _ h => h.1)

theorem inf_surcharge_realized (G : Set (Set T))
    (hA : IsCompact A) (hE : ∀ t r, IsClosed (E t r 0))
    (hP : Plateau E) (h : (FeasibleSurcharge (I := I) A E G 0).Nonempty) :
    sInf (FeasibleSurcharge (I := I) A E G 0) ∈ FeasibleSurcharge (I := I) A E G 0 := by
  let S := FeasibleSurcharge (I := I) A E G 0
  let r := sInf S
  have hb := surcharges_bdd_below (I := I) A E G 0
  refine ⟨inf_surcharge_nonneg A E G 0 h,?_⟩
  apply near_valid_limit A E hA G r (fun t => hE t r) hP
  intro d hd
  obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt h (show sInf S < r+d by dsimp [r]; linarith)
  exact ⟨s,0,csInf_le hb hs,hlt.le,le_rfl,hd.le,hs.2⟩

theorem finite_threshold_obstruction (G : Set (Set T)) (r : ℝ)
    (hA : IsCompact A) (hE : ∀ t, IsClosed (E t r 0))
    (h : ¬ Valid (I := I) A E G r 0) :
    ∃ H : Finset (Finset T), (↑H : Set (Finset T)) ⊆ SmallGroups G ∧
      ¬ (∃ p ∈ Family (I := I) A, ∀ F ∈ H, p ∈ Group E F r 0) :=
  finite_group_obstruction A E hA G r 0 hE h

def BudgetMonotone : Prop :=
  ∀ t r s e, r ≤ s → E t r e ⊆ E t s e

theorem valid_budget_mono (hM : BudgetMonotone E) (G : Set (Set T))
    {r s e : ℝ} (h : r ≤ s) (hr : Valid (I := I) A E G r e) :
    Valid (I := I) A E G s e := by
  obtain ⟨p,hp,hh⟩ := hr
  refine ⟨p,hp,?_⟩
  intro S hs
  obtain ⟨i,hi⟩ := hh S hs
  exact ⟨i,fun t ht => hM t r s e h (hi t ht)⟩

theorem approx_bound_to_exact (G : Set (Set T)) (r : ℝ)
    (hA : IsCompact A) (hE : ∀ t, IsClosed (E t r 0))
    (hP : Plateau E) (hM : BudgetMonotone E)
    (hnear : ∀ d > 0, ∃ s e, s ≤ r+d ∧ 0 ≤ e ∧ e ≤ d ∧
      Valid (I := I) A E G s e) :
    Valid (I := I) A E G r 0 := by
  apply near_valid_limit A E hA G r hE hP
  intro d hd
  obtain ⟨s,e,hs,he,he',hv⟩ := hnear d hd
  refine ⟨max s r,e,le_max_right _ _,max_le hs (by linarith),he,he',?_⟩
  exact valid_budget_mono A E hM G (le_max_left _ _) hv

theorem approximate_infimum_bound_exact (G : Set (Set T)) (r : ℝ)
    (hA : IsCompact A) (hE : ∀ t, IsClosed (E t r 0))
    (hP : Plateau E) (hM : BudgetMonotone E)
    (h : ∀ e > 0, (FeasibleSurcharge (I := I) A E G e).Nonempty ∧
          sInf (FeasibleSurcharge (I := I) A E G e) ≤ r) :
    Valid (I := I) A E G r 0 := by
  apply approx_bound_to_exact A E G r hA hE hP hM
  intro d hd
  obtain ⟨hne,hInf⟩ := h d hd
  have hlt : sInf (FeasibleSurcharge (I := I) A E G d) < r+d := by linarith
  obtain ⟨s,hs,hsl⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨s,d,hsl.le,hd.le,le_rfl,hs.2⟩

end Infima

section ApproxTransfer
variable {P Q R T Z : Type*} [PseudoMetricSpace Z]

def ApproxDominates (A : P → T → Z → ℝ → Prop) (B : Q → T → Z → ℝ → Prop)
    (p : P) (q : Q) (r e : ℝ) : Prop :=
  ∀ t z d, A p t z d → ∃ y, B q t y (d+r) ∧ dist y z ≤ e

theorem approx_dominance_trans (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (C : R → T → Z → ℝ → Prop)
    (p : P) (q : Q) (v : R) (r s e f : ℝ)
    (h : ApproxDominates A B p q r e) (hk : ApproxDominates B C q v s f) :
    ApproxDominates A C p v (r+s) (e+f) := by
  intro t z d ht
  obtain ⟨y,hy,hdy⟩ := h t z d ht
  obtain ⟨x,hx,hdx⟩ := hk t y (d+r) hy
  refine ⟨x,by simpa only [add_assoc] using hx,?_⟩
  have htr := dist_triangle x y z
  linarith

def ApproxCofinal {I : Type*} (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (q : I → Q) (r e : ℝ) : Prop :=
  ∀ p, ∃ i, ApproxDominates A B p (q i) r e

def ApproxSelective {I : Type*} (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (q : I → Q) (r e : ℝ) : Prop :=
  ∀ p t z d, A p t z d → ∃ i y, B (q i) t y (d+r) ∧ dist y z ≤ e

theorem approx_cofinal_selective {I : Type*} (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (q : I → Q) (r e : ℝ)
    (h : ApproxCofinal A B q r e) : ApproxSelective A B q r e := by
  intro p t z d ht
  obtain ⟨i,hi⟩ := h p
  obtain ⟨y,hy,hd⟩ := hi t z d ht
  exact ⟨i,y,hy,hd⟩

theorem approx_cofinal_trans {I J : Type*} (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (C : R → T → Z → ℝ → Prop)
    (q : I → Q) (v : J → R) (r s e f : ℝ)
    (h : ApproxCofinal A B q r e) (hk : ApproxCofinal B C v s f) :
    ApproxCofinal A C v (r+s) (e+f) := by
  intro p
  obtain ⟨i,hi⟩ := h p
  obtain ⟨j,hj⟩ := hk (q i)
  exact ⟨j,approx_dominance_trans A B C _ _ _ r s e f hi hj⟩

theorem approx_selective_trans {I J : Type*} (A : P → T → Z → ℝ → Prop)
    (B : Q → T → Z → ℝ → Prop) (C : R → T → Z → ℝ → Prop)
    (q : I → Q) (v : J → R) (r s e f : ℝ)
    (h : ApproxSelective A B q r e) (hk : ApproxSelective B C v s f) :
    ApproxSelective A C v (r+s) (e+f) := by
  intro p t z d ht
  obtain ⟨i,y,hy,hdy⟩ := h p t z d ht
  obtain ⟨j,x,hx,hdx⟩ := hk (q i) t y (d+r) hy
  refine ⟨j,x,by simpa only [add_assoc] using hx,?_⟩
  have htr := dist_triangle x y z
  linarith

end ApproxTransfer

section NamedVariants
variable {R : Type*} [DecidableEq R]

def UnitBudget (S U : Finset R) (d : ℝ) : Prop :=
  S.Nonempty ∧ (1 ≤ d ∨ (0 ≤ d ∧ ∃ r ∈ S, r ∈ U))

theorem unit_zero (S U : Finset R) :
    UnitBudget S U 0 ↔ ∃ r ∈ S, r ∈ U := by
  constructor
  · rintro ⟨_,h|h⟩
    · norm_num at h
    · exact h.2
  · rintro ⟨r,hr,hu⟩
    exact ⟨⟨r,hr⟩,Or.inr ⟨le_rfl,r,hr,hu⟩⟩

theorem unit_budget_nonneg {S U : Finset R} {d : ℝ} (h : UnitBudget S U d) : 0 ≤ d := by
  rcases h.2 with h|h
  · linarith
  · exact h.1

theorem unit_budget_one (S U : Finset R) (hS : S.Nonempty) {d : ℝ} (hd : 1 ≤ d) :
    UnitBudget S U d := ⟨hS,Or.inl hd⟩

theorem unit_zero_reflection (S : Finset R) (r : R) :
    UnitBudget S {r} 0 ↔ r ∈ S := by simp [unit_zero]

theorem unit_transfer_under_one_subset (S V : Finset R) (r : ℝ)
    (hr : r<1) (h : ∀ U d, UnitBudget S U d → UnitBudget V U (d+r)) :
    S ⊆ V := by
  intro a ha
  have ht := h {a} 0 ((unit_zero_reflection S a).mpr ha)
  simp only [zero_add,UnitBudget] at ht
  rcases ht.2 with hh|hh
  · linarith
  · obtain ⟨b,hb,hab⟩ := hh.2
    simpa [Finset.mem_singleton.mp hab] using hb

theorem unit_subset_transfer (S V : Finset R) (h : S ⊆ V) :
    ∀ U d, UnitBudget S U d → UnitBudget V U d := by
  intro U d hd
  refine ⟨hd.1.mono h,?_⟩
  rcases hd.2 with h|⟨h,r,hr,hu⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,r,‹S ⊆ V› hr,hu⟩

theorem unit_one_transfer (S V : Finset R) (hv : V.Nonempty) :
    ∀ U d, UnitBudget S U d → UnitBudget V U (d+1) := by
  intro U d h
  exact unit_budget_one V U hv (by linarith [unit_budget_nonneg h])

theorem exact_size_forced_identity (S V : Finset R) (r : ℝ) (hr : r<1)
    (hc : S.card=V.card)
    (h : ∀ U d, UnitBudget S U d → UnitBudget V U (d+r)) : S=V :=
  Finset.eq_of_subset_of_card_le (unit_transfer_under_one_subset S V r hr h) (le_of_eq hc.symm)

theorem unit_selective_cover {I : Type*} (W : Finset R) (V : I → Finset R)
    (h : ∀ r ∈ W, ∃ i, r ∈ V i) (S : Finset R) (hs : S ⊆ W)
    (U : Finset R) (d : ℝ) (hd : UnitBudget S U d) :
    ∃ i, UnitBudget (V i) U d := by
  rcases hd.2 with h1|⟨h0,a,ha,hU⟩
  · obtain ⟨a,ha⟩ := hd.1
    obtain ⟨i,hi⟩ := h a (hs ha)
    exact ⟨i,unit_budget_one _ _ ⟨a,hi⟩ h1⟩
  · obtain ⟨i,hi⟩ := h a (hs ha)
    exact ⟨i,⟨⟨a,hi⟩,Or.inr ⟨h0,a,hi,hU⟩⟩⟩

theorem missing_variant_obstruction {I : Type*} (V : I → Finset R) (S : Finset R)
    (r : ℝ) (hr : r<1) (a : R) (_ha : a ∈ S)
    (hmiss : ∀ i, a ∉ V i) :
    ¬ ∃ i, UnitBudget (V i) {a} r := by
  rintro ⟨i,hi⟩
  rcases hi.2 with h|⟨h0,b,hb,hu⟩
  · linarith
  · exact hmiss i (by simpa [Finset.mem_singleton.mp hu] using hb)

end NamedVariants

end O8Integrated
