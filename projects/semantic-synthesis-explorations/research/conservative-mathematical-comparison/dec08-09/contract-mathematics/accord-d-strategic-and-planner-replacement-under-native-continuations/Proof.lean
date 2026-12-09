import Mathlib
open Set
namespace AccordOrder
universe u v
variable {X : Type u} {J : Type v}
def StrictPO (R : X → X → Prop) :=
  (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z)
def Maximal (R : X → X → Prop) (M : Set X) : Set X :=
  {x | x ∈ M ∧ ∀ y ∈ M, ¬ R x y}
def Valid (M W L : J → Set X) (A B R : X → X → Prop) :=
  StrictPO R ∧ (∀ x y, A x y → R x y) ∧ (∀ x y, B x y → ¬ R x y) ∧
    (∀ j, W j ⊆ Maximal R (M j)) ∧ (∀ j, Disjoint (L j) (Maximal R (M j)))
def Loser (L : J → Set X) := {z : J × X // z.2 ∈ L z.1}
def Forbidden (M W : J → Set X) (B : X → X → Prop) (x y : X) :=
  B x y ∨ x=y ∨ ∃ j, x ∈ W j ∧ y ∈ M j
def Gen (L : J → Set X) (A : X → X → Prop) (f : Loser L → X) (x y : X) :=
  A x y ∨ ∃ z : Loser L, x=z.val.2 ∧ y=f z
def Promotion (M L : J → Set X) (f : Loser L → X) :=
  ∀ z : Loser L, f z ∈ M z.val.1
def Avoid (R F : X → X → Prop) := ∀ x y, R x y → ¬ F x y

theorem valid_avoids (M W L : J → Set X) (A B R : X → X → Prop)
    (h : Valid M W L A B R) : Avoid R (Forbidden M W B) := by
  intro x y he hf
  rcases hf with hb|heq|⟨j,hw,hm⟩
  · exact h.2.2.1 x y hb he
  · subst y
    exact h.1.1 x he
  · exact (h.2.2.2.1 j hw).2 y hm he

theorem transgen_below {r R : X → X → Prop}
    (h : ∀ x y, r x y → R x y) (htr : ∀ x y z, R x y → R y z → R x z) :
    ∀ x y, Relation.TransGen r x y → R x y := by
  intro x y he
  induction he with
  | single hr => exact h _ _ hr
  | tail hp hr ih => exact htr _ _ _ ih (h _ _ hr)

theorem comparison_from_promotions (M W L : J → Set X) (A B : X → X → Prop)
    (hW : ∀ j, W j ⊆ M j) (f : Loser L → X)
    (hp : Promotion M L f)
    (ha : Avoid (Relation.TransGen (Gen L A f)) (Forbidden M W B)) :
    Valid M W L A B (Relation.TransGen (Gen L A f)) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x hx
    exact ha x x hx (Or.inr (Or.inl rfl))
  · intro x y z hxy hyz
    exact hxy.trans hyz
  · intro x y hx
    exact Relation.TransGen.single (Or.inl hx)
  · intro x y hb hx
    exact ha x y hx (Or.inl hb)
  · intro j x hx
    refine ⟨hW j hx,?_⟩
    intro y hy he
    exact ha x y he (Or.inr (Or.inr ⟨j,hx,hy⟩))
  · intro j
    apply Set.disjoint_left.mpr
    intro x hx hmax
    let l : Loser L := ⟨(j,x),hx⟩
    exact hmax.2 (f l) (hp l) (Relation.TransGen.single (Or.inr ⟨l,rfl,rfl⟩))

theorem promotions_from_valid (M W L : J → Set X) (A B R : X → X → Prop)
    (hL : ∀ j, L j ⊆ M j) (h : Valid M W L A B R) :
    ∃ f : Loser L → X, Promotion M L f ∧
      (∀ x y, Gen L A f x y → R x y) ∧
      Avoid (Relation.TransGen (Gen L A f)) (Forbidden M W B) := by
  classical
  have hm : ∀ l : Loser L, ∃ y ∈ M l.val.1, R l.val.2 y := by
    intro l
    have hn : l.val.2 ∉ Maximal R (M l.val.1) :=
      fun hm => Set.disjoint_left.mp (h.2.2.2.2 l.val.1) l.property hm
    by_contra! hh
    exact hn ⟨hL _ l.property,fun y hy => hh y hy⟩
  choose f hM hR using hm
  have hsub : ∀ x y, Gen L A f x y → R x y := by
    intro x y hgen
    rcases hgen with hA|⟨l,rfl,rfl⟩
    · exact h.2.1 x y hA
    · exact hR l
  refine ⟨f,hM,hsub,?_⟩
  intro x y he
  exact valid_avoids M W L A B R h x y (transgen_below hsub h.1.2 x y he)

theorem exact_promotion_criterion (M W L : J → Set X) (A B : X → X → Prop)
    (hW : ∀ j, W j ⊆ M j) (hL : ∀ j, L j ⊆ M j) :
    (∃ R, Valid M W L A B R) ↔
      ∃ f : Loser L → X, Promotion M L f ∧
        Avoid (Relation.TransGen (Gen L A f)) (Forbidden M W B) := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨f,hp,_,ha⟩ := promotions_from_valid M W L A B R hL hR
    exact ⟨f,hp,ha⟩
  · rintro ⟨f,hp,ha⟩
    exact ⟨_,comparison_from_promotions M W L A B hW f hp ha⟩

theorem full_rows_exact (M W : J → Set X) (A B R : X → X → Prop)
    (h : Valid M W (fun j => M j \ W j) A B R) :
    ∀ j, Maximal R (M j) = W j := by
  intro j
  apply Set.Subset.antisymm _ (h.2.2.2.1 j)
  intro x hx
  by_contra hn
  exact Set.disjoint_left.mp (h.2.2.2.2 j) ⟨hx.1,hn⟩ hx

theorem exact_rows_imply_valid (M W : J → Set X) (A B R : X → X → Prop)
    (hP : StrictPO R) (hA : ∀ x y, A x y → R x y) (hB : ∀ x y, B x y → ¬R x y)
    (h : ∀ j, Maximal R (M j) = W j) :
    Valid M W (fun j => M j \ W j) A B R := by
  refine ⟨hP,hA,hB,?_,?_⟩
  · intro j
    rw [h j]
  · intro j
    rw [h j]
    exact Set.disjoint_left.mpr (fun x hx hw => hx.2 hw)

theorem value_grade_from_rows {V : Type*} (M W L : J → Set X)
    (A B R : X → X → Prop) (q : J → X → V) (D : J → Set V)
    (h : Valid M W L A B R)
    (hw : ∀ j, D j ⊆ q j '' W j)
    (hl : ∀ j x, x ∈ M j → q j x ∉ D j → x ∈ L j) :
    ∀ j, q j '' Maximal R (M j) = D j := by
  intro j
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    exact Set.disjoint_left.mp (h.2.2.2.2 j) (hl j x hx.1 hn) hx
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := hw j hv
    exact ⟨x,h.2.2.2.1 j hx,rfl⟩

theorem value_grade_yields_rows {V : Type*} (M : J → Set X) (q : J → X → V)
    (D : J → Set V) (A B R : X → X → Prop)
    (hP : StrictPO R) (ha : ∀ x y,A x y→R x y) (hb : ∀ x y,B x y→¬R x y)
    (h : ∀ j, q j '' Maximal R (M j) = D j) :
    ∃ W : J → Set X, Valid M W (fun j => {x | x∈M j ∧ q j x∉D j}) A B R ∧
      ∀ j, D j ⊆ q j '' W j := by
  refine ⟨fun j=>Maximal R (M j),⟨hP,ha,hb,fun j=>Set.Subset.rfl,?_⟩,?_⟩
  · intro j
    apply Set.disjoint_left.mpr
    intro x hx hm
    exact hx.2 (by rw [← h j]; exact ⟨x,hm,rfl⟩)
  · intro j
    rw [h j]

end AccordOrder


namespace AccordOrder
open Set
variable {X Y I : Type*}

theorem forward_profit_reflects_equilibrium (E : X → Y → Prop)
    (P : X → I → Prop) (Q : Y → I → Prop)
    (h : ∀ x y i, E x y → P x i → Q y i)
    (x : X) (y : Y) (hm : E x y)
    (hy : ∀ i, ¬ Q y i) : ∀ i, ¬ P x i :=
  fun i hp => hy i (h x y i hm hp)

theorem back_profit_preserves_equilibrium (E : X → Y → Prop)
    (P : X → I → Prop) (Q : Y → I → Prop)
    (h : ∀ x y i, E x y → Q y i → P x i)
    (x : X) (y : Y) (hm : E x y)
    (hx : ∀ i, ¬ P x i) : ∀ i, ¬ Q y i :=
  fun i hp => hx i (h x y i hm hp)

theorem pair_mask_max_iff (R : X → X → Prop) (hir : ∀ x, ¬R x x) (x y : X) :
    x∈Maximal R ({x,y}:Set X) ↔ ¬ R x y := by
  constructor
  · intro h
    exact h.2 y (by simp)
  · intro h
    refine ⟨by simp,?_⟩
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact hir _
    · exact h

theorem all_pair_masks_force (R S : X → X → Prop)
    (hr : ∀ x, ¬R x x) (hs : ∀ x, ¬S x x)
    (h : ∀ x y, Maximal R ({x,y}:Set X)=Maximal S ({x,y}:Set X)) :
    ∀ x y, R x y ↔ S x y := by
  intro x y
  have he : x∈Maximal R ({x,y}:Set X) ↔ x∈Maximal S ({x,y}:Set X) := by rw [h x y]
  rw [pair_mask_max_iff R hr,pair_mask_max_iff S hs] at he
  exact not_iff_not.mp he

theorem singletons_maximal (R : X → X → Prop) (hir : ∀ x, ¬R x x) (x : X) :
    Maximal R ({x}:Set X)={x} := by
  ext y
  constructor
  · exact fun h => h.1
  · intro h
    have he : y=x := h
    subst y
    exact ⟨by simp,fun z hz => by have hz' : z=x := hz; subst z; exact hir x⟩

theorem path_three_mask_failure (a b c : X) (R I : X → X → Prop)
    (hP : StrictPO R) (hi : ∀ x, ¬I x x)
    (hab : I a b) (hbc : I b c) (hn : ¬I a c)
    (h1 : Maximal R ({a,b}:Set X)=Maximal I ({a,b}:Set X))
    (h2 : Maximal R ({b,c}:Set X)=Maximal I ({b,c}:Set X)) :
    Maximal R ({a,c}:Set X)≠Maximal I ({a,c}:Set X) := by
  have hrab : R a b := by
    by_contra hn'
    have hm : a∈Maximal R ({a,b}:Set X) := (pair_mask_max_iff R hP.1 a b).mpr hn'
    rw [h1] at hm
    exact (pair_mask_max_iff I hi a b).mp hm hab
  have hrbc : R b c := by
    by_contra hn'
    have hm : b∈Maximal R ({b,c}:Set X) := (pair_mask_max_iff R hP.1 b c).mpr hn'
    rw [h2] at hm
    exact (pair_mask_max_iff I hi b c).mp hm hbc
  intro he
  have hm : a∈Maximal I ({a,c}:Set X) := (pair_mask_max_iff I hi a c).mpr hn
  rw [← he] at hm
  exact (pair_mask_max_iff R hP.1 a c).mp hm (hP.2 _ _ _ hrab hrbc)

def Targets (q : X → Y) (R : X → X → Prop) (x : X) : Set Y :=
  {b | ∃ y, R x y ∧ q y=b}
def AvoidTargets (D T : Set Y) := ∀ b ∈ T, b∉D
def Signature (a : Y) (D E : Set Y) :=
  (a∈D ∧ a∈E) ∨ (a∉D ∧ a∉E ∧ D=E)

theorem signature_from_pair_masks (a : Y) (D E : Set Y)
    (hs : AvoidTargets D {a} ↔ AvoidTargets E {a})
    (hp : ∀ b, AvoidTargets D {a,b} ↔ AvoidTargets E {a,b}) :
    Signature a D E := by
  classical
  have h0 : a∉D ↔ a∉E := by simpa [AvoidTargets] using hs
  by_cases hd : a∈D
  · exact Or.inl ⟨hd,by by_contra hn; exact (h0.mpr hn) hd⟩
  · have he : a∉E := h0.mp hd
    refine Or.inr ⟨hd,he,?_⟩
    ext b
    have h' : b∉D ↔ b∉E := by
      have hh := hp b
      simpa [AvoidTargets,hd,he] using hh
    exact not_iff_not.mp h'

theorem signature_suffices_all_masks (a : Y) (D E : Set Y) (h : Signature a D E) :
    ∀ T : Set Y, a∈T → (AvoidTargets D T ↔ AvoidTargets E T) := by
  intro T ha
  rcases h with ⟨hd,he⟩|⟨_,_,rfl⟩
  · constructor
    · intro h'; exact False.elim (h' a ha hd)
    · intro h'; exact False.elim (h' a ha he)
  · rfl

theorem exact_signature_iff (a : Y) (D E : Set Y) :
    (∀ T : Set Y, a∈T → (AvoidTargets D T ↔ AvoidTargets E T)) ↔ Signature a D E := by
  constructor
  · intro h
    exact signature_from_pair_masks a D E (h {a} (by simp)) (fun b => h {a,b} (by simp))
  · exact signature_suffices_all_masks a D E

theorem native_mask_target_equivalence (q : X → Y) (R : X → X → Prop) (T : Set Y) (x : X) :
    x∈Maximal R (q ⁻¹' T) ↔ q x∈T ∧ AvoidTargets (Targets q R x) T := by
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    rintro b hb ⟨y,hR,he⟩
    apply hx.2 y _ hR
    change q y∈T
    rwa [he]
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro y hy hR
    exact h (q y) hy ⟨y,hR,rfl⟩

theorem all_actual_winners_lift (q : X → Y) (R : X → X → Prop) (P : Y → Y → Prop)
    (h : ∀ x b, b∈Targets q R x ↔ P (q x) b) (T : Set Y) :
    Maximal R (q ⁻¹' T) = q ⁻¹' Maximal P T := by
  ext x
  rw [native_mask_target_equivalence]
  change q x∈T ∧ (∀ b∈T, b∉Targets q R x) ↔ q x∈T ∧ (∀ b∈T, ¬P (q x) b)
  simp only [h]

end AccordOrder


namespace AccordOrder
open Set
section Score
variable {X : Type*}
noncomputable def CutTerm (U : ℕ → Set X) (x : X) (n : ℕ) : ℝ := by
  classical
  exact if x∈U n then (1/2:ℝ)^n else 0
noncomputable def CutScore (U : ℕ → Set X) (x : X) : ℝ := ∑' n, CutTerm U x n
theorem cutTerm_summable (U : ℕ → Set X) (x : X) : Summable (CutTerm U x) := by
  classical
  apply Summable.of_nonneg_of_le (f:=fun n:ℕ=>(1/2:ℝ)^n)
  · intro n
    unfold CutTerm
    split <;> positivity
  · intro n
    unfold CutTerm
    split <;> first | exact le_rfl | positivity
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem cut_term_mono (U : ℕ → Set X) (x y : X)
    (h : ∀ n, x∈U n → y∈U n) : ∀ n, CutTerm U x n ≤ CutTerm U y n := by
  classical
  intro n
  by_cases hx:x∈U n
  · simp [CutTerm,hx,h n hx]
  · rw [CutTerm,if_neg hx]
    unfold CutTerm
    split <;> positivity
theorem upward_cuts_monotone (U : ℕ → Set X) (x y : X)
    (h : ∀ n, x∈U n → y∈U n) : CutScore U x ≤ CutScore U y :=
  Summable.tsum_le_tsum (cut_term_mono U x y h) (cutTerm_summable U x) (cutTerm_summable U y)

theorem upward_cuts_strict (U : ℕ → Set X) (x y : X)
    (h : ∀ n, x∈U n → y∈U n) (hs : ∃ n, x∉U n ∧ y∈U n) :
    CutScore U x < CutScore U y := by
  classical
  obtain ⟨n,hx,hy⟩ := hs
  apply Summable.tsum_lt_tsum (i:=n) (cut_term_mono U x y h) _ (cutTerm_summable U x) (cutTerm_summable U y)
  simp only [CutTerm,hx,hy,if_false,if_true]
  positivity

theorem countable_strict_comparisons_score (H S : X → X → Prop)
    (href : ∀ x, H x x) (htr : ∀ x y z, H x y → H y z → H x z)
    (hS : ∀ x y, S x y → H x y ∧ ¬H y x)
    (enum : ℕ → X×X) (henum : ∀ x y, S x y → ∃ n, enum n=(x,y)) :
    ∃ f : X→ℝ, (∀ x y, H x y→f x≤f y) ∧ (∀ x y,S x y→f x<f y) := by
  let U : ℕ→Set X := fun n=>{x | H (enum n).2 x}
  refine ⟨CutScore U,?_,?_⟩
  · intro x y hxy
    exact upward_cuts_monotone U x y (fun n hn => htr _ _ _ hn hxy)
  · intro x y hxy
    apply upward_cuts_strict U x y
    · exact fun n hn => htr _ _ _ hn (hS x y hxy).1
    · obtain ⟨n,hn⟩ := henum x y hxy
      refine ⟨n,?_,?_⟩
      · change ¬H (enum n).2 x
        rw [hn]
        exact (hS x y hxy).2
      · change H (enum n).2 y
        rw [hn]
        exact href y

theorem actual_score_exact_rows {J : Type*} (M W : J→Set X) (f : X→ℝ)
    (hW : ∀j,W j⊆M j)
    (hwin : ∀ j x, x∈W j → ∀ y∈M j, f y≤f x)
    (hlose : ∀ j x, x∈M j → x∉W j → ∃ y∈M j,f x<f y) :
    ∀j, Maximal (fun x y=>f x<f y) (M j)=W j := by
  intro j
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hn
    obtain ⟨y,hy,hh⟩ := hlose j x hx.1 hn
    exact hx.2 y hy hh
  · intro x hx
    exact ⟨hW j hx,fun y hy => not_lt_of_ge (hwin j x hx y hy)⟩

end Score

section Principle
variable {X J : Type*} (M W L : J→Set X) (A B : X→X→Prop)
def MeetOrder (x y : X) := ∀ R, Valid M W L A B R → R x y
def JoinOrder (x y : X) := ∃ R, Valid M W L A B R ∧ R x y

theorem meet_safe (hex : ∃R,Valid M W L A B R) :
    StrictPO (MeetOrder M W L A B) ∧
    (∀ x y,A x y→MeetOrder M W L A B x y) ∧
    (∀ x y,B x y→¬MeetOrder M W L A B x y) ∧
    (∀ j,W j⊆Maximal (MeetOrder M W L A B) (M j)) := by
  obtain ⟨R,hR⟩ := hex
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x h
    exact hR.1.1 x (h R hR)
  · intro x y z h1 h2 R' hR'
    exact hR'.1.2 x y z (h1 R' hR') (h2 R' hR')
  · intro x y h R' hR'
    exact hR'.2.1 x y h
  · intro x y h hb
    exact hR.2.2.1 x y h (hb R hR)
  · intro j x hx
    refine ⟨(hR.2.2.2.1 j hx).1,?_⟩
    intro y hy he
    exact (hR.2.2.2.1 j hx).2 y hy (he R hR)

theorem least_order_iff_meet_valid (_hex : ∃ R,Valid M W L A B R) :
    (∃ R, Valid M W L A B R ∧ ∀ S, Valid M W L A B S→∀x y,R x y→S x y) ↔
     Valid M W L A B (MeetOrder M W L A B) := by
  constructor
  · rintro ⟨R,hR,hmin⟩
    have he : MeetOrder M W L A B=R := by
      funext x y
      apply propext
      exact ⟨fun h=>h R hR,fun h S hS=>hmin S hS x y h⟩
    rwa [he]
  · intro h
    exact ⟨_,h,fun S hS x y hxy=>hxy S hS⟩

theorem meet_valid_iff_promotes (hex : ∃R,Valid M W L A B R) :
    Valid M W L A B (MeetOrder M W L A B) ↔
      ∀ j, Disjoint (L j) (Maximal (MeetOrder M W L A B) (M j)) := by
  constructor
  · exact fun h=>h.2.2.2.2
  · intro h
    obtain ⟨hP,hA,hB,hW⟩ := meet_safe M W L A B hex
    exact ⟨hP,hA,hB,hW,h⟩

theorem greatest_order_iff_path_avoid (hex : ∃R,Valid M W L A B R) (hW : ∀j,W j⊆M j) :
    (∃ R, Valid M W L A B R ∧ ∀ S,Valid M W L A B S→∀x y,S x y→R x y) ↔
     Avoid (Relation.TransGen (JoinOrder M W L A B)) (Forbidden M W B) := by
  constructor
  · rintro ⟨R,hR,hmax⟩ x y hp
    apply valid_avoids M W L A B R hR x y
    apply transgen_below _ hR.1.2 x y hp
    rintro a b ⟨S,hS,h⟩
    exact hmax S hS a b h
  · intro ha
    obtain ⟨R,hR⟩ := hex
    let P := Relation.TransGen (JoinOrder M W L A B)
    have hsub : ∀x y, R x y→P x y :=
      fun x y h=>Relation.TransGen.single ⟨R,hR,h⟩
    have hv : Valid M W L A B P := by
      refine ⟨⟨fun x hx=>ha x x hx (Or.inr (Or.inl rfl)), fun x y z hxy hyz => hxy.trans hyz⟩,?_,?_,?_,?_⟩
      · intro x y h
        exact hsub x y (hR.2.1 x y h)
      · intro x y h he
        exact ha x y he (Or.inl h)
      · intro j x hx
        refine ⟨hW j hx,?_⟩
        intro y hy he
        exact ha x y he (Or.inr (Or.inr ⟨j,hx,hy⟩))
      · intro j
        apply Set.disjoint_left.mpr
        intro x hx hxP
        apply Set.disjoint_left.mp (hR.2.2.2.2 j) hx
        exact ⟨hxP.1,fun y hy hxy=>hxP.2 y hy (hsub x y hxy)⟩
    exact ⟨P,hv,fun S hS x y hxy=>Relation.TransGen.single ⟨S,hS,hxy⟩⟩

end Principle
end AccordOrder


namespace AccordOrder.Partition
open Set
variable {C : Type*}
def Class (R : C→C→Prop) (x : C) : Set C := {y|R x y}
def Sufficient (K : Set C→Prop) (R : C→C→Prop) := Equivalence R ∧ ∀x,K (Class R x)
def PairGraph (K : Set C→Prop) (x y : C) := K ({x,y}:Set C)
def Components (K : Set C→Prop) := Relation.EqvGen (PairGraph K)
def PairPart (a b : C) (x y : C) := x=y ∨ (x∈({a,b}:Set C) ∧ y∈({a,b}:Set C))

theorem pair_part_equiv (a b : C) : Equivalence (PairPart a b) := by
  constructor
  · intro x; exact Or.inl rfl
  · intro x y h
    rcases h with h|⟨hx,hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy,hx⟩
  · intro x y z h1 h2
    rcases h1 with rfl|⟨hx,hy⟩
    · exact h2
    rcases h2 with rfl|⟨_,hz⟩
    · exact Or.inr ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hz⟩

theorem compatible_pair_realizes_partition (K : Set C→Prop)
    (hd : ∀A B:Set C,A⊆B→K B→K A) (hs : ∀x,K ({x}:Set C))
    (a b : C) (hab : PairGraph K a b) :
    Sufficient K (PairPart a b) := by
  refine ⟨pair_part_equiv a b,?_⟩
  intro x
  by_cases hx : x∈({a,b}:Set C)
  · apply hd _ _ _ hab
    intro y hy
    rcases hy with rfl|⟨_,hy⟩
    · exact hx
    · exact hy
  · apply hd _ _ _ (hs x)
    intro y hy
    rcases hy with he|⟨he,_⟩
    · exact he.symm
    · contradiction

theorem components_equiv (K : Set C→Prop) : Equivalence (Components K) := by
  exact ⟨fun x => Relation.EqvGen.refl x,fun {x y} h => Relation.EqvGen.symm x y h,fun {x y z} h h' => Relation.EqvGen.trans x y z h h'⟩

theorem sufficient_refines_components (K : Set C→Prop)
    (hd : ∀A B:Set C,A⊆B→K B→K A) (R : C→C→Prop)
    (h : Sufficient K R) :
    ∀x y,R x y→ Components K x y := by
  intro x y hxy
  apply Relation.EqvGen.rel
  apply hd _ (Class R x) _ (h.2 x)
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact h.1.refl _
  · exact hxy

theorem component_below_equiv (K : Set C→Prop) (R : C→C→Prop) (hR:Equivalence R)
    (h : ∀x y,PairGraph K x y→R x y) :
    ∀x y,Components K x y→R x y := by
  intro x y hp
  induction hp with
  | rel x y hxy => exact h x y hxy
  | refl x => exact hR.refl x
  | symm x y _ ih => exact hR.symm ih
  | trans x y z _ _ ih1 ih2 => exact hR.trans ih1 ih2

theorem coarsest_exists_iff_components (K : Set C→Prop)
    (hd : ∀A B:Set C,A⊆B→K B→K A) (hs : ∀x,K ({x}:Set C)) :
    (∃ R,Sufficient K R∧∀S,Sufficient K S→∀x y,S x y→R x y) ↔
      ∀x,K (Class (Components K) x) := by
  constructor
  · rintro ⟨R,hR,hmax⟩
    have hp : ∀x y,PairGraph K x y→R x y := by
      intro x y hab
      apply hmax (PairPart x y) (compatible_pair_realizes_partition K hd hs x y hab)
      exact Or.inr ⟨by simp,by simp⟩
    intro x
    apply hd _ (Class R x) _ (hR.2 x)
    exact fun y hy => component_below_equiv K R hR.1 hp x y hy
  · intro hk
    exact ⟨Components K,⟨components_equiv K,hk⟩,fun R hR=>sufficient_refines_components K hd R hR⟩

end AccordOrder.Partition


namespace AccordOrder.Cycle
open Set
variable {n : ℕ}
def nxt (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val+1<n+1 then ⟨i.val+1,h⟩ else 0
def CutRank (k i : Fin (n+1)) : ℕ :=
  if i.val≤k.val then n+1+i.val else i.val

theorem cut_rank_increases (k i : Fin (n+1)) (hi : i≠k) :
    CutRank k i < CutRank k (nxt i) := by
  have hne : i.val≠k.val := fun h=>hi (Fin.ext h)
  have hi0 := i.isLt
  have hk0 := k.isLt
  by_cases h : i.val+1<n+1
  · have hv : (nxt i).val=i.val+1 := by simp [nxt,h]
    simp only [CutRank,hv]
    by_cases h1 : i.val≤k.val
    · have h2 : i.val+1≤k.val := by omega
      rw [if_pos h1,if_pos h2]
      omega
    · have h2 : ¬ i.val+1≤k.val := by omega
      rw [if_neg h1,if_neg h2]
      omega
  · have hv : (nxt i).val=0 := by simp [nxt,h]
    have h1 : ¬i.val≤k.val := by omega
    simp only [CutRank,hv,if_neg h1,if_pos (Nat.zero_le _)]
    omega

theorem next_distinct (hn : 0<n) (i : Fin (n+1)) : i≠nxt i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  by_cases h1 : i.val+1<n+1
  · have hv : (nxt i).val=i.val+1 := by simp [nxt,h1]
    omega
  · have hv : (nxt i).val=0 := by simp [nxt,h1]
    omega

theorem one_edge_forces_comparison (hn : 0<n) (R : Fin (n+1)→Fin (n+1)→Prop)
    (h : StrictPO R) (i : Fin (n+1))
    (he : Maximal R ({i,nxt i}:Set (Fin (n+1)))={nxt i}) :
    R i (nxt i) := by
  by_contra hn'
  have hm := (pair_mask_max_iff R h.1 i (nxt i)).mpr hn'
  rw [he] at hm
  exact next_distinct hn i hm

theorem full_cycle_no_common_order (hn : 0<n) :
    ¬ ∃ R : Fin (n+1)→Fin (n+1)→Prop, StrictPO R ∧
       ∀ i, Maximal R ({i,nxt i}:Set (Fin (n+1)))={nxt i} := by
  rintro ⟨R,hR,h⟩
  let S : Fin (n+1)→Fin (n+1)→Prop := fun x y=>R y x
  letI : IsTrans (Fin (n+1)) S := ⟨fun x y z h1 h2 => hR.2 z y x h2 h1⟩
  letI : Std.Irrefl S := ⟨hR.1⟩
  have hWF : WellFounded S := Finite.wellFounded_of_trans_of_irrefl S
  obtain ⟨i,_,hi⟩ := hWF.has_min Set.univ ⟨0,by simp⟩
  exact hi (nxt i) (by simp) (one_edge_forces_comparison hn R hR i (h i))

theorem missing_edge_scalar_compatible (k : Fin (n+1)) :
    ∃ f : Fin (n+1)→ℝ, ∀ i, i≠k →
      Maximal (fun a b=>f a<f b) ({i,nxt i}:Set (Fin (n+1)))={nxt i} := by
  refine ⟨fun i=>CutRank k i,?_⟩
  intro i hi
  have hrank : (CutRank k i:ℝ)<(CutRank k (nxt i):ℝ) := by exact_mod_cast cut_rank_increases k i hi
  ext x
  constructor
  · intro h
    have hm := h.1
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
    rcases hm with hxi|hxn
    · subst x
      exact False.elim (h.2 (nxt i) (by simp) hrank)
    · exact hxn
  · intro h
    have he : x=nxt i := h
    subst x
    refine ⟨by simp,?_⟩
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact not_lt_of_gt hrank
    · exact lt_irrefl _

end AccordOrder.Cycle


namespace AccordOrder.Cover
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} [Fintype I]

def WeightedCover (C : I→Set E) (a : I→ℝ) (N : Set E) : Set E :=
  {z | ∃ g : I→E, (∀i,g i∈C i) ∧ ∃ n∈N, z=(∑ i,a i • g i)+n}

theorem weighted_cover_bound (C : I→Set E) (a : I→ℝ) (N G : Set E)
    (Λ : Set (E →L[ℝ] ℝ)) (ha : ∀i,0≤a i)
    (hn : ∀ f∈Λ,∀n∈N,f n≤0)
    (h : G⊆WeightedCover C a N) :
    ∀ f∈Λ,∀ r : I→ℝ, (∀ i,∀x∈C i,f x≤r i) →
      ∀z∈G,f z≤∑ i,a i*r i := by
  intro f hf r hr z hz
  obtain ⟨g,hg,n,hnm,rfl⟩ := h hz
  rw [map_add,map_sum]
  simp only [map_smul,smul_eq_mul]
  have hle : (∑ i,a i*f (g i))≤∑ i,a i*r i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hr i _ (hg i)) (ha i)
  linarith [hn f hf n hnm]

theorem weighted_cover_converse (C : I→Set E) (a : I→ℝ) (N G : Set E)
    (Λ : Set (E →L[ℝ] ℝ))
    (hc0 : ∀i,0∈C i) (hc : ∀i,IsCompact (C i))
    (hn0 : 0∈N) (hns : ∀n∈N,∀ t : ℝ,0≤t→t•n∈N)
    (hbipolar : ∀f : E →L[ℝ] ℝ,f∉Λ→∃n∈N,0<f n)
    (hv : Convex ℝ (WeightedCover C a N))
    (hclosed : IsClosed (WeightedCover C a N))
    (h : ∀ f∈Λ,∀ r : I→ℝ, (∀ i,∀x∈C i,f x≤r i) →
      ∀z∈G,f z≤∑ i,a i*r i) :
    G⊆WeightedCover C a N := by
  classical
  intro z hz
  by_contra hnot
  obtain ⟨f,u,hub,hu⟩:=geometric_hahn_banach_closed_point hv hclosed hnot
  have hf : f∈Λ := by
    by_contra hf
    obtain ⟨n,hn,hpos⟩ := hbipolar f hf
    let t : ℝ := (|u|+1)/(f n)
    have ht : 0≤t := div_nonneg (by positivity) hpos.le
    have hmem : t•n∈WeightedCover C a N := by
      refine ⟨fun _=>0,hc0,t•n,hns n hn t ht,?_⟩
      simp
    have hl := hub _ hmem
    rw [map_smul,smul_eq_mul] at hl
    dsimp [t] at hl
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hl
    linarith [le_abs_self u]
  have hmax : ∀ i,∃x∈C i,∀y∈C i,f y≤f x := by
    intro i
    obtain ⟨x,hx,hm⟩ := (hc i).exists_isMaxOn ⟨0,hc0 i⟩ f.continuous.continuousOn
    exact ⟨x,hx,fun y hy=>hm hy⟩
  choose g hg hm using hmax
  have hw : (∑ i,a i•g i)∈WeightedCover C a N := by
    exact ⟨g,hg,0,hn0,(add_zero _).symm⟩
  have hlt := hub _ hw
  rw [map_sum] at hlt
  simp only [map_smul,smul_eq_mul] at hlt
  exact (not_lt_of_ge (h f hf (fun i=>f (g i)) hm z hz)) (hlt.trans hu)

theorem weighted_cover_iff (C : I→Set E) (a : I→ℝ) (N G : Set E)
    (Λ : Set (E →L[ℝ] ℝ)) (ha : ∀i,0≤a i)
    (hc0 : ∀i,0∈C i) (hc : ∀i,IsCompact (C i))
    (hn0 : 0∈N) (hns : ∀n∈N,∀t : ℝ,0≤t→t•n∈N)
    (hn : ∀ f∈Λ,∀n∈N,f n≤0)
    (hbipolar : ∀ f : E →L[ℝ] ℝ,f∉Λ→∃n∈N,0<f n)
    (hv : Convex ℝ (WeightedCover C a N))
    (hclosed : IsClosed (WeightedCover C a N)) :
    G⊆WeightedCover C a N ↔
    ∀ f∈Λ,∀ r : I→ℝ, (∀i,∀x∈C i,f x≤r i)→
      ∀z∈G,f z≤∑ i,a i*r i :=
  ⟨weighted_cover_bound C a N G Λ ha hn,
   weighted_cover_converse C a N G Λ hc0 hc hn0 hns hbipolar hv hclosed⟩

theorem parabola_zero_test (a b : ℝ)
    (h : ∀t : ℝ,0≤t→t≤1→a*t+b*t*t≤0) : a≤0 := by
  by_contra ha
  have ha' : 0<a := lt_of_not_ge ha
  let t : ℝ := min 1 (a/(2*(|b|+1)))
  have hp : 0<2*(|b|+1) := by positivity
  have ht : 0<t := lt_min (by norm_num) (div_pos ha' hp)
  have ht1 : t≤1 := min_le_left _ _
  have ht2 : t*(2*(|b|+1))≤a := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hb := neg_abs_le b
  have ht3 : a+b*t>0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have ht4 : 0<(a+b*t)*t := mul_pos ht3 ht
  nlinarith [h t ht.le ht1]

theorem parabola_local_gain_bound (M t : ℝ) (hm : 0<M) :
    t-M*t*t≤1/(4*M) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hm)).mpr
  nlinarith [sq_nonneg (2*M*t-1)]

theorem parabola_local_gain_attained (M : ℝ) (hm : 1≤M) :
    ∃t : ℝ,0≤t∧t≤1∧t-M*t*t=1/(4*M) := by
  have hp : 0<M := by linarith
  refine ⟨1/(2*M), by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem no_uniform_gap_multiplier (A : ℝ) (hA : 0≤A) :
    ∃M : ℝ,1≤M∧A*(1/(4*M))<1∧
      (∀t : ℝ,0≤t→t≤1→t-M*t*t≤1/(4*M)) := by
  refine ⟨A+1,by linarith,?_,fun t _ _=>parabola_local_gain_bound _ _ (by linarith)⟩
  rw [mul_one_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

omit [Fintype I] in
theorem local_zero_test_for_cone (C : I→Set E) (K N G : Set E)
    (Λ : Set (E →L[ℝ] ℝ))
    (hC : ∀i,C i⊆K) (hN : N⊆K) (h0 : 0∈K)
    (hscale : ∀x∈K,∀t : ℝ,0≤t→t•x∈K)
    (hv : Convex ℝ K) (hclosed : IsClosed K)
    (hbipolar : ∀ f : E →L[ℝ] ℝ,f∉Λ→∃n∈N,0<f n)
    (hgen : ∀f∈Λ,(∀i,∀x∈C i,f x≤0)→∀x∈K,f x≤0) :
    G⊆K ↔ ∀ f∈Λ,(∀i,∀x∈C i,f x≤0)→∀z∈G,f z≤0 := by
  constructor
  · intro h f hf hloc z hz
    exact hgen f hf hloc z (h hz)
  · intro h z hz
    by_contra hnot
    obtain ⟨f,u,hub,hu⟩:=geometric_hahn_banach_closed_point hv hclosed hnot
    have hK : ∀x∈K,f x≤0 := by
      intro x hx
      by_contra hn
      have hp : 0<f x := lt_of_not_ge hn
      let t : ℝ := (|u|+1)/(f x)
      have ht : 0≤t := div_nonneg (by positivity) hp.le
      have hl := hub _ (hscale x hx t ht)
      rw [map_smul,smul_eq_mul] at hl
      dsimp [t] at hl
      rw [div_mul_cancel₀ _ (ne_of_gt hp)] at hl
      linarith [le_abs_self u]
    have hf : f∈Λ := by
      by_contra hn
      obtain ⟨n,hnm,hpos⟩:=hbipolar f hn
      exact (not_lt_of_ge (hK n (hN hnm))) hpos
    have hloc : ∀i,∀x∈C i,f x≤0 := fun i x hx=>hK x (hC i hx)
    have hu0 := hub 0 h0
    rw [map_zero] at hu0
    linarith [h f hf hloc z hz]

theorem noisy_native_gain_bound (C : I→Set E) (a : I→ℝ) (N G : Set E)
    (Λ : Set (E →L[ℝ] ℝ)) (ha : ∀i,0≤a i)
    (hn : ∀f∈Λ,∀n∈N,f n≤0) (hcover : G⊆WeightedCover C a N)
    (f : E →L[ℝ] ℝ) (hf : f∈Λ)
    (w e r : I→ℝ) (hw : ∀i,0<w i)
    (gain : I→E→ℝ)
    (happrox : ∀i,∀x∈C i,w i*f x≤gain i x+e i)
    (hr : ∀i,∀x∈C i,gain i x≤r i) :
    ∀z∈G,f z≤∑ i,a i*((r i+e i)/w i) := by
  apply weighted_cover_bound C a N G Λ ha hn hcover f hf
  intro i x hx
  apply (le_div_iff₀ (hw i)).mpr
  linarith [happrox i x hx,hr i x hx]

theorem duplicate_local_gaps (a b : ℝ) :
    (∀t : ℝ,0≤t→t≤1→t≤a*t+b*t)↔1≤a+b := by
  constructor
  · intro h
    linarith [h 1 (by norm_num) le_rfl]
  · intro h t ht _
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ht]

end AccordOrder.Cover
