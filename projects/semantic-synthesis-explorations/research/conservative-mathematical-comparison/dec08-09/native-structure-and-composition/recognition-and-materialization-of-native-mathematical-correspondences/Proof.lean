import Mathlib
set_option maxHeartbeats 0

namespace NativeRealization

section QuotientGrade
variable {W X Y : Type*} (s : Setoid W) (i : X → W)
variable (f : W → Y) (hf : ∀ a b, s.r a b → f a = f b)

def readout : Quotient s → Y :=
  Quotient.lift f hf

theorem readout_mk (w : W) : readout s f hf (Quotient.mk s w) = f w := rfl

theorem readout_surj_iff : Function.Surjective (readout s f hf) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨q, hq⟩ := h y
    induction q using Quotient.inductionOn with
    | _ w => exact ⟨w, hq⟩
  · intro h y
    obtain ⟨w, hw⟩ := h y
    exact ⟨Quotient.mk s w, hw⟩

theorem readout_inj_iff : Function.Injective (readout s f hf) ↔ ∀ a b, f a = f b → s.r a b := by
  constructor
  · intro h a b hab
    have hq : Quotient.mk s a = Quotient.mk s b := h hab
    exact Quotient.exact hq
  · intro h a b hab
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact Quotient.sound (h x y hab)

theorem readout_bij_iff :
    Function.Bijective (readout s f hf) ↔
    (∀ y, ∃ w, f w = y) ∧ (∀ a b, f a = f b → s.r a b) := by
  rw [Function.Bijective, readout_inj_iff, readout_surj_iff]
  exact and_comm

include hf in
theorem no_mixed_identification {a b : W} (h : f a ≠ f b) :
    Quotient.mk s a ≠ Quotient.mk s b := by
  intro heq
  exact h (hf a b (Quotient.exact heq))

def anchor : X → Quotient s := fun x => Quotient.mk s (i x)

theorem anchor_surj_iff : Function.Surjective (anchor s i) ↔ ∀ w, ∃ x, s.r (i x) w := by
  constructor
  · intro h w
    obtain ⟨x, hx⟩ := h (Quotient.mk s w)
    exact ⟨x, Quotient.exact hx⟩
  · intro h q
    induction q using Quotient.inductionOn with
    | _ w =>
      obtain ⟨x, hx⟩ := h w
      exact ⟨x, Quotient.sound hx⟩

theorem anchor_inj_iff : Function.Injective (anchor s i) ↔
    ∀ x y, s.r (i x) (i y) → x = y := by
  constructor
  · intro h x y hxy
    exact h (Quotient.sound hxy)
  · intro h x y hxy
    exact h x y (Quotient.exact hxy)

theorem anchor_bij_iff_unique : Function.Bijective (anchor s i) ↔
    ∀ w, ∃! x, s.r (i x) w := by
  rw [Function.Bijective, anchor_inj_iff, anchor_surj_iff]
  constructor
  · rintro ⟨hi, hs⟩ w
    obtain ⟨x, hx⟩ := hs w
    refine ⟨x,hx,?_⟩
    intro y hy
    exact hi y x (s.trans hy (s.symm hx))
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨z, hz, huniq⟩ := h (i y)
      exact (huniq x hxy).trans (huniq y (s.refl _)).symm
    · intro w
      obtain ⟨x,hx,_⟩ := h w
      exact ⟨x,hx⟩

theorem normal_forms_anchor_bij
    (N : W → X) (hN : ∀ a b, s.r a b → N a = N b)
    (hi : ∀ x, N (i x) = x) (hn : ∀ w, s.r (i (N w)) w) :
    Function.Bijective (anchor s i) := by
  rw [Function.Bijective, anchor_inj_iff, anchor_surj_iff]
  exact ⟨fun x y h => (hi x).symm.trans ((hN _ _ h).trans (hi y)),
    fun w => ⟨N w, hn w⟩⟩

theorem normal_form_unique
    (N N' : W → X) (hN : ∀ a b, s.r a b → N a = N b)
    (hi : ∀ x, N (i x) = x) (hn : ∀ w, s.r (i (N' w)) w) : N = N' := by
  funext w
  exact (hN _ _ (hn w)).symm.trans (hi _)

theorem anchor_component_inj {t : Setoid X}
    (h : ∀ a b, t.r a b → s.r (i a) (i b)) :
    Function.Injective (Quotient.lift (fun x => Quotient.mk s (i x))
      (fun a b hab => Quotient.sound (h a b hab)) : Quotient t → Quotient s) ↔
    ∀ a b, s.r (i a) (i b) → t.r a b := by
  constructor
  · intro hi a b hab
    have hq := hi (a₁ := Quotient.mk t a) (a₂ := Quotient.mk t b) (Quotient.sound hab)
    exact Quotient.exact hq
  · intro hi a b hab
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact Quotient.sound (hi x y (Quotient.exact hab))

end QuotientGrade

section ClosureGrade
variable {A : Type*}
def Bad (D : A → A → Prop) (S : Set A) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, D a b

def Safe (D : A → A → Prop) (C : Set A → Set A) (S : Set A) : Prop :=
  ¬ Bad D (C S)

theorem bad_mono {D : A → A → Prop} {S T : Set A} (h : S ⊆ T) :
    Bad D S → Bad D T := by
  rintro ⟨a, ha, b, hb, hd⟩
  exact ⟨a,h ha,b,h hb,hd⟩

theorem safe_antitone {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    {S T : Set A} (h : S ⊆ T) : Safe D C T → Safe D C S := by
  intro ht hs
  exact ht (bad_mono (hm h) hs)

theorem unsafe_extension {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    {S T : Set A} (h : S ⊆ T) : ¬ Safe D C S → ¬ Safe D C T := by
  intro hs ht
  exact hs (safe_antitone hm h ht)

theorem finite_bad {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    (hc : ∀ S a, a ∈ C S → ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ a ∈ C F)
    {S : Set A} (h : Bad D (C S)) : ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ Bad D (C F) := by
  obtain ⟨a, ha, b, hb, hd⟩ := h
  obtain ⟨Fa, hFa, hSa, hCa⟩ := hc S a ha
  obtain ⟨Fb, hFb, hSb, hCb⟩ := hc S b hb
  refine ⟨Fa ∪ Fb, hFa.union hFb, Set.union_subset hSa hSb, ?_⟩
  exact ⟨a,hm Set.subset_union_left hCa,b,hm Set.subset_union_right hCb,hd⟩

theorem finite_bad_iff {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    (hc : ∀ S a, a ∈ C S → ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ a ∈ C F)
    (S : Set A) :
    Bad D (C S) ↔ ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ Bad D (C F) := by
  constructor
  · exact finite_bad hm hc
  · rintro ⟨F,_,hFS,hF⟩
    exact bad_mono (hm hFS) hF

theorem finite_safe_iff {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    (hc : ∀ S a, a ∈ C S → ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ a ∈ C F)
    (S : Set A) : Safe D C S ↔ ∀ F : Set A, F.Finite → F ⊆ S → Safe D C F := by
  constructor
  · intro h F _ hF
    exact safe_antitone hm hF h
  · intro h hb
    obtain ⟨F,hF,hFS,hbF⟩ := finite_bad hm hc hb
    exact h F hF hFS hbF

def Good (D : A → A → Prop) (C : Set A → Set A) : Set A :=
  {a | Safe D C {a}}

theorem safe_subset_good {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C)
    {S : Set A} (h : Safe D C S) : S ⊆ Good D C := by
  intro a ha
  exact safe_antitone hm (Set.singleton_subset_iff.mpr ha) h

theorem greatest_safe_iff {D : A → A → Prop} {C : Set A → Set A} (hm : Monotone C) :
    (∃ S : Set A, Safe D C S ∧ ∀ T : Set A, Safe D C T → T ⊆ S) ↔
    Safe D C (Good D C) := by
  constructor
  · rintro ⟨S,hS,hgreat⟩
    apply safe_antitone hm _ hS
    intro a ha
    exact hgreat {a} ha (Set.mem_singleton a)
  · intro h
    exact ⟨Good D C,h,fun T hT => safe_subset_good hm hT⟩

theorem supported_base_unique {C I K : Set A} (hIC : I ⊆ C) (hCK : C ⊆ K)
    (hKI : K ⊆ I) : K = I ∧ C = I := by
  exact ⟨Set.Subset.antisymm hKI (hIC.trans hCK),Set.Subset.antisymm (hCK.trans hKI) hIC⟩

end ClosureGrade
section RefinementGrade
variable {Y R L : Type*} (s : Setoid R) (f : R → Y) (l : R → L)

def RefinedLift (y : Y) (k : L) := {r : R // f r = y ∧ l r = k}

def RefinedCoarseConnected (y : Y) (k : L) : Prop :=
  Nonempty (RefinedLift f l y k) ∧
    ∀ a b : RefinedLift f l y k, s.r a.val b.val

theorem refined_witness_iff (y : Y) (k : L) :
    Nonempty (RefinedLift f l y k) ↔ ∃ r, f r = y ∧ l r = k := by
  constructor
  · rintro ⟨⟨r,hr⟩⟩
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨⟨r,hr⟩⟩

theorem refined_empty_of_no_mark {y : Y} {k : L}
    (h : ∀ r, f r = y → l r ≠ k) :
    ¬ Nonempty (RefinedLift f l y k) := by
  rintro ⟨⟨r,hr,hl⟩⟩
  exact h r hr hl

theorem refined_forget_nonempty {L' : Type*} (g : L → L') (y : Y) (k : L) :
    Nonempty (RefinedLift f l y k) → Nonempty (RefinedLift f (g ∘ l) y (g k)) := by
  rintro ⟨⟨r,hr,hl⟩⟩
  exact ⟨⟨r,hr,congrArg g hl⟩⟩

theorem coarse_related_lifts_same_mark {y : Y} {k : L} (h : RefinedCoarseConnected s f l y k)
    (a b : R) (ha : f a = y) (hb : f b = y) (la : l a = k) (lb : l b = k) :
    s.r a b := h.2 ⟨a,ha,la⟩ ⟨b,hb,lb⟩

theorem mark_can_separate_lifts :
    ∃ (f : Bool → Unit) (l : Bool → Bool), Function.Surjective f ∧
      Nonempty (RefinedLift f l () true) ∧ ¬ Nonempty (RefinedLift f (fun _ => false) () true) := by
  refine ⟨fun _ => (), id, ?_, ⟨⟨true,rfl,rfl⟩⟩, ?_⟩
  · intro y
    cases y
    exact ⟨false,rfl⟩
  · rintro ⟨⟨r,_,hr⟩⟩
    cases hr

def CoarseExact (f : R → Y) : Prop := ∀ y, ∃ r, f r = y

def FineExact (f : R → Y) (l : R → L) (allowed : Y → L → Prop) : Prop :=
  ∀ y k, allowed y k → ∃ r, f r = y ∧ l r = k

theorem fine_requires_extra_lift (f : R → Y) (l : R → L) (allowed : Y → L → Prop)
    (y : Y) (k : L) (ha : allowed y k) (h : ∀ r, f r = y → l r ≠ k) :
    ¬ FineExact f l allowed := by
  intro he
  obtain ⟨r,hr,hl⟩ := he y k ha
  exact h r hr hl

theorem coarse_not_fine_example :
    ∃ (f : Bool → Bool) (l : Bool → Bool),
      CoarseExact f ∧ ¬ FineExact f l (fun _ _ => True) := by
  refine ⟨id,id,fun y => ⟨y,rfl⟩,?_⟩
  intro h
  obtain ⟨r,hr,hl⟩ := h true false trivial
  have : true = false := hr.symm.trans hl
  cases this

end RefinementGrade

section GraphGrade
variable {V : Type*} (G : V → V → Prop)

def ProperPartition (p : Setoid V) : Prop := ∀ x y, G x y → ¬ p.r x y

def ProperLabel {L : Type*} (l : V → L) : Prop := ∀ x y, G x y → l x ≠ l y

theorem label_partition {L : Type*} (l : V → L) :
    ProperPartition G (Setoid.ker l) ↔ ProperLabel G l := by rfl

def Nonedge (x y : V) : Prop := ¬ G x y

def pairMerge (a b : V) : Setoid V where
  r x y := x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.2,h.1⟩
    trans := by
      intro x y z h k
      rcases h with h | h
      · subst y
        exact k
      rcases k with k | k
      · subst z
        exact Or.inr h
      exact Or.inr ⟨h.1,k.2⟩ }

theorem pairMerge_rel (a b : V) : (pairMerge a b).r a b :=
  Or.inr ⟨Or.inl rfl,Or.inr rfl⟩

theorem pairMerge_proper (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    (a b : V) (hn : ¬ G a b) : ProperPartition G (pairMerge a b) := by
  intro x y hxy h
  change x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b) at h
  rcases h with h | ⟨hx,hy⟩
  · subst y
    exact hi x hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
  · exact hi a hxy
  · exact hn hxy
  · exact hn (hs _ _ hxy)
  · exact hi b hxy

def GreatestProper (p : Setoid V) : Prop :=
  ProperPartition G p ∧ ∀ q : Setoid V, ProperPartition G q → ∀ x y, q.r x y → p.r x y

theorem greatest_rel_iff_nonedge (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    {p : Setoid V} (hp : GreatestProper G p) (x y : V) :
    p.r x y ↔ ¬ G x y := by
  constructor
  · intro h hg
    exact hp.1 x y hg h
  · intro hn
    exact hp.2 (pairMerge x y) (pairMerge_proper G hi hs x y hn) x y (pairMerge_rel x y)

theorem greatest_implies_nonedge_trans (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    {p : Setoid V} (hp : GreatestProper G p) (a b c : V) :
    ¬ G a b → ¬ G b c → ¬ G a c := by
  intro hab hbc
  rw [← greatest_rel_iff_nonedge G hi hs hp a b] at hab
  rw [← greatest_rel_iff_nonedge G hi hs hp b c] at hbc
  exact (greatest_rel_iff_nonedge G hi hs hp a c).mp (p.trans hab hbc)

theorem nonedge_trans_greatest (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    (ht : ∀ a b c, ¬ G a b → ¬ G b c → ¬ G a c) :
    ∃ p : Setoid V, GreatestProper G p := by
  let p : Setoid V := ⟨fun x y => ¬ G x y,
    ⟨hi, fun h hg => h (hs _ _ hg), fun h k => ht _ _ _ h k⟩⟩
  refine ⟨p, ?_, ?_⟩
  · intro x y hg hp
    exact hp hg
  · intro q hq x y hxy hg
    exact hq x y hg hxy

theorem greatest_proper_iff (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x) :
    (∃ p : Setoid V, GreatestProper G p) ↔
    ∀ a b c, ¬ G a b → ¬ G b c → ¬ G a c := by
  constructor
  · rintro ⟨p,hp⟩
    exact greatest_implies_nonedge_trans G hi hs hp
  · exact nonedge_trans_greatest G hi hs

theorem nonprincipal_of_three (hi : ∀ x, ¬ G x x) (hs : ∀ x y, G x y → G y x)
    (a b c : V) (hab : ¬ G a b) (hbc : ¬ G b c) (hac : G a c) :
    ¬ ∃ p : Setoid V, GreatestProper G p := by
  rw [greatest_proper_iff G hi hs]
  intro h
  exact h a b c hab hbc hac

theorem clique_labels_injective {L : Type*} (l : V → L)
    (hp : ProperLabel G l) (hc : ∀ x y, x ≠ y → G x y) :
    Function.Injective l := by
  intro x y he
  by_contra hn
  exact hp x y (hc x y hn) he

theorem clique_label_lower_bound [Fintype V] {L : Type*} [Fintype L] (l : V → L)
    (hp : ProperLabel G l) (hc : ∀ x y, x ≠ y → G x y) :
    Fintype.card V ≤ Fintype.card L :=
  Fintype.card_le_of_injective l (clique_labels_injective G l hp hc)

theorem identity_proper (hi : ∀ x, ¬ G x x) : ProperLabel G (id : V → V) := by
  intro x y hg hxy
  change x = y at hxy
  subst y
  exact hi x hg

def EdgeDefect {L : Type*} (l : V → L) := ∃ x y, G x y ∧ l x = l y

theorem edge_defect_iff_improper {L : Type*} (l : V → L) :
    EdgeDefect G l ↔ ¬ ProperLabel G l := by
  constructor
  · rintro ⟨x,y,hg,hl⟩ h
    exact h x y hg hl
  · classical
    intro h
    by_contra hn
    apply h
    intro x y hg hl
    exact hn ⟨x,y,hg,hl⟩

theorem label_postcompose_preserves {L L' : Type*} (l : V → L) (g : L → L')
    (hg : Function.Injective g) :
    ProperLabel G (g ∘ l) ↔ ProperLabel G l := by
  constructor
  · intro hp x y hxy hl
    exact hp x y hxy (congrArg g hl)
  · intro hp x y hxy hl
    exact hp x y hxy (hg hl)

end GraphGrade

section MixedLift
variable {A B X : Type*} [One A] [One B]
variable (pull : A → X → X) (push : B → X → X)
variable (H : A → B → X → X → Prop)

def PureLaws : Prop :=
  (∀ a x y, H a 1 x y ↔ x = pull a y) ∧
  (∀ b x y, H 1 b x y ↔ y = push b x)

def MixedFactor : Prop :=
  ∀ a b x y, H a b x y → ∃ z, H 1 b x z ∧ H a 1 z y

def PureCompose : Prop :=
  (∀ a b x y z, H a 1 x y → H 1 b y z → H a b x z) ∧
  (∀ a b x y z, H 1 b x y → H a 1 y z → H a b x z)

theorem pure_left_derived (hp : PureLaws pull push H) (a : A) (x : X) :
    H a 1 (pull a x) x := (hp.1 a _ _).mpr rfl

theorem pure_right_derived (hp : PureLaws pull push H) (b : B) (x : X) :
    H 1 b x (push b x) := (hp.2 b _ _).mpr rfl

theorem interchange_from_factor (hp : PureLaws pull push H) (hf : MixedFactor H)
    (hc : PureCompose H) (a : A) (b : B) (x : X) :
    push b (pull a x) = pull a (push b x) := by
  have h := hc.1 a b _ _ _ (pure_left_derived pull push H hp a x)
    (pure_right_derived pull push H hp b x)
  obtain ⟨z, hz₁, hz₂⟩ := hf a b _ _ h
  exact ((hp.2 b _ _).mp hz₁).symm.trans ((hp.1 a _ _).mp hz₂)

theorem mixed_arrow_iff (hp : PureLaws pull push H) (hf : MixedFactor H)
    (hc : PureCompose H) (a : A) (b : B) (x y : X) :
    H a b x y ↔ push b x = pull a y := by
  constructor
  · intro h
    obtain ⟨z,hz₁,hz₂⟩ := hf a b x y h
    exact ((hp.2 b _ _).mp hz₁).symm.trans ((hp.1 a _ _).mp hz₂)
  · intro h
    refine hc.2 a b x (push b x) y (pure_right_derived pull push H hp b x) ?_
    exact (hp.1 a _ _).mpr h

theorem incompatible_interchange (hp : PureLaws pull push H)
    (hc : PureCompose H) (a : A) (b : B) (x : X)
    (hn : push b (pull a x) ≠ pull a (push b x)) : ¬ MixedFactor H := by
  intro hf
  exact hn (interchange_from_factor pull push H hp hf hc a b x)

end MixedLift

section GeneratedLaw
variable {A : Type*}
inductive Generated (P : A → A → A → Prop) (I S : Set A) : A → Prop
  | base {a} : a ∈ I → Generated P I S a
  | added {a} : a ∈ S → Generated P I S a
  | comp {a b c} : Generated P I S a → Generated P I S b → P a b c → Generated P I S c

def GenClosure (P : A → A → A → Prop) (I : Set A) (S : Set A) : Set A :=
  {a | Generated P I S a}

theorem gen_mono (P : A → A → A → Prop) (I : Set A) :
    Monotone (GenClosure P I) := by
  intro S T h a ha
  change Generated P I S a at ha
  induction ha with
  | base hi => exact Generated.base hi
  | added hs => exact Generated.added (h hs)
  | comp _ _ hc ih₁ ih₂ => exact Generated.comp ih₁ ih₂ hc

theorem gen_finite (P : A → A → A → Prop) (I S : Set A) (a : A)
    (ha : a ∈ GenClosure P I S) :
    ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ a ∈ GenClosure P I F := by
  change Generated P I S a at ha
  induction ha with
  | @base a hi => exact ⟨∅,Set.finite_empty,Set.empty_subset _,Generated.base hi⟩
  | @added a hs => exact ⟨{a},Set.finite_singleton a,Set.singleton_subset_iff.mpr hs,
      Generated.added (Set.mem_singleton a)⟩
  | @comp a b c _ _ hc ih₁ ih₂ =>
    obtain ⟨F,hF,hFS,ha⟩ := ih₁
    obtain ⟨G,hG,hGS,hb⟩ := ih₂
    exact ⟨F ∪ G,hF.union hG,Set.union_subset hFS hGS,
      Generated.comp (gen_mono P I Set.subset_union_left ha)
        (gen_mono P I Set.subset_union_right hb) hc⟩

theorem gen_least (P : A → A → A → Prop) (I S T : Set A)
    (hi : I ⊆ T) (hs : S ⊆ T) (hc : ∀ a b c, a ∈ T → b ∈ T → P a b c → c ∈ T) :
    GenClosure P I S ⊆ T := by
  intro a ha
  change Generated P I S a at ha
  induction ha with
  | base ha => exact hi ha
  | added ha => exact hs ha
  | comp _ _ h ih₁ ih₂ => exact hc _ _ _ ih₁ ih₂ h

theorem gen_idempotent (P : A → A → A → Prop) (I S : Set A) :
    GenClosure P I (GenClosure P I S) = GenClosure P I S := by
  apply Set.Subset.antisymm
  · apply gen_least P I _ _
    · exact fun _ h => Generated.base h
    · exact Set.Subset.rfl
    · exact fun _ _ _ h k hp => Generated.comp h k hp
  · exact fun _ h => Generated.added h

theorem generated_bad_iff_finite (P : A → A → A → Prop) (I : Set A)
    (R : A → A → Prop) (S : Set A) :
    Bad R (GenClosure P I S) ↔
    ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ Bad R (GenClosure P I F) :=
  finite_bad_iff (gen_mono P I) (gen_finite P I) S

end GeneratedLaw

section RestrictedZigzag
variable {W : Type*}
inductive Zig (R : W → W → Prop) : W → W → Prop
  | refl (x) : Zig R x x
  | step {x y} : R x y → Zig R x y
  | symm {x y} : Zig R x y → Zig R y x
  | trans {x y z} : Zig R x y → Zig R y z → Zig R x z

theorem zig_mono (R T : W → W → Prop) (h : ∀ a b, R a b → T a b) :
    ∀ a b, Zig R a b → Zig T a b := by
  intro a b hab
  induction hab with
  | refl x => exact Zig.refl x
  | step hr => exact Zig.step (h _ _ hr)
  | symm _ ih => exact Zig.symm ih
  | trans _ _ ih₁ ih₂ => exact Zig.trans ih₁ ih₂

theorem zig_respects {R : W → W → Prop} {Y : Type*} (f : W → Y)
    (hf : ∀ a b, R a b → f a = f b) :
    ∀ a b, Zig R a b → f a = f b := by
  intro a b h
  induction h with
  | refl => rfl
  | step hr => exact hf _ _ hr
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem zig_restricted_forget (R : W → W → Prop) (p : W → Prop)
    (a b : Subtype p) (h : Zig (fun x y : Subtype p => R x.val y.val) a b) :
    Zig R a.val b.val := by
  induction h with
  | refl x => exact Zig.refl x.val
  | step hr => exact Zig.step hr
  | symm _ ih => exact Zig.symm ih
  | trans _ _ ih₁ ih₂ => exact Zig.trans ih₁ ih₂

def BridgeRel (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
def EndMarks := {x : Fin 3 // x ≠ 1}

theorem coarse_bridge_connected : Zig BridgeRel 0 2 :=
  Zig.trans (Zig.step (Or.inl ⟨rfl,rfl⟩)) (Zig.step (Or.inr ⟨rfl,rfl⟩))

theorem restricted_bridge_no_edge (a b : EndMarks) : ¬ BridgeRel a.val b.val := by
  rintro (h | h)
  · exact b.property h.2
  · exact a.property h.1

theorem restricted_bridge_disconnected :
    ¬ Zig (fun a b : EndMarks => BridgeRel a.val b.val)
      ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  intro h
  have he := zig_respects Subtype.val (fun a b h => (restricted_bridge_no_edge a b h).elim) _ _ h
  exact (by decide : (0 : Fin 3) ≠ 2) he

end RestrictedZigzag

section ActualIdentity
variable {U V X F : Type*} [One U] [One V]
variable (s t : F → X) (p : F → U) (q : F → V) (comp : F → F → F)
variable (pull : U → X → F) (push : V → X → F)

def UniquePureArrows : Prop :=
  (∀ f, q f = 1 → f = pull (p f) (t f)) ∧
  (∀ f, p f = 1 → f = push (q f) (s f))

def ActualFactor : Prop :=
  ∀ f, ∃ g h, p g = 1 ∧ q h = 1 ∧ q g = q f ∧ p h = p f ∧
    s g = s f ∧ t h = t f ∧ t g = s h ∧ f = comp g h

theorem actual_arrow_normal_form
    (hu : UniquePureArrows s t p q pull push)
    (hf : ActualFactor s t p q comp) (f : F) :
    f = comp (push (q f) (s f)) (pull (p f) (t f)) := by
  obtain ⟨g,h,hpg,hqh,hqg,hph,hsg,hth,_,he⟩ := hf f
  calc
    f = comp g h := he
    _ = comp (push (q f) (s f)) (pull (p f) (t f)) := by
      rw [hu.2 g hpg,hu.1 h hqh,hqg,hsg,hph,hth]

theorem original_arrow_identity
    (hu : UniquePureArrows s t p q pull push)
    (hf : ActualFactor s t p q comp) {f g : F}
    (hs : s f = s g) (ht : t f = t g) (hp : p f = p g) (hq : q f = q g) :
    f = g := by
  calc
    f = comp (push (q f) (s f)) (pull (p f) (t f)) :=
      actual_arrow_normal_form s t p q comp pull push hu hf f
    _ = comp (push (q g) (s g)) (pull (p g) (t g)) := by rw [hs,ht,hp,hq]
    _ = g := (actual_arrow_normal_form s t p q comp pull push hu hf g).symm

end ActualIdentity
end NativeRealization
