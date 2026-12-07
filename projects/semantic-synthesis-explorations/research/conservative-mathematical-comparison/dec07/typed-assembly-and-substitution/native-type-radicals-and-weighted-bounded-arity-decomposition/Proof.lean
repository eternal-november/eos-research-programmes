import Mathlib

namespace TypedRadical
universe u v w z
variable {S : Type u} {I : Type v} {Q : I → Type w}

def Joint (q : (i : I) → S → Q i) : S → ((i : I) → Q i) :=
  fun s i => q i s

def Match (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (F : Finset I) (s : S) : Prop := ∀ i ∈ F, q i s = y i

theorem joint_eq_iff (q : (i : I) → S → Q i) (a b : S) :
    Joint q a = Joint q b ↔ ∀ i, q i a = q i b := by
  constructor
  · intro h i; exact congrFun h i
  · intro h; exact funext h

theorem joint_kernel_le_each (q : (i : I) → S → Q i) (a b : S) (i : I)
    (h : Joint q a = Joint q b) : q i a = q i b :=
  (joint_eq_iff q a b).mp h i

theorem joint_injective_iff (q : (i : I) → S → Q i) :
    Function.Injective (Joint q) ↔
      ∀ a b, (∀ i, q i a = q i b) → a = b := by
  simp only [Function.Injective, joint_eq_iff]

def imageMap (q : (i : I) → S → Q i) (s : S) :
    Set.range (Joint q) := ⟨Joint q s, ⟨s, rfl⟩⟩

theorem imageMap_surjective (q : (i : I) → S → Q i) :
    Function.Surjective (imageMap q) := by
  rintro ⟨y, s, rfl⟩
  exact ⟨s, rfl⟩

theorem imageMap_injective_iff (q : (i : I) → S → Q i) :
    Function.Injective (imageMap q) ↔ Function.Injective (Joint q) := by
  constructor
  · intro h a b hab
    apply h
    exact Subtype.ext hab
  · intro h a b hab
    apply h
    exact congrArg Subtype.val hab

theorem projection_factor (q : (i : I) → S → Q i) (i : I) :
    (fun y : Set.range (Joint q) => y.val i) ∘ imageMap q = q i := rfl

theorem projection_unique (q : (i : I) → S → Q i) (i : I)
    (f : Set.range (Joint q) → Q i) (h : f ∘ imageMap q = q i) :
    f = fun y => y.val i := by
  funext y
  obtain ⟨s, rfl⟩ := imageMap_surjective q y
  exact congrFun h s

theorem factor_preserves_protected {B : Type z} (q : (i : I) → S → Q i)
    (g : S → B) (h : ∀ a b, Joint q a = Joint q b → g a = g b) :
    ∃! f : Set.range (Joint q) → B, f ∘ imageMap q = g := by
  classical
  choose pick hpick using imageMap_surjective q
  let f : Set.range (Joint q) → B := fun y => g (pick y)
  have hf : f ∘ imageMap q = g := by
    funext s
    apply h
    exact congrArg Subtype.val (hpick (imageMap q s))
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  funext y
  obtain ⟨s, rfl⟩ := imageMap_surjective q y
  exact (congrFun hf' s).trans (congrFun hf s).symm

theorem factor_implies_protected {B : Type z} (q : (i : I) → S → Q i)
    (g : S → B) (f : Set.range (Joint q) → B) (h : f ∘ imageMap q = g) :
    ∀ a b, Joint q a = Joint q b → g a = g b := by
  intro a b hab
  rw [← congrFun h a, ← congrFun h b]
  exact congrArg f (Subtype.ext hab)

theorem match_mono (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    {F G : Finset I} {s : S} (h : F ⊆ G) (hm : Match q y G s) :
    Match q y F s := fun i hi => hm i (h hi)

def MergeLaw (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) : Prop :=
  ∀ i (a : Fin (k+1) → S) (x : Q i) (j : Fin (k+1)),
    (∀ l, l ≠ j → q i (a l) = x) → q i (m a) = x

theorem finite_kwise_assembly (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) (hm : MergeLaw q k m)
    (y : (i : I) → Q i) (P : S → Prop)
    (hp : ∀ a, (∀ l, P (a l)) → P (m a))
    (h : ∀ F : Finset I, F.card ≤ k → ∃ s, P s ∧ Match q y F s) :
    ∀ F : Finset I, ∃ s, P s ∧ Match q y F s := by
  classical
  intro F
  refine Finset.strongInductionOn F ?_
  intro F ih
  by_cases hF : F.card ≤ k
  · exact h F hF
  · have hh : k+1 ≤ F.card := by omega
    obtain ⟨G, hGF, hG⟩ := Finset.exists_subset_card_eq hh
    let e : Fin (k+1) ≃ ↥G := (G.equivFinOfCardEq hG).symm
    let b : Fin (k+1) → I := fun l => (e l).val
    have hb : Function.Injective b := fun l l' hl => e.injective (Subtype.ext hl)
    have hmem : ∀ l, b l ∈ F := fun l => hGF (e l).property
    have hlt : ∀ l, F.erase (b l) ⊂ F := by
      intro l
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.erase_subset _ _, ?_⟩
      intro heq
      have hbad := hmem l
      rw [← heq] at hbad
      exact (Finset.mem_erase.mp hbad).1 rfl
    choose a ha using fun l => ih (F.erase (b l)) (hlt l)
    refine ⟨m a, hp a (fun l => (ha l).1), ?_⟩
    intro i hi
    by_cases hi' : ∃ j, b j = i
    · obtain ⟨j, hj⟩ := hi'
      apply hm i a (y i) j
      intro l hlj
      apply (ha l).2 i
      apply Finset.mem_erase.mpr
      refine ⟨?_, hi⟩
      intro hil
      exact hlj (hb (hil.symm.trans hj.symm))
    · apply hm i a (y i) ⟨0, by omega⟩
      intro l hl
      apply (ha l).2 i
      exact Finset.mem_erase.mpr ⟨fun hil => hi' ⟨l, hil.symm⟩, hi⟩

theorem finite_kwise_iff [Fintype I] (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) (hm : MergeLaw q k m)
    (y : (i : I) → Q i) (P : S → Prop)
    (hp : ∀ a, (∀ l, P (a l)) → P (m a)) :
    (∃ s, P s ∧ Joint q s = y) ↔
      ∀ F : Finset I, F.card ≤ k → ∃ s, P s ∧ Match q y F s := by
  classical
  constructor
  · rintro ⟨s, hs, hq⟩ F _
    exact ⟨s, hs, fun i _ => congrFun hq i⟩
  · intro h
    obtain ⟨s, hs, hq⟩ := finite_kwise_assembly q k m hm y P hp h Finset.univ
    exact ⟨s, hs, funext fun i => hq i (Finset.mem_univ i)⟩

theorem all_finite_cylinders_iff (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) (hm : MergeLaw q k m)
    (y : (i : I) → Q i) (P : S → Prop)
    (hp : ∀ a, (∀ l, P (a l)) → P (m a)) :
    (∀ F : Finset I, ∃ s, P s ∧ Match q y F s) ↔
      ∀ F : Finset I, F.card ≤ k → ∃ s, P s ∧ Match q y F s := by
  exact ⟨fun h F _ => h F, finite_kwise_assembly q k m hm y P hp⟩

section Cost
variable {L : Type z} [CompleteLinearOrder L]
def Marginal (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (F : Finset I) : L :=
  ⨅ s : {s : S // Match q y F s}, c s.val

def Global (q : (i : I) → S → Q i) (y : (i : I) → Q i) (c : S → L) : L :=
  ⨅ s : {s : S // Joint q s = y}, c s.val

def Envelope (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (k : ℕ) : L :=
  ⨆ F : {F : Finset I // F.card ≤ k}, Marginal q y c F.val

def CylinderEnvelope (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) : L :=
  ⨆ F : Finset I, Marginal q y c F

theorem marginal_lt_iff (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (F : Finset I) (t : L) :
    Marginal q y c F < t ↔ ∃ s, c s < t ∧ Match q y F s := by
  rw [Marginal, iInf_lt_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨s.val, h, s.property⟩,
    fun ⟨s, h, hm⟩ => ⟨⟨s, hm⟩, h⟩⟩

theorem global_lt_iff (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (t : L) :
    Global q y c < t ↔ ∃ s, c s < t ∧ Joint q s = y := by
  rw [Global, iInf_lt_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨s.val, h, s.property⟩,
    fun ⟨s, h, hm⟩ => ⟨⟨s, hm⟩, h⟩⟩

theorem marginal_le_record (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (F : Finset I) (s : S) (h : Match q y F s) :
    Marginal q y c F ≤ c s :=
  iInf_le (fun s : {s : S // Match q y F s} => c s.val) ⟨s, h⟩

theorem marginal_greatest_lower_bound (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (F : Finset I) (r : L)
    (h : ∀ s, Match q y F s → r ≤ c s) : r ≤ Marginal q y c F := by
  apply le_iInf
  intro s
  exact h s.val s.property

theorem marginal_le_global (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (F : Finset I) : Marginal q y c F ≤ Global q y c := by
  apply le_iInf
  intro s
  exact marginal_le_record q y c F s.val (fun i _ => congrFun s.property i)

theorem marginal_mono (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) {F G : Finset I} (h : F ⊆ G) :
    Marginal q y c F ≤ Marginal q y c G := by
  apply le_iInf
  intro s
  exact marginal_le_record q y c F s.val (match_mono q y h s.property)

theorem envelope_le_global (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (k : ℕ) : Envelope q y c k ≤ Global q y c := by
  apply iSup_le
  intro F
  exact marginal_le_global q y c F.val

theorem envelope_le_cylinder (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (k : ℕ) : Envelope q y c k ≤ CylinderEnvelope q y c := by
  apply iSup_le
  intro F
  exact le_iSup (fun G => Marginal q y c G) F.val

theorem local_le_envelope (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (k : ℕ) (F : Finset I) (h : F.card ≤ k) :
    Marginal q y c F ≤ Envelope q y c k :=
  le_iSup (fun G : {G : Finset I // G.card ≤ k} => Marginal q y c G.val) ⟨F, h⟩

theorem weighted_cylinder_exact (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) (hm : MergeLaw q k m)
    (y : (i : I) → Q i) (c : S → L)
    (hc : ∀ t a, (∀ l, c (a l) < t) → c (m a) < t) :
    Envelope q y c k = CylinderEnvelope q y c := by
  apply le_antisymm (envelope_le_cylinder q y c k)
  apply iSup_le
  intro F
  by_contra! hn
  let t := Marginal q y c F
  have hloc : ∀ G : Finset I, G.card ≤ k → ∃ s, c s < t ∧ Match q y G s := by
    intro G hG
    apply (marginal_lt_iff q y c G t).mp
    exact lt_of_le_of_lt (local_le_envelope q y c k G hG) hn
  obtain ⟨s, hs, hF⟩ := finite_kwise_assembly q k m hm y (fun s => c s < t) (hc t) hloc F
  exact (not_lt_of_ge (marginal_le_record q y c F s hF)) hs

theorem weighted_finite_exact [Fintype I] (q : (i : I) → S → Q i) (k : ℕ)
    (m : (Fin (k+1) → S) → S) (hm : MergeLaw q k m)
    (y : (i : I) → Q i) (c : S → L)
    (hc : ∀ t a, (∀ l, c (a l) < t) → c (m a) < t) :
    Envelope q y c k = Global q y c := by
  apply le_antisymm (envelope_le_global q y c k)
  by_contra! hn
  let t := Global q y c
  have hloc : ∀ G : Finset I, G.card ≤ k → ∃ s, c s < t ∧ Match q y G s := by
    intro G hG
    apply (marginal_lt_iff q y c G t).mp
    exact lt_of_le_of_lt (local_le_envelope q y c k G hG) hn
  have h := (finite_kwise_iff q k m hm y (fun s => c s < t) (hc t)).mpr hloc
  exact (lt_irrefl t) ((global_lt_iff q y c t).mpr h)

theorem envelope_exact_of_threshold (q : (i : I) → S → Q i)
    (k : ℕ) (y : (i : I) → Q i) (c : S → L)
    (h : ∀ t, (∀ F : Finset I, F.card ≤ k → ∃ s, c s < t ∧ Match q y F s) →
      ∃ s, c s < t ∧ Joint q s = y) :
    Envelope q y c k = Global q y c := by
  apply le_antisymm (envelope_le_global q y c k)
  by_contra! hn
  have hloc : ∀ G : Finset I, G.card ≤ k →
      ∃ s, c s < Global q y c ∧ Match q y G s := by
    intro G hG
    exact (marginal_lt_iff q y c G _).mp
      (lt_of_le_of_lt (local_le_envelope q y c k G hG) hn)
  exact (lt_irrefl _) ((global_lt_iff q y c _).mpr (h _ hloc))

theorem local_bound_dominated (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) (k : ℕ) (F : Finset I) (hF : F.card ≤ k)
    (value : L) (h : ∀ s, Match q y F s → value ≤ c s) :
    value ≤ Envelope q y c k :=
  (marginal_greatest_lower_bound q y c F value h).trans (local_le_envelope q y c k F hF)

theorem cylinder_le_global (q : (i : I) → S → Q i) (y : (i : I) → Q i)
    (c : S → L) : CylinderEnvelope q y c ≤ Global q y c := by
  apply iSup_le
  intro F
  exact marginal_le_global q y c F


def CylinderLSC (h : ((i : I) → Q i) → L) : Prop :=
  ∀ y t, t < h y → ∃ F : Finset I,
    ∀ y', (∀ i ∈ F, y' i = y i) → t < h y'

theorem marginal_congr (q : (i : I) → S → Q i)
    (y y' : (i : I) → Q i) (c : S → L) (F : Finset I)
    (h : ∀ i ∈ F, y' i = y i) :
    Marginal q y c F = Marginal q y' c F := by
  apply le_antisymm
  · apply le_iInf
    intro s
    exact marginal_le_record q y c F s.val
      (fun i hi => (s.property i hi).trans (h i hi))
  · apply le_iInf
    intro s
    exact marginal_le_record q y' c F s.val
      (fun i hi => (s.property i hi).trans (h i hi).symm)

theorem cylinder_envelope_lsc (q : (i : I) → S → Q i) (c : S → L) :
    CylinderLSC (fun y => CylinderEnvelope q y c) := by
  intro y t ht
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp ht
  refine ⟨F, fun y' hy' => ?_⟩
  apply lt_of_lt_of_le hF
  rw [marginal_congr q y y' c F hy']
  exact le_iSup (fun F : Finset I => Marginal q y' c F) F

theorem cylinder_envelope_greatest_lsc (q : (i : I) → S → Q i)
    (c : S → L) (h : ((i : I) → Q i) → L) (hl : CylinderLSC h)
    (hb : ∀ y, h y ≤ Global q y c) :
    ∀ y, h y ≤ CylinderEnvelope q y c := by
  intro y
  by_contra! hn
  let e := CylinderEnvelope q y c
  have local_value : ∀ t, t < h y → t ≤ e := by
    intro t ht
    obtain ⟨F, hF⟩ := hl y t ht
    have hbound : t ≤ Marginal q y c F := by
      apply marginal_greatest_lower_bound
      intro s hs
      have hh := hF (Joint q s) hs
      have hglobal : Global q (Joint q s) c ≤ c s :=
        iInf_le (fun s' : {s' : S // Joint q s' = Joint q s} => c s'.val) ⟨s, rfl⟩
      exact le_of_lt (hh.trans_le ((hb (Joint q s)).trans hglobal))
    exact hbound.trans (le_iSup (fun F : Finset I => Marginal q y c F) F)
  obtain ⟨F, hF⟩ := hl y e hn
  have hbound : h y ≤ Marginal q y c F := by
    apply marginal_greatest_lower_bound
    intro s hs
    by_contra! hc
    have hh := hF (Joint q s) hs
    have hglobal : Global q (Joint q s) c ≤ c s :=
      iInf_le (fun s' : {s' : S // Joint q s' = Joint q s} => c s'.val) ⟨s, rfl⟩
    exact (not_le_of_gt (hh.trans_le ((hb (Joint q s)).trans hglobal))) (local_value (c s) hc)
  exact (not_le_of_gt hn) (hbound.trans (le_iSup (fun F : Finset I => Marginal q y c F) F))

theorem global_is_lsc_iff (q : (i : I) → S → Q i) (c : S → L) :
    CylinderLSC (fun y => Global q y c) ↔
      ∀ y, CylinderEnvelope q y c = Global q y c := by
  constructor
  · intro h y
    exact le_antisymm (cylinder_le_global q y c)
      (cylinder_envelope_greatest_lsc q c _ h (fun _ => le_rfl) y)
  · intro h
    have hfun : (fun y => Global q y c) = (fun y => CylinderEnvelope q y c) := by
      funext y
      exact (h y).symm
    rw [hfun]
    exact cylinder_envelope_lsc q c

end Cost

section Profiles
variable {B : Type z} (q : (i : I) → S → Q i) (g : S → B)

def Separates (P : Set I) : Prop :=
  ∀ a b, (∀ i ∈ P, q i a = q i b) → g a = g b

def Edge (a b : S) : Set I := {i | q i a ≠ q i b}

theorem profile_hitting_iff (P : Set I) :
    Separates q g P ↔ ∀ a b, g a ≠ g b → ∃ i ∈ P, i ∈ Edge q a b := by
  classical
  constructor
  · intro h a b hn
    by_contra! hh
    apply hn
    apply h a b
    intro i hi
    exact not_not.mp (hh i hi)
  · intro h a b hab
    by_contra! hn
    obtain ⟨i, hi, hne⟩ := h a b hn
    exact hne (hab i hi)

theorem profile_upward {P R : Set I} (h : P ⊆ R) (hp : Separates q g P) :
    Separates q g R := fun a b hab => hp a b (fun i hi => hab i (h hi))

theorem empty_edge_obstruction (a b : S) (hh : g a ≠ g b) (h : Edge q a b = ∅) :
    ¬ ∃ P, Separates q g P := by
  rintro ⟨P, hp⟩
  obtain ⟨i, _, hi⟩ := (profile_hitting_iff q g P).mp hp a b hh
  rw [h] at hi
  exact hi

theorem full_iff_some :
    Separates q g Set.univ ↔ ∃ P, Separates q g P :=
  ⟨fun h => ⟨Set.univ, h⟩, fun ⟨P, h⟩ => profile_upward q g (Set.subset_univ P) h⟩

def Forced : Set I := {i | ¬ Separates q g (Set.univ \ {i})}

theorem forced_necessary (P : Set I) (h : Separates q g P) :
    Forced q g ⊆ P := by
  classical
  intro i hi
  by_contra! hni
  apply hi
  apply profile_upward q g _ h
  intro j hj
  refine ⟨Set.mem_univ _, ?_⟩
  intro hji
  exact hni ((Set.mem_singleton_iff.mp hji) ▸ hj)

theorem forced_iff_all (i : I) :
    i ∈ Forced q g ↔ ∀ P, Separates q g P → i ∈ P := by
  constructor
  · intro h P hp
    exact forced_necessary q g P hp h
  · intro h hp
    exact (h (Set.univ \ {i}) hp).2 (Set.mem_singleton i)

theorem principal_profile_iff :
    (∃ P, Separates q g P ∧ ∀ R, Separates q g R → P ⊆ R) ↔
      Separates q g (Forced q g) := by
  constructor
  · rintro ⟨P, hp, hleast⟩
    apply profile_upward q g _ hp
    intro i hi
    exact (forced_iff_all q g i).mpr (fun R hr => hleast R hr hi)
  · intro h
    exact ⟨Forced q g, h, fun R hr => forced_necessary q g R hr⟩

end Profiles
end TypedRadical
