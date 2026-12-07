import Mathlib

namespace NativeRelational
universe u v w z t
variable {S : Type u} {A : Type v} {I : Type w}

section Codes
variable {σ : A → Finset I} {X : A → I → Type z}

def BlockCode (σ : A → Finset I) (X : A → I → Type z) (a : A) :=
  (i : {i : I // i ∈ σ a}) → X a i.val

def Code (σ : A → Finset I) (X : A → I → Type z) :=
  (a : A) → BlockCode σ X a

abbrev Rel := (a : A) → S → BlockCode σ X a → Prop

def Full (R : @Rel S A I σ X) (s : S) (y : Code σ X) : Prop :=
  ∀ a, R a s (y a)

def MatchScope (F : Finset I) (y z : Code σ X) : Prop :=
  ∀ a i, i.val ∈ F → z a i = y a i

def Partial (R : @Rel S A I σ X) (s : S) (y : Code σ X) (F : Finset I) : Prop :=
  ∃ z, Full R s z ∧ MatchScope F y z

def BlockFiber (R : @Rel S A I σ X) (y : Code σ X) (a : A) (s : S) : Prop :=
  R a s (y a)

theorem full_partial (R : @Rel S A I σ X) (s : S) (y : Code σ X)
    (F : Finset I) (h : Full R s y) : Partial R s y F :=
  ⟨y, h, fun _ _ _ => rfl⟩

theorem partial_mono (R : @Rel S A I σ X) (s : S) (y : Code σ X)
    {F G : Finset I} (hle : F ⊆ G) (h : Partial R s y G) : Partial R s y F := by
  obtain ⟨z, hz, hm⟩ := h
  exact ⟨z, hz, fun a i hi => hm a i (hle hi)⟩

theorem partial_block (R : @Rel S A I σ X) (s : S) (y : Code σ X)
    (F : Finset I) (a : A) (hs : σ a ⊆ F) (h : Partial R s y F) :
    BlockFiber R y a s := by
  obtain ⟨z, hz, hm⟩ := h
  have heq : z a = y a := funext fun i => hm a i (hs i.property)
  unfold BlockFiber
  rw [← heq]
  exact hz a

theorem total_full (R : @Rel S A I σ X)
    (ht : ∀ a s, ∃ x, R a s x) : ∀ s, ∃ y, Full R s y := by
  classical
  intro s
  choose y hy using fun a => ht a s
  exact ⟨y, hy⟩

def Helly (C : A → S → Prop) (h : ℕ) : Prop :=
  (∀ B : Finset A, B.card ≤ h → ∃ s, ∀ a ∈ B, C a s) →
  ∃ s, ∀ a, C a s

def Augment (C : A → S → Prop) (D : S → Prop) : Option A → S → Prop
  | none => D
  | some a => C a

theorem option_helly_reduction (C : A → S → Prop) (D : S → Prop)
    (h : ℕ) (hh : Helly (Augment C D) h)
    (hbase : ∃ s, ∀ a, C a s)
    (hsmall : ∀ B : Finset A, B.card + 1 ≤ h →
      ∃ s, D s ∧ ∀ a ∈ B, C a s) :
    ∃ s, D s ∧ ∀ a, C a s := by
  classical
  have hsome : Function.Injective (Option.some : A → Option A) := by
    intro a b hab; exact Option.some.inj hab
  have hloc : ∀ T : Finset (Option A), T.card ≤ h → ∃ s, ∀ a ∈ T, Augment C D a s := by
    intro T ht
    by_cases hn : none ∈ T
    · let B : Finset A := T.preimage Option.some hsome.injOn
      let emb : A ↪ Option A := ⟨Option.some, hsome⟩
      have hsub : B.map emb ⊆ T.erase none := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        apply Finset.mem_erase.mpr
        exact ⟨Option.some_ne_none _, Finset.mem_preimage.mp hb⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem hn] at hc
      have htpos : 0 < T.card := Finset.card_pos.mpr ⟨none, hn⟩
      have hB : B.card + 1 ≤ h := by omega
      obtain ⟨s, hs, hC⟩ := hsmall B hB
      refine ⟨s, ?_⟩
      intro a ha
      cases a with
      | none => exact hs
      | some b => exact hC b (Finset.mem_preimage.mpr ha)
    · obtain ⟨s, hs⟩ := hbase
      refine ⟨s, ?_⟩
      intro a ha
      cases a with
      | none => exact (hn ha).elim
      | some b => exact hs b
  obtain ⟨s, hs⟩ := hh hloc
  exact ⟨s, hs none, fun a => hs (some a)⟩

theorem union_scope_card [DecidableEq I] (σ : A → Finset I)
    (B : Finset A) (d : ℕ) (hd : ∀ a, (σ a).card ≤ d) :
    (B.biUnion σ).card ≤ B.card * d := by
  calc
    (B.biUnion σ).card ≤ ∑ a ∈ B, (σ a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ B, d := Finset.sum_le_sum (fun a _ => hd a)
    _ = B.card * d := by simp

theorem support_in_union [DecidableEq I] (σ : A → Finset I)
    (B : Finset A) {a : A} (ha : a ∈ B) :
    σ a ⊆ B.biUnion σ :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨a, ha, hi⟩

theorem feasibility_arity (R : @Rel S A I σ X) (y : Code σ X)
    (h d : ℕ) (hd : ∀ a, (σ a).card ≤ d)
    (hh : Helly (BlockFiber R y) h) :
    (∃ s, Full R s y) ↔
      ∀ F : Finset I, F.card ≤ h*d → ∃ s, Partial R s y F := by
  classical
  constructor
  · rintro ⟨s, hs⟩ F _
    exact ⟨s, full_partial R s y F hs⟩
  · intro hs
    apply hh
    intro B hB
    let F := B.biUnion σ
    have hF : F.card ≤ h*d :=
      (union_scope_card σ B d hd).trans (Nat.mul_le_mul_right d hB)
    obtain ⟨s, hs⟩ := hs F hF
    exact ⟨s, fun a ha => partial_block R s y F a (support_in_union σ B ha) hs⟩

theorem threshold_arity (R : @Rel S A I σ X) (y : Code σ X)
    (D : S → Prop) (h d : ℕ)
    (hd : ∀ a, (σ a).card ≤ d)
    (hh : Helly (Augment (BlockFiber R y) D) h)
    (hfeas : ∃ s, Full R s y) :
    (∃ s, D s ∧ Full R s y) ↔
      ∀ F : Finset I, F.card ≤ (h-1)*d → ∃ s, D s ∧ Partial R s y F := by
  classical
  constructor
  · rintro ⟨s, hs, hf⟩ F _
    exact ⟨s, hs, full_partial R s y F hf⟩
  · intro hs
    apply option_helly_reduction _ D h hh hfeas
    intro B hB
    have hb : B.card ≤ h-1 := by omega
    let F := B.biUnion σ
    have hF : F.card ≤ (h-1)*d :=
      (union_scope_card σ B d hd).trans (Nat.mul_le_mul_right d hb)
    obtain ⟨s, hd', hf'⟩ := hs F hF
    exact ⟨s, hd', fun a ha => partial_block R s y F a (support_in_union σ B ha) hf'⟩

section Cost
variable {L : Type t} [CompleteLinearOrder L]

def FullCost (R : @Rel S A I σ X) (y : Code σ X) (c : S → L) : L :=
  ⨅ s : {s : S // Full R s y}, c s.val

def PartialCost (R : @Rel S A I σ X) (y : Code σ X) (c : S → L)
    (F : Finset I) : L :=
  ⨅ s : {s : S // Partial R s y F}, c s.val

def CostEnvelope (R : @Rel S A I σ X) (y : Code σ X) (c : S → L) (b : ℕ) : L :=
  ⨆ F : {F : Finset I // F.card ≤ b}, PartialCost R y c F.val

theorem fullcost_lt_iff (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (v : L) :
    FullCost R y c < v ↔ ∃ s, c s < v ∧ Full R s y := by
  rw [FullCost, iInf_lt_iff]
  exact ⟨fun ⟨s, hs⟩ => ⟨s.val, hs, s.property⟩,
    fun ⟨s, hs, hf⟩ => ⟨⟨s,hf⟩,hs⟩⟩

theorem partialcost_lt_iff (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (F : Finset I) (v : L) :
    PartialCost R y c F < v ↔ ∃ s, c s < v ∧ Partial R s y F := by
  rw [PartialCost, iInf_lt_iff]
  exact ⟨fun ⟨s, hs⟩ => ⟨s.val, hs, s.property⟩,
    fun ⟨s, hs, hf⟩ => ⟨⟨s,hf⟩,hs⟩⟩

theorem partialcost_le_record (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (F : Finset I) (s : S) (hp : Partial R s y F) :
    PartialCost R y c F ≤ c s :=
  iInf_le (fun s : {s : S // Partial R s y F} => c s.val) ⟨s,hp⟩

theorem fullcost_le_record (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (s : S) (hp : Full R s y) : FullCost R y c ≤ c s :=
  iInf_le (fun s : {s : S // Full R s y} => c s.val) ⟨s,hp⟩

theorem partialcost_le_fullcost (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (F : Finset I) : PartialCost R y c F ≤ FullCost R y c := by
  apply le_iInf
  intro s
  exact partialcost_le_record R y c F s.val (full_partial R s.val y F s.property)

theorem envelope_le_full (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (b : ℕ) : CostEnvelope R y c b ≤ FullCost R y c := by
  apply iSup_le
  intro F
  exact partialcost_le_fullcost R y c F.val

theorem local_le_envelope (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (b : ℕ) (F : Finset I) (hF : F.card ≤ b) :
    PartialCost R y c F ≤ CostEnvelope R y c b :=
  le_iSup (fun G : {G : Finset I // G.card ≤ b} => PartialCost R y c G.val) ⟨F,hF⟩

theorem weighted_arity (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (h d : ℕ)
    (hd : ∀ a, (σ a).card ≤ d)
    (hh : ∀ v, Helly (Augment (BlockFiber R y) (fun s => c s < v)) h)
    (hfeas : ∃ s, Full R s y) :
    CostEnvelope R y c ((h-1)*d) = FullCost R y c := by
  apply le_antisymm (envelope_le_full R y c _)
  by_contra! hn
  let v := FullCost R y c
  have hloc : ∀ F : Finset I, F.card ≤ (h-1)*d →
      ∃ s, c s < v ∧ Partial R s y F := by
    intro F hF
    exact (partialcost_lt_iff R y c F v).mp
      (lt_of_le_of_lt (local_le_envelope R y c _ F hF) hn)
  have hglob := (threshold_arity R y (fun s => c s < v) h d hd (hh v) hfeas).mpr hloc
  exact (lt_irrefl v) ((fullcost_lt_iff R y c v).mpr hglob)

theorem fullcost_constant (R : @Rel S A I σ X) (y : Code σ X)
    (c : S → L) (s : S) (hs : Full R s y)
    (hc : ∀ s', Full R s' y → c s' = c s) :
    FullCost R y c = c s := by
  apply le_antisymm (fullcost_le_record R y c s hs)
  apply le_iInf
  intro s'
  exact le_of_eq (hc s'.val s'.property).symm

theorem inf_values_preserved (R : @Rel S A I σ X) (c : S → L)
    (htot : ∀ s, ∃ y, Full R s y) :
    (⨅ y : Code σ X, FullCost R y c) = ⨅ s : S, c s := by
  apply le_antisymm
  · apply le_iInf
    intro s
    obtain ⟨y, hy⟩ := htot s
    exact (iInf_le (fun y : Code σ X => FullCost R y c) y).trans
      (fullcost_le_record R y c s hy)
  · apply le_iInf
    intro y
    apply le_iInf
    intro s
    exact iInf_le c s.val

end Cost
end Codes

section Grades
variable {Q : A → Type z} {B : Type t}

def JointRel (R : (a : A) → S → Q a → Prop) (s : S) (y : (a : A) → Q a) : Prop :=
  ∀ a, R a s (y a)

def Overlap (R : (a : A) → S → Q a → Prop) (s t : S) : Prop :=
  ∃ y, JointRel R s y ∧ JointRel R t y

theorem overlap_iff_blocks (R : (a : A) → S → Q a → Prop) (s t : S) :
    Overlap R s t ↔ ∀ a, ∃ x, R a s x ∧ R a t x := by
  classical
  constructor
  · rintro ⟨y, hs, ht⟩ a
    exact ⟨y a, hs a, ht a⟩
  · intro h
    choose y hy using h
    exact ⟨y, fun a => (hy a).1, fun a => (hy a).2⟩

def GradeExact (R : (a : A) → S → Q a → Prop) (g : S → B) : Prop :=
  ∀ s t, Overlap R s t → g s = g t

def Authentic (R : (a : A) → S → Q a → Prop) :=
  {y : (a : A) → Q a // ∃ s, JointRel R s y}

theorem grade_decoder_iff (R : (a : A) → S → Q a → Prop) (g : S → B) :
    GradeExact R g ↔
      ∃! d : Authentic R → B, ∀ (s : S) (y : Authentic R), JointRel R s y.val → d y = g s := by
  classical
  constructor
  · intro hg
    choose p hp using fun (y : Authentic R) => y.property
    let d : Authentic R → B := fun y => g (p y)
    have hd : ∀ (s : S) (y : Authentic R), JointRel R s y.val → d y = g s :=
      fun s y hy => hg (p y) s ⟨y.val, hp y, hy⟩
    refine ⟨d, hd, ?_⟩
    intro d' hd'
    funext y
    exact hd' (p y) y (hp y)
  · rintro ⟨d, hd, _⟩ s t ⟨y, hs, ht⟩
    let y' : Authentic R := ⟨y, ⟨s,hs⟩⟩
    exact (hd s y' hs).symm.trans (hd t y' ht)

theorem grade_exact_distinguishing (R : (a : A) → S → Q a → Prop) (g : S → B) :
    GradeExact R g ↔
      ∀ s t, g s ≠ g t → ∃ a, ¬ ∃ x, R a s x ∧ R a t x := by
  classical
  constructor
  · intro h s t hn
    by_contra! hh
    have hov : Overlap R s t := (overlap_iff_blocks R s t).mpr hh
    exact hn (h s t hov)
  · intro h s t hov
    by_contra! hn
    obtain ⟨a, ha⟩ := h s t hn
    exact ha ((overlap_iff_blocks R s t).mp hov a)

def Selected (σ : A → Finset I) (P : Set I) :=
  {a : A // ∀ i ∈ σ a, i ∈ P}

def SelectedRel (σ : A → Finset I) (P : Set I)
    (R : (a : A) → S → Q a → Prop) :
    (a : Selected σ P) → S → Q a.val → Prop :=
  fun a => R a.val

theorem profile_distinguishing_iff (σ : A → Finset I) (P : Set I)
    (R : (a : A) → S → Q a → Prop) (g : S → B) :
    GradeExact (SelectedRel σ P R) g ↔
    ∀ s t, g s ≠ g t → ∃ a, (∀ i ∈ σ a, i ∈ P) ∧
      ¬ ∃ x, R a s x ∧ R a t x := by
  rw [grade_exact_distinguishing]
  constructor
  · intro h s t hn
    obtain ⟨a, ha⟩ := h s t hn
    exact ⟨a.val, a.property, ha⟩
  · intro h s t hn
    obtain ⟨a, hs, ha⟩ := h s t hn
    exact ⟨⟨a,hs⟩,ha⟩

theorem profile_mono (σ : A → Finset I) {P P' : Set I} (h : P ⊆ P')
    (R : (a : A) → S → Q a → Prop) (g : S → B)
    (hp : GradeExact (SelectedRel σ P R) g) :
    GradeExact (SelectedRel σ P' R) g := by
  apply (profile_distinguishing_iff σ P' R g).mpr
  intro s t hn
  obtain ⟨a, ha, hno⟩ := (profile_distinguishing_iff σ P R g).mp hp s t hn
  exact ⟨a, fun i hi => h (ha i hi), hno⟩

theorem profile_impossible_pair (σ : A → Finset I)
    (R : (a : A) → S → Q a → Prop) (g : S → B)
    (s t : S) (hn : g s ≠ g t)
    (h : ∀ a, ∃ x, R a s x ∧ R a t x) :
    ¬ ∃ P, GradeExact (SelectedRel σ P R) g := by
  rintro ⟨P, hp⟩
  obtain ⟨a, _, ha⟩ := (profile_distinguishing_iff σ P R g).mp hp s t hn
  exact ha (h a)

theorem profile_full_iff_some (σ : A → Finset I)
    (R : (a : A) → S → Q a → Prop) (g : S → B) :
    GradeExact (SelectedRel σ Set.univ R) g ↔
    ∃ P, GradeExact (SelectedRel σ P R) g :=
  ⟨fun h => ⟨Set.univ,h⟩,
    fun ⟨P,h⟩ => profile_mono σ (Set.subset_univ P) R g h⟩

end Grades

section Fixed
variable {W : Type u} {E : Type v} {J : Type w} {Y : J → Type u}
variable (M : (j : J) → Set (W → Y j))

def Equalized : Set W :=
  {w | ∀ j f g, f ∈ M j → g ∈ M j → f w = g w}

theorem equalizer_retract_image (e : E → W) (a : W → E)
    (j0 : J) (h : Y j0 = W)
    (hf : ∀ j f g, f ∈ M j → g ∈ M j → ∀ p, f (e p) = g (e p))
    (hid : (fun w => cast h.symm w) ∈ M j0)
    (hea : (fun w => cast h.symm (e (a w))) ∈ M j0) :
    Equalized M = Set.range e := by
  apply Set.Subset.antisymm
  · intro w hw
    have hw' := hw j0 _ _ hid hea
    have heq : w = e (a w) := by
      have he' := congrArg (cast h) hw'
      simpa using he'
    exact ⟨a w, heq.symm⟩
  · rintro w ⟨p,rfl⟩
    exact fun j f g h1 h2 => hf j f g h1 h2 p

theorem equalizer_uniqueness_of_extension (e : E → W) (a : W → E)
    (ha : ∀ p, a (e p) = p)
    (he : ∀ p, e p ∈ Equalized M) (j : J) (f g : E → Y j)
    (hf : f ∘ a ∈ M j) (hg : g ∘ a ∈ M j) : f = g := by
  funext p
  have hh := he p j (f ∘ a) (g ∘ a) hf hg
  simpa only [Function.comp_apply, ha p] using hh

theorem weak_relation_fixed_image {S : Type t} (RW : S → W → Prop)
    (RE : S → E → Prop) (e : E → W) (a : W → E)
    (he : ∀ s p, RE s p → RW s (e p))
    (ha : ∀ s w, RW s w → RE s (a w))
    (hfix : ∀ p, e (a (e p)) = e p) (s : S) :
    {w | ∃ p, RE s p ∧ e p = w} = {w | RW s w ∧ e (a w) = w} := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨he s p hp,hfix p⟩
  · rintro ⟨hw,hf⟩
    exact ⟨a w,ha s w hw,hf⟩

end Fixed

section Rectangle
variable {Q : I → Type z} {L : Type t} [CompleteLinearOrder L]

def Inside (E : (i : I) → Set (Q i)) (y : (i : I) → Q i) : Prop :=
  ∀ i, y i ∈ E i

def Cut (R : S → ((i : I) → Q i) → Prop) (E : (i : I) → Set (Q i))
    (s : S) (y : (i : I) → Q i) : Prop := R s y ∧ Inside E y

def Scoped (R : S → ((i : I) → Q i) → Prop) (s : S)
    (y : (i : I) → Q i) (F : Finset I) : Prop :=
  ∃ z, R s z ∧ ∀ i ∈ F, z i = y i

theorem cut_scoped_implies (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (s : S) (y : (i : I) → Q i) (F : Finset I)
    (h : Scoped (Cut R E) s y F) : Scoped R s y F := by
  obtain ⟨z, hz, hm⟩ := h
  exact ⟨z,hz.1,hm⟩

theorem feasibility_rectangular_inheritance (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (y : (i : I) → Q i) (hE : Inside E y) (b : ℕ)
    (h : (∀ F : Finset I, F.card ≤ b → ∃ s, Scoped R s y F) → ∃ s, R s y) :
    (∀ F : Finset I, F.card ≤ b → ∃ s, Scoped (Cut R E) s y F) →
      ∃ s, Cut R E s y := by
  intro hs
  obtain ⟨s, hr⟩ := h (fun F hF => by
    obtain ⟨s, hsc⟩ := hs F hF
    exact ⟨s,cut_scoped_implies R E s y F hsc⟩)
  exact ⟨s,hr,hE⟩

def Value (R : S → ((i : I) → Q i) → Prop) (c : S → L) (y : (i : I) → Q i) : L :=
  ⨅ s : {s : S // R s y}, c s.val

def ScopeValue (R : S → ((i : I) → Q i) → Prop) (c : S → L)
    (y : (i : I) → Q i) (F : Finset I) : L :=
  ⨅ s : {s : S // Scoped R s y F}, c s.val

def ScopeEnvelope (R : S → ((i : I) → Q i) → Prop) (c : S → L)
    (y : (i : I) → Q i) (b : ℕ) : L :=
  ⨆ F : {F : Finset I // F.card ≤ b}, ScopeValue R c y F.val

theorem cut_value_same (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (c : S → L) (y : (i : I) → Q i)
    (hE : Inside E y) : Value (Cut R E) c y = Value R c y := by
  apply le_antisymm
  · apply le_iInf
    intro s
    exact iInf_le (fun s : {s : S // Cut R E s y} => c s.val) ⟨s.val,s.property,hE⟩
  · apply le_iInf
    intro s
    exact iInf_le (fun s : {s : S // R s y} => c s.val) ⟨s.val,s.property.1⟩

theorem cut_scope_value_ge (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (c : S → L) (y : (i : I) → Q i)
    (F : Finset I) : ScopeValue R c y F ≤ ScopeValue (Cut R E) c y F := by
  apply le_iInf
  intro s
  exact iInf_le (fun s : {s : S // Scoped R s y F} => c s.val)
    ⟨s.val,cut_scoped_implies R E s.val y F s.property⟩

theorem scope_envelope_ge_cut (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (c : S → L) (y : (i : I) → Q i) (b : ℕ) :
    ScopeEnvelope R c y b ≤ ScopeEnvelope (Cut R E) c y b := by
  apply iSup_le
  intro F
  exact (cut_scope_value_ge R E c y F.val).trans
    (le_iSup (fun F : {F : Finset I // F.card ≤ b} => ScopeValue (Cut R E) c y F.val) F)

theorem scope_envelope_le_value (R : S → ((i : I) → Q i) → Prop)
    (c : S → L) (y : (i : I) → Q i) (b : ℕ) :
    ScopeEnvelope R c y b ≤ Value R c y := by
  apply iSup_le
  intro F
  apply le_iInf
  intro s
  exact iInf_le (fun s : {s : S // Scoped R s y F.val} => c s.val)
    ⟨s.val,y,s.property,fun _ _ => rfl⟩

theorem objective_rectangular_inheritance (R : S → ((i : I) → Q i) → Prop)
    (E : (i : I) → Set (Q i)) (c : S → L) (y : (i : I) → Q i) (b : ℕ)
    (hE : Inside E y) (h : ScopeEnvelope R c y b = Value R c y) :
    ScopeEnvelope (Cut R E) c y b = Value (Cut R E) c y := by
  apply le_antisymm (scope_envelope_le_value (Cut R E) c y b)
  rw [cut_value_same R E c y hE, ← h]
  exact scope_envelope_ge_cut R E c y b

end Rectangle

end NativeRelational
