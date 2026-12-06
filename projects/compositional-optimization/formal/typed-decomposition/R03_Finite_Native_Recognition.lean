import Mathlib

namespace ExactNative

open Classical
attribute [local instance] Classical.propDecidable
noncomputable section

universe u v w a
variable {C : Type u} {V : C → Type v} {W : Type w} {A : Type a}
variable [DecidableEq C]
abbrev Assignment (V : C → Type v) := (c : C) → V c

def Agree (S : Finset C) (x y : Assignment V) : Prop :=
  ∀ c ∈ S, x c = y c

structure Language (C : Type u) (V : C → Type v) (A : Type a) where
  scope : A → Finset C
  holds : A → Assignment V → Prop
  localLaw : ∀ a x y, Agree (scope a) x y → (holds a x ↔ holds a y)

variable (L : Language C V A) (rows : W → Assignment V)

def Diagram (S : Finset C) (x : Assignment V) : Prop :=
  ∀ a, L.scope a ⊆ S → (∀ w, L.holds a (rows w)) → L.holds a x

omit [DecidableEq C] in
theorem row_in_diagram (S : Finset C) (w : W) : Diagram L rows S (rows w) :=
  fun _ _ h => h w

omit [DecidableEq C] in
theorem agree_restrict {S T : Finset C} {x y : Assignment V}
    (h : S ⊆ T) (he : Agree T x y) : Agree S x y :=
  fun c hc => he c (h hc)

omit [DecidableEq C] in
theorem splice_scope {S : Finset C} {x y : Assignment V} {a : A}
    (hs : L.scope a ⊆ S) (h : Agree S x y) :
    L.holds a x ↔ L.holds a y :=
  L.localLaw a x y (agree_restrict hs h)

omit [DecidableEq C] in
theorem diagram_restrict {S T : Finset C} {x : Assignment V} (h : S ⊆ T)
    (hm : Diagram L rows T x) : Diagram L rows S x :=
  fun a ha hr => hm a (ha.trans h) hr

variable (K : Finset C)

def Separates (S : Finset C) : Prop :=
  ∀ p q : W, Agree S (rows p) (rows q) → p = q

def Forced (S : Finset C) (c : C) : Prop :=
  ∀ x, Diagram L rows S x → ∀ r, Agree K x (rows r) → x c = rows r c

def Stable (S : Finset C) : Prop :=
  ∀ c ∈ S, Forced L rows K S c

def Covered (S : Finset C) : Prop :=
  ∀ x, Diagram L rows S x → ∃ r, Agree K x (rows r)

def Exact (S : Finset C) : Prop :=
  ∀ x, Diagram L rows S x → ∃ r, Agree S x (rows r)

omit [DecidableEq C] in
theorem forced_mono {S T : Finset C} {c : C} (h : S ⊆ T)
    (hf : Forced L rows K S c) : Forced L rows K T c :=
  fun x hx r hr => hf x (diagram_restrict L rows h hx) r hr

omit [DecidableEq C] in
theorem key_forced (S : Finset C) (c : C) (hc : c ∈ K) :
    Forced L rows K S c :=
  fun _ _ _ hr => hr c hc

omit [DecidableEq C] in
theorem key_stable : Stable L rows K K :=
  fun c hc => key_forced L rows K K c hc

theorem union_stable (S T : Finset C) (hs : Stable L rows K S)
    (ht : Stable L rows K T) : Stable L rows K (S ∪ T) := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc|hc
  · exact forced_mono L rows K Finset.subset_union_left (hs c hc)
  · exact forced_mono L rows K Finset.subset_union_right (ht c hc)

omit [DecidableEq C] in
theorem exact_implies_covered (S : Finset C) (hk : K ⊆ S) (he : Exact L rows S) :
    Covered L rows K S := by
  intro x hx
  obtain ⟨r,hr⟩ := he x hx
  exact ⟨r,agree_restrict hk hr⟩

omit [DecidableEq C] in
theorem exact_implies_stable (S : Finset C) (hk : K ⊆ S)
    (hid : Separates rows K) (he : Exact L rows S) :
    Stable L rows K S := by
  intro c hc x hx r hr
  obtain ⟨v,hv⟩ := he x hx
  have q : v = r := hid v r (fun d hd => (hv d (hk hd)).symm.trans (hr d hd))
  subst v
  exact hv c hc

omit [DecidableEq C] in
theorem stable_covered_exact (S : Finset C) (hs : Stable L rows K S)
    (hc : Covered L rows K S) : Exact L rows S := by
  intro x hx
  obtain ⟨r,hr⟩ := hc x hx
  exact ⟨r,fun c hc => hs c hc x hx r hr⟩

omit [DecidableEq C] in
theorem exact_iff (S : Finset C) (hk : K ⊆ S) (hid : Separates rows K) :
    Exact L rows S ↔ Stable L rows K S ∧ Covered L rows K S :=
  ⟨fun he => ⟨exact_implies_stable L rows K S hk hid he, exact_implies_covered L rows K S hk he⟩,
   fun h => stable_covered_exact L rows K S h.1 h.2⟩

omit [DecidableEq C] in
theorem covered_mono {S T : Finset C} (h : S ⊆ T)
    (hc : Covered L rows K S) : Covered L rows K T :=
  fun x hx => hc x (diagram_restrict L rows h hx)

def prune (S : Finset C) : Finset C :=
  S.filter (Forced L rows K S)

omit [DecidableEq C] in
theorem prune_subset (S : Finset C) : prune L rows K S ⊆ S :=
  Finset.filter_subset _ _

omit [DecidableEq C] in
theorem prune_mono {S T : Finset C} (h : S ⊆ T) :
    prune L rows K S ⊆ prune L rows K T := by
  intro c hc
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨h h1,forced_mono L rows K h h2⟩

omit [DecidableEq C] in
theorem key_survives {S : Finset C} (h : K ⊆ S) :
    K ⊆ prune L rows K S := by
  intro c hc
  exact Finset.mem_filter.mpr ⟨h hc,key_forced L rows K S c hc⟩

omit [DecidableEq C] in
theorem fixed_prune_iff (S : Finset C) :
    prune L rows K S = S ↔ Stable L rows K S := by
  constructor
  · intro h c hc
    have hm : c ∈ prune L rows K S := h.symm ▸ hc
    exact (Finset.mem_filter.mp hm).2
  · intro h
    exact Finset.Subset.antisymm (prune_subset L rows K S) (fun c hc => Finset.mem_filter.mpr ⟨hc,h c hc⟩)

omit [DecidableEq C] in
theorem stable_survives {S T : Finset C} (hs : Stable L rows K S) (hst : S ⊆ T) :
    S ⊆ prune L rows K T := by
  rw [← (fixed_prune_iff L rows K S).2 hs]
  exact prune_mono L rows K hst

omit [DecidableEq C] in
theorem nonfixed_column_certificate {S T : Finset C} {c : C} (hstable : Stable L rows K S)
    (hst : S ⊆ T) (hn : ¬ Forced L rows K T c) :
    c ∉ S :=
  fun hc => hn (forced_mono L rows K hst (hstable c hc))

def greatest (U : Finset C) : Finset C :=
  U.filter (fun c => ∃ S : Finset C, S ⊆ U ∧ Stable L rows K S ∧ c ∈ S)

theorem stable_subset_greatest {S U : Finset C} (h : S ⊆ U) (hs : Stable L rows K S) :
    S ⊆ greatest L rows K U :=
  fun _ hc => Finset.mem_filter.mpr ⟨h hc,⟨S,h,hs,hc⟩⟩

theorem greatest_stable (U : Finset C) : Stable L rows K (greatest L rows K U) := by
  intro c hc
  obtain ⟨_,S,hs,ht,hm⟩ := Finset.mem_filter.mp hc
  exact forced_mono L rows K (stable_subset_greatest L rows K hs ht) (ht c hm)

theorem greatest_subset (U : Finset C) : greatest L rows K U ⊆ U :=
  Finset.filter_subset _ _

theorem greatest_keeps_key {U : Finset C} (h : K ⊆ U) :
    K ⊆ greatest L rows K U :=
  stable_subset_greatest L rows K h (key_stable L rows K)

theorem recognition_iff {U : Finset C} (hku : K ⊆ U) (hid : Separates rows K) :
    (∃ S, K ⊆ S ∧ S ⊆ U ∧ Exact L rows S) ↔ Covered L rows K (greatest L rows K U) := by
  constructor
  · rintro ⟨S,hs,hu,he⟩
    exact covered_mono L rows K
      (stable_subset_greatest L rows K hu (exact_implies_stable L rows K S hs hid he))
      (exact_implies_covered L rows K S hs he)
  · intro hc
    exact ⟨_,greatest_keeps_key L rows K hku,greatest_subset L rows K U,
      stable_covered_exact L rows K _ (greatest_stable L rows K U) hc⟩

theorem finite_descent (U : Finset C) :
    ∃ n : ℕ, n ≤ U.card ∧ (prune L rows K)^[n] U = greatest L rows K U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : prune L rows K U = U
    · refine ⟨0,by omega,?_⟩
      simp only [Function.iterate_zero, id_eq]
      exact Finset.Subset.antisymm (stable_subset_greatest L rows K subset_rfl
        ((fixed_prune_iff L rows K U).1 h)) (greatest_subset L rows K U)
    · have hsub : prune L rows K U ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨prune_subset L rows K U,h⟩
      obtain ⟨n,hn,he⟩ := ih _ hsub
      have ht : greatest L rows K (prune L rows K U) = greatest L rows K U := by
        apply Finset.Subset.antisymm
        · exact stable_subset_greatest L rows K ((greatest_subset L rows K _).trans (prune_subset L rows K U))
            (greatest_stable L rows K _)
        · exact stable_subset_greatest L rows K (stable_survives L rows K (greatest_stable L rows K U)
            (greatest_subset L rows K U)) (greatest_stable L rows K U)
      refine ⟨n+1,?_,?_⟩
      · have hc := Finset.card_lt_card hsub
        omega
      · rw [Function.iterate_succ_apply,he,ht]

theorem greatest_exact (U : Finset C) (hku : K ⊆ U) (hid : Separates rows K)
    (hex : ∃ S, K ⊆ S ∧ S ⊆ U ∧ Exact L rows S) :
    Exact L rows (greatest L rows K U) :=
  stable_covered_exact L rows K _ (greatest_stable L rows K U)
    ((recognition_iff L rows K hku hid).1 hex)

theorem spurious_obstruction (U : Finset C) (hku : K ⊆ U) (hid : Separates rows K)
    (x : Assignment V) (hx : Diagram L rows (greatest L rows K U) x)
    (hn : ∀ r, ¬ Agree K x (rows r)) :
    ¬ ∃ S, K ⊆ S ∧ S ⊆ U ∧ Exact L rows S := by
  intro he
  obtain ⟨r,hr⟩ := (recognition_iff L rows K hku hid).1 he x hx
  exact hn r hr

section Amalgam

def splice (S : Finset C) (x y : Assignment V) : Assignment V :=
  fun c => if c∈S then x c else y c

theorem splice_left (S : Finset C) (x y : Assignment V) : Agree S (splice S x y) x := by
  intro c hc
  simp [splice,hc]

theorem splice_right (S T : Finset C) (x y : Assignment V)
    (h : Agree (S ∩ T) x y) : Agree T (splice S x y) y := by
  intro c hc
  by_cases hs : c∈S
  · simpa [splice,hs] using h c (Finset.mem_inter.mpr ⟨hs,hc⟩)
  · simp [splice,hs]

theorem splice_diagram (S T : Finset C) (x y : Assignment V)
    (hx : Diagram L rows S x) (hy : Diagram L rows T y) (hxy : Agree (S ∩ T) x y)
    (nocross : ∀ a, L.scope a ⊆ S ∪ T → L.scope a ⊆ S ∨ L.scope a ⊆ T) :
    Diagram L rows (S ∪ T) (splice S x y) := by
  intro a ha hr
  rcases nocross a ha with h|h
  · exact (splice_scope L h (splice_left S x y)).2 (hx a h hr)
  · exact (splice_scope L h (splice_right S T x y hxy)).2 (hy a h hr)

theorem matching_rows_exact_union (S T : Finset C) (hs : Exact L rows S) (ht : Exact L rows T)
    (hid : Separates rows (S ∩ T)) :
    Exact L rows (S ∪ T) := by
  intro x hx
  obtain ⟨r,hr⟩ := hs x (diagram_restrict L rows Finset.subset_union_left hx)
  obtain ⟨s,hss⟩ := ht x (diagram_restrict L rows Finset.subset_union_right hx)
  have he : r=s := hid r s (fun c hc => (hr c (Finset.mem_inter.mp hc).1).symm.trans (hss c (Finset.mem_inter.mp hc).2))
  subst s
  exact ⟨r,fun c hc => (Finset.mem_union.mp hc).elim (hr c) (hss c)⟩

theorem nonseparating_overlap_obstruction (S T : Finset C)
    (hi : Separates rows S) (hj : Separates rows T)
    (nocross : ∀ a, L.scope a ⊆ S∪T → L.scope a ⊆ S ∨ L.scope a ⊆ T)
    (r s : W) (hne : r≠s) (hm : Agree (S∩T) (rows r) (rows s)) :
    ¬ Exact L rows (S∪T) := by
  intro he
  have hx := splice_diagram L rows S T (rows r) (rows s)
    (row_in_diagram L rows S r) (row_in_diagram L rows T s) hm nocross
  obtain ⟨v,hv⟩ := he _ hx
  have h1 : r=v := hi r v (fun c hc =>
    (splice_left S (rows r) (rows s) c hc).symm.trans (hv c (Finset.mem_union_left T hc)))
  have h2 : s=v := hj s v (fun c hc =>
    (splice_right S T (rows r) (rows s) hm c hc).symm.trans (hv c (Finset.mem_union_right S hc)))
  exact hne (h1.trans h2.symm)

theorem exact_union_iff_overlap (S T : Finset C) (hi : Separates rows S) (hj : Separates rows T)
    (hs : Exact L rows S) (ht : Exact L rows T)
    (nocross : ∀ a, L.scope a ⊆ S∪T → L.scope a ⊆ S ∨ L.scope a ⊆ T) :
    Exact L rows (S∪T) ↔ Separates rows (S∩T) := by
  constructor
  · intro h r s hrs
    by_contra hne
    exact nonseparating_overlap_obstruction L rows S T hi hj nocross r s hne hrs h
  · exact matching_rows_exact_union L rows S T hs ht

theorem exact_union_iff_mixed (S T : Finset C) (hi : Separates rows S)
    (hj : Separates rows T) (hs : Exact L rows S) (ht : Exact L rows T) :
    Exact L rows (S∪T) ↔
      ∀ r s, Agree (S∩T) (rows r) (rows s) →
        Diagram L rows (S∪T) (splice S (rows r) (rows s)) → r=s := by
  constructor
  · intro hex r s hm hdiag
    obtain ⟨v,hv⟩ := hex _ hdiag
    have h1 : r=v := hi r v (fun c hc =>
      (splice_left S (rows r) (rows s) c hc).symm.trans (hv c (Finset.mem_union_left T hc)))
    have h2 : s=v := hj s v (fun c hc =>
      (splice_right S T (rows r) (rows s) hm c hc).symm.trans (hv c (Finset.mem_union_right S hc)))
    exact h1.trans h2.symm
  · intro h x hx
    obtain ⟨r,hr⟩ := hs x (diagram_restrict L rows Finset.subset_union_left hx)
    obtain ⟨s,haa⟩ := ht x (diagram_restrict L rows Finset.subset_union_right hx)
    have hm : Agree (S∩T) (rows r) (rows s) :=
      fun c hc => (hr c (Finset.mem_inter.mp hc).1).symm.trans (haa c (Finset.mem_inter.mp hc).2)
    have hsplice : Agree (S∪T) (splice S (rows r) (rows s)) x := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc|hc
      · exact (splice_left S (rows r) (rows s) c hc).trans (hr c hc).symm
      · exact (splice_right S T (rows r) (rows s) hm c hc).trans (haa c hc).symm
    have hd : Diagram L rows (S∪T) (splice S (rows r) (rows s)) :=
      fun a ha hall => (splice_scope L ha hsplice).2 (hx a ha hall)
    obtain rfl := h r s hm hd
    exact ⟨r,fun c hc => (Finset.mem_union.mp hc).elim (hr c) (haa c)⟩

end Amalgam

section Polymorphism

variable {N : Type*}

def combine (op : ∀ c, (N → V c) → V c) (x : N → Assignment V) : Assignment V :=
  fun c => op c (fun i => x i c)

def Preserves (op : ∀ c, (N → V c) → V c) : Prop :=
  ∀ a (x : N → Assignment V), (∀ i, L.holds a (x i)) →
    L.holds a (combine op x)

omit [DecidableEq C] in
theorem combined_diagram (op : ∀ c, (N → V c) → V c)
    (hp : Preserves L op) (S : Finset C) (x : N → Assignment V)
    (hx : ∀ i, Diagram L rows S (x i)) :
    Diagram L rows S (combine op x) := by
  intro a ha hrow
  exact hp a x (fun i => hx i a ha hrow)

omit [DecidableEq C] in
theorem combined_row_obstruction (op : ∀ c, (N → V c) → V c)
    (hp : Preserves L op) (S : Finset C) (r : N → W)
    (hn : ∀ w, ¬ Agree K (combine op (fun i => rows (r i))) (rows w)) :
    ¬ Covered L rows K S := by
  intro h
  obtain ⟨w,hw⟩ := h _ (combined_diagram L rows op hp S _
    (fun i => row_in_diagram L rows S (r i)))
  exact hn w hw

omit [DecidableEq C] in
theorem symmetry_forces_fixed {S : Finset C} {c : C}
    (g : ∀ c, V c → V c)
    (hp : ∀ a x, L.holds a x → L.holds a (fun c => g c (x c)))
    (hf : Forced L rows K S c)
    (r : W) (hk : ∀ d ∈ K, g d (rows r d) = rows r d) :
    g c (rows r c) = rows r c := by
  have hd : Diagram L rows S (fun d => g d (rows r d)) := fun a _ h => hp a _ (h r)
  exact hf _ hd r hk

omit [DecidableEq C] in
theorem symmetry_removes {S T : Finset C} {c : C} (hstable : Stable L rows K S)
    (hst : S ⊆ T) (g : ∀ c, V c → V c)
    (hp : ∀ a x, L.holds a x → L.holds a (fun c => g c (x c)))
    (r : W) (hk : ∀ d ∈ K, g d (rows r d) = rows r d)
    (hm : g c (rows r c) ≠ rows r c) :
    c ∉ S := by
  apply nonfixed_column_certificate L rows K hstable hst
  intro hf
  exact hm (symmetry_forces_fixed L rows K g hp hf r hk)

end Polymorphism

section FreshComposition
variable {X I : Type*} {Y : I → Type*} (P : I → X → Prop) (Q : (i : I) → X → Y i → Prop)

theorem fresh_coverage (x : X) (h : ∀ i, P i x ↔ ∃ y, Q i x y) :
    (∀ i, P i x) ↔ ∃ yy : (i : I) → Y i, ∀ i, Q i x (yy i) := by
  constructor
  · intro hs
    exact ⟨fun i => ((h i).1 (hs i)).choose,fun i => ((h i).1 (hs i)).choose_spec⟩
  · rintro ⟨yy,hy⟩ i
    exact (h i).2 ⟨yy i,hy i⟩

theorem fresh_unique (x : X) (h : ∀ i, P i x ↔ ∃ y, Q i x y)
    (uniq : ∀ i y z, Q i x y → Q i x z → y=z)
    (native : ∀ i, P i x) :
    ∃! yy : (i : I) → Y i, ∀ i, Q i x (yy i) := by
  obtain ⟨yy,hy⟩ := (fresh_coverage P Q x h).1 native
  refine ⟨yy,hy,?_⟩
  intro y hz
  funext i
  exact uniq i _ _ (hz i) (hy i)

theorem fresh_false (x : X) (h : ∀ i, P i x ↔ ∃ y, Q i x y)
    (hn : ¬∀ i, P i x) :
    ¬∃ yy : (i : I) → Y i, ∀ i, Q i x (yy i) :=
  fun hx => hn ((fresh_coverage P Q x h).2 hx)

def NativeRecords := {p : X × ((i : I) → Y i) // ∀ i, Q i p.1 (p.2 i)}
def OriginalRecords := {x : X // ∀ i, P i x}

def forgetRecords (h : ∀ i x, P i x ↔ ∃ y, Q i x y) :
    NativeRecords Q → OriginalRecords P :=
  fun r => ⟨r.1.1, fun i => (h i _).2 ⟨r.1.2 i,r.2 i⟩⟩

theorem forget_bijective (h : ∀ i x, P i x ↔ ∃ y, Q i x y)
    (uniq : ∀ i x y z, Q i x y → Q i x z → y=z) :
    Function.Bijective (forgetRecords P Q h) := by
  constructor
  · intro a b he
    have hx : a.val.1 = b.val.1 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · exact hx
    · funext i
      exact uniq i _ _ _ (a.2 i) (hx.symm ▸ b.2 i)
  · intro r
    obtain ⟨yy,hy⟩ := (fresh_coverage P Q r.val (fun i => h i _)).1 r.2
    exact ⟨⟨(r.val,yy),hy⟩,rfl⟩

end FreshComposition
end
end ExactNative
