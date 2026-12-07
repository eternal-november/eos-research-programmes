import Mathlib

namespace ComparisonNames

variable {X Z I A S T : Type*}

def Cell (U : I → A → Set X) (F : Finset I) (p : I → A) : Set X :=
  {x | ∀ i ∈ F, x ∈ U i (p i)}

def Germ [TopologicalSpace X] (U : I → A → Set X) (x : X) (p : I → A) : Prop :=
  ∀ F : Finset I, x ∈ closure (Cell U F p)

theorem cell_antitone (U : I → A → Set X) {F G : Finset I} (h : F ⊆ G) (p : I → A) :
    Cell U G p ⊆ Cell U F p := by
  intro x hx i hi
  exact hx i (h hi)

theorem cell_agree (U : I → A → Set X) (F : Finset I) {p q : I → A}
    (h : ∀ i ∈ F, p i = q i) : Cell U F p = Cell U F q := by
  ext x
  constructor <;> intro hx i hi
  · simpa only [← h i hi] using hx i hi
  · simpa only [h i hi] using hx i hi

theorem cell_union [DecidableEq I] (U : I → A → Set X) (F G : Finset I) (p : I → A) :
    Cell U (F ∪ G) p = Cell U F p ∩ Cell U G p := by
  ext x
  simp only [Cell, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_union]
  aesop

theorem cell_empty (U : I → A → Set X) (p : I → A) : Cell U ∅ p = Set.univ := by
  ext x
  simp [Cell]

theorem germ_forces_single [TopologicalSpace X] (U : I → A → Set X) {x : X} {p : I → A}
    (h : Germ U x p) (i : I) : x ∈ closure (U i (p i)) := by
  apply closure_mono _ (h {i})
  intro z hz
  exact hz i (Finset.mem_singleton_self _)

theorem germ_project [TopologicalSpace X] (U : I → A → Set X) {x : X} {p : I → A}
    (h : Germ U x p) (j : S → I) : Germ (fun s => U (j s)) x (p ∘ j) := by
  classical
  intro F
  apply closure_mono _ (h (F.image j))
  intro z hz s hs
  exact hz (j s) (Finset.mem_image_of_mem j hs)

theorem finite_obstruction [TopologicalSpace X] (U : I → A → Set X) (x : X) (p : I → A) :
    ¬ Germ U x p ↔ ∃ F : Finset I, x ∉ closure (Cell U F p) := by
  classical
  simp [Germ]

theorem germ_of_point [TopologicalSpace X] (U : I → A → Set X) {x : X} {p : I → A}
    (h : ∀ i, x ∈ U i (p i)) : Germ U x p := by
  intro F
  apply subset_closure
  exact fun i _ => h i

theorem germ_correct [TopologicalSpace X] (U : I → A → Set X)
    (op : ∀ i a, IsOpen (U i a))
    (excl : ∀ i a b x, x ∈ U i a → x ∈ U i b → a = b)
    {x : X} {p : I → A} (h : Germ U x p) {i : I} {a : A} (ha : x ∈ U i a) :
    p i = a := by
  have hcl := germ_forces_single U h i
  obtain ⟨z,hza,hzp⟩ := (mem_closure_iff.mp hcl) (U i a) (op i a) ha
  exact excl i _ _ z hzp hza

def Holds (π : Z → X) (b : Z → S) (x : X) (s : S) : Prop := ∃ z, π z = x ∧ b z = s

theorem forced_closed_image [TopologicalSpace X] (π : Z → X) (b : Z → S) (V : S → Set X)
    (hit : ∀ s x, x ∈ V s → Holds π b x s)
    (closed : ∀ s, IsClosed {x | Holds π b x s}) (s : S) :
    closure (V s) ⊆ {x | Holds π b x s} := by
  exact closure_minimal (hit s) (closed s)

theorem compact_tag_image [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    [CompactSpace Z] [TopologicalSpace S] [T1Space S]
    {π : Z → X} {b : Z → S} (hp : Continuous π) (hb : Continuous b) (s : S) :
    IsClosed {x | Holds π b x s} := by
  have h1 : IsCompact (b ⁻¹' ({s} : Set S)) := (isClosed_singleton.preimage hb).isCompact
  have h2 := (h1.image hp).isClosed
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z, he, hz⟩
  · rintro ⟨z,he,hz⟩
    exact ⟨z,hz,he⟩

theorem finite_separating_menu [Fintype S] (p : S → I → A)
    (h : Function.Injective p) :
    ∃ F : Finset I, ∀ s t, (∀ i ∈ F, p s i = p t i) → s = t := by
  classical
  let f : S × S → Finset I := fun k =>
    if ne : k.1 ≠ k.2 then
      {Classical.choose (show ∃ i, p k.1 i ≠ p k.2 i by
        by_contra! hn
        exact ne (h (funext hn)))} else ∅
  refine ⟨Finset.univ.biUnion f, ?_⟩
  intro s t hg
  by_contra ne
  have ex : ∃ i, p s i ≠ p t i := by
    by_contra! hn
    exact ne (h (funext hn))
  let i := Classical.choose ex
  have hi : i ∈ f (s,t) := by simp [f, ne, i]
  have hu : i ∈ Finset.univ.biUnion f :=
    Finset.mem_biUnion.mpr ⟨(s,t),Finset.mem_univ _,hi⟩
  exact (Classical.choose_spec ex) (hg i hu)

theorem finite_germs_fit_menu [TopologicalSpace X] [Fintype S] (U : I → A → Set X)
    {x : X} (p : S → I → A) (inj : Function.Injective p) (h : ∀ s, Germ U x (p s)) :
    ∃ F : Finset I, (∀ s, x ∈ closure (Cell U F (p s))) ∧
        ∀ s t, (∀ i ∈ F, p s i = p t i) → s = t := by
  obtain ⟨F,hF⟩ := finite_separating_menu p inj
  exact ⟨F,fun s => h s F,hF⟩

theorem names_in_fibre (π : Z → X) (b : Z → S) (x : X) (h : ∀ s, Holds π b x s) :
    Nonempty (S ↪ {z : Z // π z = x}) := by
  classical
  let sel : S → Z := fun s => Classical.choose (h s)
  have ho : ∀ s, π (sel s) = x ∧ b (sel s) = s := fun s => Classical.choose_spec (h s)
  refine ⟨⟨fun s => ⟨sel s, (ho s).1⟩, ?_⟩⟩
  intro s t eq
  have ee : sel s = sel t := congrArg Subtype.val eq
  exact (ho s).2.symm.trans ((congrArg b ee).trans (ho t).2)

theorem at_least_distinct_labels [Fintype S] (π : Z → X) (b : Z → S) (x : X)
    [Fintype {z : Z // π z = x}] (h : ∀ s, Holds π b x s) :
    Fintype.card S ≤ Fintype.card {z : Z // π z = x} := by
  obtain ⟨e⟩ := names_in_fibre π b x h
  exact Fintype.card_le_of_injective _ e.injective

theorem independent_profiles_upper [Fintype S] [Fintype T] [Fintype A]
    (p : S → T → A) (h : Function.Injective p) :
    Fintype.card S ≤ Fintype.card A ^ Fintype.card T := by
  classical
  simpa using Fintype.card_le_of_injective p h

theorem all_profiles_attained [Fintype S] [Fintype T] [Fintype A]
    (p : S → T → A) (h : Function.Bijective p) :
    Fintype.card S = Fintype.card A ^ Fintype.card T := by
  classical
  simpa using Fintype.card_congr (Equiv.ofBijective p h)

theorem compatible_coordinates (q : I → A) (d : S → I) (a : S → A)
    (h : ∀ s, q (d s) = a s) {s t : S} (e : d s = d t) : a s = a t := by
  rw [← h s, ← h t, e]

theorem two_contradictory_marks (b : Z → Bool) (z : Z) : ¬ (b z = true ∧ b z = false) := by
  simp

theorem budget_lower (n m d k : ℕ) (hn : 1 ≤ n) (hd : d+1 ≤ k) (hk : k+(n-1) ≤ m) :
    n+d ≤ m := by omega

theorem budget_upper (n m e : ℕ) (hn : n ≤ m) (he : ¬ (m-n+1 ≤ e)) : n+e ≤ m := by omega

theorem branch_sum (entries : List ℕ) :
    (entries.map (fun k => 1+k)).sum = entries.length + entries.sum := by
  induction entries with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem charge_split (n e b : ℕ) (h : n=1+e) :
    n+b = 1+(e+b) := by omega

theorem binary_charge_induction (k : ℕ) (a b : Fin k → ℕ)
    (h : ∀ i, a i = 1 + b i) : (∑ i, a i) = k + ∑ i, b i := by
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem normalized_readout_conflict (π : Z → X) (sur : Function.Surjective π)
    (b : Z → A) {u v : A} (ne : u ≠ v) {V W : Set X}
    (hu : ∀ z, π z ∈ V → b z = u) (hv : ∀ z, π z ∈ W → b z = v) :
    Disjoint V W := by
  refine Set.disjoint_left.mpr ?_
  intro x ux vx
  obtain ⟨z,rfl⟩ := sur x
  exact ne ((hu z ux).symm.trans (hv z vx))

theorem exact_decode_descends (π : Z → X) (sur : Function.Surjective π) (f : X → A)
    (g : Z → A) (h : ∀ z, g z = f (π z)) {a : A} :
    π '' {z | g z = a} = {x | f x = a} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (h z).symm.trans hz
  · intro hx
    obtain ⟨z,rfl⟩ := sur x
    exact ⟨z,(h z).trans hx,rfl⟩

theorem forced_threshold_disagreement {a b : ℝ} (h : a < b) :
    ∃ t : ℝ, a < t ∧ t < b := exists_between h

theorem sign_conflict_prevents_one_name (π : Z → X) (b : Z → Bool) {x : X}
    (h0 : Holds π b x false) (h1 : Holds π b x true) :
    ¬ Subsingleton {z : Z // π z = x} := by
  intro hs
  obtain ⟨a,ha,hfa⟩ := h0
  obtain ⟨c,hc,hfc⟩ := h1
  have he := hs.allEq (⟨a,ha⟩ : {z : Z // π z = x}) ⟨c,hc⟩
  have hac : a=c := congrArg Subtype.val he
  simp_all

def Stage (π : Z → X) (b : I → Z → A) (x : X) (p : I → A) (F : Finset I) : Set Z :=
  {z | π z = x ∧ ∀ i ∈ F, b i z = p i}

theorem stage_antitone (π : Z → X) (b : I → Z → A) (x : X) (p : I → A)
    {F G : Finset I} (h : F ⊆ G) : Stage π b x p G ⊆ Stage π b x p F := by
  intro z hz
  exact ⟨hz.1, fun i hi => hz.2 i (h hi)⟩

theorem stage_closed [TopologicalSpace Z] [TopologicalSpace X] [T1Space X]
    [TopologicalSpace A] [T1Space A] {π : Z → X} {b : I → Z → A}
    (hp : Continuous π) (hb : ∀ i, Continuous (b i)) (x : X) (p : I → A) (F : Finset I) :
    IsClosed (Stage π b x p F) := by
  have h : Stage π b x p F = (π ⁻¹' {x}) ∩ ⋂ i : F, (b i.val ⁻¹' {p i.val}) := by
    ext z
    simp [Stage]
  rw [h]
  exact (isClosed_singleton.preimage hp).inter
    (isClosed_iInter (fun i => isClosed_singleton.preimage (hb i.val)))

theorem simultaneous_lift [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X]
    [T1Space X] [TopologicalSpace A] [T1Space A] {π : Z → X} {b : I → Z → A}
    (hp : Continuous π) (hb : ∀ i, Continuous (b i)) (x : X) (p : I → A)
    (h : ∀ F, (Stage π b x p F).Nonempty) : ∃ z, π z = x ∧ ∀ i, b i z = p i := by
  classical
  have hd : Directed (fun a b => a ⊇ b) (Stage π b x p) := by
    intro F G
    exact ⟨F ∪ G,stage_antitone π b x p Finset.subset_union_left,
      stage_antitone π b x p Finset.subset_union_right⟩
  have hc := stage_closed hp hb x p
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (Stage π b x p) hd h (fun i => (hc i).isCompact) hc
  have hh := Set.mem_iInter.mp hz
  exact ⟨z,(hh ∅).1,fun i => (hh {i}).2 i (Finset.mem_singleton_self i)⟩

theorem finite_image_closed [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace A] [T1Space A] {π : Z → X} {b : I → Z → A}
    (hp : Continuous π) (hb : ∀ i, Continuous (b i)) (p : I → A) (F : Finset I) :
    IsClosed {x | (Stage π b x p F).Nonempty} := by
  have hg : IsCompact (⋂ i : F, (b i.val ⁻¹' {p i.val})) :=
    (isClosed_iInter (fun i : F => isClosed_singleton.preimage (hb i.val))).isCompact
  convert (hg.image hp).isClosed using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_iInter, Set.mem_preimage,
    Set.mem_singleton_iff, Subtype.forall]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,hz.2,hz.1⟩
  · rintro ⟨z,hz,hp'⟩
    exact ⟨z,hp',hz⟩

theorem germ_has_real_name [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace A] [T1Space A] {π : Z → X} {b : I → Z → A}
    (hs : Function.Surjective π) (hp : Continuous π) (hb : ∀ i, Continuous (b i))
    (U : I → A → Set X) (respects : ∀ i z a, π z ∈ U i a → b i z = a)
    {x : X} {p : I → A} (hg : Germ U x p) : ∃ z, π z = x ∧ ∀ i, b i z = p i := by
  apply simultaneous_lift hp hb
  intro F
  apply closure_minimal (t := {u | (Stage π b u p F).Nonempty}) _ (finite_image_closed hp hb p F) (hg F)
  intro y hy
  obtain ⟨z,rfl⟩ := hs y
  exact ⟨z,rfl,fun i hi => respects i z (p i) (hy i hi)⟩

theorem closed_native_values [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    [CompactSpace Z] [TopologicalSpace A] [T1Space A] {π : Z → X} {b : Z → A}
    (hp : Continuous π) (hs : Function.Surjective π) (hb : Continuous b) {f : X → A}
    (hf : ∀ z, b z = f (π z)) (a : A) : IsClosed {x | f x = a} := by
  rw [← exact_decode_descends π hs f b hf]
  exact ((isClosed_singleton.preimage hb).isCompact.image hp).isClosed

def Projected (H : Set (X × (I → A))) (F : Finset I) (p : I → A) : Set X :=
  {x | ∃ q, (x,q) ∈ H ∧ ∀ i ∈ F, q i = p i}

theorem projection_mono (H : Set (X × (I → A))) {F G : Finset I} (h : F ⊆ G) (p : I → A) :
    Projected H G p ⊆ Projected H F p := by
  rintro x ⟨q,hq,ha⟩
  exact ⟨q,hq,fun i hi => ha i (h hi)⟩

theorem projection_marks (H : Set (X × (I → A))) {x : X} {p : I → A} (hp : (x,p) ∈ H)
    (F : Finset I) : x ∈ Projected H F p := ⟨p,hp,fun _ _ => rfl⟩

theorem distinct_cylinders_distinct_lifts (F : Finset I) (p : S → I → A)
    (sep : ∀ s t, (∀ i ∈ F, p s i = p t i) → s=t)
    (q : S → I → A) (hq : ∀ s i, i ∈ F → q s i = p s i) : Function.Injective q := by
  intro s t eq
  apply sep s t
  intro i hi
  exact (hq s i hi).symm.trans ((congrFun eq i).trans (hq t i hi))

theorem simultaneous_cylinder_count [Fintype S] (H : Set (X × (I → A))) (x : X)
    (F : Finset I) (p : S → I → A) (atx : ∀ s, x ∈ Projected H F (p s))
    (sep : ∀ s t, (∀ i ∈ F, p s i = p t i) → s=t) :
    Nonempty (S ↪ {q : I → A // (x,q) ∈ H}) := by
  classical
  let q : S → I → A := fun s => Classical.choose (atx s)
  have hq : ∀ s, (x,q s) ∈ H ∧ ∀ i ∈ F, q s i = p s i := fun s => Classical.choose_spec (atx s)
  have inj := distinct_cylinders_distinct_lifts F p sep q (fun s => (hq s).2)
  refine ⟨⟨fun s => ⟨q s,(hq s).1⟩,?_⟩⟩
  intro s t st
  exact inj (congrArg Subtype.val st)

theorem finite_witness_strata_iff [Fintype S] (H : Set (X × (I → A))) (x : X) :
    Nonempty (S ↪ {q : I → A // (x,q) ∈ H}) ↔
    ∃ (F : Finset I) (p : S → I → A), (∀ s, x ∈ Projected H F (p s)) ∧
      ∀ s t, (∀ i ∈ F, p s i = p t i) → s=t := by
  constructor
  · rintro ⟨e⟩
    let p : S → I → A := fun s => (e s).val
    have hi : Function.Injective p := fun s t h => e.injective (Subtype.ext h)
    obtain ⟨F,sep⟩ := finite_separating_menu p hi
    exact ⟨F,p,fun s => projection_marks H (e s).property F,sep⟩
  · rintro ⟨F,p,atx,sep⟩
    exact simultaneous_cylinder_count H x F p atx sep

end ComparisonNames
