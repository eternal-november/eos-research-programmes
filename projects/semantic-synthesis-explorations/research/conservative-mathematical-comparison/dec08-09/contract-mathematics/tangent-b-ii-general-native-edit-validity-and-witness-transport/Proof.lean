import Mathlib
open Set
namespace TypedEdit
universe u v w
variable {U : Type u}
variable (J : U → Type v) (Q : (u : U) → J u → Set U)
def Lifting (S : Set U) : Prop :=
  ∀ u ∈ S, ∀ q : J u, ∃ v ∈ S, v ∈ Q u q
def Prune (A : Set U) : Set U :=
  {u | u ∈ A ∧ ∀ q : J u, ∃ v ∈ A, v ∈ Q u q}
def Core (A : Set U) : Set U :=
  {u | ∃ S : Set U, S ⊆ A ∧ Lifting J Q S ∧ u ∈ S}
theorem core_subset (A : Set U) : Core J Q A ⊆ A := by
  rintro u ⟨S,hSA,_,hu⟩
  exact hSA hu
theorem core_lifting (A : Set U) : Lifting J Q (Core J Q A) := by
  rintro u ⟨S,hSA,hS,hu⟩ q
  obtain ⟨v,hv,hQ⟩ := hS u hu q
  exact ⟨v,⟨S,hSA,hS,hv⟩,hQ⟩
theorem core_greatest {S A : Set U} (h : S ⊆ A) (hS : Lifting J Q S) :
    S ⊆ Core J Q A := fun _ hu => ⟨S,h,hS,hu⟩
theorem prune_mono {A B : Set U} (h : A ⊆ B) : Prune J Q A ⊆ Prune J Q B := by
  rintro u ⟨hu,hQ⟩
  refine ⟨h hu,?_⟩
  intro q
  obtain ⟨v,hv,hq⟩ := hQ q
  exact ⟨v,h hv,hq⟩
theorem prune_subset (A : Set U) : Prune J Q A ⊆ A := fun _ h => h.1
theorem lift_iff_fixed (S : Set U) : Lifting J Q S ↔ Prune J Q S = S := by
  constructor
  · intro h
    exact Set.Subset.antisymm (prune_subset J Q S) (fun u hu => ⟨hu,h u hu⟩)
  · intro h u hu
    have hh : u ∈ Prune J Q S := by rwa [h]
    exact hh.2
theorem core_fixed (A : Set U) : Prune J Q (Core J Q A) = Core J Q A :=
  (lift_iff_fixed J Q _).mp (core_lifting J Q A)
theorem core_mono {A B : Set U} (h : A ⊆ B) : Core J Q A ⊆ Core J Q B :=
  core_greatest J Q ((core_subset J Q A).trans h) (core_lifting J Q A)
def Round (A : Set U) : ℕ → Set U
  | 0 => A
  | n+1 => Prune J Q (Round A n)
theorem round_decreasing (A : Set U) (n : ℕ) :
    Round J Q A (n+1) ⊆ Round J Q A n := prune_subset J Q _
theorem core_survives (A : Set U) (n : ℕ) : Core J Q A ⊆ Round J Q A n := by
  induction n with
  | zero => exact core_subset J Q A
  | succ n ih =>
    rw [Round,← core_fixed J Q A]
    exact prune_mono J Q ih
theorem fixed_round_is_core (A : Set U) (n : ℕ)
    (hb : Round J Q A n ⊆ A)
    (h : Round J Q A (n+1) = Round J Q A n) :
    Round J Q A n = Core J Q A :=
  Set.Subset.antisymm (core_greatest J Q hb ((lift_iff_fixed J Q _).mpr h))
    (core_survives J Q A n)

variable {V : Type w}
def Edit (E : U → V → Prop) (N : Set V) (S : Set U) : Set V :=
  N ∪ {v | ∃ u ∈ S, E u v}
def GoodPre (E : U → V → Prop) (G : Set V) : Set U :=
  {u | ∃ v ∈ G, E u v}
theorem edit_avoids_iff (E : U → V → Prop) (N G : Set V) (S : Set U) :
    Disjoint (Edit E N S) G ↔ Disjoint N G ∧ S ⊆ (GoodPre E G)ᶜ := by
  constructor
  · intro h
    refine ⟨Set.disjoint_left.mpr (fun v hv hg => Set.disjoint_left.mp h (Or.inl hv) hg),?_⟩
    intro u hu hg
    obtain ⟨v,hv,he⟩ := hg
    exact Set.disjoint_left.mp h (Or.inr ⟨u,hu,he⟩) hv
  · rintro ⟨hN,hS⟩
    apply Set.disjoint_left.mpr
    intro v hv hg
    rcases hv with hv|⟨u,hu,he⟩
    · exact Set.disjoint_left.mp hN hv hg
    · exact hS hu ⟨v,hg,he⟩

theorem uniform_failure_iff (E : U → V → Prop) (N G : Set V) (M : Set U) (a : V) :
    (∃ S : Set U, M ⊆ S ∧ Lifting J Q S ∧ a ∈ Edit E N S ∧ Disjoint (Edit E N S) G) ↔
      Disjoint N G ∧ M ⊆ Core J Q (GoodPre E G)ᶜ ∧
        a ∈ Edit E N (Core J Q (GoodPre E G)ᶜ) := by
  constructor
  · rintro ⟨S,hM,hS,ha,havoid⟩
    obtain ⟨hN,hg⟩ := (edit_avoids_iff E N G S).mp havoid
    have hC := core_greatest J Q hg hS
    refine ⟨hN,hM.trans hC,?_⟩
    rcases ha with ha|⟨u,hu,he⟩
    · exact Or.inl ha
    · exact Or.inr ⟨u,hC hu,he⟩
  · rintro ⟨hN,hM,ha⟩
    let C := Core J Q (GoodPre E G)ᶜ
    exact ⟨C,hM,core_lifting J Q _,ha,(edit_avoids_iff E N G C).mpr ⟨hN,core_subset J Q _⟩⟩

theorem evidence_consistent_iff (M : Set U) :
    (∃ S : Set U, M ⊆ S ∧ Lifting J Q S) ↔ M ⊆ Core J Q Set.univ := by
  constructor
  · rintro ⟨S,hM,hS⟩
    exact hM.trans (core_greatest J Q (Set.subset_univ _) hS)
  · intro h
    exact ⟨_,h,core_lifting J Q _⟩

theorem one_step_transfer (E : U → V → Prop) (N G : Set V)
    (S : Set U) (hS : Lifting J Q S) (u : U) (hu : u ∈ S)
    (q : J u) (h : Q u q ⊆ GoodPre E G) :
    ∃ v ∈ Edit E N S, v ∈ G := by
  obtain ⟨v,hv,hq⟩ := hS u hu q
  obtain ⟨v',hg,he⟩ := h hq
  exact ⟨v',Or.inr ⟨v,hv,he⟩,hg⟩
end TypedEdit


namespace TypedEdit
open Set
universe u v
variable {U : Type u} (J : U → Type v) (Q : (u : U) → J u → Set U)
theorem rounds_antitone (A : Set U) : Antitone (Round J Q A) :=
  antitone_nat_of_succ_le (round_decreasing J Q A)
theorem round_in_A (A : Set U) (n : ℕ) : Round J Q A n ⊆ A :=
  rounds_antitone J Q A (Nat.zero_le n)

theorem omega_equal_core (A : Set U)
    (h : Lifting J Q (⋂ n, Round J Q A n)) :
    (⋂ n, Round J Q A n) = Core J Q A := by
  apply Set.Subset.antisymm
  · exact core_greatest J Q (by simpa only [Round] using Set.iInter_subset (Round J Q A) 0) h
  · intro u hu
    exact Set.mem_iInter.mpr (fun n => core_survives J Q A n hu)

theorem finite_menu_omega (A : Set U) (hfin : ∀ u (q : J u), (Q u q ∩ A).Finite) :
    (⋂ n, Round J Q A n) = Core J Q A := by
  classical
  apply omega_equal_core J Q A
  intro u hu q
  have hhit (n : ℕ) : ∃ v ∈ Round J Q A n, v ∈ Q u q :=
    (Set.mem_iInter.mp hu (n+1)).2 q
  by_contra! H
  have hn (v : U) (hv : v ∈ Q u q ∩ A) : ∃ n, v ∉ Round J Q A n := by
    have hv' := H v
    by_contra! hh
    exact hv' (Set.mem_iInter.mpr hh) hv.1
  let s := (hfin u q).toFinset
  let f : U → ℕ := fun v => if h : v ∈ Q u q ∩ A then Classical.choose (hn v h) else 0
  let n := s.sup f
  obtain ⟨v,hv,hq⟩ := hhit n
  have ha : v ∈ Q u q ∩ A := ⟨hq,round_in_A J Q A n hv⟩
  have hs : v ∈ s := (hfin u q).mem_toFinset.mpr ha
  have hf : f v ≤ n := Finset.le_sup hs
  have hbad : v ∉ Round J Q A (f v) := by
    dsimp [f]; rw [dif_pos ha]
    exact Classical.choose_spec (hn v ha)
  exact hbad (rounds_antitone J Q A hf hv)

section Compact
variable [TopologicalSpace U]
theorem compact_menu_omega (A : Set U) (hA : IsCompact A) (hAc : IsClosed A)
    (hQ : ∀ u (q : J u), IsClosed (Q u q))
    (hP : ∀ B : Set U, IsClosed B → IsClosed (Prune J Q B)) :
    (⋂ n, Round J Q A n) = Core J Q A := by
  apply omega_equal_core J Q A
  intro u hu q
  have hclosed (n : ℕ) : IsClosed (Round J Q A n) := by
    induction n with
    | zero => exact hAc
    | succ n ih => exact hP _ ih
  let T := fun n => Q u q ∩ Round J Q A n
  have hd (n : ℕ) : T (n+1) ⊆ T n := fun v hv => ⟨hv.1,round_decreasing J Q A n hv.2⟩
  have hn (n : ℕ) : (T n).Nonempty := by
    obtain ⟨v,hv,hq⟩ := (Set.mem_iInter.mp hu (n+1)).2 q
    exact ⟨v,hq,hv⟩
  have hc0 : IsCompact (T 0) := by
    change IsCompact (Q u q ∩ A)
    rw [Set.inter_comm]
    exact hA.inter_right (hQ u q)
  have htcl (n : ℕ) : IsClosed (T n) := (hQ u q).inter (hclosed n)
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hd hn hc0 htcl
  have he := Set.mem_iInter.mp hv
  exact ⟨v,Set.mem_iInter.mpr (fun n => (he n).2),(he 0).1⟩

end Compact
end TypedEdit


namespace TypedEdit.Support
open Set
variable {U : Type*} [DecidableEq U]
def Rules (A : ℕ → Finset U) (B : ℕ → Set U) (S : Set U) : Prop :=
  ∀ n, (↑(A n) : Set U) ⊆ S → ∃ b ∈ S, b ∈ B n
def Safe (F : Set (Finset U)) : Set (Finset U) :=
  {s | ∀ t ∈ F, ¬ t ⊆ s}
def Enabled (A : ℕ → Finset U) (s : Finset U) := {n : ℕ // A n ⊆ s}
def Extend (A : ℕ → Finset U) (B : ℕ → Set U) (s : Finset U) (q : Enabled A s) : Set (Finset U) :=
  {t | ∃ b ∈ B q.val, t = insert b s}
def ConfigCore (A : ℕ → Finset U) (B : ℕ → Set U) (F : Set (Finset U)) :=
  Core (Enabled A) (Extend A B) (Safe F)

theorem actual_model_in_core (A : ℕ → Finset U) (B : ℕ → Set U)
    (F : Set (Finset U)) (S : Set U) (hR : Rules A B S)
    (hF : ∀ t ∈ F, ¬ (↑t : Set U) ⊆ S)
    (s : Finset U) (hs : (↑s : Set U) ⊆ S) : s ∈ ConfigCore A B F := by
  let D : Set (Finset U) := {s | (↑s : Set U) ⊆ S}
  have hD : D ⊆ Safe F := by
    intro t ht f hf hft
    apply hF f hf
    exact fun u hu => ht (hft hu)
  have hL : Lifting (Enabled A) (Extend A B) D := by
    intro s hs q
    have hA : (↑(A q.val) : Set U) ⊆ S := fun u hu => hs (q.property hu)
    obtain ⟨b,hb,hB⟩ := hR q.val hA
    refine ⟨insert b s,?_,⟨b,hB,rfl⟩⟩
    intro u hu
    change u ∈ insert b s at hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact hb
    · exact hs h
  exact core_greatest (Enabled A) (Extend A B) hD hL hs

theorem finite_support_eventual (s : ℕ → Finset U) (hm : Monotone s)
    (t : Finset U) (ht : ∀ u ∈ t, ∃ n, u ∈ s n) :
    ∃ n, t ⊆ s n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,Finset.empty_subset _⟩
  | @insert a t ha ih =>
    obtain ⟨n,hn⟩ := ih (fun u hu => ht u (Finset.mem_insert_of_mem hu))
    obtain ⟨m,hm'⟩ := ht a (Finset.mem_insert_self _ _)
    refine ⟨max n m,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · exact hm (le_max_right _ _) hm'
    · exact hm (le_max_left _ _) (hn hu')

theorem core_yields_actual_countable_model (A : ℕ → Finset U) (B : ℕ → Set U)
    (F : Set (Finset U)) (s0 : Finset U)
    (hs0 : s0 ∈ ConfigCore A B F) (schedule : ℕ → ℕ)
    (fair : ∀ q N, ∃ n ≥ N, schedule n=q) :
    ∃ S : Set U, (↑s0 : Set U) ⊆ S ∧ Rules A B S ∧
      ∀ t ∈ F, ¬ (↑t : Set U) ⊆ S := by
  classical
  let C := ConfigCore A B F
  have hL := core_lifting (Enabled A) (Extend A B) (Safe F)
  have hs : ∀ n (s : {s : Finset U // s ∈ C}), ∃ t : {s : Finset U // s ∈ C},
      s.val ⊆ t.val ∧ (A (schedule n) ⊆ s.val → ∃ b ∈ t.val, b ∈ B (schedule n)) := by
    intro n s
    by_cases hA : A (schedule n) ⊆ s.val
    · let q : Enabled A s.val := ⟨schedule n,hA⟩
      obtain ⟨t,ht,⟨b,hb,he⟩⟩ := hL s.val s.property q
      refine ⟨⟨t,ht⟩,?_,?_⟩
      · change s.val ⊆ t
        rw [he]
        exact Finset.subset_insert _ _
      · intro _
        refine ⟨b,?_,hb⟩
        change b ∈ t
        rw [he]
        exact Finset.mem_insert_self _ _
    · exact ⟨s,Finset.Subset.refl _,fun h => False.elim (hA h)⟩
  choose step hsub hsat using hs
  let path : ℕ → {s : Finset U // s ∈ C} :=
    Nat.rec ⟨s0,hs0⟩ (fun n s => step n s)
  let s : ℕ → Finset U := fun n => (path n).val
  have hstep (n : ℕ) : s n ⊆ s (n+1) := hsub n (path n)
  have hmono : Monotone s := monotone_nat_of_le_succ hstep
  have hsat' (n : ℕ) (h : A (schedule n) ⊆ s n) :
      ∃ b ∈ s (n+1), b ∈ B (schedule n) := hsat n (path n) h
  let S : Set U := {u | ∃ n, u ∈ s n}
  refine ⟨S,fun u hu => ⟨0,hu⟩,?_,?_⟩
  · intro q hA
    obtain ⟨n,hn⟩ := finite_support_eventual s hmono (A q) (fun u hu => hA hu)
    obtain ⟨m,hm,hq⟩ := fair q n
    have he : A (schedule m) ⊆ s m := by rw [hq]; exact hn.trans (hmono hm)
    obtain ⟨b,hb,hBQ⟩ := hsat' m he
    exact ⟨b,⟨m+1,hb⟩,by simpa [hq] using hBQ⟩
  · intro t ht hbad
    obtain ⟨n,hn⟩ := finite_support_eventual s hmono t (fun u hu => hbad hu)
    have hsafe : s n ∈ Safe F := core_subset (Enabled A) (Extend A B) _ (path n).property
    exact hsafe t ht hn

theorem countable_core_exact (A : ℕ → Finset U) (B : ℕ → Set U)
    (F : Set (Finset U)) (s0 : Finset U) (schedule : ℕ → ℕ)
    (fair : ∀ q N, ∃ n ≥ N, schedule n=q) :
    s0 ∈ ConfigCore A B F ↔ ∃ S : Set U, (↑s0 : Set U) ⊆ S ∧ Rules A B S ∧
      ∀ t ∈ F, ¬ (↑t : Set U) ⊆ S := by
  constructor
  · intro h
    exact core_yields_actual_countable_model A B F s0 h schedule fair
  · rintro ⟨S,h1,h2,h3⟩
    exact actual_model_in_core A B F S h2 h3 s0 h1

def Produced {V : Type*} (P : V → Set (Finset U)) (S : Set U) : Set V :=
  {v | ∃ t ∈ P v, (↑t : Set U) ⊆ S}
omit [DecidableEq U] in
theorem support_avoidance {V : Type*} (P : V → Set (Finset U)) (S : Set U) (G : Set V) :
    Disjoint (Produced P S) G ↔
      ∀ v ∈ G, ∀ t ∈ P v, ¬ (↑t : Set U) ⊆ S := by
  constructor
  · intro h v hv t ht hs
    exact Set.disjoint_left.mp h ⟨t,ht,hs⟩ hv
  · intro h
    apply Set.disjoint_left.mpr
    rintro v ⟨t,ht,hs⟩ hv
    exact h v hv t ht hs

end TypedEdit.Support


namespace TypedEdit.Support
open Set
variable {U V W : Type*} [DecidableEq U]
def ComposeSupports (P : V → Set (Finset U)) (R : W → Set (Finset V)) (w : W) : Set (Finset U) :=
  {a | ∃ b ∈ R w, ∃ f : V → Finset U, (∀ v ∈ b, f v ∈ P v) ∧ a = b.biUnion f}

theorem actual_support_composition (P : V → Set (Finset U)) (R : W → Set (Finset V)) (S : Set U) :
    Produced R (Produced P S) = Produced (ComposeSupports P R) S := by
  classical
  ext w
  constructor
  · rintro ⟨b,hb,hS⟩
    have hx : ∀ v ∈ b, ∃ a ∈ P v, (↑a : Set U) ⊆ S := fun v hv => hS hv
    choose f hf hfS using hx
    let g : V → Finset U := fun v => if h : v ∈ b then f v h else ∅
    refine ⟨b.biUnion g,⟨b,hb,g,?_,rfl⟩,?_⟩
    · intro v hv
      dsimp [g]; rw [dif_pos hv]
      exact hf v hv
    · intro u hu
      obtain ⟨v,hv,huv⟩ := Finset.mem_biUnion.mp hu
      have he : g v = f v hv := dif_pos hv
      rw [he] at huv
      exact hfS v hv huv
  · rintro ⟨a,⟨b,hb,f,hf,rfl⟩,hS⟩
    refine ⟨b,hb,?_⟩
    intro v hv
    refine ⟨f v,hf v hv,?_⟩
    intro u hu
    exact hS (Finset.mem_biUnion.mpr ⟨v,hv,hu⟩)

theorem joint_supports_not_union_closed :
    ∃ P : Unit → Set (Finset Bool), ∃ S T : Set Bool,
      Disjoint (Produced P S) Set.univ ∧ Disjoint (Produced P T) Set.univ ∧
        ¬ Disjoint (Produced P (S ∪ T)) Set.univ := by
  refine ⟨fun _ => {{true,false}}, {true}, {false}, ?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,hS⟩ _
    have he : t={true,false} := ht
    subst t
    have hh : false ∈ ({true} : Set Bool) := hS (by simp)
    simp at hh
  · apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,hS⟩ _
    have he : t={true,false} := ht
    subst t
    have hh : true ∈ ({false} : Set Bool) := hS (by simp)
    simp at hh
  · intro h
    have hh : () ∈ Produced (fun _ => {{true,false}}) ({true} ∪ {false} : Set Bool) := by
      refine ⟨{true,false},by simp,?_⟩
      intro b _
      cases b <;> simp
    exact Set.disjoint_left.mp h hh (by simp)
end TypedEdit.Support

namespace TypedEdit
open Set
variable {U V W I J K : Type*}
def RelComp (E : U → V → Prop) (F : V → W → Prop) (u : U) (w : W) :=
  ∃ v, E u v ∧ F v w
theorem edit_composition (E : U → V → Prop) (F : V → W → Prop) (B : Set V) (C : Set W) (S : Set U) :
    Edit F C (Edit E B S) = Edit (RelComp E F) (Edit F C B) S := by
  ext w
  constructor
  · rintro (hw|⟨v,hv,hf⟩)
    · exact Or.inl (Or.inl hw)
    rcases hv with hv|⟨u,hu,he⟩
    · exact Or.inl (Or.inr ⟨v,hv,hf⟩)
    · exact Or.inr ⟨u,hu,v,he,hf⟩
  · rintro ((hw|⟨v,hv,hf⟩)|⟨u,hu,v,he,hf⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨v,Or.inl hv,hf⟩
    · exact Or.inr ⟨v,Or.inr ⟨u,hu,he⟩,hf⟩

def Strong (E : U → V → Prop) (Q : U → I → Set U) (Q' : V → J → Set V)
    (R : U → V → I → J → Prop) :=
  ∀ u v i j, E u v → R u v i j → ∀ x ∈ Q u i, ∃ y ∈ Q' v j, E x y
def QueryComp (E : U → V → Prop) (F : V → W → Prop)
    (R : U → V → I → J → Prop) (R' : V → W → J → K → Prop) (u : U) (w : W) (i : I) (k : K) :=
  ∃ v j, E u v ∧ F v w ∧ R u v i j ∧ R' v w j k

theorem strong_transport_composes (E : U → V → Prop) (F : V → W → Prop)
    (Q : U → I → Set U) (Q' : V → J → Set V) (Q'' : W → K → Set W)
    (R : U → V → I → J → Prop) (R' : V → W → J → K → Prop)
    (h : Strong E Q Q' R) (h' : Strong F Q' Q'' R') :
    Strong (RelComp E F) Q Q'' (QueryComp E F R R') := by
  intro u w i k _ hq x hx
  obtain ⟨v,j,he,hf,hr,hr'⟩ := hq
  obtain ⟨y,hy,hey⟩ := h u v i j he hr x hx
  obtain ⟨z,hz,hfz⟩ := h' v w j k hf hr' y hy
  exact ⟨z,hz,y,hey,hfz⟩

theorem strong_imports_actual_reply (E : U → V → Prop)
    (Q : U → I → Set U) (Q' : V → J → Set V) (R : U → V → I → J → Prop)
    (h : Strong E Q Q' R) (u : U) (v : V) (i : I) (j : J)
    (he : E u v) (hr : R u v i j) (hx : (Q u i).Nonempty) :
    ∃ x ∈ Q u i, ∃ y ∈ Q' v j, E x y := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,he'⟩ := h u v i j he hr x hx
  exact ⟨x,hx,y,hy,he'⟩

theorem weak_pair_paths_fail :
    ∃ d0 d1 d2 : Bool → ℕ,
      (∃ b, d0 b ≤ 1 ∧ d1 b ≤ 1) ∧ (∃ b, d1 b ≤ 1 ∧ d2 b ≤ 1) ∧
      ¬ ∃ b, d0 b ≤ 1 ∧ d1 b ≤ 1 ∧ d2 b ≤ 1 := by
  refine ⟨fun b => if b then 1 else 2,fun _ => 1,fun b => if b then 2 else 1,
    ⟨true,by decide,by decide⟩,⟨false,by decide,by decide⟩,?_⟩
  rintro ⟨b,h0,_,h2⟩
  cases b
  · norm_num at h0
  · norm_num at h2

theorem no_equivariant_duplicate_choice :
    ¬∃ s : Unit → Bool, ∀ u, s u = !(s u) := by
  rintro ⟨s,h⟩
  have he := h ()
  cases hs : s () <;> simp [hs] at he

end TypedEdit


namespace TypedEdit
open Set
universe u v w z
variable {U : Type u} {V : Type v}
    (J : U → Type w) (J' : V → Type z)
    (Q : (u : U) → J u → Set U) (Q' : (v : V) → J' v → Set V)
def PairQuery (p : U × V) := J p.1 ⊕ J' p.2
def PairMenu (p : U × V) : PairQuery J J' p → Set (U × V)
  | Sum.inl q => {p' | p'.1 ∈ Q p.1 q}
  | Sum.inr q => {p' | p'.2 ∈ Q' p.2 q}
def PairCore (D : Set (U×V)) :=
  Core (PairQuery J J') (PairMenu J J' Q Q') D

theorem paired_old_projection_lifting (D : Set (U×V)) :
    Lifting J Q (Prod.fst '' PairCore J J' Q Q' D) := by
  rintro u ⟨⟨u,v⟩,hp,rfl⟩ q
  have hL := core_lifting (PairQuery J J') (PairMenu J J' Q Q') D
  obtain ⟨p,hp',hq⟩ := hL (u,v) hp (Sum.inl q)
  exact ⟨p.1,⟨p,hp',rfl⟩,hq⟩

theorem paired_new_projection_lifting (D : Set (U×V)) :
    Lifting J' Q' (Prod.snd '' PairCore J J' Q Q' D) := by
  rintro v ⟨⟨u,v⟩,hp,rfl⟩ q
  have hL := core_lifting (PairQuery J J') (PairMenu J J' Q Q') D
  obtain ⟨p,hp',hq⟩ := hL (u,v) hp (Sum.inr q)
  exact ⟨p.2,⟨p,hp',rfl⟩,hq⟩

theorem paired_coverage_iff (D : Set (U×V)) (M : Set (U×V)) :
    (∃ P : Set (U×V), M ⊆ P ∧ P ⊆ D ∧
      Lifting (PairQuery J J') (PairMenu J J' Q Q') P) ↔
        M ⊆ PairCore J J' Q Q' D := by
  constructor
  · rintro ⟨P,hM,hD,hL⟩
    exact hM.trans (core_greatest (PairQuery J J') (PairMenu J J' Q Q') hD hL)
  · intro h
    exact ⟨_,h,core_subset (PairQuery J J') (PairMenu J J' Q Q') D,
      core_lifting (PairQuery J J') (PairMenu J J' Q Q') D⟩

end TypedEdit

namespace TypedEdit.Metric
open Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Z]
def RightLip (W : Y → Set X) (δ : Y → Y → ℝ) (K : ℝ) :=
  ∀ y z, ∀ x ∈ W y, ∃ u ∈ W z, dist x u ≤ K*δ y z
def RelImage (C : X → Set Z) (W : Y → Set X) (y : Y) : Set Z :=
  {z | ∃ x ∈ W y, z ∈ C x}
def Anchored (C : X → Set Z) (L : ℝ) :=
  ∀ x u, ∀ a ∈ C x, ∃ b ∈ C u, dist a b ≤ L*dist x u
theorem state_anchored_transfer (C : X → Set Z) (W : Y → Set X) (δ : Y → Y → ℝ)
    (K L : ℝ) (hL : 0 ≤ L) (hc : Anchored C L) (hw : RightLip W δ K) :
    RightLip (RelImage C W) δ (L*K) := by
  rintro y z a ⟨x,hx,ha⟩
  obtain ⟨u,hu,hd⟩ := hw y z x hx
  obtain ⟨b,hb,hd'⟩ := hc x u a ha
  refine ⟨b,⟨u,hu,hb⟩,?_⟩
  calc
    _ ≤ L*dist x u := hd'
    _ ≤ L*(K*δ y z) := mul_le_mul_of_nonneg_left hd hL
    _ = (L*K)*δ y z := by ring

def ProbeDist (r : ℝ) (i j : Bool) := if i=j then 0 else r
def Probe (x u : X) (b : Bool) : Set X := if b then {u} else {x}
theorem two_point_probe_old_lift (x u : X) (K : ℝ) (hK : 0 < K) :
    RightLip (Probe x u) (ProbeDist (dist x u/K)) K := by
  intro i j a ha
  have he : K*(dist x u/K) = dist x u := by field_simp
  cases i <;> cases j <;> simp [Probe,ProbeDist] at ha ⊢
  all_goals subst a
  · rfl
  · rw [he]
  · rw [he,dist_comm u x]
  · rfl

theorem all_probe_transfer_necessity (C : X → Set Z) (K L : ℝ) (hK : 0 < K)
    (h : ∀ x u, x≠u → RightLip (RelImage C (Probe x u)) (ProbeDist (dist x u/K)) (L*K)) :
    Anchored C L := by
  intro x u a ha
  by_cases heq : x=u
  · subst u
    exact ⟨a,ha,by simp⟩
  have hA : a ∈ RelImage C (Probe x u) false := ⟨x,by simp [Probe],ha⟩
  obtain ⟨b,⟨u',hu',hb⟩,hd⟩ := h x u heq false true a hA
  have he : u'=u := by simpa [Probe] using hu'
  subst u'
  refine ⟨b,hb,?_⟩
  have heq' : (L*K)*ProbeDist (dist x u/K) false true = L*dist x u := by
    simp only [ProbeDist,Bool.false_eq_true,if_false]
    field_simp
  rw [heq'] at hd
  exact hd

theorem all_probe_transfer_iff (C : X → Set Z) (K L : ℝ) (hK : 0 < K) (hL : 0 ≤ L) :
    (∀ x u, x≠u → RightLip (RelImage C (Probe x u)) (ProbeDist (dist x u/K)) (L*K)) ↔ Anchored C L := by
  constructor
  · exact all_probe_transfer_necessity C K L hK
  · intro h x u _
    exact state_anchored_transfer C (Probe x u) _ K L hL h (two_point_probe_old_lift x u K hK)

end TypedEdit.Metric


namespace TypedEdit.Metric
open Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
def OutputPush (p : Y → Z) (W : Y → Set X) (z : Z) : Set X :=
  {x | ∃ y, p y=z ∧ x ∈ W y}
def CoLift (p : Y → Z) (M : ℝ) :=
  ∀ y z, ∃ y', p y'=z ∧ dist y y' ≤ M*dist (p y) z

theorem output_query_transfer (p : Y → Z) (M K : ℝ) (hK : 0 ≤ K)
    (hp : CoLift p M) (W : Y → Set X) (hw : RightLip W dist K) :
    RightLip (OutputPush p W) dist (K*M) := by
  rintro z z' x ⟨y,hy,hx⟩
  obtain ⟨y',hy',hd⟩ := hp y z'
  obtain ⟨u,hu,hxu⟩ := hw y y' x hx
  refine ⟨u,⟨y',hy',hu⟩,?_⟩
  calc
    _ ≤ K*dist y y' := hxu
    _ ≤ K*(M*dist (p y) z') := mul_le_mul_of_nonneg_left hd hK
    _ = (K*M)*dist z z' := by rw [hy]; ring

theorem diagonal_old_lift : RightLip (fun y : Y => {y}) dist 1 := by
  intro y z x hx
  have he : x=y := hx
  exact ⟨z,rfl,by rw [he,one_mul]⟩

theorem output_correction_necessity (p : Y → Z) (M : ℝ)
    (h : RightLip (OutputPush p (fun y => {y})) dist M) : CoLift p M := by
  intro y z
  obtain ⟨u,⟨y',he,hy⟩,hd⟩ := h (p y) z y ⟨y,rfl,rfl⟩
  have hy' : u=y' := hy
  exact ⟨y',he,by rw [← hy']; exact hd⟩

theorem output_diagonal_iff (p : Y → Z) (M : ℝ) :
    RightLip (OutputPush p (fun y => {y})) dist M ↔ CoLift p M := by
  constructor
  · exact output_correction_necessity p M
  · intro h
    simpa using output_query_transfer p M 1 (by norm_num) h (fun y => {y}) diagonal_old_lift

theorem composed_modulus_bound (a b c r : ℝ) (φ κ χ η : ℝ → ℝ)
    (hφ : a ≤ φ r) (hκ : b ≤ κ a) (hχ : c ≤ χ b+η r)
    (mκ : Monotone κ) (mχ : Monotone χ) :
    c ≤ χ (κ (φ r))+η r :=
  hχ.trans (add_le_add (mχ (hκ.trans (mκ hφ))) le_rfl)

end TypedEdit.Metric

namespace TypedEdit.Block
open Matrix
variable {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
def Pos {a b : Type*} (A : Matrix a b ℝ) := ∀ a b, 0 ≤ A a b
theorem mulVec_mono {a b : Type*} [Fintype b] (A : Matrix a b ℝ) (hA : Pos A)
    (x y : b → ℝ) (h : ∀ b, x b ≤ y b) :
    ∀ a, (A *ᵥ x) a ≤ (A *ᵥ y) a := by
  intro a
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (hA a b))

omit [Fintype l] in
theorem rectangular_transport_bound (K : Matrix i j ℝ) (M : Matrix j k ℝ)
    (L : Matrix l i ℝ) (P : Matrix l k ℝ) (hK : Pos K) (hL : Pos L)
    (r' : k → ℝ) (r : j → ℝ) (d : i → ℝ) (d' : l → ℝ)
    (hr : ∀ j, r j ≤ (M *ᵥ r') j)
    (hd : ∀ i, d i ≤ (K *ᵥ r) i)
    (hd' : ∀ l, d' l ≤ (L *ᵥ d + P *ᵥ r') l) :
    ∀ l, d' l ≤ ((L*K*M+P) *ᵥ r') l := by
  have h1 : ∀ i, d i ≤ (K *ᵥ (M *ᵥ r')) i :=
    fun i => (hd i).trans (mulVec_mono K hK _ _ hr i)
  intro l
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact (hd' l).trans (add_le_add (mulVec_mono L hL _ _ h1 l) le_rfl)

omit [Fintype l] in
theorem edited_linear_relation_exact (K : Matrix i j ℝ) (M : Matrix j k ℝ)
    (L : Matrix l i ℝ) (P : Matrix l k ℝ) (y' : k → ℝ) (x' : l → ℝ) :
    (∃ (x : i → ℝ) (y : j → ℝ), x=K *ᵥ y ∧ y=M *ᵥ y' ∧ x'=L *ᵥ x+P *ᵥ y') ↔
      x'=(L*K*M+P) *ᵥ y' := by
  constructor
  · rintro ⟨x,y,hx,hy,hx'⟩
    rw [hx',hx,hy,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  · intro h
    refine ⟨K *ᵥ (M *ᵥ y'), M *ᵥ y',rfl,rfl,?_⟩
    rw [h,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

end TypedEdit.Block


namespace TypedEdit.Triangle
open Set
inductive Node where
| a | b | c | leaf
deriving DecidableEq, Fintype
def color : Node → Fin 3
| .a => 0
| .b => 1
| .c => 2
| .leaf => 1
def edge : Node → Node → Bool
| .a,.b | .b,.a | .a,.c | .c,.a | .b,.c | .c,.b | .a,.leaf | .leaf,.a => true
| _,_ => false
def d (x y : Node) : ℕ := if x=y then 0 else if edge x y then 1 else 2
def delta (x y : Fin 3) : ℕ := if x=y then 0 else 1
abbrev J (_ : Node) := Fin 3
def Q (x : Node) (j : J x) : Set Node := {y | color y=j ∧ d x y ≤ delta (color x) j}
instance (x y : Node) (j : J x) : Decidable (y∈Q x j) :=
  inferInstanceAs (Decidable (color y=j ∧ d x y ≤ delta (color x) j))

theorem actual_d_zero (x y : Node) : d x y=0 ↔ x=y := by
  cases x <;> cases y <;> decide
theorem actual_d_symmetric (x y : Node) : d x y=d y x := by
  cases x <;> cases y <;> decide
theorem actual_d_triangle (x y z : Node) : d x z ≤ d x y+d y z := by
  cases x <;> cases y <;> cases z <;> decide
theorem leaf_is_bad_candidate :
    Node.leaf ∈ Q Node.a 1 ∧ Q Node.leaf 2=∅ := by
  constructor
  · decide
  · ext n
    cases n <;> simp only [Set.mem_empty_iff_false] <;> decide
theorem no_leaf_in_lifting (S : Set Node) (h : Lifting J Q S) : Node.leaf ∉ S := by
  intro hl
  obtain ⟨v,hv,hq⟩ := h _ hl 2
  rw [leaf_is_bad_candidate.2] at hq
  exact hq
theorem actual_triangle_lifting : Lifting J Q ({Node.a,Node.b,Node.c} : Set Node) := by
  intro u hu q
  cases u <;> fin_cases q
  all_goals first | exact ⟨Node.a,by simp,by decide⟩ | exact ⟨Node.b,by simp,by decide⟩ | exact ⟨Node.c,by simp,by decide⟩ | simp at hu
theorem triangle_forces_good (S : Set Node) (h : Lifting J Q S) (ha : Node.a∈S) :
    Node.b∈S := by
  obtain ⟨v,hv,hq⟩ := h _ ha 1
  have hbad : Node.leaf∉S := no_leaf_in_lifting S h
  cases v
  · have hn : Node.a ∉ Q Node.a 1 := by decide
    exact False.elim (hn hq)
  · exact hv
  · have hn : Node.c ∉ Q Node.a 1 := by decide
    exact False.elim (hn hq)
  · exact False.elim (hbad hv)

theorem core_triangle_exact : Core J Q Set.univ={Node.a,Node.b,Node.c} := by
  apply Set.Subset.antisymm
  · intro u hu
    have hn : Node.leaf ∉ Core J Q Set.univ := no_leaf_in_lifting _ (core_lifting J Q _)
    cases u <;> simp_all
  · exact core_greatest J Q (Set.subset_univ _) actual_triangle_lifting

end TypedEdit.Triangle
