import Mathlib

namespace SketchQuotient
universe u v w
open Set

section Cone
variable {I : Type u} {V : Type v} {A : I → Type w}
variable (leg : (i : I) → V → A i)
variable (S : (i : I) → Setoid (A i)) (T : Setoid V)
variable (resp : ∀ i x y, T.r x y → (S i).r (leg i x) (leg i y))

def project (i : I) : Quotient T → Quotient (S i) :=
  Quotient.map (leg i) (fun {a b} h => resp i a b h)

def tuples (z : Quotient T) : (i : I) → Quotient (S i) := fun i => project leg S T resp i z

theorem project_mk (i : I) (x : V) :
    project leg S T resp i (Quotient.mk T x) = Quotient.mk (S i) (leg i x) := rfl

theorem tuples_eq_iff (x y : V) :
    tuples leg S T resp (Quotient.mk T x) = tuples leg S T resp (Quotient.mk T y) ↔
      ∀ i, (S i).r (leg i x) (leg i y) := by
  constructor
  · intro h i
    exact Quotient.exact (congrFun h i)
  · intro h; funext i
    exact Quotient.sound (h i)

theorem injectivity_iff :
    Function.Injective (tuples leg S T resp) ↔
      ∀ x y, (∀ i, (S i).r (leg i x) (leg i y)) → T.r x y := by
  constructor
  · intro h x y hr
    exact Quotient.exact (h ((tuples_eq_iff leg S T resp x y).mpr hr))
  · intro h x y he
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound (h x y ((tuples_eq_iff leg S T resp x y).mp he))

variable (Match : ((i : I) → Quotient (S i)) → Prop)
variable (hm : ∀ x : V, Match (fun i => Quotient.mk (S i) (leg i x)))

def chart (z : Quotient T) : {t // Match t} :=
  ⟨tuples leg S T resp z, by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact hm x⟩

theorem chart_mk (z : V) :
    (chart leg S T resp Match hm (Quotient.mk T z)).val =
      (fun i => Quotient.mk (S i) (leg i z)) := rfl

theorem chart_injective_iff :
    Function.Injective (chart leg S T resp Match hm) ↔
      ∀ x y, (∀ i, (S i).r (leg i x) (leg i y)) → T.r x y := by
  rw [← injectivity_iff leg S T resp]
  constructor
  · intro h x y he
    exact h (Subtype.ext he)
  · intro h x y he
    exact h (congrArg Subtype.val he)

theorem chart_surjective_iff :
    Function.Surjective (chart leg S T resp Match hm) ↔
      ∀ a : (i : I) → A i, Match (fun i => Quotient.mk (S i) (a i)) →
        ∃ z : V, ∀ i, (S i).r (leg i z) (a i) := by
  classical
  constructor
  · intro h a ha
    obtain ⟨q,hq⟩ := h ⟨fun i => Quotient.mk (S i) (a i),ha⟩
    obtain ⟨z,rfl⟩ := Quotient.exists_rep q
    refine ⟨z,?_⟩
    intro i; exact Quotient.exact (congrFun (congrArg Subtype.val hq) i)
  · intro h t
    have reps (i : I) := Quotient.exists_rep (t.val i)
    let a (i : I) := Classical.choose (reps i)
    have he (i : I) : Quotient.mk (S i) (a i) = t.val i := Classical.choose_spec (reps i)
    have hf : (fun i => Quotient.mk (S i) (a i)) = t.val := funext he
    obtain ⟨z,hz⟩ := h a (hf.symm ▸ t.property)
    refine ⟨Quotient.mk T z,Subtype.ext ?_⟩
    funext i
    exact (Quotient.sound (hz i)).trans (he i)

theorem chart_bijective_iff :
    Function.Bijective (chart leg S T resp Match hm) ↔
      (∀ x y, (∀ i, (S i).r (leg i x) (leg i y)) → T.r x y) ∧
      (∀ a : (i : I) → A i, Match (fun i => Quotient.mk (S i) (a i)) →
        ∃ z : V, ∀ i, (S i).r (leg i z) (a i)) := by
  exact and_congr (chart_injective_iff leg S T resp Match hm)
    (chart_surjective_iff leg S T resp Match hm)

theorem injective_old_of_chart {x y : V} (h :
    Function.Injective (chart leg S T resp Match hm))
    (hxy : ∀ i, (S i).r (leg i x) (leg i y)) : T.r x y :=
  (chart_injective_iff leg S T resp Match hm).mp h x y hxy

theorem missing_chart_filler (a : (i : I) → A i)
    (ha : Match (fun i => Quotient.mk (S i) (a i)))
    (hno : ∀ z : V, ¬ ∀ i, (S i).r (leg i z) (a i)) :
    ¬ Function.Surjective (chart leg S T resp Match hm) := by
  intro h
  obtain ⟨z,hz⟩ := (chart_surjective_iff leg S T resp Match hm).mp h a ha
  exact hno z hz

end Cone

section Rules
variable {B : Type u} {Q : Type v}
structure Theory (B : Type u) (Q : Type v) where
  required : Set B
  allowed : Set B
  implication : Set (Finset B × B)
  guard : Q → Finset B
  choices : Q → Set (Finset B)

def Closed (P : Theory B Q) (S : Set B) :=
  ∀ (g : Finset B) (a : B), (g,a) ∈ P.implication → (g : Set B) ⊆ S → a ∈ S

def Legal (P : Theory B Q) (S : Set B) :=
  P.required ⊆ S ∧ S ⊆ P.allowed ∧ Closed P S ∧
  ∀ q : Q, (P.guard q : Set B) ⊆ S →
    ∃ F ∈ P.choices q, (F : Set B) ⊆ S

def Feasible (P : Theory B Q) (R : Set B) :=
  ∃ S, Legal P S ∧ R ⊆ S

def Poss (P : Theory B Q) : Set B := {a | ∃ S, Legal P S ∧ a ∈ S}

theorem legal_subset_possible (P : Theory B Q) {S : Set B} (h : Legal P S) :
    S ⊆ Poss P := fun _ ha => ⟨S,h,ha⟩

theorem required_subset_possible (P : Theory B Q) (h : ∃ S, Legal P S) :
    P.required ⊆ Poss P := by
  obtain ⟨S,hs⟩ := h
  exact hs.1.trans (legal_subset_possible P hs)

theorem possible_subset_allowed (P : Theory B Q) :
    Poss P ⊆ P.allowed := by
  rintro a ⟨S,hS,ha⟩
  exact hS.2.1 ha

theorem directed_legal_union (P : Theory B Q) (c : Set (Set B)) (hn : c.Nonempty)
    (hd : DirectedOn (· ⊆ ·) c) (h : ∀ S ∈ c, Legal P S) :
    Legal P (⋃ S ∈ c, S) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨S,hs⟩ := hn
    exact (h S hs).1.trans (subset_iUnion_of_subset S (subset_iUnion_of_subset hs Subset.rfl))
  · simp only [iUnion_subset_iff]
    exact fun S hS => (h S hS).2.1
  · intro g a hg hsub
    obtain ⟨S,hS,hs⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun t : Set B => t) hn hd hsub
    exact mem_iUnion_of_mem S (mem_iUnion_of_mem hS ((h S hS).2.2.1 g a hg hs))
  · intro q hsub
    obtain ⟨S,hS,hs⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun t : Set B => t) hn hd hsub
    obtain ⟨F,hF,hFS⟩ := (h S hS).2.2.2 q hs
    exact ⟨F,hF,hFS.trans (subset_iUnion_of_subset S (subset_iUnion_of_subset hS Subset.rfl))⟩

theorem possible_eq_union (P : Theory B Q) :
    Poss P = ⋃ S ∈ {S | Legal P S}, S := by
  ext a; simp [Poss]

theorem greatest_iff_possible_legal (P : Theory B Q) :
    (∃ S, Legal P S ∧ ∀ T, Legal P T → T ⊆ S) ↔ Legal P (Poss P) := by
  constructor
  · rintro ⟨S,hS,h⟩
    have he : S = Poss P := by
      apply Subset.antisymm (legal_subset_possible P hS)
      rintro a ⟨T,hT,ha⟩; exact h T hT ha
    rwa [← he]
  · exact fun h => ⟨Poss P,h,fun _ => legal_subset_possible P⟩

theorem greatest_iff_directed (P : Theory B Q) (hn : ∃ S, Legal P S) :
    (∃ S, Legal P S ∧ ∀ T, Legal P T → T ⊆ S) ↔
      DirectedOn (· ⊆ ·) {S | Legal P S} := by
  constructor
  · rintro ⟨S,hS,h⟩ a ha b hb
    exact ⟨S,hS,h a ha,h b hb⟩
  · intro h
    apply (greatest_iff_possible_legal P).mpr
    rw [possible_eq_union]
    exact directed_legal_union P _ hn h (fun _ hS => hS)

theorem no_greatest_pair (P : Theory B Q) (hn : ∃ S, Legal P S) :
    (¬ ∃ S, Legal P S ∧ ∀ T, Legal P T → T ⊆ S) ↔
      ∃ U V, Legal P U ∧ Legal P V ∧ ¬ Feasible P (U ∪ V) := by
  rw [greatest_iff_directed P hn]
  classical
  unfold DirectedOn Feasible
  push_neg
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    refine ⟨a,b,ha,hb,?_⟩
    intro S hS hs
    exact h S hS (subset_union_left.trans hs) (subset_union_right.trans hs)
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨a,ha,b,hb,?_⟩
    intro S hS h1 h2
    exact h S hS (union_subset h1 h2)

theorem exists_maximal (P : Theory B Q) {S : Set B} (hS : Legal P S) :
    ∃ M, S ⊆ M ∧ Maximal (Legal P) M := by
  apply zorn_subset_nonempty {S | Legal P S} _ S hS
  intro c hc hchain hn
  exact ⟨⋃ t ∈ c, t, directed_legal_union P c hn hchain.directedOn (fun _ h => hc h),
    fun t ht => subset_iUnion_of_subset t (subset_iUnion_of_subset ht Subset.rfl)⟩

theorem feasible_mono (P : Theory B Q) {S T : Set B} (h : S ⊆ T) :
    Feasible P T → Feasible P S := by
  rintro ⟨U,hU,hTU⟩; exact ⟨U,hU,h.trans hTU⟩

theorem legal_feasible (P : Theory B Q) {S : Set B} (h : Legal P S) :
    Feasible P S := ⟨S,h,Subset.rfl⟩

theorem feasible_singleton_iff (P : Theory B Q) (a : B) :
    Feasible P {a} ↔ a ∈ Poss P := by
  constructor
  · rintro ⟨S,hS,h⟩; exact ⟨S,hS,h (mem_singleton a)⟩
  · rintro ⟨S,hS,h⟩; exact ⟨S,hS,singleton_subset_iff.mpr h⟩

theorem horn_conflict (P : Theory B Q) (g : Finset B) (a : B)
    (hg : (g,a) ∈ P.implication) (ha : a ∉ Poss P) :
    ¬ Feasible P (g : Set B) := by
  rintro ⟨S,hS,hs⟩
  exact ha ⟨S,hS,hS.2.2.1 g a hg hs⟩

theorem coverage_conflict (P : Theory B Q) (q : Q)
    (h : ∀ F ∈ P.choices q, ¬ (F : Set B) ⊆ Poss P) :
    ¬ Feasible P (P.guard q : Set B) := by
  rintro ⟨S,hS,hs⟩
  obtain ⟨F,hF,hFS⟩ := hS.2.2.2 q hs
  exact h F hF (hFS.trans (legal_subset_possible P hS))

theorem no_greatest_finite_obstruction (P : Theory B Q) (hn : ∃ S, Legal P S)
    (h : ¬ ∃ S, Legal P S ∧ ∀ T, Legal P T → T ⊆ S) :
    ∃ F : Finset B, (∀ a ∈ F, Feasible P {a}) ∧ ¬ Feasible P (F : Set B) := by
  classical
  have he : ¬ Legal P (Poss P) := fun hh => h ((greatest_iff_possible_legal P).mpr hh)
  have hh : ¬ Closed P (Poss P) ∨
      ¬ (∀ q : Q, (P.guard q : Set B) ⊆ Poss P →
        ∃ F ∈ P.choices q, (F : Set B) ⊆ Poss P) := by
    by_contra! h'
    exact he ⟨required_subset_possible P hn,possible_subset_allowed P,h'.1,h'.2⟩
  rcases hh with hclosed | hchoice
  · unfold Closed at hclosed
    push_neg at hclosed
    obtain ⟨g,a,hg,hsub,ha⟩ := hclosed
    exact ⟨g,fun a ha => (feasible_singleton_iff P a).mpr (hsub ha),horn_conflict P g a hg ha⟩
  · push_neg at hchoice
    obtain ⟨q,hsub,hno⟩ := hchoice
    exact ⟨P.guard q,fun a ha => (feasible_singleton_iff P a).mpr (hsub ha),coverage_conflict P q hno⟩

theorem finite_obstruction_no_greatest (P : Theory B Q) (F : Finset B)
    (h : ∀ a ∈ F, Feasible P {a}) (hf : ¬ Feasible P (F : Set B)) :
    ¬ ∃ S, Legal P S ∧ ∀ T, Legal P T → T ⊆ S := by
  intro hg
  apply hf
  obtain ⟨S,hS,he⟩ := hg
  refine ⟨S,hS,?_⟩
  intro a ha
  obtain ⟨T,hT,haT⟩ := h a ha
  exact he T hT (haT (mem_singleton a))

end Rules

section CompactRules
variable {Z : Type u} {J : Type v} {L : Type w}
variable [TopologicalSpace Z] [CompactSpace Z]
variable (K : Set Z) (G : J → Set Z) (W : J → L → Set Z)
def Solution : Set Z :=
  K ∩ ⋂ j, ((G j)ᶜ ∪ ⋃ l, W j l)
def BoundedWitness (F : J → Finset L) : Set Z :=
  K ∩ ⋂ j, ((G j)ᶜ ∪ ⋃ l ∈ F j, W j l)

omit [TopologicalSpace Z] [CompactSpace Z] in
theorem solution_rule {x : Z} (hx : x ∈ Solution K G W) (j : J) (hg : x ∈ G j) :
    ∃ l, x ∈ W j l := by
  rcases Set.mem_iInter.mp hx.2 j with h | h
  · exact False.elim (h hg)
  · exact Set.mem_iUnion.mp h

omit [TopologicalSpace Z] [CompactSpace Z] in
theorem bounded_subset_solution (F : J → Finset L) :
    BoundedWitness K G W F ⊆ Solution K G W := by
  intro x hx
  refine ⟨hx.1,Set.mem_iInter.mpr ?_⟩
  intro j
  rcases Set.mem_iInter.mp hx.2 j with h | h
  · exact Or.inl h
  · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hl'⟩ := Set.mem_iUnion.mp hl
    exact Or.inr (Set.mem_iUnion.mpr ⟨l,hl'⟩)

omit [TopologicalSpace Z] [CompactSpace Z] in
theorem bounded_eq_of_cover (F : J → Finset L)
    (h : ∀ j, Solution K G W ∩ G j ⊆ ⋃ l ∈ F j, W j l) :
    Solution K G W = BoundedWitness K G W F := by
  apply Subset.antisymm _ (bounded_subset_solution K G W F)
  intro x hx
  refine ⟨hx.1,Set.mem_iInter.mpr ?_⟩
  intro j; by_cases hp : x ∈ G j
  · exact Or.inr (h j ⟨hx,hp⟩)
  · exact Or.inl hp

omit [CompactSpace Z] in
theorem closed_bounded (F : J → Finset L) (hK : IsClosed K)
    (hG : ∀ j, IsOpen (G j)) (hW : ∀ j l, IsClosed (W j l)) :
    IsClosed (BoundedWitness K G W F) := by
  apply hK.inter
  apply isClosed_iInter
  intro j
  apply (hG j).isClosed_compl.union
  exact (F j).finite_toSet.isClosed_biUnion (fun a _ => hW j a)

theorem closed_solution_finite_witness (hV : IsClosed (Solution K G W))
    (hG : ∀ j, IsClosed (G j)) (hW : ∀ j l, IsOpen (W j l)) (j : J) :
    ∃ F : Finset L, Solution K G W ∩ G j ⊆ ⋃ l ∈ F, W j l := by
  have hcompact := (hV.inter (hG j)).isCompact
  have hcov : Solution K G W ∩ G j ⊆ ⋃ l, W j l := by
    intro z hz
    obtain ⟨l, hl⟩ := solution_rule K G W hz.1 j hz.2
    exact Set.mem_iUnion.mpr ⟨l,hl⟩
  obtain ⟨F,hF⟩ := hcompact.elim_finite_subcover (W j) (hW j) hcov
  exact ⟨F,hF⟩

omit [CompactSpace Z] in
theorem closed_solution_of_finite_witness
    (hK : IsClosed K) (hG : ∀ j, IsOpen (G j)) (hW : ∀ j l, IsClosed (W j l))
    (h : ∀ j, ∃ F : Finset L, Solution K G W ∩ G j ⊆ ⋃ l ∈ F, W j l) :
    IsClosed (Solution K G W) := by
  choose F hF using h
  rw [bounded_eq_of_cover K G W F hF]
  exact closed_bounded K G W F hK hG hW

theorem closed_solution_iff_uniform_finite
    (hK : IsClosed K) (hG : ∀ j, IsClopen (G j)) (hW : ∀ j l, IsClopen (W j l)) :
    IsClosed (Solution K G W) ↔
      ∀ j, ∃ F : Finset L, Solution K G W ∩ G j ⊆ ⋃ l ∈ F, W j l := by
  exact ⟨fun h => closed_solution_finite_witness K G W h (fun j => (hG j).1)
    (fun j l => (hW j l).2), closed_solution_of_finite_witness K G W hK
    (fun j => (hG j).2) (fun j l => (hW j l).1)⟩

end CompactRules


section SemanticClosure
variable {B : Type u} (M : Set (Set B))
def consequence (S : Set B) : Set B := {a | ∀ T ∈ M, S ⊆ T → a ∈ T}

theorem cons_extensive (S : Set B) : S ⊆ consequence M S := by
  intro a ha T _ hST
  exact hST ha

theorem cons_mono {S T : Set B} (h : S ⊆ T) :
    consequence M S ⊆ consequence M T := by
  intro a ha U hU hTU
  exact ha U hU (h.trans hTU)

theorem cons_below {S T : Set B} (hT : T ∈ M) (hST : S ⊆ T) :
    consequence M S ⊆ T := by
  intro a ha
  exact ha T hT hST

theorem cons_idem (S : Set B) :
    consequence M (consequence M S) = consequence M S := by
  apply Subset.antisymm _ (cons_extensive M _)
  intro a ha T hT hST
  exact ha T hT (cons_below M hT hST)

theorem cons_fix_of_model {S : Set B} (hs : S ∈ M) :
    consequence M S = S :=
  Subset.antisymm (cons_below M hs Subset.rfl) (cons_extensive M S)

theorem cons_as_inter (S : Set B) :
    consequence M S = ⋂₀ {T ∈ M | S ⊆ T} := by
  ext a; change (∀ T ∈ M, S ⊆ T → a ∈ T) ↔ _
  simp

theorem cons_is_model (inter : ∀ C ⊆ M, ⋂₀ C ∈ M) (S : Set B) :
    consequence M S ∈ M := by
  rw [cons_as_inter]
  exact inter _ (fun _ h => h.1)

theorem cons_fix_iff_model (inter : ∀ C ⊆ M, ⋂₀ C ∈ M) (S : Set B) :
    consequence M S = S ↔ S ∈ M := by
  constructor
  · intro h; exact h ▸ cons_is_model M inter S
  · exact cons_fix_of_model M

theorem cons_finite_support (inter : ∀ C ⊆ M, ⋂₀ C ∈ M)
    (direct : ∀ C ⊆ M, C.Nonempty → DirectedOn (· ⊆ ·) C → ⋃₀ C ∈ M)
    {S : Set B} {a : B} (ha : a ∈ consequence M S) :
    ∃ F : Finset B, (F : Set B) ⊆ S ∧ a ∈ consequence M (F : Set B) := by
  classical
  let C : Set (Set B) := {U | ∃ F : Finset B, (F : Set B) ⊆ S ∧
      U = consequence M (F : Set B)}
  have hc : C ⊆ M := by
    rintro U ⟨F,hF,rfl⟩
    exact cons_is_model M inter _
  have hn : C.Nonempty := ⟨consequence M (∅ : Set B),∅,by simp,by simp⟩
  have hd : DirectedOn (· ⊆ ·) C := by
    rintro U ⟨F,hF,rfl⟩ V ⟨H,hH,rfl⟩
    have hFH : (↑(F ∪ H) : Set B) ⊆ S := by
      rw [Finset.coe_union]; exact union_subset hF hH
    refine ⟨consequence M (↑(F ∪ H) : Set B), ⟨F ∪ H,hFH,rfl⟩, ?_,?_⟩
    · apply cons_mono M
      exact_mod_cast Finset.subset_union_left
    · apply cons_mono M
      exact_mod_cast Finset.subset_union_right
  have hS : S ⊆ ⋃₀ C := by
    intro b hb
    refine Set.mem_sUnion.mpr ⟨consequence M {b},⟨{b},by simpa using hb,by simp⟩,
      cons_extensive M {b} (mem_singleton b)⟩
  have h := cons_below M (direct C hc hn hd) hS ha
  obtain ⟨U,⟨F,hF,rfl⟩,haU⟩ := Set.mem_sUnion.mp h
  exact ⟨F,hF,haU⟩

theorem forbidden_finite_support (inter : ∀ C ⊆ M, ⋂₀ C ∈ M)
    (direct : ∀ C ⊆ M, C.Nonempty → DirectedOn (· ⊆ ·) C → ⋃₀ C ∈ M)
    (K S : Set B) (h : ¬ consequence M S ⊆ K) :
    ∃ F : Finset B, (F : Set B) ⊆ S ∧ ¬ consequence M (F : Set B) ⊆ K := by
  classical
  change ¬ (∀ ⦃a : B⦄, a ∈ consequence M S → a ∈ K) at h
  push_neg at h
  obtain ⟨a,ha,hK⟩ := h
  obtain ⟨F,hF,haF⟩ := cons_finite_support M inter direct ha
  exact ⟨F,hF,fun hc => hK (hc haF)⟩

end SemanticClosure

end SketchQuotient