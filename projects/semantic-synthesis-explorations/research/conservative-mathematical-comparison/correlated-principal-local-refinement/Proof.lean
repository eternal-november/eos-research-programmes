import Mathlib

namespace LocalRefinement
universe u v w
open Set

section Hypergraph
variable {A : Type u}
def Safe (H : Set (Set A)) (S : Set A) : Prop := ∀ e ∈ H, ¬ e ⊆ S
def Hits (H : Set (Set A)) (T : Set A) : Prop := ∀ e ∈ H, (e ∩ T).Nonempty
def MinHits (H : Set (Set A)) (T : Set A) : Prop :=
  Hits H T ∧ ∀ U, Hits H U → U ⊆ T → T ⊆ U
def MaxSafe (H : Set (Set A)) (S : Set A) : Prop :=
  Safe H S ∧ ∀ U, Safe H U → S ⊆ U → U ⊆ S

theorem safe_downward {H : Set (Set A)} {S T : Set A}
    (h : Safe H T) (hs : S ⊆ T) : Safe H S := by
  intro e he hsub
  exact h e he (hsub.trans hs)

theorem safe_hits_compl (H : Set (Set A)) (S : Set A) :
    Safe H S ↔ Hits H Sᶜ := by
  classical
  constructor
  · intro h e he
    by_contra hn
    apply h e he
    intro a ha
    by_contra hnot
    exact hn ⟨a,ha,hnot⟩
  · intro h e he hsub
    obtain ⟨a,ha,hn⟩ := h e he
    exact hn (hsub ha)

theorem max_safe_iff_min_hits (H : Set (Set A)) (S : Set A) :
    MaxSafe H S ↔ MinHits H Sᶜ := by
  classical
  constructor
  · rintro ⟨hS,h⟩
    refine ⟨(safe_hits_compl H S).mp hS,?_⟩
    intro U hU hu
    have hh : Safe H Uᶜ := (safe_hits_compl H Uᶜ).mpr (by simpa using hU)
    have hs : S ⊆ Uᶜ := by simpa using compl_subset_compl.mpr hu
    exact (by simpa using compl_subset_compl.mpr (h Uᶜ hh hs))
  · rintro ⟨hS,h⟩
    refine ⟨(safe_hits_compl H S).mpr hS,?_⟩
    intro U hU hu
    have hh := h Uᶜ ((safe_hits_compl H U).mp hU) (compl_subset_compl.mpr hu)
    exact compl_subset_compl.mp hh

theorem min_hits_private_edges (H : Set (Set A)) (T : Set A) (hT : Hits H T) :
    MinHits H T ↔ ∀ a ∈ T, ∃ e ∈ H, e ∩ T = {a} := by
  classical
  constructor
  · rintro ⟨_,h⟩ a ha
    have hnot : ¬ Hits H (T \ {a}) := by
      intro hh
      exact (h (T \ {a}) hh diff_subset ha).2 (mem_singleton a)
    unfold Hits at hnot
    push_neg at hnot
    obtain ⟨e,he,hn⟩ := hnot
    refine ⟨e,he,?_⟩
    have h1 : e ∩ T ⊆ {a} := by
      intro z hz
      by_contra hne
      have hz' : z ∈ e ∩ (T \ {a}) := ⟨hz.1,hz.2,hne⟩
      rw [hn] at hz'
      exact hz'
    obtain ⟨z,hz⟩ := hT e he
    have hza := h1 hz
    exact Subset.antisymm h1 (by simpa [Set.mem_singleton_iff.mp hza] using singleton_subset_iff.mpr hz)
  · intro h
    refine ⟨hT,?_⟩
    intro U hU hu a ha
    obtain ⟨e,he,heq⟩ := h a ha
    obtain ⟨x,hxe,hxU⟩ := hU e he
    have hx : x ∈ e ∩ T := ⟨hxe,hu hxU⟩
    rw [heq,mem_singleton_iff] at hx
    simpa [hx] using hxU

def FiniteSupport (H : Set (Set A)) : Prop :=
  ∀ S, ¬ Safe H S → ∃ F : Finset A, (F : Set A) ⊆ S ∧ ¬ Safe H (F : Set A)

theorem finite_support_iff_finite_edges_below (H : Set (Set A)) :
    FiniteSupport H ↔ ∀ e ∈ H, ∃ f ∈ H, f.Finite ∧ f ⊆ e := by
  classical
  constructor
  · intro h e he
    obtain ⟨F,hF,hn⟩ := h e (fun g => g e he Subset.rfl)
    unfold Safe at hn
    push_neg at hn
    obtain ⟨f,hf,hsub⟩ := hn
    exact ⟨f,hf,F.finite_toSet.subset hsub,hsub.trans hF⟩
  · intro h S hn
    unfold Safe at hn
    push_neg at hn
    obtain ⟨e,he,hsub⟩ := hn
    obtain ⟨f,hf,hfin,hfe⟩ := h e he
    exact ⟨hfin.toFinset,by simpa using hfe.trans hsub,
      fun hs => hs f hf (by simp)⟩

theorem finite_support_directed_union (H : Set (Set A))
    (hF : FiniteSupport H) (C : Set (Set A)) (hn : C.Nonempty)
    (hd : DirectedOn (· ⊆ ·) C) (h : ∀ S ∈ C, Safe H S) :
    Safe H (⋃ S ∈ C, S) := by
  classical
  by_contra he
  obtain ⟨F,hsub,hbad⟩ := hF _ he
  obtain ⟨S,hS,hFS⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun t : Set A => t) hn hd hsub
  exact hbad (safe_downward (h S hS) hFS)

theorem finite_support_maximal_extension (H : Set (Set A))
    (hF : FiniteSupport H) {S : Set A} (hs : Safe H S) :
    ∃ T, S ⊆ T ∧ MaxSafe H T := by
  obtain ⟨T,hST,hT⟩ := zorn_subset_nonempty {S | Safe H S}
    (fun c hc hch hn => ⟨⋃ S ∈ c, S,
      finite_support_directed_union H hF c hn hch.directedOn (fun _ hS => hc hS),
      fun U hU => subset_iUnion_of_subset U (subset_iUnion_of_subset hU Subset.rfl)⟩) S hs
  exact ⟨T,hST,hT.prop,fun _ hU hTU => hT.2 hU hTU⟩

end Hypergraph

section Closure
variable {A : Type u}
structure Cl (A : Type u) where
  run : Set A → Set A
  ext : ∀ S, S ⊆ run S
  mono : Monotone run
  idem : ∀ S, run (run S) = run S

def Feasible (C : Cl A) (H : Set (Set A)) (S : Set A) : Prop := Safe H (C.run S)
def Legal (C : Cl A) (H : Set (Set A)) (S : Set A) : Prop :=
  C.run S = S ∧ Safe H S

theorem feasible_iff_legal_extension (C : Cl A) (H : Set (Set A)) (S : Set A) :
    Feasible C H S ↔ ∃ T, Legal C H T ∧ S ⊆ T := by
  constructor
  · intro h
    exact ⟨C.run S,⟨C.idem S,h⟩,C.ext S⟩
  · rintro ⟨T,⟨hT,hs⟩,hST⟩
    have hh := C.mono hST
    rw [hT] at hh
    exact safe_downward hs hh

theorem feasible_downward (C : Cl A) (H : Set (Set A)) {S T : Set A}
    (hT : Feasible C H T) (hST : S ⊆ T) : Feasible C H S :=
  safe_downward hT (C.mono hST)

theorem feasible_closed (C : Cl A) (H : Set (Set A)) {S : Set A}
    (h : Feasible C H S) : Feasible C H (C.run S) := by
  unfold Feasible at *
  simpa only [C.idem] using h

def Possible (C : Cl A) (H : Set (Set A)) : Set A :=
  {a | Feasible C H {a}}

theorem legal_in_possible (C : Cl A) (H : Set (Set A)) {T : Set A}
    (hT : Legal C H T) : T ⊆ Possible C H := by
  intro a ha
  exact (feasible_iff_legal_extension C H {a}).mpr ⟨T,hT,singleton_subset_iff.mpr ha⟩

theorem possible_fixed_if_feasible (C : Cl A) (H : Set (Set A))
    (h : Feasible C H (Possible C H)) : Legal C H (Possible C H) := by
  have hl : Legal C H (C.run (Possible C H)) := ⟨C.idem _,h⟩
  exact ⟨Subset.antisymm (legal_in_possible C H hl) (C.ext _),safe_downward h (C.ext _)⟩

theorem greatest_iff_possible_feasible (C : Cl A) (H : Set (Set A)) :
    (∃ S, Legal C H S ∧ ∀ T, Legal C H T → T ⊆ S) ↔
      Feasible C H (Possible C H) := by
  constructor
  · rintro ⟨S,hS,h⟩
    apply (feasible_iff_legal_extension C H _).mpr
    refine ⟨S,hS,?_⟩
    intro a ha
    obtain ⟨T,hT,hsub⟩ := (feasible_iff_legal_extension C H {a}).mp ha
    exact h T hT (hsub (mem_singleton a))
  · intro h
    exact ⟨Possible C H,possible_fixed_if_feasible C H h,fun _ => legal_in_possible C H⟩

theorem singleton_possible_iff (C : Cl A) (H : Set (Set A)) (a : A)
    (h : C.run {a} = {a}) :
    a ∈ Possible C H ↔ {a} ∉ H ∧ ∅ ∉ H := by
  constructor
  · intro hh
    change Safe H (C.run {a}) at hh
    rw [h] at hh
    exact ⟨fun ha => hh _ ha Subset.rfl,fun he => hh _ he (empty_subset _)⟩
  · rintro ⟨ha,he⟩
    change Safe H (C.run {a})
    rw [h]
    intro e he' hsub
    by_cases ht : e.Nonempty
    · obtain ⟨b,hb⟩ := ht
      have hb' : b = a := mem_singleton_iff.mp (hsub hb)
      have eq : e = {a} := Subset.antisymm hsub (singleton_subset_iff.mpr (hb' ▸ hb))
      exact ha (eq ▸ he')
    · exact he ((Set.not_nonempty_iff_eq_empty.mp ht) ▸ he')

theorem feasible_maximal_is_legal (C : Cl A) (H : Set (Set A)) {S : Set A}
    (hS : Feasible C H S) (hm : ∀ T, Feasible C H T → S ⊆ T → T ⊆ S) :
    Legal C H S := by
  exact ⟨Subset.antisymm (hm _ (feasible_closed C H hS) (C.ext S)) (C.ext S),
    safe_downward hS (C.ext S)⟩

end Closure

section Probes
variable {A : Type u} {Q : Type v}
variable (Δ : A → Set Q)
def Ban (S : Set A) : Set Q := ⋃ a ∈ S, Δ a
def Keep (S : Set A) : Set Q := (Ban Δ S)ᶜ
def Merges (J : Set Q) : Set A := {a | Disjoint (Δ a) J}

theorem merges_keep_galois (S : Set A) (J : Set Q) :
    S ⊆ Merges Δ J ↔ J ⊆ Keep Δ S := by
  constructor
  · intro h q hq hbad
    obtain ⟨a,ha,hqa⟩ := mem_iUnion₂.mp hbad
    exact (Set.disjoint_left.mp (h ha)) hqa hq
  · intro h a ha
    apply Set.disjoint_left.mpr
    intro q hqa hq
    exact h hq (mem_iUnion₂.mpr ⟨a,ha,hqa⟩)

def QClosure (S : Set A) : Set A := Merges Δ (Keep Δ S)

theorem qcl_ext (S : Set A) : S ⊆ QClosure Δ S :=
  (merges_keep_galois Δ S _).mpr Subset.rfl

theorem keep_antitone : Antitone (Keep Δ) := by
  intro S T h q hq hbad
  obtain ⟨a,ha,hqa⟩ := mem_iUnion₂.mp hbad
  exact hq (mem_iUnion₂.mpr ⟨a,h ha,hqa⟩)

theorem merges_antitone : Antitone (Merges Δ) := by
  intro J L h a ha
  exact ha.mono_right h

theorem qcl_mono : Monotone (QClosure Δ) := fun _ _ h =>
  merges_antitone Δ (keep_antitone Δ h)

theorem keep_merges_ext (J : Set Q) : J ⊆ Keep Δ (Merges Δ J) :=
  (merges_keep_galois Δ _ J).mp Subset.rfl

theorem qcl_idem (S : Set A) : QClosure Δ (QClosure Δ S) = QClosure Δ S := by
  apply Subset.antisymm _ (qcl_ext Δ _)
  exact merges_antitone Δ (keep_merges_ext Δ (Keep Δ S))

def queryClosure : Cl A where
  run := QClosure Δ
  ext := qcl_ext Δ
  mono := qcl_mono Δ
  idem := qcl_idem Δ

theorem merges_fixed (J : Set Q) : QClosure Δ (Merges Δ J) = Merges Δ J := by
  exact Subset.antisymm (merges_antitone Δ (keep_merges_ext Δ J)) (qcl_ext Δ _)

theorem fixed_iff_realized (S : Set A) :
    QClosure Δ S = S ↔ ∃ J : Set Q, Merges Δ J = S := by
  constructor
  · intro h; exact ⟨Keep Δ S,h⟩
  · rintro ⟨J,rfl⟩; exact merges_fixed Δ J

theorem qcl_pair_iff (S : Set A) (a : A) :
    a ∈ QClosure Δ S ↔ Δ a ⊆ Ban Δ S := by
  classical
  change Disjoint (Δ a) ((Ban Δ S)ᶜ) ↔ _
  simp [disjoint_compl_right_iff_subset]

def QueryGood (H : Set (Set A)) (J : Set Q) : Prop := Safe H (Merges Δ J)

theorem query_good_iff_hits (H : Set (Set A)) (J : Set Q) :
    QueryGood Δ H J ↔ Hits (Ban Δ '' H) J := by
  classical
  constructor
  · intro h B hB
    obtain ⟨e,he,rfl⟩ := hB
    by_contra hn
    apply h e he
    intro a ha
    apply Set.disjoint_left.mpr
    intro q hqa hq
    exact hn ⟨q,mem_iUnion₂.mpr ⟨a,ha,hqa⟩,hq⟩
  · intro h e he hsub
    obtain ⟨q,hqe,hqj⟩ := h _ ⟨e,he,rfl⟩
    obtain ⟨a,ha,hqa⟩ := mem_iUnion₂.mp hqe
    exact (Set.disjoint_left.mp (hsub ha)) hqa hqj

theorem query_admit_iff_coverage (H : Set (Set A)) (S : Set A) :
    (∃ J, QueryGood Δ H J ∧ S ⊆ Merges Δ J) ↔
      ∀ e ∈ H, ¬ Ban Δ e ⊆ Ban Δ S := by
  classical
  have heq : (∀ e ∈ H, ¬ Ban Δ e ⊆ Ban Δ S) ↔ Safe H (QClosure Δ S) := by
    constructor
    · intro h e he heS
      apply h e he
      intro q hq
      obtain ⟨a,ha,hqa⟩ := mem_iUnion₂.mp hq
      exact (qcl_pair_iff Δ S a).mp (heS ha) hqa
    · intro h e he heS
      apply h e he
      intro a ha
      apply (qcl_pair_iff Δ S a).mpr
      intro q hq
      exact heS (mem_iUnion₂.mpr ⟨a,ha,hq⟩)
  rw [heq]
  constructor
  · rintro ⟨J,hJ,hSJ⟩
    exact safe_downward hJ (merges_antitone Δ ((merges_keep_galois Δ S J).mp hSJ))
  · intro h
    exact ⟨Keep Δ S,h,qcl_ext Δ S⟩

theorem singleton_query_possible (H : Set (Set A)) (a : A) :
    a ∈ Possible (queryClosure Δ) H ↔
      ∀ e ∈ H, ¬ Ban Δ e ⊆ Δ a := by
  have h := query_admit_iff_coverage Δ H {a}
  have hc : (∃ J, QueryGood Δ H J ∧ {a} ⊆ Merges Δ J) ↔
      Feasible (queryClosure Δ) H {a} := by
    constructor
    · rintro ⟨J,hJ,hsub⟩
      exact safe_downward hJ (merges_antitone Δ ((merges_keep_galois Δ _ _).mp hsub))
    · intro hh
      exact ⟨Keep Δ {a},hh,qcl_ext Δ _⟩
  change Feasible (queryClosure Δ) H {a} ↔ _
  rw [← hc,h]
  simp [Ban]

theorem unavoidable_query (H : Set (Set A)) (q : Q) :
    q ∈ Keep Δ (Possible (queryClosure Δ) H) ↔
      ∀ a : A, q ∈ Δ a → ∃ e ∈ H, Ban Δ e ⊆ Δ a := by
  classical
  constructor
  · intro h a ha
    have hn : a ∉ Possible (queryClosure Δ) H := fun hp =>
      h (mem_iUnion₂.mpr ⟨a,hp,ha⟩)
    rw [singleton_query_possible] at hn
    push_neg at hn
    exact hn
  · intro h hq
    obtain ⟨a,ha,hqa⟩ := mem_iUnion₂.mp hq
    obtain ⟨e,he,hsub⟩ := h a hqa
    exact ((singleton_query_possible Δ H a).mp ha e he) hsub

end Probes

section Reach
variable {A : Type u} {X : Type v}
variable (G : A → X → X → Prop)

inductive Reach (S : Set A) : X → X → Prop
  | refl (x) : Reach S x x
  | edge {a : A} {x y} : a ∈ S → G a x y → Reach S x y
  | symm {x y} : Reach S x y → Reach S y x
  | trans {x y z} : Reach S x y → Reach S y z → Reach S x z

def Respects {Y : Type w} (S : Set A) (f : X → Y) : Prop :=
  ∀ a ∈ S, ∀ x y, G a x y → f x = f y

theorem respects_reach {Y : Type w} {S : Set A} {f : X → Y}
    (h : Respects G S f) {x y : X} (r : Reach G S x y) : f x = f y := by
  induction r with
  | refl _ => rfl
  | edge ha hxy => exact h _ ha _ _ hxy
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem reach_characteristic_respects (S : Set A) (x : X) :
    Respects G S (fun y => Reach G S x y) := by
  intro a ha u v huv
  apply propext
  exact ⟨fun h => Reach.trans h (Reach.edge ha huv),
    fun h => Reach.trans h (Reach.symm (Reach.edge ha huv))⟩

theorem reach_iff_every_binary_readout (S : Set A) (x y : X) :
    Reach G S x y ↔ ∀ f : X → Prop, Respects G S f → f x = f y := by
  constructor
  · intro h f hf; exact respects_reach G hf h
  · intro h
    rw [← h _ (reach_characteristic_respects G S x)]
    exact Reach.refl x

theorem triangle_graph_condition (a b c : A) :
    (∀ x y, G c x y → Reach G {a,b} x y) ↔
      ∀ f : X → Prop, Respects G {a,b} f → Respects G {c} f := by
  constructor
  · intro h f hf d hd x y hxy
    have he : d = c := mem_singleton_iff.mp hd
    subst d
    exact respects_reach G hf (h x y hxy)
  · intro h x y hxy
    apply (reach_iff_every_binary_readout G {a,b} x y).mpr
    intro f hf
    exact h f hf c (mem_singleton c) x y hxy

end Reach

section AtomicPrincipal
variable {A : Type u}
def Forbidden (H : Set (Set A)) : Set A := {a | {a} ∈ H}
def IndividuallySafe (H : Set (Set A)) : Set A := (Forbidden H)ᶜ

theorem possible_unrestricted (C : Cl A) (H : Set (Set A))
    (h : ∀ a, C.run {a} = {a}) (he : ∅ ∉ H) :
    Possible C H = IndividuallySafe H := by
  ext a
  rw [singleton_possible_iff C H a (h a)]
  simp [IndividuallySafe,Forbidden,he]

theorem safe_individual_iff (H : Set (Set A)) :
    Safe H (IndividuallySafe H) ↔ ∀ e ∈ H, (e ∩ Forbidden H).Nonempty := by
  simpa [IndividuallySafe] using safe_hits_compl H (IndividuallySafe H)

theorem unrestricted_principal_test (C : Cl A) (H : Set (Set A))
    (h : ∀ a, C.run {a} = {a}) (he : ∅ ∉ H) :
    (∃ S, Legal C H S ∧ ∀ T, Legal C H T → T ⊆ S) ↔
    C.run (IndividuallySafe H) = IndividuallySafe H ∧
      ∀ e ∈ H, (e ∩ Forbidden H).Nonempty := by
  constructor
  · intro hh
    have hf := (greatest_iff_possible_feasible C H).mp hh
    have hl := possible_fixed_if_feasible C H hf
    rw [possible_unrestricted C H h he] at hl
    exact ⟨hl.1,(safe_individual_iff H).mp hl.2⟩
  · rintro ⟨hc,hh⟩
    have hl : Legal C H (IndividuallySafe H) := ⟨hc,(safe_individual_iff H).mpr hh⟩
    refine ⟨_,hl,?_⟩
    intro T hT
    rw [← possible_unrestricted C H h he]
    exact legal_in_possible C H hT

end AtomicPrincipal

section SupportLaw
variable {A : Type u} {X : Type v}
variable (G : A → X → X → Prop)
variable (base : X → X → Prop) (supp : X → X → Set A)

theorem support_graph_iff_binary_conflict :
    (∀ x y, base x y → Reach G (supp x y) x y) ↔
    ∀ (f : X → Prop) x y, base x y → f x ≠ f y →
      ∃ a ∈ supp x y, ∃ p q, G a p q ∧ f p ≠ f q := by
  classical
  constructor
  · intro h f x y hb hn
    by_contra he
    push_neg at he
    exact hn (respects_reach G he (h x y hb))
  · intro h x y hb
    apply (reach_iff_every_binary_readout G (supp x y) x y).mpr
    intro f hf
    by_contra hn
    obtain ⟨a,ha,p,q,hpq,hnot⟩ := h f x y hb hn
    exact hnot (hf a ha p q hpq)

theorem reach_empty_diag {x y : X} (h : Reach G (∅ : Set A) x y) : x = y := by
  induction h with
  | refl x => rfl
  | edge h _ => exact False.elim h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem support_empty_injective (h : ∀ x y, base x y → Reach G (supp x y) x y)
    {x y : X} (hb : base x y) (hs : supp x y = ∅) : x = y := by
  have hr := h x y hb
  rw [hs] at hr
  exact reach_empty_diag G hr

end SupportLaw

end LocalRefinement