import Mathlib

namespace RecursiveProfileCore
open Classical
open Set
noncomputable section

section Exact
variable {A B C D G : Type*}

def ExactMap (X : Set A) (Y : Set B) (f : A → B) : Prop :=
  MapsTo f X Y ∧ InjOn f X ∧ SurjOn f X Y

theorem exact_unique (X : Set A) (Y : Set B) (f : A → B) :
    ExactMap X Y f ↔ MapsTo f X Y ∧
      ∀ y ∈ Y, ∃! x, x ∈ X ∧ f x = y := by
  constructor
  · rintro ⟨hm, hi, hs⟩
    refine ⟨hm, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hs hy
    exact ⟨x, ⟨hx,hxy⟩, fun z hz => hi hz.1 hx (hz.2.trans hxy.symm)⟩
  · rintro ⟨hm, hu⟩
    refine ⟨hm, ?_, ?_⟩
    · intro x hx z hz he
      obtain ⟨w, _, hw⟩ := hu (f z) (hm hz)
      exact (hw x ⟨hx,he⟩).trans (hw z ⟨hz,rfl⟩).symm
    · intro y hy
      obtain ⟨x,hx,_⟩ := hu y hy
      exact ⟨x,hx.1,hx.2⟩

theorem exact_identity (X : Set A) : ExactMap X X id :=
  ⟨fun _ h => h,fun _ _ _ _ h => h,fun x hx => ⟨x,hx,rfl⟩⟩

theorem exact_comp (X : Set A) (Y : Set B) (Z : Set C)
    (f : A → B) (g : B → C) (hf : ExactMap X Y f) (hg : ExactMap Y Z g) :
    ExactMap X Z (g ∘ f) := by
  refine ⟨fun x hx => hg.1 (hf.1 hx), ?_, ?_⟩
  · intro x hx y hy he
    exact hf.2.1 hx hy (hg.2.1 (hf.1 hx) (hf.1 hy) he)
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := hg.2.2 hc
    obtain ⟨a,ha,hab⟩ := hf.2.2 hb
    exact ⟨a,ha,by change g (f a)=c; rw [hab,hbc]⟩

theorem exact_nonempty (X : Set A) (Y : Set B) (f : A → B)
    (h : ExactMap X Y f) : X.Nonempty ↔ Y.Nonempty := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨f a,h.1 ha⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha,_⟩ := h.2.2 hb
    exact ⟨a,ha⟩

theorem exact_injective (X : Set A) (Y : Set B) (f : A → B)
    (h : ExactMap X Y f) {x z : A} (hx : x∈X) (hz : z∈X) :
    f x=f z ↔ x=z :=
  ⟨h.2.1 hx hz,fun h => congrArg f h⟩

theorem exact_image (X : Set A) (Y : Set B) (f : A → B) :
    ExactMap X Y f ↔ f '' X = Y ∧ InjOn f X := by
  unfold ExactMap
  constructor
  · rintro ⟨hm,hi,hs⟩
    refine ⟨Subset.antisymm ?_ hs,hi⟩
    intro y hy
    obtain ⟨x,hx,he⟩ := hy
    rw [←he]
    exact hm hx
  · rintro ⟨he,hi⟩
    exact ⟨fun x hx => he ▸ mem_image_of_mem f hx,hi,by rw [←he]; exact fun _ h => h⟩

def exactEquiv (X : Set A) (Y : Set B) (f : A → B) (h : ExactMap X Y f) :
    X ≃ Y := Equiv.ofBijective (fun x => ⟨f x,h.1 x.property⟩)
  ⟨by intro x y he; exact Subtype.ext (h.2.1 x.property y.property (congrArg Subtype.val he)),
   by intro y; obtain ⟨x,hx,he⟩ := h.2.2 y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

theorem exact_fibre (X : Set A) (Y : Set B) (E : Set C) (F : Set D)
    (f : A → B) (g : C → D) (π : C → A) (σ : D → B)
    (hf : ExactMap X Y f) (hg : ExactMap E F g)
    (hπ : MapsTo π E X) (hσ : MapsTo σ F Y)
    (hc : ∀ e∈E, σ (g e)=f (π e)) (x : A) (hx : x∈X) :
    ExactMap {e∈E | π e=x} {e∈F | σ e=f x} g := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact ⟨hg.1 he.1, (hc e he.1).trans (congrArg f he.2)⟩
  · intro e he z hz heq
    exact hg.2.1 he.1 hz.1 heq
  · intro z hz
    obtain ⟨e,he,hez⟩ := hg.2.2 hz.1
    refine ⟨e,⟨he,?_⟩,hez⟩
    apply hf.2.1 (hπ he) hx
    rw [←hc e he,hez]
    exact hz.2

theorem exact_grade_image (X : Set A) (Y : Set B) (f : A → B)
    (u : A → G) (v : B → G) (hf : ExactMap X Y f)
    (hgrade : ∀ x∈X, v (f x)=u x) : u '' X=v '' Y := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨f x,hf.1 hx,hgrade x hx⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hf.2.2 hy
    exact ⟨x,hx,(hgrade x hx).symm⟩

theorem exact_preserves_min (X : Set A) (Y : Set B) (f : A → B)
    [Preorder G] (u : A → G) (v : B → G) (hf : ExactMap X Y f)
    (hgrade : ∀ x∈X, v (f x)=u x) (x : A) (hx : x∈X) :
    (∀ z∈X, u x≤u z) ↔ (∀ y∈Y, v (f x)≤v y) := by
  constructor
  · intro h y hy
    obtain ⟨z,hz,rfl⟩ := hf.2.2 hy
    rw [hgrade x hx,hgrade z hz]
    exact h z hz
  · intro h z hz
    have hh := h (f z) (hf.1 hz)
    rwa [hgrade x hx,hgrade z hz] at hh

end Exact

section QuotientAssemblies
variable {I A : Type*}
def Coherent (r : I → I → Prop) (x : I → A) :=
  ∀ i j, r i j → x i=x j

def descend (r : I → I → Prop) (x : I → A) (h : Coherent r x) :
    Quot r → A := Quot.lift x h

theorem descend_mk (r : I → I → Prop) (x : I → A) (h : Coherent r x)
    (i : I) : descend r x h (Quot.mk r i)=x i := rfl

theorem pull_coherent (r : I → I → Prop) (z : Quot r → A) :
    Coherent r (z ∘ Quot.mk r) := fun i j h => congrArg z (Quot.sound h)

theorem descend_unique (r : I → I → Prop) (x : I → A) (h : Coherent r x)
    (z : Quot r → A) (hz : ∀ i,z (Quot.mk r i)=x i) :
    z=descend r x h := by
  funext q
  induction q using Quot.ind with
  | mk i => exact hz i

theorem quotient_pull_injective (r : I → I → Prop) :
    Function.Injective (fun z : Quot r → A => z ∘ Quot.mk r) := by
  intro x y h
  funext q
  induction q using Quot.ind with
  | mk i => exact congrFun h i

theorem quotient_pull_image (r : I → I → Prop) (x : I → A) :
    Coherent r x ↔ ∃ z : Quot r → A, z ∘ Quot.mk r=x := by
  constructor
  · intro h
    exact ⟨descend r x h,rfl⟩
  · rintro ⟨z,rfl⟩
    exact pull_coherent r z

theorem quotient_pull_exact (r : I → I → Prop) :
    ExactMap (Set.univ : Set (Quot r → A)) {x | Coherent r x}
      (fun z => z ∘ Quot.mk r) := by
  refine ⟨fun z _ => pull_coherent r z,?_,?_⟩
  · intro x _ y _ he
    exact quotient_pull_injective r he
  · intro x hx
    obtain ⟨z,hz⟩ := (quotient_pull_image r x).1 hx
    exact ⟨z,Set.mem_univ _,hz⟩

end QuotientAssemblies

section SupportReports
variable {I J V : Type*}

def readout (t : J → I) (S : Set J) (x : I → V) : S → V :=
  fun j => x (t j)

def Consistent (t : J → I) (S : Set J) (y : S → V) : Prop :=
  ∀ j k : S, t j=t k → y j=y k

def Covered (t : J → I) (S : Set J) : Prop := ∀ i, ∃ j : S,t j=i

theorem reports_consistent (t : J → I) (S : Set J) (x : I → V) :
    Consistent t S (readout t S x) := fun j k h => congrArg x h

theorem consistent_reconstruct [Nonempty V] (t : J → I) (S : Set J)
    (y : S → V) (hy : Consistent t S y) : ∃ x : I → V,readout t S x=y := by
  let x : I → V := fun i => if h : ∃ j : S,t j=i then y h.choose else Classical.choice inferInstance
  refine ⟨x,?_⟩
  funext j
  have h : ∃ k : S,t k=t j := ⟨j,rfl⟩
  change x (t j)=y j
  simp only [x,dif_pos h]
  exact hy h.choose j h.choose_spec

theorem report_surjectivity [Nonempty V] (t : J → I) (S : Set J) (y : S → V) :
    Consistent t S y ↔ ∃ x : I → V,readout t S x=y :=
  ⟨consistent_reconstruct t S y,by rintro ⟨x,rfl⟩; exact reports_consistent t S x⟩

theorem cover_monotone (t : J → I) {S T : Set J} (h : S⊆T) :
    Covered t S → Covered t T := by
  intro hc i
  obtain ⟨j,hj⟩ := hc i
  exact ⟨⟨j,h j.property⟩,hj⟩

theorem covered_injective (t : J → I) (S : Set J) (hc : Covered t S) :
    Function.Injective (readout (V:=V) t S) := by
  intro x z he
  funext i
  obtain ⟨j,hj⟩ := hc i
  have hh := congrFun he j
  change x (t j)=z (t j) at hh
  rwa [hj] at hh

theorem missing_not_injective [Nontrivial V] (t : J → I) (S : Set J)
    (i : I) (hm : ∀ j : S,t j≠i) : ¬Function.Injective (readout (V:=V) t S) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  let x : I→V := fun _ => a
  let z : I→V := fun k => if k=i then b else a
  intro hi
  have hr : readout t S x=readout t S z := by
    funext j
    change a=(if t j=i then b else a)
    rw [if_neg (hm j)]
  have he := congrFun (hi hr) i
  exact hab (by simpa [x,z] using he)

theorem report_injective_iff [Nontrivial V] (t : J → I) (S : Set J) :
    Function.Injective (readout (V:=V) t S) ↔ Covered t S := by
  constructor
  · intro hi i
    by_contra h
    push_neg at h
    exact missing_not_injective t S i h hi
  · exact covered_injective t S

theorem exact_reports_iff [Nontrivial V] (t : J → I) (S : Set J) :
    ExactMap (Set.univ : Set (I→V)) {y | Consistent t S y} (readout t S) ↔
      Covered t S := by
  constructor
  · intro h
    apply (report_injective_iff (V:=V) t S).1
    exact fun _ _ he => h.2.1 (Set.mem_univ _) (Set.mem_univ _) he
  · intro h
    refine ⟨fun x _ => reports_consistent t S x, ?_, ?_⟩
    · intro x _ z _ he
      exact covered_injective t S h he
    · intro y hy
      obtain ⟨x,hx⟩ := consistent_reconstruct t S y hy
      exact ⟨x,Set.mem_univ _,hx⟩

theorem unique_reports [Nontrivial V] (t : J → I) (S : Set J)
    (h : Covered t S) (y : S→V) :
    Consistent t S y ↔ ∃! x : I→V,readout t S x=y := by
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := consistent_reconstruct t S y hy
    exact ⟨x,hx,fun z hz => covered_injective t S h (hz.trans hx.symm)⟩
  · rintro ⟨x,rfl,_⟩
    exact reports_consistent t S x

def OnePerFibre (t : J→I) (S : Set J) :=
  ∀ j k : S,t j=t k → j=k

theorem unique_fibres_minimal (t : J→I) (S : Set J) (hC : Covered t S)
    (hU : OnePerFibre t S) {T : Set J} (hT : T⊆S) (hTC : Covered t T) : T=S := by
  apply Subset.antisymm hT
  intro j hj
  obtain ⟨k,hk⟩ := hTC (t j)
  have he := hU ⟨k,hT k.property⟩ ⟨j,hj⟩ hk
  have he' : (k:J)=j := congrArg Subtype.val he
  rw [←he']
  exact k.property

theorem repeated_fibre_removable (t : J→I) (S : Set J) (hC : Covered t S)
    (j k : S) (hne : j≠k) (he : t j=t k) : Covered t (S \ {(j:J)}) := by
  intro i
  obtain ⟨l,hl⟩ := hC i
  by_cases hl' : l=j
  · subst l
    refine ⟨⟨k,⟨k.property,?_⟩⟩,he.symm.trans hl⟩
    intro hh
    exact hne (Subtype.ext hh.symm)
  · refine ⟨⟨l,⟨l.property,?_⟩⟩,hl⟩
    intro h
    exact hl' (Subtype.ext h)

theorem missing_forces_slot (t : J→I) (S : Set J) (h : Covered t S)
    (j : J) (hu : ∀ k : J,t k=t j → k=j) : j∈S := by
  obtain ⟨k,hk⟩ := h (t j)
  exact hu k hk ▸ k.property

end SupportReports

section ProfileOrder
variable {A : Type*}
def Minimal (C : Set (Set A)) (P : Set A) :=
  P∈C ∧ ∀ Q∈C, Q⊆P → Q=P
def Principal (C : Set (Set A)) (P : Set A) :=
  P∈C ∧ ∀ Q∈C,P⊆Q
def Branches (C : Set (Set A)) :=
  ∀ P∈C, ∃! Q, Minimal C Q ∧ Q⊆P

theorem principal_minimal {C : Set (Set A)} {P : Set A}
    (h : Principal C P) : Minimal C P :=
  ⟨h.1,fun Q hQ hQP => Subset.antisymm hQP (h.2 Q hQ)⟩

theorem minimum_eq_principal {C : Set (Set A)} {P Q : Set A}
    (hP : Principal C P) (hQ : Minimal C Q) : Q=P :=
  (hQ.2 P hP.1 (hP.2 Q hQ.1)).symm

theorem principal_unique {C : Set (Set A)} {P Q : Set A}
    (hP : Principal C P) (hQ : Principal C Q) : P=Q :=
  Subset.antisymm (hP.2 Q hQ.1) (hQ.2 P hP.1)

theorem principal_branches {C : Set (Set A)} {P : Set A}
    (hP : Principal C P) : Branches C := by
  intro Q hQ
  exact ⟨P,⟨principal_minimal hP,hP.2 Q hQ⟩,fun R hR => minimum_eq_principal hP hR.1⟩

theorem fork_no_branches {C : Set (Set A)} {P Q T : Set A}
    (hP : Minimal C P) (hQ : Minimal C Q) (hne : P≠Q) (hT : T∈C)
    (hp : P⊆T) (hq : Q⊆T) : ¬Branches C := by
  intro h
  obtain ⟨R,_,hr⟩ := h T hT
  exact hne ((hr P ⟨hP,hp⟩).trans (hr Q ⟨hQ,hq⟩).symm)

theorem principal_iff_intersection {C : Set (Set A)} :
    (∃ P,Principal C P) ↔ sInter C ∈ C := by
  constructor
  · rintro ⟨P,hP⟩
    have he : sInter C=P := Subset.antisymm (sInter_subset_of_mem hP.1)
      (fun x hx => mem_sInter.mpr (fun Q hQ => hP.2 Q hQ hx))
    rw [he]
    exact hP.1
  · intro h
    exact ⟨sInter C,h,fun Q hQ => sInter_subset_of_mem hQ⟩

theorem directed_principal_of_minimum {C : Set (Set A)} {P : Set A}
    (hP : Minimal C P)
    (hd : ∀ Q∈C, ∀ R∈C, ∃ T∈C,T⊆Q ∧ T⊆R) : Principal C P := by
  refine ⟨hP.1,?_⟩
  intro Q hQ
  obtain ⟨T,hT,hTP,hTQ⟩ := hd P hP.1 Q hQ
  have he := hP.2 T hT hTP
  rwa [←he]

theorem unique_branch_is_least_below {C : Set (Set A)} (h : Branches C)
    {P Q R : Set A} (hP : P∈C) (hQ : Minimal C Q) (hQP : Q⊆P)
    (hR : R∈C) (hRP : R⊆P) : Q⊆R := by
  obtain ⟨S,hS,hs⟩ := h R hR
  obtain ⟨T,_,ht⟩ := h P hP
  have hqt := ht Q ⟨hQ,hQP⟩
  have hst := ht S ⟨hS.1,hS.2.trans hRP⟩
  have he := hqt.trans hst.symm
  rw [he]
  exact hS.2

end ProfileOrder

section GridObstruction
variable {L : Type*} (Good : L→Prop)

def B0 : Set (Option L) := {none}
def A0 (l : L) : Set (Option L) := {some l}
def T0 : Set (Option L) := univ
def GridC (Good : L→Prop) : Set (Set (Option L)) :=
  {p | p=B0 ∨ p=T0 ∨ ∃ l,Good l ∧ p=A0 l}

theorem base_valid : B0 ∈ GridC Good := Or.inl rfl
theorem top_valid : T0 ∈ GridC Good := Or.inr (Or.inl rfl)
theorem alternate_valid (l : L) (h : Good l) : A0 l ∈ GridC Good :=
  Or.inr (Or.inr ⟨l,h,rfl⟩)

theorem base_minimal : Minimal (GridC Good) B0 := by
  refine ⟨base_valid Good,?_⟩
  intro Q hQ h
  rcases hQ with hQ|hQ|⟨l,_,hQ⟩
  · exact hQ
  · apply Subset.antisymm h
    rw [hQ]
    exact subset_univ _
  · have hz : some l ∈ Q := hQ.symm ▸ (mem_singleton _)
    have hm := h hz
    simp [B0] at hm

theorem alt_minimal (l : L) (h : Good l) : Minimal (GridC Good) (A0 l) := by
  refine ⟨alternate_valid Good l h,?_⟩
  intro Q hQ hsub
  rcases hQ with hQ|hQ|⟨k,_,hQ⟩
  · have hz : (none : Option L) ∈ Q := hQ.symm ▸ (mem_singleton _)
    have hm := hsub hz
    simp [A0] at hm
  · apply Subset.antisymm hsub
    rw [hQ]
    exact subset_univ _
  · have hz : some k ∈ Q := hQ.symm ▸ (mem_singleton _)
    have hm := hsub hz
    have he : k=l := by simpa [A0] using hm
    simpa [he] using hQ

theorem base_alt_distinct (l : L) : (B0 : Set (Option L)) ≠ A0 l := by
  intro h
  have hm : none ∈ A0 l := h ▸ (mem_singleton _)
  simpa [A0] using hm

theorem grid_principal_iff :
    (∃ P, Principal (GridC Good) P) ↔ ∀ l, ¬Good l := by
  constructor
  · rintro ⟨P,hP⟩ l hl
    have hb := minimum_eq_principal hP (base_minimal Good)
    have ha := minimum_eq_principal hP (alt_minimal Good l hl)
    exact base_alt_distinct l (hb.trans ha.symm)
  · intro h
    refine ⟨B0,base_valid Good,?_⟩
    intro Q hQ
    rcases hQ with hq|hq|⟨l,hl,_⟩
    · rw [hq]
    · rw [hq]; exact subset_univ _
    · exact (h l hl).elim

theorem grid_branches_iff :
    Branches (GridC Good) ↔ ∀ l, ¬Good l := by
  constructor
  · intro h l hl
    exact fork_no_branches (base_minimal Good) (alt_minimal Good l hl)
      (base_alt_distinct l) (top_valid Good) (subset_univ _) (subset_univ _) h
  · intro h
    obtain ⟨P,hP⟩ := (grid_principal_iff Good).2 h
    exact principal_branches hP

end GridObstruction

section PrefixRecovery

def bitRead (S : Set ℕ) (b : Bool) (n : ℕ) : Option Bool :=
  if n∈S then some b else none

theorem bitRead_iff (S : Set ℕ) :
    Function.Injective (bitRead S) ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have hz : S=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have he : bitRead S true=bitRead S false := by
      funext n
      simp [bitRead,hz]
    have hh := h he
    cases hh
  · rintro ⟨n,hn⟩ a b he
    have hh := congrFun he n
    simpa [bitRead,hn] using hh

theorem bitRead_separates_at (S : Set ℕ) (n : ℕ) (hn : n∈S) (a b : Bool) :
    bitRead S a n=bitRead S b n ↔ a=b := by simp [bitRead,hn]

theorem no_uniform_prefix :
    ∀ N : ℕ, ∃ S : Set ℕ, S.Nonempty ∧
      ∀ n<N, bitRead S true n=bitRead S false n := by
  intro N
  refine ⟨{N},⟨N,rfl⟩,?_⟩
  intro n hn
  simp [bitRead,ne_of_lt hn]

theorem prefix_recovery_for_each_nonempty (S : Set ℕ) (h : S.Nonempty) :
    ∃ N : ℕ, ∀ a b : Bool,(∀ n<N,bitRead S a n=bitRead S b n) → a=b := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  intro a b he
  exact (bitRead_separates_at S n hn a b).1 (he n (by omega))

end PrefixRecovery

section ClosureDefect
variable {X I J A B : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B]

def SameObs (f : X→A) : Set (X×X) := {p | f p.1=f p.2}

theorem sameObs_open (f : X→A) (hf : Continuous f) : IsOpen (SameObs f) := by
  exact (isOpen_discrete {p : A×A | p.1=p.2}).preimage
    ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))

theorem sameObs_closed (f : X→A) (hf : Continuous f) : IsClosed (SameObs f) :=
  isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)

def UniformRecovery (G : Set X) (a : I→X→A) (b : J→X→B) : Prop :=
  ∀ j, ∃ F : Finset I, ∀ x∈G, ∀ y∈G,
    (∀ i∈F,a i x=a i y) → b j x=b j y

def ClosureFunctional (G : Set X) (a : I→X→A) (b : J→X→B) : Prop :=
  ∀ x∈closure G, ∀ y∈closure G,
    (∀ i,a i x=a i y) → ∀ j,b j x=b j y

theorem uniform_implies_closure (G : Set X) (a : I→X→A) (b : J→X→B)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ j, Continuous (b j))
    (h : UniformRecovery G a b) : ClosureFunctional G a b := by
  intro x hx y hy he j
  obtain ⟨F,hF⟩ := h j
  let S : Set (X×X) := (⋂ i∈F, SameObs (a i)) ∩ (SameObs (b j))ᶜ
  have hs : IsOpen S := (isOpen_biInter_finset (fun i _ => sameObs_open (a i) (ha i))).inter
    (sameObs_closed (b j) (hb j)).isOpen_compl
  have hsub : G ×ˢ G ⊆ Sᶜ := by
    intro p hp hps
    have agree : ∀ i∈F,a i p.1=a i p.2 := by
      simpa only [Set.mem_iInter] using hps.1
    exact hps.2 (hF p.1 hp.1 p.2 hp.2 agree)
  have hcl : closure G ×ˢ closure G ⊆ Sᶜ := by
    rw [←closure_prod_eq]
    exact closure_minimal hsub hs.isClosed_compl
  by_contra hn
  apply hcl (show (x,y)∈closure G ×ˢ closure G from ⟨hx,hy⟩)
  refine ⟨?_,hn⟩
  simp only [Set.mem_iInter]
  exact fun i _ => he i

theorem closure_implies_uniform (G : Set X) (a : I→X→A) (b : J→X→B)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ j, Continuous (b j))
    (h : ClosureFunctional G a b) : UniformRecovery G a b := by
  intro j
  let K : Set (X×X) := (closure G ×ˢ closure G) ∩ (SameObs (b j))ᶜ
  let U (i : I) : Set (X×X) := (SameObs (a i))ᶜ
  have hc : IsCompact K :=
    ((isClosed_closure.prod isClosed_closure).inter
      (sameObs_open (b j) (hb j)).isClosed_compl).isCompact
  have ho (i : I) : IsOpen (U i) := (sameObs_closed (a i) (ha i)).isOpen_compl
  have hcover : K ⊆ ⋃ i,U i := by
    intro p hp
    apply Set.mem_iUnion.mpr
    by_contra hn
    push_neg at hn
    have he (i : I) : a i p.1=a i p.2 := by
      exact not_not.mp (hn i)
    exact hp.2 (h p.1 hp.1.1 p.2 hp.1.2 he j)
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover U ho hcover
  refine ⟨F,?_⟩
  intro x hx y hy he
  by_contra hn
  have hh := hF (show (x,y)∈K from ⟨⟨subset_closure hx,subset_closure hy⟩,hn⟩)
  simp only [Set.mem_iUnion] at hh
  obtain ⟨i,hi,hi'⟩ := hh
  exact hi' (he i hi)

theorem exact_closure_defect (G : Set X) (a : I→X→A) (b : J→X→B)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ j, Continuous (b j)) :
    UniformRecovery G a b ↔ ClosureFunctional G a b :=
  ⟨uniform_implies_closure G a b ha hb,closure_implies_uniform G a b ha hb⟩

theorem closed_exact_recovery (G : Set X) (hg : IsClosed G)
    (a : I→X→A) (b : J→X→B)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ j, Continuous (b j))
    (h : ∀ x∈G, ∀ y∈G, (∀ i,a i x=a i y) → ∀ j,b j x=b j y) :
    UniformRecovery G a b := by
  apply closure_implies_uniform G a b ha hb
  unfold ClosureFunctional
  rw [hg.closure_eq]
  exact h

end ClosureDefect

end
end RecursiveProfileCore
