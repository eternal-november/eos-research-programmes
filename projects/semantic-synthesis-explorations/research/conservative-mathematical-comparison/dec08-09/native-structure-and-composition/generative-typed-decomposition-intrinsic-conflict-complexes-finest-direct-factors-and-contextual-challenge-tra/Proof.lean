import Mathlib
namespace GeneratedDecomposition
open Set
variable {X Y : Type*}
abbrev Rival (X Y : Type*) := X → Y → X → Y → Prop
def LeftLaw (cmp : Rival X Y) (B : Set Y) (x x' : X) :=
  ∀ y ∈ B, cmp x y x' y
def RightLaw (cmp : Rival X Y) (A : Set X) (y y' : Y) :=
  ∀ x ∈ A, cmp x y x y'
def LeftPortable (cmp : Rival X Y) (A : Set X) (B : Set Y) :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B,
    cmp x y x' y ↔ cmp x y' x' y'
def RightPortable (cmp : Rival X Y) (A : Set X) (B : Set Y) :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B,
    cmp x y x y' ↔ cmp x' y x' y'
def Joint (cmp : Rival X Y) (A : Set X) (B : Set Y) :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B,
    cmp x y x' y → cmp x' y x' y' → cmp x y x' y'
def Chart (feas : X → Y → Prop) (cmp : Rival X Y) (A : Set X) (B : Set Y) :=
  (∀ x ∈ A, ∀ y ∈ B, feas x y) ∧ LeftPortable cmp A B ∧
    RightPortable cmp A B ∧ Joint cmp A B
def LocalOpt {P : Type*} (r : P → P → Prop) (A : Set P) (x : P) :=
  x ∈ A ∧ ∀ a ∈ A, r x a
def GlobalOpt (cmp : Rival X Y) (A : Set X) (B : Set Y) (x : X) (y : Y) :=
  x ∈ A ∧ y ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, cmp x y a b
theorem left_law_pointwise (cmp : Rival X Y) {A : Set X} {B : Set Y}
    (h : LeftPortable cmp A B) {x x' : X} {y : Y}
    (hx : x ∈ A) (hx' : x' ∈ A) (hy : y ∈ B) :
    LeftLaw cmp B x x' ↔ cmp x y x' y := by
  constructor
  · intro hh
    exact hh y hy
  · intro hh z hz
    exact (h x hx x' hx' y hy z hz).mp hh
theorem right_law_pointwise (cmp : Rival X Y) {A : Set X} {B : Set Y}
    (h : RightPortable cmp A B) {x : X} {y y' : Y}
    (hx : x ∈ A) (hy : y ∈ B) (hy' : y' ∈ B) :
    RightLaw cmp A y y' ↔ cmp x y x y' := by
  constructor
  · intro hh
    exact hh x hx
  · intro hh z hz
    exact (h x hx z hz y hy y' hy').mp hh
theorem chart_restrict (feas : X → Y → Prop) (cmp : Rival X Y) {A A' : Set X} {B B' : Set Y}
    (h : Chart feas cmp A B) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Chart feas cmp A' B' := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy
    exact h.1 x (ha hx) y (hb hy)
  · intro x hx x' hx' y hy y' hy'
    exact h.2.1 x (ha hx) x' (ha hx') y (hb hy) y' (hb hy')
  · intro x hx x' hx' y hy y' hy'
    exact h.2.2.1 x (ha hx) x' (ha hx') y (hb hy) y' (hb hy')
  · intro x hx x' hx' y hy y' hy' h1 h2
    exact h.2.2.2 x (ha hx) x' (ha hx') y (hb hy) y' (hb hy') h1 h2
theorem chart_bellman (feas : X → Y → Prop) (cmp : Rival X Y)
    {A U : Set X} {B V : Set Y} (h : Chart feas cmp A B)
    (hu : U ⊆ A) (hv : V ⊆ B) (x : X) (y : Y) :
    GlobalOpt cmp U V x y ↔ LocalOpt (LeftLaw cmp B) U x ∧
      LocalOpt (RightLaw cmp A) V y := by
  constructor
  · rintro ⟨hx,hy,hs⟩
    refine ⟨⟨hx,?_⟩,⟨hy,?_⟩⟩
    · intro a ha
      exact (left_law_pointwise cmp h.2.1 (hu hx) (hu ha) (hv hy)).mpr
        (hs a ha y hy)
    · intro b hb
      exact (right_law_pointwise cmp h.2.2.1 (hu hx) (hv hy) (hv hb)).mpr
        (hs x hx b hb)
  · rintro ⟨⟨hx,hl⟩,⟨hy,hr⟩⟩
    refine ⟨hx,hy,?_⟩
    intro a ha b hb
    exact h.2.2.2 x (hu hx) a (hu ha) y (hv hy) b (hv hb)
      (hl a ha y (hv hy)) (hr b hb a (hu ha))
theorem two_global (cmp : Rival X Y) (refl : ∀ x y, cmp x y x y)
    (x a : X) (y : Y) :
    GlobalOpt cmp ({x,a} : Set X) {y} x y ↔ cmp x y a y := by
  constructor
  · intro h
    exact h.2.2 a (by simp) y (by simp)
  · intro h
    refine ⟨by simp,by simp,?_⟩
    intro z hz b hb
    have e : b = y := hb
    subst b
    rcases hz with e|e
    · simpa [e] using refl x y
    · simpa [Set.mem_singleton_iff.mp e] using h
theorem two_global_right (cmp : Rival X Y) (refl : ∀ x y, cmp x y x y)
    (x : X) (y b : Y) :
    GlobalOpt cmp {x} ({y,b} : Set Y) x y ↔ cmp x y x b := by
  constructor
  · intro h
    exact h.2.2 x (by simp) b (by simp)
  · intro h
    refine ⟨by simp,by simp,?_⟩
    intro z hz w hw
    have e : z = x := hz
    subst z
    rcases hw with e|e
    · simpa [e] using refl x y
    · simpa [Set.mem_singleton_iff.mp e] using h
theorem local_two {P : Type*} (r : P → P → Prop) (refl : Reflexive r)
    (x a : P) : LocalOpt r ({x,a} : Set P) x ↔ r x a := by
  constructor
  · intro h
    exact h.2 a (by simp)
  · intro h
    refine ⟨by simp,?_⟩
    intro z hz
    rcases hz with e|e
    · simpa [e] using refl x
    · simpa [Set.mem_singleton_iff.mp e] using h
theorem local_single {P : Type*} (r : P → P → Prop) (refl : Reflexive r) (x : P) :
    LocalOpt r ({x} : Set P) x := by
  refine ⟨by simp,?_⟩
  intro a ha
  have e : a = x := ha
  subst a
  exact refl x
theorem reconstruct_laws (cmp : Rival X Y) (refl : ∀ x y, cmp x y x y)
    (A : Set X) (B : Set Y) (l : X → X → Prop) (r : Y → Y → Prop)
    (hl : Reflexive l) (hr : Reflexive r)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, ∀ x y,
      GlobalOpt cmp U V x y ↔ LocalOpt l U x ∧ LocalOpt r V y) :
    (∀ x ∈ A, ∀ a ∈ A, ∀ y ∈ B, cmp x y a y ↔ l x a) ∧
    (∀ x ∈ A, ∀ y ∈ B, ∀ b ∈ B, cmp x y x b ↔ r y b) := by
  constructor
  · intro x hx a ha y hy
    have hu : ({x,a} : Set X) ⊆ A := by
      intro z hz
      rcases hz with e|e
      · simpa [e] using hx
      · simpa [Set.mem_singleton_iff.mp e] using ha
    have hv : ({y} : Set Y) ⊆ B := by simpa
    rw [← two_global cmp refl x a y,h _ hu _ hv x y, local_two l hl]
    simp [local_single r hr y]
  · intro x hx y hy b hb
    have hu : ({x} : Set X) ⊆ A := by simpa
    have hv : ({y,b} : Set Y) ⊆ B := by
      intro z hz
      rcases hz with e|e
      · simpa [e] using hy
      · simpa [Set.mem_singleton_iff.mp e] using hb
    rw [← two_global_right cmp refl x y b,h _ hu _ hv x y, local_two r hr]
    simp [local_single l hl x]
theorem partition_laws_necessary (cmp : Rival X Y) (refl : ∀ x y, cmp x y x y)
    (A : Set X) (B : Set Y) (l : X → X → Prop) (r : Y → Y → Prop)
    (hl : Reflexive l) (hr : Reflexive r)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, ∀ x y,
      GlobalOpt cmp U V x y ↔ LocalOpt l U x ∧ LocalOpt r V y) :
    LeftPortable cmp A B ∧ RightPortable cmp A B ∧ Joint cmp A B := by
  obtain ⟨hL,hR⟩ := reconstruct_laws cmp refl A B l r hl hr h
  refine ⟨?_,?_,?_⟩
  · intro x hx a ha y hy b hb
    exact (hL x hx a ha y hy).trans (hL x hx a ha b hb).symm
  · intro x hx a ha y hy b hb
    exact (hR x hx y hy b hb).trans (hR a ha y hy b hb).symm
  · intro x hx a ha y hy b hb h1 h2
    have hu : ({x,a} : Set X) ⊆ A := by
      intro z hz
      rcases hz with e|e
      · simpa [e] using hx
      · simpa [Set.mem_singleton_iff.mp e] using ha
    have hv : ({y,b} : Set Y) ⊆ B := by
      intro z hz
      rcases hz with e|e
      · simpa [e] using hy
      · simpa [Set.mem_singleton_iff.mp e] using hb
    have hxy := (h _ hu _ hv x y).mpr
      ⟨(local_two l hl x a).mpr ((hL x hx a ha y hy).mp h1),
       (local_two r hr y b).mpr ((hR a ha y hy b hb).mp h2)⟩
    exact hxy.2.2 a (by simp) b (by simp)
theorem law_unique_left (cmp : Rival X Y) (refl : ∀ x y, cmp x y x y)
    (A : Set X) (B : Set Y) (hn : B.Nonempty) (l : X → X → Prop) (r : Y → Y → Prop)
    (hl : Reflexive l) (hr : Reflexive r)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, ∀ x y,
      GlobalOpt cmp U V x y ↔ LocalOpt l U x ∧ LocalOpt r V y)
    (x a : X) (hx : x ∈ A) (ha : a ∈ A) :
    LeftLaw cmp B x a ↔ l x a := by
  obtain ⟨hL,_⟩ := reconstruct_laws cmp refl A B l r hl hr h
  constructor
  · intro k
    obtain ⟨y,hy⟩ := hn
    exact (hL x hx a ha y hy).mp (k y hy)
  · intro k y hy
    exact (hL x hx a ha y hy).mpr k
theorem transitive_joint (cmp : Rival X Y)
    (ht : ∀ x y a b u v, cmp x y a b → cmp a b u v → cmp x y u v) :
    Joint cmp (Set.univ : Set X) (Set.univ : Set Y) := by
  intro x _ a _ y _ b _ h1 h2
  exact ht x y a y a b h1 h2
theorem singleton_chart (feas : X → Y → Prop) (cmp : Rival X Y)
    (x : X) (y : Y) (hf : feas x y) :
    Chart feas cmp {x} {y} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb
    have e1 : a = x := ha
    have e2 : b = y := hb
    simpa [e1,e2] using hf
  · intro a ha b hb u hu v hv
    have e1 : a = x := ha
    have e2 : b = x := hb
    have e3 : u = y := hu
    have e4 : v = y := hv
    simp [e1,e2,e3,e4]
  · intro a ha b hb u hu v hv
    have e1 : a = x := ha
    have e2 : b = x := hb
    have e3 : u = y := hu
    have e4 : v = y := hv
    simp [e1,e2,e3,e4]
  · intro a ha b hb u hu v hv h1 _
    have e1 : a = x := ha
    have e2 : b = x := hb
    have e3 : u = y := hu
    have e4 : v = y := hv
    simpa [e1,e2,e3,e4] using h1
def LDomain (Z : Set (X ⊕ Y)) : Set X := Sum.inl ⁻¹' Z
def RDomain (Z : Set (X ⊕ Y)) : Set Y := Sum.inr ⁻¹' Z
def PairSupport (x : X) (y : Y) : Set (X ⊕ Y) := {Sum.inl x, Sum.inr y}
def QuadSupport (x a : X) (y b : Y) : Set (X ⊕ Y) :=
  {Sum.inl x,Sum.inl a,Sum.inr y,Sum.inr b}
def Bad (feas : X → Y → Prop) (cmp : Rival X Y) (S : Set (X ⊕ Y)) :=
  (∃ x y, ¬feas x y ∧ S = PairSupport x y) ∨
  (∃ x a y b, ¬(cmp x y a y ↔ cmp x b a b) ∧ S = QuadSupport x a y b) ∨
  (∃ x a y b, ¬(cmp x y x b ↔ cmp a y a b) ∧ S = QuadSupport x a y b) ∨
  (∃ x a y b, cmp x y a y ∧ cmp a y a b ∧ ¬cmp x y a b ∧ S = QuadSupport x a y b)
def Independent (feas : X → Y → Prop) (cmp : Rival X Y) (Z : Set (X ⊕ Y)) :=
  ∀ S, Bad feas cmp S → ¬ S ⊆ Z
theorem pair_subset_iff (Z : Set (X ⊕ Y)) (x : X) (y : Y) :
    PairSupport x y ⊆ Z ↔ x ∈ LDomain Z ∧ y ∈ RDomain Z := by
  simp [PairSupport,LDomain,RDomain,Set.insert_subset_iff]
theorem quad_subset_iff (Z : Set (X ⊕ Y)) (x a : X) (y b : Y) :
    QuadSupport x a y b ⊆ Z ↔
      x ∈ LDomain Z ∧ a ∈ LDomain Z ∧ y ∈ RDomain Z ∧ b ∈ RDomain Z := by
  simp [QuadSupport,LDomain,RDomain,Set.insert_subset_iff]
theorem chart_iff_independent (feas : X → Y → Prop) (cmp : Rival X Y) (Z : Set (X ⊕ Y)) :
    Chart feas cmp (LDomain Z) (RDomain Z) ↔ Independent feas cmp Z := by
  classical
  constructor
  · intro h S hs sub
    rcases hs with h1|h2|h3|h4
    · obtain ⟨x,y,hbad,rfl⟩ := h1
      obtain ⟨hx,hy⟩ := (pair_subset_iff Z x y).mp sub
      exact hbad (h.1 x hx y hy)
    · obtain ⟨x,a,y,b,hbad,rfl⟩ := h2
      obtain ⟨hx,ha,hy,hb⟩ := (quad_subset_iff Z x a y b).mp sub
      exact hbad (h.2.1 x hx a ha y hy b hb)
    · obtain ⟨x,a,y,b,hbad,rfl⟩ := h3
      obtain ⟨hx,ha,hy,hb⟩ := (quad_subset_iff Z x a y b).mp sub
      exact hbad (h.2.2.1 x hx a ha y hy b hb)
    · obtain ⟨x,a,y,b,h1,h2,hbad,rfl⟩ := h4
      obtain ⟨hx,ha,hy,hb⟩ := (quad_subset_iff Z x a y b).mp sub
      exact hbad (h.2.2.2 x hx a ha y hy b hb h1 h2)
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      by_contra bad
      exact h _ (Or.inl ⟨x,y,bad,rfl⟩) ((pair_subset_iff Z x y).mpr ⟨hx,hy⟩)
    · intro x hx a ha y hy b hb
      by_contra bad
      exact h _ (Or.inr (Or.inl ⟨x,a,y,b,bad,rfl⟩))
        ((quad_subset_iff Z x a y b).mpr ⟨hx,ha,hy,hb⟩)
    · intro x hx a ha y hy b hb
      by_contra bad
      exact h _ (Or.inr (Or.inr (Or.inl ⟨x,a,y,b,bad,rfl⟩)))
        ((quad_subset_iff Z x a y b).mpr ⟨hx,ha,hy,hb⟩)
    · intro x hx a ha y hy b hb h1 h2
      by_contra bad
      exact h _ (Or.inr (Or.inr (Or.inr ⟨x,a,y,b,h1,h2,bad,rfl⟩)))
        ((quad_subset_iff Z x a y b).mpr ⟨hx,ha,hy,hb⟩)

theorem bad_finite (feas : X → Y → Prop) (cmp : Rival X Y) {S : Set (X ⊕ Y)}
    (hb : Bad feas cmp S) : S.Finite := by
  rcases hb with h1|h2|h3|h4
  · obtain ⟨x,y,_,rfl⟩ := h1
    simp [PairSupport]
  · obtain ⟨x,a,y,b,_,rfl⟩ := h2
    simp [QuadSupport]
  · obtain ⟨x,a,y,b,_,rfl⟩ := h3
    simp [QuadSupport]
  · obtain ⟨x,a,y,b,_,_,_,rfl⟩ := h4
    simp [QuadSupport]
theorem finite_in_chain {T : Type*} (c : Set (Set T))
    (hc : IsChain (fun x y => x ⊆ y) c) (hn : c.Nonempty)
    (S : Set T) (hS : S.Finite) (hs : S ⊆ ⋃₀ c) :
    ∃ Z ∈ c, S ⊆ Z := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨Z,hz⟩ := hn
    exact ⟨Z,hz,empty_subset _⟩
  | @insert a S ha hfin ih =>
    obtain ⟨Z,hz,hsub⟩ := ih (fun x hx => hs (Or.inr hx))
    obtain ⟨V,hv,hav⟩ := Set.mem_sUnion.mp (hs (Or.inl rfl))
    by_cases eq : Z = V
    · subst V
      exact ⟨Z,hz,Set.insert_subset_iff.mpr ⟨hav,hsub⟩⟩
    · rcases hc hz hv eq with hzv|hvz
      · exact ⟨V,hv,Set.insert_subset_iff.mpr ⟨hav,hsub.trans hzv⟩⟩
      · exact ⟨Z,hz,Set.insert_subset_iff.mpr ⟨hvz hav,hsub⟩⟩
theorem chain_union_independent (feas : X → Y → Prop) (cmp : Rival X Y)
    (c : Set (Set (X ⊕ Y))) (hc : IsChain (fun x y => x ⊆ y) c)
    (hn : c.Nonempty) (hi : ∀ Z ∈ c, Independent feas cmp Z) :
    Independent feas cmp (⋃₀ c) := by
  intro S hb hs
  obtain ⟨Z,hz,hsub⟩ := finite_in_chain c hc hn S (bad_finite feas cmp hb) hs
  exact hi Z hz S hb hsub
theorem maximal_seam (feas : X → Y → Prop) (cmp : Rival X Y) (Z : Set (X ⊕ Y))
    (hi : Independent feas cmp Z) :
    ∃ M, Z ⊆ M ∧ Independent feas cmp M ∧
      ∀ N, M ⊆ N → Independent feas cmp N → N ⊆ M := by
  let family : Set (Set (X ⊕ Y)) := {A | Independent feas cmp A}
  have hz : Z ∈ family := hi
  obtain ⟨M,hzm,hm⟩ :=
    zorn_subset_nonempty family (fun c hsub hc hn =>
      ⟨⋃₀ c,chain_union_independent feas cmp c hc hn (fun A ha => hsub ha),
        Set.sUnion_subset_iff.mp (Subset.rfl)⟩) Z hz
  exact ⟨M,hzm,hm.1,fun N hmn hn => hm.2 hn hmn⟩


section Tests
variable {P Q T : Type*}
def Summary (tests : Set (Set P)) (A : Set P) : Set (Set P) :=
  {C | C ∈ tests ∧ A ⊆ C}
def Hull (tests : Set (Set P)) (A : Set P) : Set P :=
  {x | ∀ C ∈ Summary tests A, x ∈ C}
theorem subset_hull (tests : Set (Set P)) (A : Set P) : A ⊆ Hull tests A := by
  intro x hx C hC
  exact hC.2 hx
theorem hull_summary (tests : Set (Set P)) (A : Set P) :
    Summary tests (Hull tests A) = Summary tests A := by
  ext C
  constructor
  · rintro ⟨hc,hsub⟩
    exact ⟨hc,(subset_hull tests A).trans hsub⟩
  · intro hC
    exact ⟨hC.1,fun x hx => hx C hC⟩
theorem hull_idem (tests : Set (Set P)) (A : Set P) :
    Hull tests (Hull tests A) = Hull tests A := by
  change {x | ∀ C ∈ Summary tests (Hull tests A), x ∈ C} = {x | ∀ C ∈ Summary tests A, x ∈ C}
  rw [hull_summary]
theorem summary_iff_hull (tests : Set (Set P)) (A B : Set P) :
    Summary tests A = Summary tests B ↔ Hull tests A = Hull tests B := by
  constructor
  · intro h
    unfold Hull
    rw [h]
  · intro h
    rw [← hull_summary tests A,← hull_summary tests B,h]
def TestStable (tests : Set (Set P)) (out : Set (Set Q)) (f : P → Q) :=
  ∀ A : Set P, A.Nonempty → Summary out (f '' Hull tests A) = Summary out (f '' A)
theorem test_stable_iff (tests : Set (Set P)) (out : Set (Set Q)) (f : P → Q) :
    TestStable tests out f ↔
      ∀ D ∈ out, (f ⁻¹' D).Nonempty → Hull tests (f ⁻¹' D) = f ⁻¹' D := by
  constructor
  · intro h D hD hne
    apply Subset.antisymm
    · intro x hx
      have hd : D ∈ Summary out (f '' (f ⁻¹' D)) := by
        refine ⟨hD,?_⟩
        rintro _ ⟨y,hy,rfl⟩
        exact hy
      rw [← h (f ⁻¹' D) hne] at hd
      exact hd.2 ⟨x,hx,rfl⟩
    · exact subset_hull _ _
  · intro h A hn
    apply Subset.antisymm
    · rintro D ⟨hD,hd⟩
      refine ⟨hD,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hd ⟨x,subset_hull tests A hx,rfl⟩
    · rintro D ⟨hD,hsub⟩
      have hA : A ⊆ f ⁻¹' D := by
        intro x hx
        exact hsub ⟨x,hx,rfl⟩
      have hne := hn.mono hA
      refine ⟨hD,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      have hx' : x ∈ Hull tests (f ⁻¹' D) := by
        intro C hC
        exact hx C ⟨hC.1,hA.trans hC.2⟩
      rw [h D hD hne] at hx'
      exact hx'
theorem pullback_tests_sufficient (tests : Set (Set P)) (out : Set (Set Q)) (f : P → Q)
    (h : ∀ D ∈ out, f ⁻¹' D ∈ tests) : TestStable tests out f := by
  rw [test_stable_iff]
  intro D hD _
  apply Subset.antisymm
  · intro x hx
    exact hx _ ⟨h D hD,Subset.rfl⟩
  · exact subset_hull _ _
theorem test_stable_factors (tests : Set (Set P)) (out : Set (Set Q)) (f : P → Q)
    (h : TestStable tests out f) {A B : Set P} (ha : A.Nonempty) (hb : B.Nonempty)
    (he : Summary tests A = Summary tests B) :
    Summary out (f '' A) = Summary out (f '' B) := by
  have hh := (summary_iff_hull tests A B).mp he
  rw [← h A ha,← h B hb,hh]
theorem binary_section_summary (L : Set (Set P)) (R : Set (Set Q)) (O : Set (Set T))
    (f : P → Q → T)
    (hl : ∀ D ∈ O, ∀ y : Q, {x | f x y ∈ D} ∈ L)
    (hr : ∀ D ∈ O, ∀ x : P, {y | f x y ∈ D} ∈ R)
    (A : Set P) (B : Set Q) :
    (∀ D ∈ O, (∀ x ∈ A, ∀ y ∈ B, f x y ∈ D) ↔
        (∀ x ∈ Hull L A, ∀ y ∈ Hull R B, f x y ∈ D)) := by
  intro D hD
  constructor
  · intro h x hx y hy
    have hL : {a | f a y ∈ D} ∈ Summary L A := by
      refine ⟨hl D hD y,?_⟩
      intro z hz
      exact hy {b | f z b ∈ D} ⟨hr D hD z,fun w hw => h z hz w hw⟩
    exact hx _ hL
  · intro h x hx y hy
    exact h x (subset_hull L A hx) y (subset_hull R B hy)
theorem forced_probe_of_singleton {P : Type*} (r : P → P → Prop) (hr : Reflexive r)
    (A : Set P) (p : P) :
    LocalOpt r (insert p A) p ↔ A ⊆ {a | r p a} := by
  constructor
  · intro h a ha
    exact h.2 a (Or.inr ha)
  · intro h
    refine ⟨by simp,?_⟩
    intro a ha
    rcases ha with he|ha
    · simpa [he] using hr p
    · exact h ha
end Tests


section Scopes
variable {I : Type*} {X : I → Type*}
def Agree (S : Set I) (a b : (i : I) → X i) := ∀ i ∈ S, a i = b i
noncomputable def Mix (S : Set I) (a b : (i : I) → X i) : (i : I) → X i := by
  classical
  exact fun i => if i ∈ S then a i else b i
def MixClosed (W : Set ((i : I) → X i)) (S : Set I) :=
  ∀ a ∈ W, ∀ b ∈ W, Mix S a b ∈ W
theorem mix_inter (S T : Set I) (a b : (i : I) → X i) :
    Mix (S ∩ T) a b = Mix S (Mix T a b) b := by
  classical
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Mix,hs,ht]
theorem mix_compl (S : Set I) (a b : (i : I) → X i) :
    Mix Sᶜ a b = Mix S b a := by
  classical
  funext i
  by_cases hs : i ∈ S <;> simp [Mix,hs]
theorem mixed_inter_closed (W : Set ((i : I) → X i)) {S T : Set I}
    (hs : MixClosed W S) (ht : MixClosed W T) : MixClosed W (S ∩ T) := by
  intro a ha b hb
  rw [mix_inter]
  exact hs _ (ht a ha b hb) b hb
theorem mixed_compl_closed (W : Set ((i : I) → X i)) {S : Set I}
    (h : MixClosed W S) : MixClosed W Sᶜ := by
  intro a ha b hb
  rw [mix_compl]
  exact h b hb a ha
def ScopePortable (W : Set ((i : I) → X i))
    (r : ((i : I) → X i) → ((i : I) → X i) → Prop) (S : Set I) :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W,
    Agree Sᶜ a b → Agree Sᶜ c d → Agree S a c → Agree S b d → (r a b ↔ r c d)
theorem scope_portable_inter (W : Set ((i : I) → X i))
    (r : ((i : I) → X i) → ((i : I) → X i) → Prop) {S T : Set I}
    (hms : MixClosed W S) (hs : ScopePortable W r S) (ht : ScopePortable W r T) :
    ScopePortable W r (S ∩ T) := by
  classical
  intro a ha b hb c hc d hd hab hcd hac hbd
  let e := Mix S a c
  let f := Mix S b d
  have he : e ∈ W := hms a ha c hc
  have hf : f ∈ W := hms b hb d hd
  have habS : Agree Sᶜ a b := by
    intro i hi
    exact hab i (by simp [show i ∉ S from hi])
  have hefS : Agree Sᶜ e f := by
    intro i hi
    have hn : i ∉ S := hi
    have hcdi := hcd i (by simp [hn])
    simpa [e,f,Mix,hn] using hcdi
  have haeS : Agree S a e := by
    intro i hi
    simp [e,Mix,hi]
  have hbfS : Agree S b f := by
    intro i hi
    simp [f,Mix,hi]
  have hefT : Agree Tᶜ e f := by
    intro i hi
    have hn : i ∉ T := hi
    by_cases hiS : i ∈ S
    · have habi := hab i (by simp [hn])
      simpa [e,f,Mix,hiS] using habi
    · have hcdi := hcd i (by simp [hn])
      simpa [e,f,Mix,hiS] using hcdi
  have hcdT : Agree Tᶜ c d := by
    intro i hi
    exact hcd i (by simp [show i ∉ T from hi])
  have hecT : Agree T e c := by
    intro i hi
    by_cases hiS : i ∈ S
    · have haci := hac i ⟨hiS,hi⟩
      simpa [e,Mix,hiS] using haci
    · simp [e,Mix,hiS]
  have hfdT : Agree T f d := by
    intro i hi
    by_cases hiS : i ∈ S
    · have hbdi := hbd i ⟨hiS,hi⟩
      simpa [f,Mix,hiS] using hbdi
    · simp [f,Mix,hiS]
  exact (hs a ha b hb e he f hf habS hefS haeS hbfS).trans
    (ht e he f hf c hc d hd hefT hcdT hecT hfdT)
end Scopes


section Contexts
variable {Θ : Type*}
theorem independent_all_contexts (feas : Θ → X → Y → Prop) (cmp : Θ → Rival X Y)
    (Z : Set (X ⊕ Y)) :
    (∀ S, (∃ θ, Bad (feas θ) (cmp θ) S) → ¬ S ⊆ Z) ↔
      ∀ θ, Chart (feas θ) (cmp θ) (LDomain Z) (RDomain Z) := by
  simp only [chart_iff_independent,Independent]
  constructor
  · intro h θ S hb
    exact h S ⟨θ,hb⟩
  · intro h S ⟨θ,hθ⟩
    exact h θ S hθ
end Contexts
section Sharp
def bitCost (x y : Bool) : ℕ := if x = y then 0 else 1
def bitCompare : Rival Bool Bool := fun x y a b => bitCost x y ≤ bitCost a b
theorem bit_trans (x y a b u v : Bool) :
    bitCompare x y a b → bitCompare a b u v → bitCompare x y u v := by
  exact le_trans
theorem bit_left_singleton (x : Bool) (B : Set Bool) :
    Chart (fun _ _ => True) bitCompare {x} B := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro a ha b hb y hy z hz
    have h1 : a = x := ha
    have h2 : b = x := hb
    simp [h1,h2,bitCompare]
  · intro a ha b hb y hy z hz
    have h1 : a = x := ha
    have h2 : b = x := hb
    simp [h1,h2]
  · intro a ha b hb y hy z hz h1 h2
    exact bit_trans _ _ _ _ _ _ h1 h2
theorem bit_right_singleton (y : Bool) (A : Set Bool) :
    Chart (fun _ _ => True) bitCompare A {y} := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro a ha b hb x hx z hz
    have h1 : x = y := hx
    have h2 : z = y := hz
    simp [h1,h2]
  · intro a ha b hb x hx z hz
    have h1 : x = y := hx
    have h2 : z = y := hz
    simp [h1,h2,bitCompare]
  · intro a ha b hb x hx z hz h1 h2
    exact bit_trans _ _ _ _ _ _ h1 h2
theorem bit_full_not_chart :
    ¬ Chart (fun (_ : Bool) (_ : Bool) => True) bitCompare Set.univ Set.univ := by
  intro h
  have hh := h.2.1 false (by simp) true (by simp) false (by simp) true (by simp)
  norm_num [bitCompare,bitCost] at hh
theorem bit_proper_chart (Z : Set (Bool ⊕ Bool)) (h : Z ≠ Set.univ) :
    Chart (fun _ _ => True) bitCompare (LDomain Z) (RDomain Z) := by
  classical
  have hn : ∃ z : Bool ⊕ Bool, z ∉ Z := by
    by_contra! hn
    exact h (Set.eq_univ_of_forall hn)
  obtain ⟨z,hz⟩ := hn
  cases z with
  | inl x =>
    have hs : LDomain Z ⊆ {!x} := by
      intro a ha
      by_cases e : a = x
      · subst a
        exact False.elim (hz ha)
      · cases a <;> cases x <;> simp_all
    exact chart_restrict _ _ (bit_left_singleton (!x) _) hs Subset.rfl
  | inr y =>
    have hs : RDomain Z ⊆ {!y} := by
      intro b hb
      by_cases e : b = y
      · subst b
        exact False.elim (hz hb)
      · cases b <;> cases y <;> simp_all
    exact chart_restrict _ _ (bit_right_singleton (!y) _) Subset.rfl hs
end Sharp


section Refinement
variable {I : Type*} {X : I → Type*}
def Meets (P Q : Set (Set I)) : Set (Set I) := {S | ∃ A ∈ P, ∃ B ∈ Q, S = A ∩ B}
def JointScopes (W : Set ((i : I) → X i))
    (r : ((i : I) → X i) → ((i : I) → X i) → Prop) (P : Set (Set I)) :=
  ∀ a ∈ W, ∀ b ∈ W, (∀ S ∈ P, r a (Mix S b a)) → r a b
theorem joint_refinement (W : Set ((i : I) → X i))
    (r : ((i : I) → X i) → ((i : I) → X i) → Prop) (P Q : Set (Set I))
    (hp : JointScopes W r P) (hq : JointScopes W r Q)
    (hmp : ∀ S ∈ P, MixClosed W S) : JointScopes W r (Meets P Q) := by
  intro a ha b hb h
  apply hp a ha b hb
  intro S hS
  apply hq a ha (Mix S b a) (hmp S hS b hb a ha)
  intro T hT
  rw [← mix_inter T S,Set.inter_comm]
  exact h _ ⟨S,hS,T,hT,rfl⟩
theorem all_refinement_portable (W : Set ((i : I) → X i))
    (r : ((i : I) → X i) → ((i : I) → X i) → Prop) (P Q : Set (Set I))
    (hp : ∀ S ∈ P, ScopePortable W r S) (hq : ∀ S ∈ Q, ScopePortable W r S)
    (hmp : ∀ S ∈ P, MixClosed W S) :
    ∀ S ∈ Meets P Q, ScopePortable W r S := by
  rintro S ⟨A,hA,B,hB,rfl⟩
  exact scope_portable_inter W r (hmp A hA) (hp A hA) (hq B hB)
theorem all_refinement_mixed (W : Set ((i : I) → X i)) (P Q : Set (Set I))
    (hp : ∀ S ∈ P, MixClosed W S) (hq : ∀ S ∈ Q, MixClosed W S) :
    ∀ S ∈ Meets P Q, MixClosed W S := by
  rintro S ⟨A,hA,B,hB,rfl⟩
  exact mixed_inter_closed W (hp A hA) (hq B hB)
end Refinement


section NativeFormation
variable {T : Type*}
def Avoid (edges : Set (Set T)) (A : Set T) :=
  ∀ S ∈ edges, ¬ S ⊆ A
theorem avoid_downward (edges : Set (Set T)) {A B : Set T}
    (h : Avoid edges B) (sub : A ⊆ B) : Avoid edges A :=
  fun S hs hS => h S hs (hS.trans sub)
theorem native_seed_exact (edges : Set (Set T)) (native : Set T → Prop)
    (cl : Set T → Set T)
    (extensive : ∀ A, A ⊆ cl A)
    (isnative : ∀ A, native (cl A))
    (least : ∀ A B, A ⊆ B → native B → cl A ⊆ B) (A : Set T) :
    (∃ B, A ⊆ B ∧ native B ∧ Avoid edges B) ↔ Avoid edges (cl A) := by
  constructor
  · rintro ⟨B,hAB,hN,hB⟩
    exact avoid_downward edges hB (least A B hAB hN)
  · intro h
    exact ⟨cl A,extensive A,isnative A,h⟩
theorem native_maximal (edges : Set (Set T)) (native : Set T → Prop)
    (hfin : ∀ S ∈ edges, S.Finite)
    (hunion : ∀ c : Set (Set T), IsChain (fun A B => A ⊆ B) c → c.Nonempty →
      (∀ A ∈ c, native A) → native (⋃₀ c))
    (A : Set T) (hA : native A) (havoid : Avoid edges A) :
    ∃ M, A ⊆ M ∧ native M ∧ Avoid edges M ∧
      ∀ N, M ⊆ N → native N → Avoid edges N → N ⊆ M := by
  let family : Set (Set T) := {B | native B ∧ Avoid edges B}
  have ha : A ∈ family := ⟨hA,havoid⟩
  obtain ⟨M,hAM,hm⟩ := zorn_subset_nonempty family
    (fun c hsub hc hn => by
      refine ⟨⋃₀ c,⟨hunion c hc hn (fun Z hz => (hsub hz).1),?_⟩,
        Set.sUnion_subset_iff.mp (Subset.rfl)⟩
      intro S hs hS
      obtain ⟨Z,hZ,hSZ⟩ := finite_in_chain c hc hn S (hfin S hs) hS
      exact (hsub hZ).2 S hs hSZ) A ha
  exact ⟨M,hAM,hm.1.1,hm.1.2,fun N hmn hn hav => hm.2 ⟨hn,hav⟩ hmn⟩
end NativeFormation

end GeneratedDecomposition
