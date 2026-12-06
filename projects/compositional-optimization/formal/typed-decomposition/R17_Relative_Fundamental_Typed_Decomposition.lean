import Mathlib

namespace RelativeDecomposition
open Classical
open Set
open scoped BigOperators
noncomputable section

section Reports
variable {S D G : Type*} {R : D→Type*}

def Agree (P : Set D) (u v : ∀ d,R d) := ∀ d∈P,u d=v d

def Separates (r : S→∀ d,R d) (g : S→G) (P : Set D) :=
  ∀ x y, Agree P (r x) (r y) → g x=g y

def Lifts (N : Set (∀d,R d)) (r : S→∀d,R d) (P : Set D) :=
  ∀ y∈N, ∃ x, Agree P (r x) y

def read (P : Set D) (u : ∀d,R d) : (d : P)→R d := fun d => u d

def NativeAt (N : Set (∀d,R d)) (P : Set D) := read P '' N

theorem agree_iff_read (P : Set D) (u v : ∀d,R d) :
    Agree P u v ↔ read P u=read P v := by
  constructor
  · intro h; funext d; exact h d d.property
  · intro h d hd; exact congrFun h ⟨d,hd⟩

theorem lifts_iff_image (N : Set (∀d,R d)) (r : S→∀d,R d) (P : Set D)
    (hs : ∀ x,r x∈N) :
    Lifts N r P ↔ Set.range (read P ∘ r)=NativeAt N P := by
  constructor
  · intro h
    apply Subset.antisymm
    · rintro y ⟨x,rfl⟩
      exact ⟨r x,hs x,rfl⟩
    · rintro y ⟨u,hu,he⟩
      obtain ⟨x,hx⟩ := h u hu
      exact ⟨x,((agree_iff_read P _ _).1 hx).trans he⟩
  · intro h y hy
    have hm : read P y∈NativeAt N P := ⟨y,hy,rfl⟩
    rw [←h] at hm
    obtain ⟨x,hx⟩ := hm
    exact ⟨x,(agree_iff_read P _ _).2 hx⟩

theorem separates_mono (r : S→∀d,R d) (g : S→G) {P Q : Set D} (h : P⊆Q) :
    Separates r g P → Separates r g Q := by
  intro hp x y he
  exact hp x y (fun d hd => he d (h hd))

theorem lifts_anti (N : Set (∀d,R d)) (r : S→∀d,R d) {P Q : Set D} (h : P⊆Q) :
    Lifts N r Q → Lifts N r P := by
  intro hp y hy
  obtain ⟨x,hx⟩ := hp y hy
  exact ⟨x,fun d hd => hx d (h hd)⟩

def GradeExact (N : Set (∀d,R d)) (r : S→∀d,R d) (g : S→G) (P : Set D) :=
  ∀ y∈NativeAt N P, ∃! z, ∃ x,read P (r x)=y ∧ g x=z

theorem exact_grade_iff (N : Set (∀d,R d)) (r : S→∀d,R d) (g : S→G)
    (P : Set D) (hs : ∀ x,r x∈N) :
    GradeExact N r g P ↔ Lifts N r P ∧ Separates r g P := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro y hy
      obtain ⟨z,⟨x,hx,_⟩,_⟩ := h (read P y) ⟨y,hy,rfl⟩
      exact ⟨x,(agree_iff_read P _ _).2 hx⟩
    · intro x y he
      let a := read P (r x)
      obtain ⟨z,_,hz⟩ := h a ⟨r x,hs x,rfl⟩
      have hx := hz (g x) ⟨x,rfl,rfl⟩
      have hy := hz (g y) ⟨y,((agree_iff_read P _ _).1 he).symm,rfl⟩
      exact hx.trans hy.symm
  · rintro ⟨hl,hsep⟩ y hy
    obtain ⟨v,hv,he⟩ := hy
    obtain ⟨x,hx⟩ := hl v hv
    have hxy := ((agree_iff_read P _ _).1 hx).trans he
    refine ⟨g x,⟨x,hxy,rfl⟩,?_⟩
    rintro z ⟨w,hw,hz⟩
    rw [←hz]
    exact hsep w x ((agree_iff_read P _ _).2 (hw.trans hxy.symm))

def decodeGrade (N : Set (∀d,R d)) (r : S→∀d,R d) (g : S→G)
    (P : Set D) (h : GradeExact N r g P) (y : NativeAt N P) : G :=
  (h y y.property).choose

theorem decode_original (N : Set (∀d,R d)) (r : S→∀d,R d) (g : S→G)
    (P : Set D) (h : GradeExact N r g P) (hs : ∀ x,r x∈N) (x : S) :
    decodeGrade N r g P h ⟨read P (r x),⟨r x,hs x,rfl⟩⟩=g x := by
  symm
  exact (h _ ⟨r x,hs x,rfl⟩).choose_spec.2 _ ⟨x,rfl,rfl⟩

theorem grade_exact_stronger (N : Set (∀d,R d)) (r : S→∀d,R d)
    (g : S→G) (P : Set D) (hs : ∀ x,r x∈N)
    (h : GradeExact N r id P) : GradeExact N r g P := by
  obtain ⟨hl,hsep⟩ := (exact_grade_iff N r id P hs).1 h
  apply (exact_grade_iff N r g P hs).2
  exact ⟨hl,fun x y he => congrArg g (hsep x y he)⟩

def Pos (r : S→∀d,R d) (g : S→G) : Set (Set D) :=
  {H | ∃ x y,g x≠g y ∧ H={d | r x d≠r y d}}

def Neg (N : Set (∀d,R d)) (r : S→∀d,R d) : Set (Set D) :=
  {F | ∃ y∈N, ∀ x,∃ d∈F,r x d≠y d}

def Hits (H : Set (Set D)) (P : Set D) := ∀ h∈H,(h∩P).Nonempty

def Avoid (F : Set (Set D)) (P : Set D) := ∀ f∈F, ¬ f⊆P

theorem sep_iff_hits (r : S→∀d,R d) (g : S→G) (P : Set D) :
    Separates r g P ↔ Hits (Pos r g) P := by
  constructor
  · intro h H hH
    obtain ⟨x,y,hg,rfl⟩ := hH
    by_contra hn
    apply hg
    apply h x y
    intro d hd
    by_contra he
    exact hn ⟨d,he,hd⟩
  · intro h x y he
    by_contra hg
    obtain ⟨d,hd⟩ := h _ ⟨x,y,hg,rfl⟩
    exact hd.1 (he d hd.2)

theorem lifts_iff_avoid (N : Set (∀d,R d)) (r : S→∀d,R d) (P : Set D) :
    Lifts N r P ↔ Avoid (Neg N r) P := by
  constructor
  · intro h F hF hs
    obtain ⟨y,hy,hy'⟩ := hF
    obtain ⟨x,hx⟩ := h y hy
    obtain ⟨d,hd,hne⟩ := hy' x
    exact hne (hx d (hs hd))
  · intro h y hy
    by_contra hn
    apply h P ?_ (Subset.rfl)
    refine ⟨y,hy,?_⟩
    intro x
    by_contra hh
    apply hn
    refine ⟨x,?_⟩
    intro d hd
    by_contra hne
    exact hh ⟨d,hd,hne⟩

theorem exact_bipolar (N : Set (∀d,R d)) (r : S→∀d,R d) (g : S→G)
    (P : Set D) (hs : ∀ x,r x∈N) :
    GradeExact N r g P ↔ Hits (Pos r g) P ∧ Avoid (Neg N r) P := by
  rw [exact_grade_iff N r g P hs,lifts_iff_avoid,sep_iff_hits,and_comm]

section LocalExtension
variable {N : Set (∀d,R d)} {r : S→∀d,R d}

theorem restriction_surjective (P Q : Set D) (h : P⊆Q) (y : NativeAt N P) :
    ∃ z : NativeAt N Q, ∀ d : P, z.val ⟨d,h d.property⟩=y.val d := by
  obtain ⟨u,hu,he⟩ := y.property
  refine ⟨⟨read Q u,⟨u,hu,rfl⟩⟩,?_⟩
  intro d
  exact congrFun he d

theorem exact_between (g : S→G) (hs : ∀ x,r x∈N) {P Q T : Set D}
    (hPQ : P⊆Q) (hQT : Q⊆T) (hP : GradeExact N r g P)
    (hT : GradeExact N r g T) : GradeExact N r g Q := by
  apply (exact_grade_iff N r g Q hs).2
  exact ⟨lifts_anti N r hQT ((exact_grade_iff N r g T hs).1 hT).1,
    separates_mono r g hPQ ((exact_grade_iff N r g P hs).1 hP).2⟩

end LocalExtension
end Reports

section GradeDoctrine
variable {D A : Type*}

def Expressions (Closed : Set A→Prop) (U : D→Set A) (P : Set D) : Set A :=
  ⋂₀ {V | Closed V ∧ ∀ i∈P,U i⊆V}

def GradeClauses (Closed : Set A→Prop) (U : D→Set A) (a : A) : Set (Set D) :=
  {H | ∃ V,Closed V ∧ a∉V ∧ H={i | ¬ U i⊆V}}

theorem expression_iff_hits (Closed : Set A→Prop) (U : D→Set A) (P : Set D) (a : A) :
    a∈Expressions Closed U P ↔ Hits (GradeClauses Closed U a) P := by
  constructor
  · intro h H hH
    obtain ⟨V,hV,ha,rfl⟩ := hH
    by_contra hn
    apply ha
    apply Set.mem_sInter.mp h V
    refine ⟨hV,?_⟩
    intro i hi
    by_contra hh
    exact hn ⟨i,hh,hi⟩
  · intro h
    apply Set.mem_sInter.mpr
    intro V hV
    by_contra hn
    obtain ⟨i,hi⟩ := h _ ⟨V,hV.1,hn,rfl⟩
    exact hi.1 (hV.2 i hi.2)

theorem expression_mono (Closed : Set A→Prop) (U : D→Set A) {P Q : Set D} (h : P⊆Q) :
    Expressions Closed U P ⊆ Expressions Closed U Q := by
  intro a ha
  apply Set.mem_sInter.mpr
  intro V hV
  exact Set.mem_sInter.mp ha V ⟨hV.1,fun i hi => hV.2 i (h hi)⟩

theorem hits_union_clauses (H K : Set (Set D)) (P : Set D) :
    Hits (H∪K) P ↔ Hits H P ∧ Hits K P := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (Or.inl hu),fun u hu => h u (Or.inr hu)⟩
  · rintro ⟨h,k⟩ u hu
    rcases hu with hu|hu
    · exact h u hu
    · exact k u hu

end GradeDoctrine

section Facets
variable {D : Type*}
variable (H A : Set (Set D))

def Downward (A : Set (Set D)) := ∀ P∈A, ∀ Q⊆P,Q∈A
def Valid (H A : Set (Set D)) (P : Set D) := Hits H P ∧ P∈A
def Facet (A : Set (Set D)) (L : Set D) :=
  L∈A ∧ ∀ Q∈A,L⊆Q → Q=L
def Viable (H A : Set (Set D)) (L : Set D) := Facet A L ∧ Hits H L
def HasFacets (A : Set (Set D)) := ∀ P∈A,∃ L,Facet A L ∧ P⊆L
def Forced (H : Set (Set D)) (L : Set D) : Set D :=
  {d | ∃ h∈H,h∩L={d}}
def ForcedAll (H A : Set (Set D)) : Set D :=
  {d | ∀ L,Viable H A L → d∈Forced H L}
def Principal (H A : Set (Set D)) (P : Set D) :=
  Valid H A P ∧ ∀ Q,Valid H A Q → P⊆Q
def Minimal (H A : Set (Set D)) (P : Set D) :=
  Valid H A P ∧ ∀ Q,Valid H A Q → Q⊆P → Q=P
def Branches (H A : Set (Set D)) :=
  ∀ P,Valid H A P → ∃! Q,Minimal H A Q ∧ Q⊆P

theorem hits_mono {P Q : Set D} (h : P⊆Q) : Hits H P → Hits H Q := by
  intro he B hB
  obtain ⟨d,hd⟩ := he B hB
  exact ⟨d,hd.1,h hd.2⟩

theorem avoid_downward (F : Set (Set D)) :
    Downward {P | Avoid F P} := by
  intro P hp Q hq f hf hh
  exact hp f hf (hh.trans hq)

theorem valid_between (hA : Downward A) {P Q R : Set D}
    (hPQ : P⊆Q) (hQR : Q⊆R) (hp : Valid H A P) (hr : Valid H A R) :
    Valid H A Q :=
  ⟨hits_mono H hPQ hp.1,hA R hr.2 Q hQR⟩

theorem common_upper (hA : Downward A) {P Q : Set D}
    (hp : Valid H A P) (hq : Valid H A Q) :
    (∃ R,Valid H A R ∧ P⊆R ∧ Q⊆R) ↔ P∪Q∈A := by
  constructor
  · rintro ⟨R,hR,hp',hq'⟩
    exact hA R hR.2 _ (union_subset hp' hq')
  · intro h
    exact ⟨P∪Q,⟨hits_mono H subset_union_left hp.1,h⟩,subset_union_left,subset_union_right⟩

theorem common_lower (hA : Downward A) {P Q : Set D}
    (hp : Valid H A P) (hq : Valid H A Q) :
    (∃ R,Valid H A R ∧ R⊆P ∧ R⊆Q) ↔ Hits H (P∩Q) := by
  constructor
  · rintro ⟨R,hR,hp',hq'⟩
    exact hits_mono H (subset_inter hp' hq') hR.1
  · intro h
    exact ⟨P∩Q,⟨h,hA P hp.2 _ inter_subset_left⟩,inter_subset_left,inter_subset_right⟩

theorem forced_in_facet (L : Set D) : Forced H L⊆L := by
  rintro d ⟨h,hh,he⟩
  have hm : d∈h∩L := by rw [he]; simp
  exact hm.2

theorem forced_hits_subset (L Q : Set D) (hQ : Q⊆L) (hh : Hits H Q) :
    Forced H L⊆Q := by
  rintro d ⟨h,hH,he⟩
  obtain ⟨e,hm⟩ := hh h hH
  have ht : e∈h∩L := ⟨hm.1,hQ hm.2⟩
  rw [he] at ht
  simpa only [Set.mem_singleton_iff.mp ht] using hm.2

theorem not_forced_delete (L : Set D) (hL : Hits H L) (d : D)
    (hd : d∉Forced H L) : Hits H (L\{d}) := by
  intro h hh
  by_contra hn
  apply hd
  refine ⟨h,hh,?_⟩
  apply Subset.antisymm
  · intro x hx
    by_contra hne
    exact hn ⟨x,hx.1,⟨hx.2,hne⟩⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hL h hh
    have he : y=d := by
      by_contra hne
      exact hn ⟨y,hy.1,⟨hy.2,hne⟩⟩
    have hxd : x=d := hx
    rw [hxd,←he]
    exact hy

theorem forced_characterization (L : Set D) (hL : Hits H L) (d : D) :
    d∈Forced H L ↔ ∀ Q⊆L,Hits H Q → d∈Q := by
  constructor
  · intro h Q hQ hHQ
    exact forced_hits_subset H L Q hQ hHQ h
  · intro h
    by_contra hn
    have he := h (L\{d}) diff_subset (not_forced_delete H L hL d hn)
    exact he.2 rfl

theorem valid_has_viable (hA : HasFacets A) {P : Set D} (h : Valid H A P) :
    ∃ L,Viable H A L ∧ P⊆L := by
  obtain ⟨L,hL,hP⟩ := hA P h.2
  exact ⟨L,⟨hL,hits_mono H hP h.1⟩,hP⟩

theorem exists_valid_iff_viable (hA : HasFacets A) :
    (∃ P,Valid H A P) ↔ ∃ L,Viable H A L := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨L,hL,_⟩ := valid_has_viable H A hA hP
    exact ⟨L,hL⟩
  · rintro ⟨L,hL⟩
    exact ⟨L,⟨hL.2,hL.1.1⟩⟩

theorem forced_all_characterization (hA : Downward A) (hc : HasFacets A) (d : D) :
    d∈ForcedAll H A ↔ ∀ P,Valid H A P → d∈P := by
  constructor
  · intro h P hP
    obtain ⟨L,hL,hle⟩ := valid_has_viable H A hc hP
    exact forced_hits_subset H L P hle hP.1 (h L hL)
  · intro h L hL
    apply (forced_characterization H L hL.2 d).2
    intro Q hQ hhit
    exact h Q ⟨hhit,hA L hL.1.1 Q hQ⟩

theorem forced_all_subset (hA : Downward A) (hc : HasFacets A)
    {P : Set D} (hP : Valid H A P) : ForcedAll H A⊆P := by
  intro d hd
  exact (forced_all_characterization H A hA hc d).1 hd P hP

theorem global_principal_iff (hA : Downward A) (hc : HasFacets A)
    (hne : ∃ P,Valid H A P) :
    (∃ P, Principal H A P) ↔ Hits H (ForcedAll H A) := by
  constructor
  · rintro ⟨P,hP⟩
    have he : ForcedAll H A=P := by
      apply Subset.antisymm (forced_all_subset H A hA hc hP.1)
      intro d hd
      exact (forced_all_characterization H A hA hc d).2
        (fun Q hQ => hP.2 Q hQ hd)
    rw [he]
    exact hP.1.1
  · intro h
    obtain ⟨Q,hQ⟩ := hne
    refine ⟨ForcedAll H A,⟨h,hA Q hQ.2 _ (forced_all_subset H A hA hc hQ)⟩,?_⟩
    intro P hP
    exact forced_all_subset H A hA hc hP

theorem forced_valid_minimal (hA : Downward A) (L : Set D) (hL : Viable H A L)
    (hh : Hits H (Forced H L)) :
    Minimal H A (Forced H L) := by
  have hsub := forced_in_facet H L
  refine ⟨⟨hh,hA L hL.1.1 _ hsub⟩,?_⟩
  intro Q hQ hle
  exact Subset.antisymm hle (forced_hits_subset H L Q (hle.trans hsub) hQ.1)

theorem facet_force_branch (hA : Downward A) (hc : HasFacets A)
    (h : ∀ L,Viable H A L → Hits H (Forced H L)) :
    Branches H A := by
  intro P hP
  obtain ⟨L,hL,hPL⟩ := valid_has_viable H A hc hP
  have hf := forced_valid_minimal H A hA L hL (h L hL)
  have hfp := forced_hits_subset H L P hPL hP.1
  refine ⟨Forced H L,⟨hf,hfp⟩,?_⟩
  intro Q hQ
  exact hQ.1.2 _ hf.1
    (forced_hits_subset H L Q (hQ.2.trans hPL) hQ.1.1.1) |>.symm

theorem branches_force (hA : Downward A)
    (h : Branches H A) (L : Set D) (hL : Viable H A L) :
    Hits H (Forced H L) := by
  obtain ⟨P,hP,hunique⟩ := h L ⟨hL.2,hL.1.1⟩
  have hforced : P=Forced H L := by
    apply Subset.antisymm ?_ (forced_hits_subset H L P hP.2 hP.1.1.1)
    intro d hd
    apply (forced_characterization H L hL.2 d).2
    intro Q hQL hQ
    obtain ⟨R,hR,_⟩ := h Q ⟨hQ,hA L hL.1.1 Q hQL⟩
    have he := hunique R ⟨hR.1,hR.2.trans hQL⟩
    exact hR.2 (he.symm ▸ hd)
  rw [←hforced]
  exact hP.1.1.1

theorem branches_iff_local_forced (hA : Downward A) (hc : HasFacets A) :
    Branches H A ↔ ∀ L,Viable H A L → Hits H (Forced H L) :=
  ⟨branches_force H A hA,facet_force_branch H A hA hc⟩

end Facets

section Contexts
variable {S G : Type*}

def StableEq (C : Set (S→S)) (g : S→G) (x y : S) :=
  ∀ c∈C,g (c x)=g (c y)

theorem stable_refl (C : Set (S→S)) (g : S→G) (x : S) :
    StableEq C g x x := by intro c _; rfl

theorem stable_symm (C : Set (S→S)) (g : S→G) {x y : S}
    (h : StableEq C g x y) : StableEq C g y x :=
  fun c hc => (h c hc).symm

theorem stable_trans (C : Set (S→S)) (g : S→G) {x y z : S}
    (h : StableEq C g x y) (h' : StableEq C g y z) : StableEq C g x z :=
  fun c hc => (h c hc).trans (h' c hc)

theorem stable_refines_grade (C : Set (S→S)) (g : S→G) (hi : id∈C)
    {x y : S} (h : StableEq C g x y) : g x=g y := h id hi

theorem stable_context (C : Set (S→S)) (g : S→G)
    (hc : ∀ u∈C,∀ v∈C,u∘v∈C) {x y : S} (h : StableEq C g x y)
    (c : S→S) (hm : c∈C) : StableEq C g (c x) (c y) := by
  intro d hd
  exact h (d∘c) (hc d hd c hm)

theorem stable_greatest (C : Set (S→S)) (g : S→G) (E : S→S→Prop)
    (hr : ∀ x y,E x y → g x=g y)
    (hc : ∀ c∈C,∀ x y,E x y → E (c x) (c y))
    {x y : S} (h : E x y) : StableEq C g x y :=
  fun c hm => hr _ _ (hc c hm _ _ h)

variable {T A B : Type*}

theorem descend_unique_iff (r : S→A) (s : T→B) (k : S→T) (hr : Function.Surjective r) :
    (∃! f : A→B,∀ x,f (r x)=s (k x)) ↔
    ∀ x y,r x=r y → s (k x)=s (k y) := by
  constructor
  · rintro ⟨f,hf,_⟩ x y he
    rw [←hf x,←hf y,he]
  · intro h
    let f (a : A) := s (k ((hr a).choose))
    have hf x : f (r x)=s (k x) := h _ _ (hr (r x)).choose_spec
    refine ⟨f,hf,?_⟩
    intro g hg
    funext a
    obtain ⟨x,rfl⟩ := hr a
    exact (hg x).trans (hf x).symm

theorem descent_comp (r : S→A) (s : T→B) (k : S→T) (f : A→B)
    {U C : Type*} (t : U→C) (l : T→U) (h : B→C)
    (hf : ∀x,f (r x)=s (k x)) (hh : ∀y,h (s y)=t (l y)) :
    ∀ x,(h∘f) (r x)=t ((l∘k) x) := by
  intro x
  change h (f (r x))=t (l (k x))
  rw [hf,hh]

end Contexts

section CartesianFrames
variable {X I J : Type*} (o : X)

/-- A genuine product decomposition retaining the actual reset maps. -/
structure Frame (I : Type*) where
  p : I→X→X
  point : ∀ i,p i o=o
  idem : ∀ i x,p i (p i x)=p i x
  ortho : ∀ i j,i≠j → ∀ x,p i (p j x)=o
  injective : Function.Injective (fun x i => p i x)
  assemble : ∀ f : I→X, (∀ i,p i (f i)=f i) → ∃ x,∀ i,p i x=f i

variable (P : Frame o I) (Q : Frame o J)
def CommuteFrames := ∀ i j x,P.p i (Q.p j x)=Q.p j (P.p i x)

theorem frame_ext (x y : X) (h : ∀ i,P.p i x=P.p i y) : x=y :=
  P.injective (funext h)

theorem assemble_unique (a : I→X) (ha : ∀ i,P.p i (a i)=a i) :
    ∃! x,∀ i,P.p i x=a i := by
  obtain ⟨x,hx⟩ := P.assemble a ha
  exact ⟨x,hx,fun y hy => frame_ext o P y x (fun i => (hy i).trans (hx i).symm)⟩

def assembleAt (a : I→X) (ha : ∀ i,P.p i (a i)=a i) : X :=
  (P.assemble a ha).choose

theorem assembleAt_spec (a : I→X) (ha : ∀i,P.p i (a i)=a i) (i : I) :
    P.p i (assembleAt o P a ha)=a i :=
  (P.assemble a ha).choose_spec i

def group (U : Set I) (x : X) : X :=
  assembleAt o P (fun i => if i∈U then P.p i x else o)
    (by intro i; by_cases hi : i∈U <;> simp [hi,P.idem,P.point])

theorem group_spec (U : Set I) (x : X) (i : I) :
    P.p i (group o P U x) = if i∈U then P.p i x else o :=
  assembleAt_spec o P _ _ i

theorem group_point (U : Set I) : group o P U o=o := by
  apply frame_ext o P
  intro i
  simp [group_spec,P.point]

theorem group_empty (x : X) : group o P ∅ x=o := by
  apply frame_ext o P
  intro i
  simp [group_spec,P.point]

theorem group_univ (x : X) : group o P univ x=x := by
  apply frame_ext o P
  intro i
  simp [group_spec]

theorem group_single (i : I) (x : X) : group o P {i} x=P.p i x := by
  apply frame_ext o P
  intro j
  rw [group_spec]
  by_cases h : j=i
  · subst j
    simp [P.idem]
  · simp [h,P.ortho j i h]

theorem group_inter (U V : Set I) (x : X) :
    group o P U (group o P V x)=group o P (U∩V) x := by
  apply frame_ext o P
  intro i
  simp only [group_spec,Set.mem_inter_iff]
  by_cases hU : i∈U <;> by_cases hV : i∈V <;> simp [hU,hV]

theorem group_idem (U : Set I) (x : X) :
    group o P U (group o P U x)=group o P U x := by
  rw [group_inter,inter_self]

theorem group_commute (U V : Set I) (x : X) :
    group o P U (group o P V x)=group o P V (group o P U x) := by
  rw [group_inter,group_inter,inter_comm]

theorem group_orthogonal (U V : Set I) (h : Disjoint U V) (x : X) :
    group o P U (group o P V x)=o := by
  rw [group_inter,Set.disjoint_iff_inter_eq_empty.mp h,group_empty]

theorem group_membership (f : X→X) (U : Set I)
    (h : ∀ i x,P.p i (f x)=if i∈U then P.p i x else o) :
    f=group o P U := by
  funext x
  apply frame_ext o P
  intro i
  rw [h,group_spec]

def joint (ij : I×J) (x : X) := P.p ij.1 (Q.p ij.2 x)

theorem joint_point (ij : I×J) : joint o P Q ij o=o := by
  simp [joint,P.point,Q.point]

theorem joint_idem (h : CommuteFrames o P Q) (ij : I×J) (x : X) :
    joint o P Q ij (joint o P Q ij x)=joint o P Q ij x := by
  unfold joint
  rw [←h ij.1 ij.2,Q.idem,P.idem]

theorem joint_orthogonal (h : CommuteFrames o P Q) (ij kl : I×J)
    (hn : ij≠kl) (x : X) :
    joint o P Q ij (joint o P Q kl x)=o := by
  unfold joint
  rw [←h kl.1 ij.2]
  by_cases he : ij.1=kl.1
  · have hne : ij.2≠kl.2 := fun h₂ => hn (Prod.ext he h₂)
    rw [Q.ortho _ _ hne,P.point,P.point]
  · exact P.ortho _ _ he _

theorem joint_injective (h : CommuteFrames o P Q) :
    Function.Injective (fun x ij => joint o P Q ij x) := by
  intro x y he
  apply frame_ext o P
  intro i
  apply frame_ext o Q
  intro j
  rw [←h i j,←h i j]
  exact congrFun he (i,j)

theorem joint_fixed_left (h : CommuteFrames o P Q) (i : I) (j : J)
    (x : X) (hx : joint o P Q (i,j) x=x) : P.p i x=x := by
  unfold joint at hx
  rw [←hx,P.idem,hx]

theorem joint_fixed_right (h : CommuteFrames o P Q) (i : I) (j : J)
    (x : X) (hx : joint o P Q (i,j) x=x) : Q.p j x=x := by
  unfold joint at hx
  rw [←hx,←h i j,Q.idem,hx]

theorem joint_assemble (h : CommuteFrames o P Q)
    (z : I×J→X) (hz : ∀ ij,joint o P Q ij (z ij)=z ij) :
    ∃ x,∀ ij,joint o P Q ij x=z ij := by
  have hq (i : I) : ∃ x,∀ j,Q.p j x=z (i,j) := by
    apply Q.assemble
    intro j
    exact joint_fixed_right o P Q h i j _ (hz (i,j))
  choose a ha using hq
  have hap (i : I) : P.p i (a i)=a i := by
    apply frame_ext o Q
    intro j
    rw [←h i j,ha i j]
    exact joint_fixed_left o P Q h i j _ (hz (i,j))
  obtain ⟨x,hx⟩ := P.assemble a hap
  refine ⟨x,?_⟩
  intro ij
  rw [joint,h,hx,ha]

def jointFrame (h : CommuteFrames o P Q) : Frame o (I×J) where
  p := joint o P Q
  point := joint_point o P Q
  idem := joint_idem o P Q h
  ortho := joint_orthogonal o P Q h
  injective := joint_injective o P Q h
  assemble := joint_assemble o P Q h

theorem jointRefinesLeft (h : CommuteFrames o P Q) (i : I) (x : X) :
    group o (jointFrame o P Q h) {ij | ij.1=i} x=P.p i x := by
  apply frame_ext o (jointFrame o P Q h)
  intro ij
  rw [group_spec]
  change (if ij.1=i then joint o P Q ij x else o)=joint o P Q ij (P.p i x)
  by_cases hi : ij.1=i
  · rw [if_pos hi]
    rcases ij with ⟨k,j⟩
    change k=i at hi
    subst k
    unfold joint
    rw [←h i j,P.idem]
  · rw [if_neg hi]
    unfold joint
    rw [←h i ij.2,P.ortho _ _ hi]

theorem jointRefinesRight (h : CommuteFrames o P Q) (j : J) (x : X) :
    group o (jointFrame o P Q h) {ij | ij.2=j} x=Q.p j x := by
  apply frame_ext o (jointFrame o P Q h)
  intro ij
  rw [group_spec]
  change (if ij.2=j then joint o P Q ij x else o)=joint o P Q ij (Q.p j x)
  by_cases hj : ij.2=j
  · rw [if_pos hj]
    rcases ij with ⟨i,k⟩
    change k=j at hj
    subst k
    unfold joint
    rw [Q.idem]
  · rw [if_neg hj]
    unfold joint
    rw [Q.ortho _ _ hj,P.point]

theorem grade_joint {M : Type*} [AddCommMonoid M] [Fintype I] [Fintype J]
    (h : CommuteFrames o P Q) (g : X→M)
    (hp : ∀ x,g x=∑ i,g (P.p i x)) (hq : ∀ x,g x=∑ j,g (Q.p j x)) :
    ∀ x,g x=∑ ij,g (joint o P Q ij x) := by
  intro x
  conv_lhs => rw [hp x]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hq (P.p i x)]
  apply Finset.sum_congr rfl
  intro j _
  rw [joint,h i j]

end CartesianFrames

section NativeProjection
variable {D I V : Type*}
variable (U : I→Set D) (localRule : I→(D→V)→Prop)

def GlobalNative : Set (D→V) := {x | ∀ i,localRule i x}

theorem native_projection_overlap (P : Set D) (y : D→V)
    (hscope : ∀ i x z,(∀ d∈U i,x d=z d) → localRule i x → localRule i z)
    (hshared : ∀ i j,i≠j → U i∩U j⊆P)
    (hloc : ∀ i,∃ z,localRule i z ∧ ∀ d∈U i, d∈P → z d=y d) :
    ∃ x∈GlobalNative localRule, ∀ d∈P,x d=y d := by
  choose z hz using hloc
  let x : D→V := fun d =>
    if d∈P then y d else if h : ∃ i,d∈U i then z h.choose d else y d
  refine ⟨x,?_,?_⟩
  · intro i
    apply hscope i (z i) x ?_ (hz i).1
    intro d hd
    by_cases hp : d∈P
    · simpa [x,hp] using (hz i).2 d hd hp
    · have he : ∃ j,d∈U j := ⟨i,hd⟩
      have hi : he.choose=i := by
        by_contra hne
        exact hp (hshared _ _ hne ⟨he.choose_spec,hd⟩)
      simp [x,hp,he,hi]
  · intro d hd
    simp [x,hd]

theorem native_projection_converse (P : Set D) (y : D→V)
    (h : ∃ x∈GlobalNative localRule, ∀ d∈P,x d=y d) :
    ∀ i,∃ z,localRule i z ∧ ∀ d∈U i,d∈P → z d=y d := by
  obtain ⟨x,hx,he⟩ := h
  exact fun i => ⟨x,hx i,fun d _ hd => he d hd⟩

theorem native_projection_iff (P : Set D) (y : D→V)
    (hscope : ∀ i x z,(∀ d∈U i,x d=z d) → localRule i x → localRule i z)
    (hshared : ∀ i j,i≠j → U i∩U j⊆P) :
    (∃ x∈GlobalNative localRule,∀ d∈P,x d=y d) ↔
      ∀ i,∃ z,localRule i z ∧ ∀ d∈U i,d∈P → z d=y d :=
  ⟨native_projection_converse U localRule P y,
    native_projection_overlap U localRule P y hscope hshared⟩

end NativeProjection

section CompactLift
variable {S D : Type*} {R : D→Type*}
variable [TopologicalSpace S] [CompactSpace S]
variable [∀d,TopologicalSpace (R d)] [∀d,T2Space (R d)]

theorem compact_lift_finite (N : Set (∀d,R d)) (r : S→∀d,R d)
    (hc : ∀d,Continuous (fun x => r x d)) (P : Set D)
    (hF : ∀ F : Finset D,((F:Set D)⊆P) → Lifts N r (F:Set D)) :
    Lifts N r P := by
  intro y hy
  by_contra hn
  let O (d:P) : Set S := {x | r x d≠y d}
  have ho (d:P) : IsOpen (O d) :=
    (isOpen_ne (x:=y d)).preimage (hc d)
  have hcover : (Set.univ : Set S)⊆⋃ d,O d := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_contra h
    push_neg at h
    apply hn
    refine ⟨x,?_⟩
    intro d hd
    exact not_not.mp (h ⟨d,hd⟩)
  obtain ⟨F,hf⟩ := (isCompact_univ : IsCompact (Set.univ : Set S)).elim_finite_subcover O ho hcover
  let G := F.image (fun d:P => (d:D))
  have hGP : (G:Set D)⊆P := by
    intro d hd
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp hd
    exact he ▸ a.property
  obtain ⟨x,hx⟩ := hF G hGP y hy
  have hh := hf (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hh
  obtain ⟨d,hd,hn'⟩ := hh
  exact hn' (hx d (Finset.mem_image.mpr ⟨d,hd,rfl⟩))

theorem compact_lift_iff (N : Set (∀d,R d)) (r : S→∀d,R d)
    (hc : ∀d,Continuous (fun x => r x d)) (P : Set D) :
    Lifts N r P ↔ ∀ F : Finset D,((F:Set D)⊆P) → Lifts N r (F:Set D) :=
  ⟨fun h F hf => lifts_anti N r hf h,compact_lift_finite N r hc P⟩

variable {G:Type*} [TopologicalSpace G] [DiscreteTopology G]

theorem compact_separation_finite (r : S→∀d,R d) (g : S→G)
    (hc : ∀d,Continuous (fun x => r x d)) (hg : Continuous g) (P : Set D)
    (h : Separates r g P) :
    ∃ F : Finset D,(F:Set D)⊆P ∧ Separates r g (F:Set D) := by
  let K : Set (S×S) := {z | g z.1≠g z.2}
  let O (d:P) : Set (S×S) := {z | r z.1 d≠r z.2 d}
  have hK : IsCompact K := by
    have hopen : IsOpen {z:S×S | g z.1=g z.2} :=
      (isOpen_discrete {p:G×G | p.1=p.2}).preimage
        ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))
    exact hopen.isClosed_compl.isCompact
  have ho (d:P) : IsOpen (O d) :=
    (isClosed_eq ((hc d).comp continuous_fst) ((hc d).comp continuous_snd)).isOpen_compl
  have hcover : K⊆⋃d,O d := by
    intro z hz
    apply Set.mem_iUnion.mpr
    by_contra hn
    push_neg at hn
    apply hz
    apply h z.1 z.2
    intro d hd
    exact not_not.mp (hn ⟨d,hd⟩)
  obtain ⟨F,hf⟩ := hK.elim_finite_subcover O ho hcover
  let G' := F.image (fun d:P => (d:D))
  have hGP : (G':Set D)⊆P := by
    intro d hd
    obtain ⟨a,_,he⟩ := Finset.mem_image.mp hd
    exact he ▸ a.property
  refine ⟨G',hGP,?_⟩
  intro x y he
  by_contra hn
  have hh := hf (show (x,y)∈K from hn)
  simp only [Set.mem_iUnion] at hh
  obtain ⟨d,hd,hn'⟩ := hh
  exact hn' (he d (Finset.mem_image.mpr ⟨d,hd,rfl⟩))

end CompactLift

section StableColumns
variable {S D V : Type*}
variable (K : Set D) (r : S→D→V) (N : Set D→Set (D→V))

def Match (P : Set D) (x y : D→V) := ∀ d∈P,x d=y d

def Force (P : Set D) : Set D :=
  {d | d∈P ∧ ∀ y∈N P,∀ x,Match K y (r x) → y d=r x d}
def Stable (P : Set D) := K⊆P ∧ Force K r N P=P
def KeyGood (P : Set D) := ∀ y∈N P,∃ x, Match K y (r x)
def ColumnExact (P : Set D) := ∀ y∈N P,∃ x, Match P y (r x)

theorem force_deflation (P : Set D) : Force K r N P⊆P := fun _ h => h.1

theorem force_keeps_key (P : Set D) (h : K⊆P) : K⊆Force K r N P := by
  intro d hd
  exact ⟨h hd,fun y _ x he => he d hd⟩

theorem key_stable : Stable K r N K :=
  ⟨Subset.rfl,Subset.antisymm (force_deflation K r N K) (force_keeps_key K r N K Subset.rfl)⟩

theorem force_mono (hN : ∀ P Q,P⊆Q → N Q⊆N P)
    {P Q : Set D} (h : P⊆Q) : Force K r N P⊆Force K r N Q := by
  intro d hd
  exact ⟨h hd.1,fun y hy x he => hd.2 y (hN P Q h hy) x he⟩

def GreatestStable := ⋃₀ {P | Stable K r N P}

theorem stable_below_greatest {P : Set D} (h : Stable K r N P) :
    P⊆GreatestStable K r N := fun d hd => Set.mem_sUnion.mpr ⟨P,h,hd⟩

theorem greatest_is_stable (hN : ∀ P Q,P⊆Q → N Q⊆N P) :
    Stable K r N (GreatestStable K r N) := by
  refine ⟨stable_below_greatest K r N (key_stable K r N),
    Subset.antisymm (force_deflation K r N _) ?_⟩
  intro d hd
  obtain ⟨P,hP,hdP⟩ := Set.mem_sUnion.mp hd
  have hs : Stable K r N P := hP
  have he : d∈Force K r N P := by rwa [hs.2]
  exact force_mono K r N hN (stable_below_greatest K r N hs) he

theorem exact_implies_stable {P : Set D} (hKP : K⊆P)
    (hkey : ∀ x z,Match K (r x) (r z) → x=z)
    (h : ColumnExact r N P) : Stable K r N P := by
  refine ⟨hKP,Subset.antisymm (force_deflation K r N P) ?_⟩
  intro d hd
  refine ⟨hd,?_⟩
  intro y hy x hx
  obtain ⟨z,hz⟩ := h y hy
  have he : z=x := hkey z x (fun a ha => (hz a (hKP ha)).symm.trans (hx a ha))
  subst z
  exact hz d hd

theorem stable_key_iff_exact {P : Set D} (h : Stable K r N P) :
    KeyGood K r N P ↔ ColumnExact r N P := by
  constructor
  · intro hK y hy
    obtain ⟨x,hx⟩ := hK y hy
    refine ⟨x,?_⟩
    intro d hd
    have hh : d∈Force K r N P := by rwa [h.2]
    exact hh.2 y hy x hx
  · intro hE y hy
    obtain ⟨x,hx⟩ := hE y hy
    exact ⟨x,fun d hd => hx d (h.1 hd)⟩

theorem greatest_recognition (hN : ∀ P Q,P⊆Q → N Q⊆N P)
    (hkey : ∀ x z,Match K (r x) (r z) → x=z) :
    (∃ P,K⊆P ∧ ColumnExact r N P) ↔ KeyGood K r N (GreatestStable K r N) := by
  constructor
  · rintro ⟨P,hKP,hE⟩ y hy
    have hs := exact_implies_stable K r N hKP hkey hE
    obtain ⟨x,hx⟩ := hE y (hN P _ (stable_below_greatest K r N hs) hy)
    exact ⟨x,fun d hd => hx d (hKP hd)⟩
  · intro h
    have hs := greatest_is_stable K r N hN
    exact ⟨GreatestStable K r N,hs.1,(stable_key_iff_exact K r N hs).1 h⟩

end StableColumns

end
end RelativeDecomposition
