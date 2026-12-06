import Mathlib
open CategoryTheory
namespace CommonScalar
universe u v w z
section Cover
variable {S : Type u} [Category.{v} S]
abbrev Words (a b : S) := Set (a ⟶ b)
structure Coverage (S : Type u) [Category.{v} S] where
  cov : ∀ {a b : S}, (a⟶b) → Words a b → Prop
  mem : ∀ {a b} {p : a⟶b} {T}, p∈T → cov p T
  cut : ∀ {a b} {p : a⟶b} {U T}, cov p U → (∀ q∈U,cov q T) → cov p T
  pre : ∀ {a b c} (f : a⟶b) {p : b⟶c} {T}, cov p T →
       cov (f≫p) ((fun q => f≫q) '' T)
  post : ∀ {a b c} (g : b⟶c) {p : a⟶b} {T}, cov p T →
       cov (p≫g) ((fun q => q≫g) '' T)
variable (R : Coverage S)
def j {a b : S} (T : Words a b) : Words a b := {p | R.cov p T}
def prod {a b c : S} (G : Words b c) (F : Words a b) : Words a c :=
  {p | ∃ f∈F,∃ g∈G,p=f≫g}
theorem j_ext {a b : S} (T : Words a b) : T⊆j R T := fun _ hp=>R.mem hp
theorem j_mono {a b : S} {U T : Words a b} (h : U⊆T) : j R U⊆j R T :=
  fun _ hp=>R.cut hp (fun _ hq=>R.mem (h hq))
theorem j_idem {a b : S} (T : Words a b) : j R (j R T)=j R T := by
  apply Set.Subset.antisymm
  · intro p hp
    exact R.cut hp (fun q hq=>hq)
  · exact j_ext R _
theorem j_of_subset_fixed {a b : S} {U T : Words a b}
    (ht : j R T=T) (h : U⊆T) : j R U⊆T := by
  rw [← ht]
  exact j_mono R h
theorem j_cut {a b : S} {U T : Words a b} (h : U⊆j R T) : j R U⊆j R T := by
  intro p hp
  exact R.cut hp h
theorem j_cmp_iff {a b : S} {U T : Words a b} :
    j R U⊆j R T ↔ U⊆j R T :=
  ⟨fun h=> (j_ext R U).trans h,j_cut R⟩
theorem j_meets_fixed {I : Type z} {a b : S} (T : I→Words a b)
    (h : ∀ i, j R (T i)=T i) :
    j R (⋂ i,T i)=⋂ i,T i := by
  apply Set.Subset.antisymm
  · intro p hp
    apply Set.mem_iInter.mpr
    intro i
    have hh := j_mono R (Set.iInter_subset T i) hp
    rwa [h i] at hh
  · exact j_ext R _
theorem prod_mono {a b c : S} {G G' : Words b c} {F F' : Words a b}
    (hg : G⊆G') (hf : F⊆F') : prod G F⊆prod G' F' := by
  rintro p ⟨f,hf',g,hg',rfl⟩
  exact ⟨f,hf hf',g,hg hg',rfl⟩
theorem scalar_nucleus {a b c : S} (G : Words b c) (F : Words a b) :
    prod (j R G) (j R F) ⊆ j R (prod G F) := by
  rintro p ⟨f,hf,g,hg,rfl⟩
  have hf' := R.post g hf
  apply R.cut hf'
  rintro q ⟨f',hf'',rfl⟩
  have hg' := R.pre f' hg
  apply R.cut hg'
  rintro q ⟨g',hg'',rfl⟩
  exact R.mem ⟨f',hf'',g',hg'',rfl⟩
theorem scalar_product_quotient {a b c : S} (G : Words b c) (F : Words a b) :
    j R (prod (j R G) (j R F)) = j R (prod G F) := by
  apply Set.Subset.antisymm
  · exact j_cut R (scalar_nucleus R G F)
  · exact j_mono R (prod_mono (j_ext R G) (j_ext R F))
theorem scalar_join_quotient {I : Type z} {a b : S} (T : I→Words a b) :
    j R (⋃ i,j R (T i))=j R (⋃ i,T i) := by
  apply Set.Subset.antisymm
  · apply j_cut R
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact j_mono R (Set.subset_iUnion T i) hi
  · apply j_mono R
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i,j_ext R _ hi⟩
theorem exact_meet {I : Type z} {a b : S} (f : I→(a⟶b)) (m : a⟶b)
    (hlo : ∀ i,R.cov m {f i})
    (hup : ∀ p : a⟶b, (∀ i,R.cov p {f i}) → R.cov p {m}) :
    j R {m}=⋂ i,j R {f i} := by
  apply Set.Subset.antisymm
  · intro p hp
    apply Set.mem_iInter.mpr
    intro i
    apply R.cut hp
    intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact hlo i
  · intro p hp
    exact hup p (fun i=>Set.mem_iInter.mp hp i)
theorem right_intro_bound {a b c : S} (f : a⟶b) (h : a⟶c) (r : b⟶c)
    (hintro : ∀ p : b⟶c,R.cov (f≫p) {h} → R.cov p {r})
    (U : Words b c) (hu : j R (prod U (j R {f}))⊆j R {h}) :
    U⊆j R {r} := by
  intro p hp
  apply hintro
  apply hu
  apply j_ext R
  exact ⟨f,j_ext R _ (by simp),p,hp,rfl⟩
theorem left_intro_bound {a b c : S} (g : b⟶c) (h : a⟶c) (r : a⟶b)
    (hintro : ∀ p : a⟶b,R.cov (p≫g) {h} → R.cov p {r})
    (U : Words a b) (hu : j R (prod (j R {g}) U)⊆j R {h}) :
    U⊆j R {r} := by
  intro p hp
  apply hintro
  apply hu
  apply j_ext R
  exact ⟨p,hp,g,j_ext R _ (by simp),rfl⟩
theorem right_existing_bound {a b c : S} (f : a⟶b) (h : a⟶c) (r : b⟶c)
    (hm : R.cov (f≫r) {h}) :
    j R (prod (j R {r}) (j R {f}))⊆j R {h} := by
  rw [scalar_product_quotient]
  apply j_cut R
  rintro p ⟨u,hu,v,hv,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hu
  obtain rfl := Set.mem_singleton_iff.mp hv
  exact hm
theorem left_existing_bound {a b c : S} (g : b⟶c) (h : a⟶c) (r : a⟶b)
    (hm : R.cov (r≫g) {h}) :
    j R (prod (j R {g}) (j R {r}))⊆j R {h} := by
  exact right_existing_bound R r h g hm
theorem right_exact {a b c : S} (f : a⟶b) (h : a⟶c) (r : b⟶c)
    (hintro : ∀ p : b⟶c,R.cov (f≫p) {h} → R.cov p {r})
    (hm : R.cov (f≫r) {h}) (U : Words b c) :
    j R (prod (j R U) (j R {f}))⊆j R {h} ↔ j R U⊆j R {r} := by
  constructor
  · exact right_intro_bound R f h r hintro (j R U)
  · intro hu
    exact (j_mono R (prod_mono hu Set.Subset.rfl)).trans
      (right_existing_bound R f h r hm)
theorem left_exact {a b c : S} (g : b⟶c) (h : a⟶c) (r : a⟶b)
    (hintro : ∀ p : a⟶b,R.cov (p≫g) {h} → R.cov p {r})
    (hm : R.cov (r≫g) {h}) (U : Words a b) :
    j R (prod (j R {g}) (j R U))⊆j R {h} ↔ j R U⊆j R {r} := by
  constructor
  · exact left_intro_bound R g h r hintro (j R U)
  · intro hu
    exact (j_mono R (prod_mono Set.Subset.rfl hu)).trans
      (left_existing_bound R g h r hm)
theorem native_join_exact {a b : S} (f : a⟶b) (A : Words a b)
    (h1 : R.cov f A) (h2 : ∀ g∈A,R.cov g {f}) : j R {f}=j R A := by
  apply Set.Subset.antisymm
  · apply j_cut R
    intro g hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact h1
  · exact j_cut R h2
end Cover

section Module
variable {S : Type u} [Category.{v} S] (R : Coverage S)
variable {M : S→Type w}
variable (act : ∀ {a b : S}, (a⟶b) → M a → M b)
structure ModuleCoverage (R : Coverage S) (M : S→Type w)
    (act : ∀ {a b : S}, (a⟶b) → M a → M b) where
  cov : ∀ {a : S}, M a → Set (M a) → Prop
  mem : ∀ {a} {x : M a} {T}, x∈T → cov x T
  cut : ∀ {a} {x : M a} {U T}, cov x U → (∀ y∈U,cov y T) → cov x T
  action : ∀ {a b} (f : a⟶b) {x : M a} {T}, cov x T →
      cov (act f x) ((fun y=>act f y) '' T)
  scalar : ∀ {a b} {f : a⟶b} {F}, R.cov f F → (x : M a) →
      cov (act f x) ((fun g=>act g x) '' F)
variable (P : ModuleCoverage R M act)
def mJ {a : S} (T : Set (M a)) := {x | P.cov x T}
def imageAct {a b : S} (F : Words a b) (T : Set (M a)) : Set (M b) :=
  {y | ∃ f∈F,∃ x∈T,y=act f x}
theorem m_ext {a : S} (T : Set (M a)) : T⊆mJ R act P T := fun _ h=>P.mem h
theorem m_mono {a : S} {U T : Set (M a)} (h : U⊆T) :
    mJ R act P U⊆mJ R act P T := fun _ hp=>P.cut hp (fun _ hy=>P.mem (h hy))
theorem m_cut {a : S} {U T : Set (M a)} (h : U⊆mJ R act P T) :
    mJ R act P U⊆mJ R act P T := fun _ hp=>P.cut hp h
theorem m_idem {a : S} (T : Set (M a)) : mJ R act P (mJ R act P T)=mJ R act P T :=
  Set.Subset.antisymm (m_cut R act P Set.Subset.rfl) (m_ext R act P _)
theorem imageAct_mono {a b : S} {F F' : Words a b} {T T' : Set (M a)}
    (hf : F⊆F') (ht : T⊆T') :
    imageAct act F T⊆imageAct act F' T' := by
  rintro y ⟨f,hhf,x,hht,rfl⟩
  exact ⟨f,hf hhf,x,ht hht,rfl⟩
theorem mixed_nucleus {a b : S} (F : Words a b) (T : Set (M a)) :
    imageAct act (j R F) (mJ R act P T) ⊆ mJ R act P (imageAct act F T) := by
  rintro y ⟨f,hf,x,hx,rfl⟩
  apply P.cut (P.scalar hf x)
  rintro y ⟨f',hf',rfl⟩
  apply P.cut (P.action f' hx)
  rintro y ⟨x',hx',rfl⟩
  exact P.mem ⟨f',hf',x',hx',rfl⟩
theorem mixed_quotient {a b : S} (F : Words a b) (T : Set (M a)) :
    mJ R act P (imageAct act (j R F) (mJ R act P T)) =
    mJ R act P (imageAct act F T) := by
  apply Set.Subset.antisymm
  · exact m_cut R act P (mixed_nucleus R act P F T)
  · exact m_mono R act P (imageAct_mono act (j_ext R F) (m_ext R act P T))
theorem native_grade_bound {a b : S} (x : M a) (y : M b) (h : a⟶b)
    (hintro : ∀ f : a⟶b, P.cov (act f x) {y}→R.cov f {h})
    (F : Words a b)
    (hF : mJ R act P (imageAct act F (mJ R act P {x}))⊆mJ R act P {y}) :
    F⊆j R {h} := by
  intro f hf
  apply hintro
  apply hF
  apply m_ext R act P
  exact ⟨f,hf,x,m_ext R act P _ (by simp),rfl⟩
theorem native_grade_existing {a b : S} (x : M a) (y : M b) (h : a⟶b)
    (hy : P.cov (act h x) {y}) :
    mJ R act P (imageAct act (j R {h}) (mJ R act P {x}))⊆mJ R act P {y} := by
  rw [mixed_quotient R act P]
  apply m_cut R act P
  rintro z ⟨f,hf,x',hx,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hf
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact hy
theorem native_grade_exact {a b : S} (x : M a) (y : M b) (h : a⟶b)
    (hintro : ∀ f : a⟶b, P.cov (act f x) {y}→R.cov f {h})
    (hy : P.cov (act h x) {y}) (F : Words a b) :
    mJ R act P (imageAct act (j R F) (mJ R act P {x}))⊆mJ R act P {y} ↔
    j R F⊆j R {h} := by
  constructor
  · exact native_grade_bound R act P x y h hintro (j R F)
  · intro hF
    exact (m_mono R act P (imageAct_mono act hF Set.Subset.rfl)).trans
      (native_grade_existing R act P x y h hy)
theorem native_weighted_meet_bound {I : Type z} {a : S}
    (b : I→S) (f : ∀ i,a⟶b i) (y : ∀ i,M (b i)) (m : M a)
    (hintro : ∀ x : M a, (∀ i,P.cov (act (f i) x) {y i})→P.cov x {m})
    (U : Set (M a))
    (hu : ∀ i,mJ R act P (imageAct act (j R {f i}) U)⊆mJ R act P {y i}) :
    U⊆mJ R act P {m} := by
  intro x hx
  apply hintro
  intro i
  apply hu i
  apply m_ext R act P
  exact ⟨f i,j_ext R _ (by simp),x,hx,rfl⟩
theorem native_weighted_meet_existing {I : Type z} {a : S}
    (b : I→S) (f : ∀ i,a⟶b i) (y : ∀ i,M (b i)) (m : M a)
    (hy : ∀ i,P.cov (act (f i) m) {y i}) :
    ∀ i,mJ R act P (imageAct act (j R {f i}) (mJ R act P {m}))⊆mJ R act P {y i} :=
  fun i=>native_grade_existing R act P m (y i) (f i) (hy i)
theorem native_weighted_meet_exact {I : Type z} {a : S}
    (b : I→S) (f : ∀ i,a⟶b i) (y : ∀ i,M (b i)) (m : M a)
    (hintro : ∀ x : M a, (∀ i,P.cov (act (f i) x) {y i})→P.cov x {m})
    (hy : ∀ i,P.cov (act (f i) m) {y i}) (U : Set (M a)) :
    (∀ i,mJ R act P (imageAct act (j R {f i}) (mJ R act P U))⊆mJ R act P {y i}) ↔
    mJ R act P U⊆mJ R act P {m} := by
  constructor
  · exact native_weighted_meet_bound R act P b f y m hintro _
  · intro h i
    exact (m_mono R act P (imageAct_mono act Set.Subset.rfl h)).trans
      (native_weighted_meet_existing R act P b f y m hy i)
theorem shared_grade_forced {a b : S} (x : M a) (y : M b) (h k : a⟶b)
    (hi : ∀ f : a⟶b,P.cov (act f x) {y}→R.cov f {h})
    (ki : ∀ f : a⟶b,P.cov (act f x) {y}→R.cov f {k})
    (hh : P.cov (act h x) {y}) (hk : P.cov (act k x) {y}) :
    j R {h}=j R {k} := by
  apply Set.Subset.antisymm
  · apply j_cut R
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ki f hh
  · apply j_cut R
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact hi f hk
end Module

section Semantics
variable {A : Type u} {L : Type v} [CompleteLattice L]
variable (C : A→Set A→Prop) (val : A→L)
variable (memC : ∀ {a T},a∈T→C a T)
variable (cutC : ∀ {a U T},C a U→(∀ b∈U,C b T)→C a T)
variable (sound : ∀ {a T}, C a T→val a≤sSup (val '' T))
def ev (T : Set A) : L := sSup (val '' T)
def cls (T : Set A) : Set A := {a|C a T}
include memC sound in
theorem evaluation_factor (T : Set A) : ev val (cls C T)=ev val T := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨a,ha,rfl⟩
    exact sound ha
  · apply sSup_le
    rintro z ⟨a,ha,rfl⟩
    exact le_sSup ⟨a,memC ha,rfl⟩
include sound in
theorem forbidden_not_derived {a b : A} (h : ¬ val a≤val b) :
    ¬ C a {b} := by
  intro hc
  apply h
  simpa using sound hc
include memC cutC in
theorem cls_order_iff {U T : Set A} : cls C U⊆cls C T ↔ U⊆cls C T := by
  constructor
  · intro h x hx
    exact h (memC hx)
  · intro h x hx
    exact cutC hx h
include memC sound in
theorem comparison_sound {U T : Set A} (h : cls C U⊆cls C T) :
    ev val U≤ev val T := by
  rw [← evaluation_factor C val memC sound U,← evaluation_factor C val memC sound T]
  apply sSup_le
  rintro z ⟨a,ha,rfl⟩
  exact le_sSup ⟨a,h ha,rfl⟩
end Semantics

section FiniteSupport
variable {A : Type u} (C : A→Set A→Prop)
def cf (a : A) (S : Set A) := ∃ T : Set A, T.Finite ∧ T⊆S ∧ C a T
theorem cf_mem (hmem : ∀ a : A,C a {a}) {a : A} {S : Set A} (h : a∈S) :
    cf C a S := ⟨{a},Set.finite_singleton a,Set.singleton_subset_iff.mpr h,hmem a⟩
theorem cf_mono {a : A} {S T : Set A} (h : S⊆T) :
    cf C a S → cf C a T := by
  rintro ⟨U,hf,hs,hc⟩
  exact ⟨U,hf,hs.trans h,hc⟩
theorem cf_cut (hcut : ∀ {a : A} {U T : Set A}, U.Finite→T.Finite→
    C a U→(∀ b∈U,C b T)→C a T)
    (hmono : ∀ {a : A} {U T : Set A}, U.Finite→T.Finite→U⊆T→C a U→C a T)
    {a : A} {S T : Set A} (h : cf C a S) (hall : ∀ b∈S,cf C b T) :
    cf C a T := by
  classical
  obtain ⟨U,hUf,hUs,hU⟩ := h
  have hx : ∀ b : U,∃ V : Set A,V.Finite∧V⊆T∧C b.val V :=
    fun b=>hall b.val (hUs b.property)
  choose V hV using hx
  haveI : Finite U := hUf
  let W := ⋃ b : U,V b
  have hw : W.Finite := Set.finite_iUnion (fun b=>(hV b).1)
  have hWT : W⊆T := by
    intro x hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact (hV b).2.1 hb
  refine ⟨W,hw,hWT,hcut hUf hw hU ?_⟩
  intro b hb
  let bb : U := ⟨b,hb⟩
  exact hmono (hV bb).1 hw (Set.subset_iUnion V bb) (hV bb).2.2
end FiniteSupport

section Obstructions
variable {L : Type u} [CompleteLattice L]
theorem full_join_collapse {I : Type v} (a : I→L) (x : L)
    (hcover : (⨆ i,a i)=⊤) (hx : ∀ i,a i≤x) : x=⊤ := by
  apply top_unique
  rw [← hcover]
  exact iSup_le hx
theorem forbidden_full_join {I : Type v} (a : I→L) (x : L)
    (hcover : (⨆ i,a i)=⊤) (hne : x≠⊤) : ¬ (∀ i,a i≤x) :=
  fun h=>hne (full_join_collapse a x hcover h)
variable {S : Type*} [Category S] [∀ a b : S, Bot (a⟶b)]
theorem invertible_bottom_collapse {a b : S} (f : a⟶b) (g : b⟶a)
    (hfg : f≫g=𝟙 a) (hbot : (⊥ : a⟶b)≫g=⊥)
    (hf : f=⊥) : 𝟙 a=⊥ := by rw [hf,hbot] at hfg; exact hfg.symm
theorem no_invertible_bottom {a b : S} (f : a⟶b) (g : b⟶a)
    (hfg : f≫g=𝟙 a) (hbot : (⊥ : a⟶b)≫g=⊥)
    (hne : 𝟙 a≠⊥) : f≠⊥ := fun hf=>hne (invertible_bottom_collapse f g hfg hbot hf)
end Obstructions
end CommonScalar
