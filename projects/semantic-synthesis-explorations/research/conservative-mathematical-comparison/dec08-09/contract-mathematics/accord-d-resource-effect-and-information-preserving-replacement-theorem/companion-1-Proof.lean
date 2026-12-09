import Mathlib
open Set
namespace Accord

section Tests
variable {I : Type*} {X : I→Type*}

def Pull {i j : I} (f : X i→Option (X j)) (B : Set (X j)) : Set (X i) :=
  {x | ∃ y∈B, f x = some y}

def Dom {i j : I} (f : X i→Option (X j)) : Set (X i) :=
  {x | ∃ y, f x=some y}

inductive Generated (A : ∀ i, Set (Set (X i)))
    (E : ∀ i j, Set (X i→Option (X j))) : ∀ i, Set (X i)→Prop
  | pin {i B} : B∈A i → Generated A E i B
  | all (i) : Generated A E i univ
  | compl {i B} : Generated A E i B → Generated A E i Bᶜ
  | inter {i B C} : Generated A E i B → Generated A E i C → Generated A E i (B∩C)
  | domain {i j f} : f∈E i j → Generated A E i (Dom f)
  | pull {i j f B} : f∈E i j → Generated A E j B → Generated A E i (Pull f B)

def ObsEq (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) (x y : X i) : Prop :=
  ∀ B, Generated A E i B → (x∈B ↔ y∈B)

def Preserves (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (R : ∀ i, X i→X i→Prop) : Prop :=
  (∀ i x y, R i x y → ∀ B∈A i, x∈B ↔ y∈B) ∧
  (∀ i j f, f∈E i j → ∀ x y, R i x y →
     (x∈Dom f ↔ y∈Dom f) ∧
     ∀ u v, f x=some u → f y=some v → R j u v)

theorem obsEq_refl (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) (x : X i) : ObsEq A E i x x := by
  intro B h; rfl

theorem obsEq_symm (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) {x y : X i} (h : ObsEq A E i x y) : ObsEq A E i y x := by
  intro B hb
  exact (h B hb).symm

theorem obsEq_trans (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) {x y z : X i} (h : ObsEq A E i x y) (h' : ObsEq A E i y z) :
    ObsEq A E i x z := by
  intro B hb
  exact (h B hb).trans (h' B hb)

theorem pull_some {i j : I} (f : X i→Option (X j)) (B : Set (X j))
    (x : X i) (u : X j) (h : f x=some u) : x∈Pull f B ↔ u∈B := by
  constructor
  · rintro ⟨v,hv,he⟩
    have hvu : v=u := Option.some.inj (he.symm.trans h)
    simpa [hvu] using hv
  · intro hu
    exact ⟨u,hu,h⟩

theorem obsEq_preserves (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j))) :
    Preserves A E (ObsEq A E) := by
  constructor
  · intro i x y h B hb
    exact h B (Generated.pin hb)
  · intro i j f hf x y h
    refine ⟨h _ (Generated.domain hf),?_⟩
    intro u v hu hv B hb
    exact (pull_some f B x u hu).symm.trans
      ((h _ (Generated.pull hf hb)).trans (pull_some f B y v hv))

theorem generated_saturated (A : ∀ i, Set (Set (X i)))
    (E : ∀ i j, Set (X i→Option (X j))) (R : ∀ i, X i→X i→Prop)
    (hR : Preserves A E R) {i : I} {B : Set (X i)} (hB : Generated A E i B) :
    ∀ x y, R i x y → (x∈B ↔ y∈B) := by
  induction hB with
  | pin hp =>
    intro x y h
    exact hR.1 _ x y h _ hp
  | all i => intro x y h; simp
  | compl hb ih =>
    intro x y h
    exact not_congr (ih x y h)
  | inter hb hc ih1 ih2 =>
    intro x y h
    exact and_congr (ih1 x y h) (ih2 x y h)
  | domain hf =>
    intro x y h
    exact (hR.2 _ _ _ hf x y h).1
  | pull hf hb ih =>
    intro x y h
    have hsec := hR.2 _ _ _ hf x y h
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨v,hv⟩ := hsec.1.mp ⟨u,he⟩
      exact ⟨v,(ih u v (hsec.2 u v he hv)).mp hu,hv⟩
    · rintro ⟨v,hv,he⟩
      obtain ⟨u,hu⟩ := hsec.1.mpr ⟨v,he⟩
      exact ⟨u,(ih u v (hsec.2 u v hu he)).mpr hv,hu⟩

theorem greatest_exact_kernel (A : ∀ i, Set (Set (X i)))
    (E : ∀ i j, Set (X i→Option (X j))) (R : ∀ i, X i→X i→Prop)
    (hR : Preserves A E R) :
    ∀ i x y, R i x y → ObsEq A E i x y := by
  intro i x y h B hb
  exact generated_saturated A E R hR hb x y h

def Record (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) (x : X i) : Set (Set (X i)) := {B | Generated A E i B ∧ x∈B}

theorem record_eq_iff (A : ∀ i, Set (Set (X i))) (E : ∀ i j, Set (X i→Option (X j)))
    (i : I) (x y : X i) : Record A E i x=Record A E i y ↔ ObsEq A E i x y := by
  constructor
  · intro h B hb
    have h1 : B∈Record A E i x ↔ B∈Record A E i y := by rw [h]
    exact ⟨fun hx => (h1.mp ⟨hb,hx⟩).2,fun hy => (h1.mpr ⟨hb,hy⟩).2⟩
  · intro h
    ext B
    constructor
    · rintro ⟨hb,hx⟩; exact ⟨hb,(h B hb).mp hx⟩
    · rintro ⟨hb,hy⟩; exact ⟨hb,(h B hb).mpr hy⟩
end Tests

section Factor
variable {X Q Y : Type*}
theorem surjective_factor (q : X→Q) (p : X→Y) (hq : Function.Surjective q)
    (h : ∀ x y, q x=q y → p x=p y) :
    ∃! f : Q→Y, ∀ x, f (q x)=p x := by
  classical
  choose s hs using hq
  let f := fun b=>p (s b)
  have hf : ∀ x, f (q x)=p x := fun x=>h _ _ (hs (q x))
  refine ⟨f,hf,?_⟩
  intro g hg
  funext b
  calc
    g b=g (q (s b)) := congrArg g (hs b).symm
    _=p (s b) := hg _
    _=f b := rfl

def RelatedOption (R : Y→Y→Prop) (a b : Option Y) : Prop :=
  match a,b with
  | none,none => True
  | some x,some y => R x y
  | _,_ => False

theorem relatedOption_trans {R : Y→Y→Prop}
    (hR : ∀ x y z, R x y → R y z → R x z)
    {a b c : Option Y} (ha : RelatedOption R a b) (hb : RelatedOption R b c) :
    RelatedOption R a c := by
  cases a <;> cases b <;> cases c <;> simp_all [RelatedOption]
  exact hR _ _ _ ha hb

theorem binary_sections_strong {A B C : Type*} (f : A→B→Option C)
    (RA : A→A→Prop) (RB : B→B→Prop) (RC : C→C→Prop)
    (ht : ∀ x y z, RC x y → RC y z → RC x z)
    (hA : ∀ a a', RA a a' → ∀ b, RelatedOption RC (f a b) (f a' b))
    (hB : ∀ b b', RB b b' → ∀ a, RelatedOption RC (f a b) (f a b'))
    (a a' : A) (b b' : B) (ha : RA a a') (hb : RB b b') :
    RelatedOption RC (f a b) (f a' b') :=
  relatedOption_trans ht (hA a a' ha b) (hB b b' hb a')
end Factor

end Accord

namespace Accord
section Frames
variable {R : Type*}
def FrameProfile (op : R→R→Option R) (F : Set R) (x : R) : Set R :=
  {a∈F | ∃ y, op x a=some y}

theorem frame_update (op : R→R→Option R) (F : Set R)
    (hassoc : ∀ x a b, (op x a).bind (fun r=>op r b)=(op a b).bind (op x))
    (hclosed : ∀ a∈F,∀ b∈F,∀ c,op a b=some c→c∈F)
    (x a y : R) (ha : a∈F) (hy : op x a=some y) :
    FrameProfile op F y = {b∈F | ∃ c∈FrameProfile op F x,op a b=some c} := by
  ext b
  have h := hassoc x a b
  rw [hy] at h
  change op y b=(op a b).bind (op x) at h
  constructor
  · rintro ⟨hb,w,hw⟩
    cases hc : op a b with
    | none => simp [hc,hw] at h
    | some c =>
      have hs : op x c=some w := by simpa [hc,hw] using h.symm
      exact ⟨hb,c,⟨hclosed a ha b hb c hc,w,hs⟩,hc⟩
  · rintro ⟨hb,c,⟨hc,w,hw⟩,hab⟩
    exact ⟨hb,w,by simpa [hab,hw] using h⟩

theorem frame_inclusion_transfer (op : R→R→Option R) (F : Set R)
    (hassoc : ∀ x a b, (op x a).bind (fun r=>op r b)=(op a b).bind (op x))
    (hc : ∀ a∈F,∀ b∈F,∀ c,op a b=some c→c∈F)
    (x y a x' : R) (ha : a∈F) (hx' : op x a=some x')
    (hxy : FrameProfile op F x ⊆ FrameProfile op F y) :
    ∃ y',op y a=some y' ∧ FrameProfile op F x'⊆FrameProfile op F y' := by
  obtain ⟨_,y',hy'⟩ := hxy (show a∈FrameProfile op F x from ⟨ha,x',hx'⟩)
  refine ⟨y',hy',?_⟩
  rw [frame_update op F hassoc hc x a x' ha hx',frame_update op F hassoc hc y a y' ha hy']
  rintro b ⟨hb,c,hcx,h'⟩
  exact ⟨hb,c,hxy hcx,h'⟩

theorem frame_equality_transfer (op : R→R→Option R) (F : Set R)
    (hassoc : ∀ x a b, (op x a).bind (fun r=>op r b)=(op a b).bind (op x))
    (hc : ∀ a∈F,∀ b∈F,∀ c,op a b=some c→c∈F)
    (x y a : R) (ha : a∈F) (hxy : FrameProfile op F x=FrameProfile op F y) :
    RelatedOption (fun u v=>FrameProfile op F u=FrameProfile op F v) (op x a) (op y a) := by
  cases hx : op x a with
  | none =>
    cases hy : op y a with
    | none => trivial
    | some y' =>
      have hmem : a∈FrameProfile op F y := ⟨ha,y',hy⟩
      rw [←hxy] at hmem
      obtain ⟨_,z,hz⟩ := hmem
      simp [hx] at hz
  | some x' =>
    obtain ⟨y',hy',_⟩ := frame_inclusion_transfer op F hassoc hc x y a x' ha hx hxy.le
    rw [hy']
    change FrameProfile op F x'=FrameProfile op F y'
    rw [frame_update op F hassoc hc x a x' ha hx,frame_update op F hassoc hc y a y' ha hy',hxy]
end Frames

section Release
variable {X Y : Type*}
def ReleaseExact (qX : X→Set Unit) (qY : Y→Set Unit)
    (f : X→Option Y) : Prop :=
  ∀ a b, qY a=qY b →
    ((∃ x,f x=some a)↔(∃ y,f y=some b)) ∧
    ∀ x y,f x=some a→f y=some b→qX x=qX y

theorem partial_inverse_grade {Q T : Type*} (f : X→Option Y) (g : Y→Option X)
    (qX : X→Q) (qY : Y→T)
    (hinv : ∀ x y, f x=some y↔g y=some x) :
    (∀ a b, qY a=qY b → RelatedOption (fun x y=>qX x=qX y) (g a) (g b)) ↔
    ((∀ a b, qY a=qY b → ((∃ x,f x=some a)↔(∃ y,f y=some b))) ∧
     ∀ x y a b,f x=some a→f y=some b→qY a=qY b→qX x=qX y) := by
  constructor
  · intro h
    constructor
    · intro a b hq
      have h' := h a b hq
      constructor
      · rintro ⟨x,hx⟩
        have hg := (hinv x a).mp hx
        rw [hg] at h'
        cases hb : g b with
        | none => simp [hb,RelatedOption] at h'
        | some y => exact ⟨y,(hinv y b).mpr hb⟩
      · rintro ⟨y,hy⟩
        have hg := (hinv y b).mp hy
        rw [hg] at h'
        cases ha : g a with
        | none => simp [ha,RelatedOption] at h'
        | some x => exact ⟨x,(hinv x a).mpr ha⟩
    · intro x y a b hx hy hq
      have hh := h a b hq
      rw [(hinv x a).mp hx,(hinv y b).mp hy] at hh
      exact hh
  · rintro ⟨hd,hr⟩ a b hq
    cases ha : g a with
    | none =>
      cases hb : g b with
      | none => trivial
      | some y =>
        obtain ⟨x,hx⟩ := (hd a b hq).mpr ⟨y,(hinv y b).mpr hb⟩
        have hc := (hinv x a).mp hx
        simp [ha] at hc
    | some x =>
      obtain ⟨y,hy⟩ := (hd a b hq).mp ⟨x,(hinv x a).mpr ha⟩
      rw [(hinv y b).mp hy]
      exact hr x y a b ((hinv x a).mpr ha) hy hq

def SmallFrame : Set ℕ := {a | a=0∨2≤a∧a≤5}
def SmallProfile (x : ℕ) : Set ℕ := {a∈SmallFrame | x+a≤5}

theorem small_top_collapsed : SmallProfile 4=SmallProfile 5 := by
  ext a
  simp only [SmallProfile,SmallFrame,mem_setOf_eq]
  omega

theorem small_preimages_distinct : SmallProfile 2≠SmallProfile 3 := by
  intro h
  have ha : 3∈SmallProfile 2 := by norm_num [SmallProfile,SmallFrame]
  rw [h] at ha
  norm_num [SmallProfile,SmallFrame] at ha

theorem small_add2_domain_saturated (x y : ℕ) (h : SmallProfile x=SmallProfile y) :
    2≤x ↔ 2≤y := by
  have htest : 4∈SmallProfile x ↔ 4∈SmallProfile y := by rw [h]
  simp only [SmallProfile,SmallFrame,mem_setOf_eq] at htest
  omega

theorem total_amount_release_distinguishes (x y : ℕ) (h : ∀ a : ℕ,a≤x↔a≤y) : x=y :=
  le_antisymm ((h x).mp le_rfl) ((h y).mpr le_rfl)

end Release

section Translation
variable {X : Type*} [AddCommGroup X]
def Displacement (C : Set X) (V : AddSubgroup X) (x : X) : Set X :=
  {v∈V | x+v∈C}

theorem displacement_update (C : Set X) (V : AddSubgroup X) (x v : X) (hv : v∈V) :
    Displacement C V (x+v)={w | v+w∈Displacement C V x} := by
  ext w
  constructor
  · rintro ⟨hw,hc⟩
    exact ⟨V.add_mem hv hw,by simpa [add_assoc] using hc⟩
  · rintro ⟨hw,hc⟩
    have hw' : w∈V := by
      have ht := V.sub_mem hw hv
      rw [show (v+w)-v=w by abel] at ht
      exact ht
    exact ⟨hw',by simpa [add_assoc] using hc⟩

def WordDefined (C : Set X) (V : AddSubgroup X) (x : X) : List X→Prop
  | [] => True
  | v::w => v∈Displacement C V x ∧ WordDefined C V (x+v) w

theorem same_profile_words (C : Set X) (V : AddSubgroup X) (w : List X)
    (x y : X) (h : Displacement C V x=Displacement C V y) :
    WordDefined C V x w↔WordDefined C V y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons v w ih =>
    change (v∈Displacement C V x ∧ WordDefined C V (x+v) w) ↔
      (v∈Displacement C V y ∧ WordDefined C V (y+v) w)
    constructor
    · rintro ⟨hv,hw⟩
      have hv' : v∈Displacement C V y := by rwa [←h]
      have he : Displacement C V (x+v)=Displacement C V (y+v) := by
        rw [displacement_update C V x v hv.1,displacement_update C V y v hv'.1,h]
      exact ⟨hv',(ih _ _ he).mp hw⟩
    · rintro ⟨hv,hw⟩
      have hv' : v∈Displacement C V x := by rwa [h]
      have he : Displacement C V (x+v)=Displacement C V (y+v) := by
        rw [displacement_update C V x v hv'.1,displacement_update C V y v hv.1,h]
      exact ⟨hv',(ih _ _ he).mpr hw⟩

theorem frame_words_converse (C : Set X) (V : AddSubgroup X) (x y : X)
    (h : ∀ w, WordDefined C V x w↔WordDefined C V y w) :
    Displacement C V x=Displacement C V y := by
  ext v
  simpa [WordDefined] using h [v]

theorem two_order_exact (C : Set X) (V : AddSubgroup X) (x u v : X) :
    WordDefined C V x [u,v] ∧ WordDefined C V x [v,u] ↔
      u∈Displacement C V x ∧ v∈Displacement C V x ∧ u+v∈Displacement C V x := by
  simp only [WordDefined,and_true]
  constructor
  · rintro ⟨⟨hu,hv⟩,⟨hv',hu'⟩⟩
    exact ⟨hu,hv',V.add_mem hu.1 hv.1,by simpa [add_assoc] using hv.2⟩
  · rintro ⟨hu,hv,h⟩
    exact ⟨⟨hu,hv.1,by simpa [add_assoc] using h.2⟩,
      ⟨hv,hu.1,by simpa [add_assoc,add_comm,add_left_comm] using h.2⟩⟩

end Translation
end Accord

namespace Accord
section Geometry
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem finite_small_positive (s : Finset I) (b d : I→ℝ)
    (hb : ∀ i∈s,0<b i) (hd : ∀ i∈s,0≤d i) :
    ∃ ε : ℝ,0<ε ∧ ∀ i∈s,ε*d i<b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert i s hi ih =>
    obtain ⟨ε,hε,hn⟩ := ih (fun j hj=>hb j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hd j (Finset.mem_insert_of_mem hj))
    have hbi : 0<b i := hb _ (Finset.mem_insert_self _ _)
    have hdi : 0≤d i := hd _ (Finset.mem_insert_self _ _)
    let δ := min ε (b i/(2*(d i+1)))
    have hδ : 0<δ := by dsimp [δ]; positivity
    refine ⟨δ,hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hjs
    · have h1 : δ≤b j/(2*(d j+1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0<2*(d j+1))).mp h1
      nlinarith
    · have h1 : δ≤ε := min_le_left _ _
      exact (mul_le_mul_of_nonneg_right h1 (hd j hj)).trans_lt (hn j hjs)

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

def PolyDomain (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) : Set E :=
  {x | ∀ i, a i x≤b i}

def ShiftProfile (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) (V : Submodule ℝ E) (x : E) : Set E :=
  {v∈V | x+v∈PolyDomain a b}

theorem facet_separator_pos (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) (V : Submodule ℝ E)
    (L : E→ₗ[ℝ]Q) (j : I) (c k w : E)
    (hj : a j c=b j) (hstrict : ∀ i, i≠j→a i c<b i)
    (hwV : w∈V) (hw : a j w=1) (hk : L k=0) (hpos : 0<a j k) :
    ∃ x∈PolyDomain a b,∃ y∈PolyDomain a b,
      L x=L y ∧ ShiftProfile a b V x≠ShiftProfile a b V y := by
  let d := a j k
  let n := -(d+1) • w
  let u := (d/2+1) • w
  have hd : 0<d := hpos
  have hn : a j n=-(d+1) := by simp [n,hw]
  have hu : a j u=d/2+1 := by simp [u,hw]
  have hnk : a j (n+k) = -1 := by rw [map_add,hn]; dsimp [d]; ring
  have hnu : a j (n+u) = -d/2 := by rw [map_add,hn,hu]; ring
  have hnku : a j (n+k+u)=d/2 := by rw [map_add,hnk,hu]; ring
  let slack := fun i : I => if i=j then 1 else b i-a i c
  let mag := fun i : I => |a i n|+|a i (n+k)|+|a i (n+u)|
  have hslack : ∀ i∈Finset.univ,0<slack i := by
    intro i _
    by_cases h : i=j
    · simp [slack,h]
    · simp only [slack,if_neg h]
      linarith [hstrict i h]
  obtain ⟨ε,hε,hsmall⟩ := finite_small_positive Finset.univ slack mag hslack
    (by intro i _; dsimp [mag]; positivity)
  have hC (z : E) (hz : a j z≤0) (hmag : ∀ i, abs (a i z) ≤ mag i) :
      c+ε • z∈PolyDomain a b := by
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hi : i=j
    · subst i
      rw [hj]
      have := mul_nonpos_of_nonneg_of_nonpos hε.le hz
      linarith
    · have hs := hsmall i (Finset.mem_univ i)
      simp only [slack,if_neg hi] at hs
      have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hmag i)) hε.le
      linarith
  have hnC := hC n (by rw [hn]; linarith) (by intro i; dsimp [mag]; have := abs_nonneg (a i (n+k)); have := abs_nonneg (a i (n+u)); linarith)
  have hnkC := hC (n+k) (by rw [hnk]; norm_num) (by intro i; dsimp [mag]; have := abs_nonneg (a i n); have := abs_nonneg (a i (n+u)); linarith)
  have hnuC := hC (n+u) (by rw [hnu]; linarith) (by intro i; dsimp [mag]; have := abs_nonneg (a i n); have := abs_nonneg (a i (n+k)); linarith)
  refine ⟨c+ε • n,hnC,c+ε • (n+k),hnkC,?_,?_⟩
  · simp [map_add,map_smul,hk]
  · intro he
    have hvV : ε • u∈V := V.smul_mem _ (V.smul_mem _ hwV)
    have hmem : ε • u∈ShiftProfile a b V (c+ε • n) := by
      refine ⟨hvV,?_⟩
      rw [show (c+ε • n)+ε • u=c+ε • (n+u) by simp only [smul_add,add_assoc]]
      exact hnuC
    rw [he] at hmem
    have hfail := hmem.2 j
    rw [show (c+ε • (n+k))+ε • u=c+ε • (n+k+u) by simp only [smul_add,add_assoc],
      map_add,map_smul,smul_eq_mul,hj,hnku] at hfail
    have hp : 0<ε*(d/2) := mul_pos hε (by positivity)
    linarith

theorem visible_facet_separator (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) (V : Submodule ℝ E)
    (L : E→ₗ[ℝ]Q) (j : I) (c k : E)
    (hj : a j c=b j) (hstrict : ∀ i, i≠j→a i c<b i)
    (hv : ∃ w∈V,a j w≠0) (hk : L k=0) (hne : a j k≠0) :
    ∃ x∈PolyDomain a b,∃ y∈PolyDomain a b,
      L x=L y ∧ ShiftProfile a b V x≠ShiftProfile a b V y := by
  obtain ⟨w,hw,hwne⟩ := hv
  let w' := (a j w)⁻¹ • w
  have hwV : w'∈V := V.smul_mem _ hw
  have hw1 : a j w'=1 := by simp [w',hwne]
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · exact facet_separator_pos a b V L j c (-k) w' hj hstrict hwV hw1
      (by simp [hk]) (by simpa using neg_pos.mpr hneg)
  · exact facet_separator_pos a b V L j c k w' hj hstrict hwV hw1 hk hpos

omit [Fintype I] [DecidableEq I] in
theorem visible_facets_sufficient (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) (V : Submodule ℝ E)
    (L : E→ₗ[ℝ]Q)
    (h : ∀ k,L k=0→∀ j,(∃ v∈V,a j v≠0)→a j k=0) :
    ∀ x∈PolyDomain a b,∀ y∈PolyDomain a b,L x=L y→
      ShiftProfile a b V x=ShiftProfile a b V y := by
  intro x hx y hy he
  have hk : L (x-y)=0 := by rw [map_sub,he,sub_self]
  have hv : ∀ i,(∃ v∈V,a i v≠0)→a i x=a i y := by
    intro i hi
    have hh := h (x-y) hk i hi
    rw [map_sub,sub_eq_zero] at hh
    exact hh
  ext v
  constructor <;> intro hmem
  · refine ⟨hmem.1,?_⟩
    intro i
    by_cases hi : ∃ w∈V,a i w≠0
    · have hn := hmem.2 i
      rwa [map_add,←hv i hi,←map_add]
    · have hzero : a i v=0 := by by_contra hz; exact hi ⟨v,hmem.1,hz⟩
      simpa [map_add,hzero] using hy i
  · refine ⟨hmem.1,?_⟩
    intro i
    by_cases hi : ∃ w∈V,a i w≠0
    · have hn := hmem.2 i
      rwa [map_add,hv i hi,←map_add]
    · have hzero : a i v=0 := by by_contra hz; exact hi ⟨v,hmem.1,hz⟩
      simpa [map_add,hzero] using hx i

theorem visible_facets_exact (a : I→E→ₗ[ℝ]ℝ) (b : I→ℝ) (V : Submodule ℝ E)
    (L : E→ₗ[ℝ]Q)
    (hfacet : ∀ j,∃ c,a j c=b j ∧ ∀ i,i≠j→a i c<b i) :
    (∀ k,L k=0→∀ j,(∃ v∈V,a j v≠0)→a j k=0) ↔
    (∀ x∈PolyDomain a b,∀ y∈PolyDomain a b,L x=L y→
      ShiftProfile a b V x=ShiftProfile a b V y) := by
  constructor
  · exact visible_facets_sufficient a b V L
  · intro h k hk j hv
    by_contra hn
    obtain ⟨c,hc,hstrict⟩ := hfacet j
    obtain ⟨x,hx,y,hy,he,hne⟩ := visible_facet_separator a b V L j c k hc hstrict hv hk hn
    exact hne (h x hx y hy he)
end Geometry
end Accord

namespace Accord
section Fix
variable {X Q : Type*}

theorem finite_fibre_chain_common (q : X→Q)
    (hf : ∀ y, (q ⁻¹' {y}).Finite)
    (C : Set (Set X)) (hc : IsChain (fun A B=>A⊆B) C) (hne : C.Nonempty)
    (y : Q) (h : ∀ A∈C, y∈q '' A) :
    ∃ x, q x=y ∧ ∀ A∈C,x∈A := by
  let T := (fun A : Set X=>A ∩ q ⁻¹' {y}) '' C
  have hfin : T.Finite := (hf y).powerset.subset (by
    rintro B ⟨A,_,rfl⟩
    exact inter_subset_right)
  have hT : T.Nonempty := hne.image _
  obtain ⟨B,hB⟩ := hfin.exists_minimal hT
  obtain ⟨A0,hA0,hAeq⟩ := hB.1
  obtain ⟨x,hx,hxy⟩ := h A0 hA0
  refine ⟨x,hxy,?_⟩
  have hxB : x∈B := by rw [←hAeq]; exact ⟨hx,hxy⟩
  intro A hA
  rcases hc.total hA0 hA with hsub|hsub
  · exact hsub hx
  · have ht : A∩q ⁻¹' {y}∈T := ⟨A,hA,rfl⟩
    have hs : A∩q ⁻¹' {y}⊆B := by
      rw [←hAeq]
      exact inter_subset_inter_left _ hsub
    have he := hB.eq_of_le ht hs
    rw [←he] at hxB
    exact hxB.1

theorem quotient_lfp_exact (q : X→Q) (hq : Function.Surjective q)
    (F : Set X→o Set X) (G : Set Q→o Set Q) (h : ∀ A,q '' F A=G (q '' A)) :
    q '' F.lfp=G.lfp := by
  apply Subset.antisymm
  · have hp : F (q ⁻¹' G.lfp) ⊆ q ⁻¹' G.lfp := by
      intro x hx
      have hm : q x∈q '' F (q ⁻¹' G.lfp) := ⟨x,hx,rfl⟩
      rw [h,image_preimage_eq _ hq,G.map_lfp] at hm
      exact hm
    have hle := F.lfp_le hp
    rintro y ⟨x,hx,rfl⟩
    exact hle hx
  · apply G.lfp_le
    rw [←h,F.map_lfp]

theorem quotient_gfp_forward (q : X→Q) (F : Set X→o Set X) (G : Set Q→o Set Q)
    (h : ∀ A,q '' F A=G (q '' A)) : q '' F.gfp⊆G.gfp := by
  apply G.le_gfp
  rw [←h,F.map_gfp]

theorem quotient_gfp_finite_fibre (q : X→Q) (hq : Function.Surjective q)
    (hf : ∀ y,(q ⁻¹' {y}).Finite)
    (F : Set X→o Set X) (G : Set Q→o Set Q)
    (h : ∀ A,q '' F A=G (q '' A)) :
    q '' F.gfp=G.gfp := by
  let S : Set (Set X) := {A | F Aᶜ⊆Aᶜ ∧ q '' Aᶜ=G.gfp}
  let A0 := q ⁻¹' G.gfp
  have hc0 : q '' A0=G.gfp := image_preimage_eq _ hq
  have hp0 : F A0⊆A0 := by
    intro x hx
    have hmem : q x∈q '' F A0 := ⟨x,hx,rfl⟩
    rw [h,hc0,G.map_gfp] at hmem
    exact hmem
  have hn0 : A0ᶜ∈S := by
    change F ((A0ᶜ)ᶜ)⊆(A0ᶜ)ᶜ ∧ q '' ((A0ᶜ)ᶜ)=G.gfp
    simpa only [compl_compl] using And.intro hp0 hc0
  have hchain : ∀ C⊆S, IsChain (fun A B : Set X=>A⊆B) C→C.Nonempty→
      ∃ U∈S,∀ A∈C,A⊆U := by
    intro C hCS hc hne
    let U := ⋃₀ C
    refine ⟨U,?_,fun A hA=>subset_sUnion_of_mem hA⟩
    change F Uᶜ⊆Uᶜ ∧ q '' Uᶜ=G.gfp
    constructor
    · intro x hx hxu
      obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hxu
      have hsub : Uᶜ⊆Aᶜ := compl_subset_compl.mpr (subset_sUnion_of_mem hA)
      exact (hCS hA).1 (F.monotone hsub hx) hxA
    · apply Subset.antisymm
      · rintro y ⟨x,hx,rfl⟩
        obtain ⟨A,hA⟩ := hne
        have hx' : x∈Aᶜ := (compl_subset_compl.mpr (subset_sUnion_of_mem hA)) hx
        have hh : q x∈q '' Aᶜ := ⟨x,hx',rfl⟩
        rwa [(hCS hA).2] at hh
      · intro y hy
        let T := (fun A : Set X=>Aᶜ) '' C
        have hT : IsChain (fun A B : Set X=>A⊆B) T := by
          rintro A ⟨A',hA',rfl⟩ B ⟨B',hB',rfl⟩ _
          rcases hc.total hA' hB' with hsub|hsub
          · exact Or.inr (compl_subset_compl.mpr hsub)
          · exact Or.inl (compl_subset_compl.mpr hsub)
        have hnon : T.Nonempty := hne.image _
        have hmeet : ∀ A∈T,y∈q '' A := by
          rintro A ⟨B,hB,rfl⟩
          rwa [(hCS hB).2]
        obtain ⟨x,hxy,hx⟩ := finite_fibre_chain_common q hf T hT hnon y hmeet
        refine ⟨x,?_,hxy⟩
        intro hxu
        obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hxu
        exact (hx Aᶜ ⟨A,hA,rfl⟩) hxA
  obtain ⟨M,_,hM⟩ := zorn_subset_nonempty S hchain A0ᶜ hn0
  let A := Mᶜ
  have hA : F A⊆A ∧ q '' A=G.gfp := hM.1
  have hFA : q '' F A=G.gfp := by rw [h,hA.2,G.map_gfp]
  have hFpre : F (F A)⊆F A := F.monotone hA.1
  have hFC : (F A)ᶜ∈S := by
    change F ((F A)ᶜ)ᶜ⊆((F A)ᶜ)ᶜ ∧ q '' ((F A)ᶜ)ᶜ=G.gfp
    simpa only [compl_compl] using And.intro hFpre hFA
  have hinc : M⊆(F A)ᶜ := by
    have hh := compl_subset_compl.mpr hA.1
    simpa only [A,compl_compl] using hh
  have heq := hM.eq_of_le hFC hinc
  have he : A=F A := by
    apply compl_injective
    simpa only [A,compl_compl] using heq
  apply Subset.antisymm (quotient_gfp_forward q F G h)
  have hAF : A⊆F.gfp := F.le_gfp he.le
  rw [←hA.2]
  exact image_mono hAF

noncomputable def ShiftFibre (q : X→Q) (b : Q) (seq : ℕ→X) (x : X) : X := by
  classical
  exact if h : x∈range seq then seq (Classical.choose h+1)
    else if q x=b then seq 0 else x

theorem shift_fibre_on_seq (q : X→Q) (b : Q) (seq : ℕ→X)
    (he : Function.Injective seq) (n : ℕ) :
    ShiftFibre q b seq (seq n)=seq (n+1) := by
  classical
  have h : seq n∈range seq := ⟨n,rfl⟩
  unfold ShiftFibre
  rw [dif_pos h]
  have hh := he (Classical.choose_spec h)
  rw [hh]

theorem shift_fibre_same_q (q : X→Q) (b : Q) (seq : ℕ→X)
    (hs : ∀ n,q (seq n)=b) (x : X) : q (ShiftFibre q b seq x)=q x := by
  classical
  unfold ShiftFibre
  split_ifs with h h'
  · rw [hs]
    rw [←Classical.choose_spec h,hs]
  · rw [hs,h']
  · rfl

theorem shift_fibre_image_range (q : X→Q) (b : Q) (seq : ℕ→X)
    {x : X} (h : q x=b) : ShiftFibre q b seq x∈range seq := by
  classical
  unfold ShiftFibre
  split_ifs
  · exact mem_range_self _
  · exact mem_range_self _

def ImageOp (f : X→X) : Set X→o Set X :=
  ⟨fun A=>f '' A,fun _ _ h=>image_mono h⟩

theorem shift_fibre_no_fixed_witness (q : X→Q) (b : Q) (seq : ℕ→X)
    (he : Function.Injective seq) (hs : ∀ n,q (seq n)=b)
    (A : Set X) (hA : ShiftFibre q b seq '' A=A) :
    b∉q '' A := by
  classical
  rintro ⟨x,hx,hxb⟩
  have hr (x : X) (hx : x∈A) (hxb : q x=b) : x∈range seq := by
    rw [←hA] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hzq : q z=b := by rwa [shift_fibre_same_q q b seq hs] at hxb
    exact shift_fibre_image_range q b seq hzq
  obtain ⟨n,rfl⟩ := hr x hx hxb
  have hne : ∃ n, seq n∈A := ⟨n,hx⟩
  let k := Nat.find hne
  have hk : seq k∈A := Nat.find_spec hne
  rw [←hA] at hk
  obtain ⟨z,hz,hze⟩ := hk
  have hzq : q z=b := by
    calc
      q z=q (ShiftFibre q b seq z) := (shift_fibre_same_q q b seq hs z).symm
      _=b := by rw [hze,hs]
  obtain ⟨m,rfl⟩ := hr z hz hzq
  rw [shift_fibre_on_seq q b seq he] at hze
  have hkm : m + 1 = k := he hze
  have hmin : k ≤ m := Nat.find_min' hne hz
  omega

theorem infinite_fibre_gfp_obstruction (q : X→Q) (b : Q)
    (hinf : (q ⁻¹' {b}).Infinite) :
    ∃ F : Set X→o Set X,
      (∀ A,q '' F A=q '' A) ∧ b∉q '' F.gfp := by
  let emb := hinf.natEmbedding
  let seq : ℕ→X := fun n=>(emb n).val
  have hs : ∀ n,q (seq n)=b := fun n=>(emb n).property
  have he : Function.Injective seq := fun i j h=>emb.injective (Subtype.ext h)
  let F := ImageOp (ShiftFibre q b seq)
  refine ⟨F,?_,?_⟩
  · intro A
    change q '' (ShiftFibre q b seq '' A)=q '' A
    rw [image_image]
    congr 1
    funext x
    exact shift_fibre_same_q q b seq hs x
  · apply shift_fibre_no_fixed_witness q b seq he hs F.gfp
    exact F.map_gfp

theorem finite_fibre_universal_gfp_iff (q : X→Q) (hq : Function.Surjective q) :
    (∀ y,(q ⁻¹' {y}).Finite) ↔
    (∀ F : Set X→o Set X,∀ G : Set Q→o Set Q,
        (∀ A,q '' F A=G (q '' A))→q '' F.gfp=G.gfp) := by
  constructor
  · intro hf F G h
    exact quotient_gfp_finite_fibre q hq hf F G h
  · intro h y
    by_contra hn
    have hi : (q ⁻¹' {y}).Infinite := hn
    obtain ⟨F,hF,hno⟩ := infinite_fibre_gfp_obstruction q y hi
    have he := h F OrderHom.id hF
    have hG : (OrderHom.id : Set Q→o Set Q).gfp=univ :=
      le_antisymm (subset_univ _) (OrderHom.le_gfp _ le_rfl)
    rw [hG] at he
    exact hno (by rw [he]; trivial)
end Fix
end Accord

namespace Accord
section Measure
open MeasureTheory
variable {X Q Y A : Type*} [MeasurableSpace X] [MeasurableSpace Q]

def PullbackInfo (q : X→Q) : Prop :=
  ∀ B : Set X, MeasurableSet B ↔ ∃ C : Set Q, MeasurableSet C ∧ q ⁻¹' C=B

theorem pullback_info_space_iff (q : X→Q) :
    PullbackInfo q ↔ (inferInstance : MeasurableSpace X)=MeasurableSpace.comap q (inferInstance : MeasurableSpace Q) := by
  constructor
  · intro h
    apply MeasurableSpace.ext
    intro B
    exact (h B).trans MeasurableSpace.measurableSet_comap.symm
  · intro h B
    rw [←MeasurableSpace.measurableSet_comap]
    exact Iff.of_eq (congrArg (fun m=>@MeasurableSet X m B) h)

theorem pullback_info_q_measurable (q : X→Q) (h : PullbackInfo q) : Measurable q := by
  intro C hC
  exact (h _).mpr ⟨C,hC,rfl⟩

theorem pullback_event_saturated (q : X→Q) (h : PullbackInfo q)
    (B : Set X) (hB : MeasurableSet B) {x y : X} (he : q x=q y) :
    x∈B ↔ y∈B := by
  obtain ⟨C,_,hC⟩ := (h B).mp hB
  rw [←hC]
  change q x∈C ↔ q y∈C
  rw [he]

theorem measurable_choice_factor [MeasurableSpace Y] (q : X→Q) (p : X→Y)
    (hq : Function.Surjective q) (hinfo : PullbackInfo q)
    (hp : Measurable p)
    (hsep : ∀ u v : Y, (∀ B : Set Y, MeasurableSet B→(u∈B↔v∈B))→u=v) :
    ∃! f : Q→Y, Measurable f ∧ ∀ x,f (q x)=p x := by
  have hfibre : ∀ x y,q x=q y→p x=p y := by
    intro x y he
    apply hsep
    intro B hB
    exact pullback_event_saturated q hinfo _ (hp hB) he
  obtain ⟨f,hf,huniq⟩ := surjective_factor q p hq hfibre
  refine ⟨f,⟨?_,hf⟩,fun g hg=>huniq g hg.2⟩
  intro B hB
  obtain ⟨C,hC,he⟩ := (hinfo (p ⁻¹' B)).mp (hp hB)
  have hpre : q ⁻¹' (f ⁻¹' B)=q ⁻¹' C := by
    ext x
    rw [he]
    change f (q x)∈B↔p x∈B
    rw [hf]
  have hval := (Set.preimage_injective.mpr hq) hpre
  rwa [hval]

theorem pullback_choice_measurable [MeasurableSpace Y] (q : X→Q)
    (h : PullbackInfo q) (f : Q→Y) (hf : Measurable f) :
    Measurable (f ∘ q) := hf.comp (pullback_info_q_measurable q h)

theorem measurable_kernel_factor [MeasurableSpace A] (q : X→Q)
    (P : X→Measure A) (hq : Function.Surjective q) (hinfo : PullbackInfo q)
    (heval : ∀ B : Set A, MeasurableSet B→Measurable (fun x=>P x B)) :
    ∃! F : Q→Measure A,
      (∀ B : Set A,MeasurableSet B→Measurable (fun x=>F x B)) ∧
      ∀ x,F (q x)=P x := by
  have hfib : ∀ x y,q x=q y→P x=P y := by
    intro x y he
    apply Measure.ext
    intro B hB
    apply le_antisymm
    · by_contra! hlt
      let C : Set ENNReal := Iic (P y B)
      have hme : MeasurableSet C := measurableSet_Iic
      have htt := pullback_event_saturated q hinfo _ ((heval B hB) hme) he
      have hn : y∈(fun x=>P x B) ⁻¹' C := by
        change P y B≤P y B
        exact le_rfl
      have hx := htt.mpr hn
      exact (not_le_of_gt hlt) hx
    · by_contra! hlt
      let C : Set ENNReal := Iic (P x B)
      have hme : MeasurableSet C := measurableSet_Iic
      have htt := pullback_event_saturated q hinfo _ ((heval B hB) hme) he
      have hx : x∈(fun x=>P x B) ⁻¹' C := by
        change P x B≤P x B
        exact le_rfl
      have hy := htt.mp hx
      exact (not_le_of_gt hlt) hy
  obtain ⟨F,hF,huniq⟩ := surjective_factor q P hq hfib
  refine ⟨F,⟨?_,hF⟩,fun G hG=>huniq G hG.2⟩
  intro B hB T hT
  obtain ⟨C,hC,hpre⟩ := (hinfo ((fun x=>P x B) ⁻¹' T)).mp ((heval B hB) hT)
  have heq : q ⁻¹' ((fun z=>F z B) ⁻¹' T)=q ⁻¹' C := by
    ext x
    rw [hpre]
    change F (q x) B∈T↔P x B∈T
    rw [hF]
  have hval := (Set.preimage_injective.mpr hq) heq
  rwa [hval]

theorem exact_integral_pushforward (q : X→Q) (hinfo : PullbackInfo q)
    (μ : Measure X) (f : Q→ℝ) (hf : AEStronglyMeasurable f (Measure.map q μ)) :
    ∫ y,f y ∂Measure.map q μ = ∫ x,f (q x) ∂μ :=
  integral_map (pullback_info_q_measurable q hinfo).aemeasurable hf

end Measure

section Tables
variable {X Y : Type*}

def Rectangle (f : X→Y→ℝ) : Prop :=
  ∀ x x' y y',f x y+f x' y'=f x y'+f x' y

def AdditiveTable (f : X→Y→ℝ) : Prop :=
  ∃ u : X→ℝ,∃ v : Y→ℝ,∀ x y,f x y=u x+v y

theorem additive_rectangle (f : X→Y→ℝ) (h : AdditiveTable f) : Rectangle f := by
  obtain ⟨u,v,h⟩ := h
  intro x x' y y'
  rw [h,h,h,h]
  ring

theorem rectangle_additive (f : X→Y→ℝ) (x₀ : X) (y₀ : Y) (h : Rectangle f) :
    AdditiveTable f := by
  refine ⟨fun x=>f x y₀,fun y=>f x₀ y-f x₀ y₀,?_⟩
  intro x y
  linarith [h x x₀ y y₀]

theorem rectangle_additive_iff (f : X→Y→ℝ) (x₀ : X) (y₀ : Y) :
    Rectangle f↔AdditiveTable f :=
  ⟨rectangle_additive f x₀ y₀,additive_rectangle f⟩

theorem boolean_rectangle_one_factor (f : X→Y→ℝ)
    (hbool : ∀ x y,f x y=0∨f x y=1) (hr : Rectangle f) :
    (∀ x y y',f x y=f x y')∨(∀ x x' y,f x y=f x' y) := by
  classical
  by_cases h : ∃ x x' y,f x y≠f x' y
  · left
    obtain ⟨a,b,c,hd⟩ := h
    have hconst : ∀ d,f a d=f a c := by
      intro d
      have hrect := hr a b c d
      rcases hbool a c with h0|h0 <;> rcases hbool b c with h1|h1 <;>
        rcases hbool a d with h2|h2 <;> rcases hbool b d with h3|h3 <;>
        simp_all
      all_goals linarith
    intro x y y'
    linarith [hr a x y y',hconst y,hconst y']
  · right
    push_neg at h
    exact h

theorem one_factor_rectangle (f : X→Y→ℝ)
    (h : (∀ x y y',f x y=f x y')∨(∀ x x' y,f x y=f x' y)) :
    Rectangle f := by
  intro x x' y y'
  rcases h with h|h
  · rw [h x y y',h x' y' y]
  · rw [h x x' y,h x' x y']; ring

theorem boolean_additive_iff_one_factor (f : X→Y→ℝ) (x₀ : X) (y₀ : Y)
    (hbool : ∀ x y,f x y=0∨f x y=1) :
    AdditiveTable f↔((∀ x y y',f x y=f x y')∨(∀ x x' y,f x y=f x' y)) :=
  ⟨fun h=>boolean_rectangle_one_factor f hbool (additive_rectangle f h),
    fun h=>rectangle_additive f x₀ y₀ (one_factor_rectangle f h)⟩

theorem rectangle_mass_invariant (a b c d ε : ℝ) :
    (a+ε)+(b-ε)=a+b ∧ (c-ε)+(d+ε)=c+d ∧
    (a+ε)+(c-ε)=a+c ∧ (b-ε)+(d+ε)=b+d := by
  norm_num

theorem rectangle_score_difference (a b c d ε A B C D : ℝ) :
    ((a+ε)*A+(b-ε)*B+(c-ε)*C+(d+ε)*D)-
    ((a-ε)*A+(b+ε)*B+(c+ε)*C+(d-ε)*D)=
     2*ε*(A+D-B-C) := by ring

theorem aggregate_bit_choice_flip :
    ((1/2:ℝ)<3/4) ∧ (3/4:ℝ)<1 := by norm_num
end Tables
end Accord

namespace Accord
section Aggregate

theorem sum_table_second_difference (f u v : ℕ→ℝ) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m)
    (ha : ∀ i ≤ n, ∀ j ≤ m, f (i+j)=u i+v j)
    (s : ℕ) (hs : s+2 ≤ n+m) :
    f s+f (s+2)=2*f (s+1) := by
  let i := min s (n-1)
  let j := s-i
  have hi : i ≤ s := min_le_left _ _
  have hin : i+1 ≤ n := by dsimp [i]; have := min_le_right s (n-1); omega
  have hjm : j+1 ≤ m := by
    dsimp [j,i]
    by_cases h : s ≤ n-1
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (by omega : n-1 ≤ s)]; omega
  have hij : i+j=s := by dsimp [j]; omega
  have h00 := ha i (by omega) j (by omega)
  have h10 := ha (i+1) hin j (by omega)
  have h01 := ha i (by omega) (j+1) hjm
  have h11 := ha (i+1) hin (j+1) hjm
  rw [hij] at h00
  rw [show i+1+j=s+1 by omega] at h10
  rw [show i+(j+1)=s+1 by omega] at h01
  rw [show i+1+(j+1)=s+2 by omega] at h11
  linarith

theorem affine_from_second_difference (f : ℕ→ℝ) (N : ℕ)
    (h : ∀ s,s+2 ≤ N→ f s+f (s+2)=2*f (s+1)) :
    ∀ k ≤ N, f k=f 0+(k:ℝ)*(f 1-f 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h0 : k=0
    · subst k; norm_num
    · by_cases h1 : k=1
      · subst k; norm_num
      · let s := k-2
        have hsk : s+2=k := by dsimp [s]; omega
        have ha := ih s (by omega) (by omega)
        have hb := ih (s+1) (by omega) (by omega)
        have hr := h s (by omega)
        rw [hsk] at hr
        have hcast : (k:ℝ)=(s:ℝ)+2 := by exact_mod_cast hsk.symm
        rw [Nat.cast_add,Nat.cast_one] at hb
        rw [hcast]
        linarith

theorem sum_table_affine (f u v : ℕ→ℝ) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m)
    (ha : ∀ i ≤ n, ∀ j ≤ m, f (i+j)=u i+v j) :
    ∀ s ≤ n+m,  f s=f 0+(s:ℝ)*(f 1-f 0) :=
  affine_from_second_difference f (n+m) (sum_table_second_difference f u v n m hn hm ha)

def Threshold (s c : ℕ) : ℝ := if s≤c then 1 else 0

theorem threshold_difference (s c : ℕ) :
    Threshold s (c+1)-Threshold s c = (if s=c+1 then 1 else 0) := by
  unfold Threshold
  by_cases h : s≤c
  · have h' : s≤c+1 := by omega
    have hn : s≠c+1 := by omega
    simp [h,h',hn]
  · by_cases he : s=c+1
    · subst s; simp [h]
    · have h' : ¬s≤c+1 := by omega
      simp [h,h',he]

theorem threshold_zero (s : ℕ) : Threshold s 0=(if s=0 then 1 else 0) := by
  simp [Threshold]

theorem affine_functions_unique (a b c d : ℝ)
    (h0 : a=c) (h1 : a+b=c+d) : a=c ∧ b=d :=
  ⟨h0,by linarith⟩

end Aggregate

section Concrete
def Coupled (a b z : ℝ) : Prop :=
  0≤a∧a≤1∧0≤b∧b≤1∧1≤z∧z≤2∧a+b≤z

theorem separate_axis_one_same (a : ℝ) : Coupled a 0 1↔Coupled a 0 2 := by
  unfold Coupled
  norm_num
  intro h0 h1
  linarith

theorem separate_axis_two_same (b : ℝ) : Coupled 0 b 1↔Coupled 0 b 2 := by
  unfold Coupled
  norm_num
  intro h0 h1
  linarith

theorem coupled_joint_separates : ¬Coupled 1 1 1 ∧ Coupled 1 1 2 := by
  norm_num [Coupled]

theorem box_diagonal_interval {I : Type*} (x : I→ℝ) (m M t : ℝ)
    (hm : ∀ i,m≤x i) (hM : ∀ i,x i≤M)
    (ha : ∃ i,x i=m) (hb : ∃ i,x i=M) :
    (∀ i,0≤x i+t ∧ x i+t≤1)↔(-m≤t ∧ t≤1-M) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    have h1 := (h i).1
    have h2 := (h j).2
    rw [hi] at h1
    rw [hj] at h2
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩ i
    exact ⟨by linarith [hm i],by linarith [hM i]⟩

theorem effect_append_not_restored {E : Type*} (log : List E) (a b : E) :
    log++[a,b]≠log := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen

theorem mixed_prefix_obstruction :
    (0:ℤ)+1∈Set.Icc 0 1 ∧ (0:ℤ)+1-1∈Set.Icc 0 1 ∧
    ¬((0:ℤ)-1∈Set.Icc 0 1) := by norm_num

end Concrete
end Accord
