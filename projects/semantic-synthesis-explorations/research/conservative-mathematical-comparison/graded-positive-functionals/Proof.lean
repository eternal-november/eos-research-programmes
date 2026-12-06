import Mathlib

open Set
open scoped BigOperators
namespace MixedObservables
universe u v w z

section JoinGrade
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {Q : Type z} [CompleteLattice Q]

def Hit (r : X→Y→Prop) (f : Y→Q) (x : X) : Q :=
  sSup (f '' {y | r x y})

theorem hit_le_iff (r : X→Y→Prop) (f : Y→Q) (x : X) (a : Q) :
    Hit r f x≤a ↔∀ y,r x y→f y≤a := by
  constructor
  · intro h y hy
    exact (le_sSup (show f y∈f '' {y|r x y} from ⟨y,hy,rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy

theorem hit_ge_of_related (r : X→Y→Prop) (f : Y→Q) (x : X) (y : Y) (h : r x y) :
    f y≤Hit r f x := (hit_le_iff r f x _).mp le_rfl y h

theorem hit_mono (r : X→Y→Prop) (f g : Y→Q) (h : ∀ y,f y≤g y) (x : X) :
    Hit r f x≤Hit r g x :=
  (hit_le_iff r f x _).mpr (fun y hy=>(h y).trans (hit_ge_of_related r g x y hy))

theorem hit_relation_mono (r s : X→Y→Prop) (f : Y→Q) (h : ∀ x y,r x y→s x y) (x : X) :
    Hit r f x≤Hit s f x :=
  (hit_le_iff r f x _).mpr (fun y hy=>hit_ge_of_related s f x y (h x y hy))

theorem hit_empty (r : X→Y→Prop) (f : Y→Q) (x : X) (h : ∀ y,¬r x y) :
    Hit r f x=⊥ := by
  apply le_antisymm ((hit_le_iff r f x _).mpr (fun y hy=>False.elim (h y hy))) bot_le

theorem hit_id (f : X→Q) (x : X) : Hit (fun a b : X=>a=b) f x=f x := by
  apply le_antisymm
  · exact (hit_le_iff _ _ _ _).mpr (fun y hy=>by subst y; exact le_rfl)
  · exact hit_ge_of_related _ _ _ _ rfl

theorem hit_join {I : Type*} (r : X→Y→Prop) (f : I→Y→Q) (x : X) :
    Hit r (fun y=>⨆ i,f i y) x=⨆ i,Hit r (f i) x := by
  apply le_antisymm
  · apply (hit_le_iff _ _ _ _).mpr
    intro y hy
    apply iSup_le
    intro i
    exact (hit_ge_of_related r (f i) x y hy).trans (le_iSup (fun i=>Hit r (f i) x) i)
  · apply iSup_le
    intro i
    exact hit_mono r (f i) _ (fun y=>le_iSup (fun i=>f i y) i) x

def RelComp (r : X→Y→Prop) (s : Y→Z→Prop) : X→Z→Prop :=
  fun x z=>∃ y,r x y∧s y z

theorem hit_composition (r : X→Y→Prop) (s : Y→Z→Prop) (f : Z→Q) (x : X) :
    Hit (RelComp r s) f x=Hit r (fun y=>Hit s f y) x := by
  apply le_antisymm
  · apply (hit_le_iff _ _ _ _).mpr
    rintro z ⟨y,hy,hz⟩
    exact (hit_ge_of_related s f y z hz).trans (hit_ge_of_related r _ x y hy)
  · apply (hit_le_iff _ _ _ _).mpr
    intro y hy
    apply (hit_le_iff _ _ _ _).mpr
    intro z hz
    exact hit_ge_of_related _ f x z ⟨y,hy,hz⟩

theorem hit_eq_bot_iff (r : X→Y→Prop) (f : Y→Q) (x : X) :
    Hit r f x=⊥↔∀ y,r x y→f y=⊥ := by
  constructor
  · intro h y hy
    have hh := hit_ge_of_related r f x y hy
    rw [h] at hh
    exact le_antisymm hh bot_le
  · intro h
    exact le_antisymm ((hit_le_iff _ _ _ _).mpr (fun y hy=>by rw [h y hy])) bot_le

theorem hit_nonbot_iff (r : X→Y→Prop) (f : Y→Q) (x : X) :
    Hit r f x≠⊥↔∃ y,r x y∧f y≠⊥ := by
  classical
  constructor
  · intro h
    by_contra! hn
    apply h
    apply (hit_eq_bot_iff r f x).mpr
    exact hn
  · rintro ⟨y,hy,hf⟩ h
    exact hf ((hit_eq_bot_iff r f x).mp h y hy)

variable {R : Type*} [CompleteLattice R]

theorem hit_change_grade_exact (h : Q→R) (hh : ∀ S : Set Q,h (sSup S)=sSup (h '' S))
    (r : X→Y→Prop) (f : Y→Q) (x : X) :
    h (Hit r f x)=Hit r (fun y=>h (f y)) x := by
  unfold Hit
  rw [hh,Set.image_image]

theorem hit_change_grade_lax (h : Q→R) (hh : Monotone h)
    (r : X→Y→Prop) (f : Y→Q) (x : X) :
    Hit r (fun y=>h (f y)) x≤h (Hit r f x) :=
  (hit_le_iff _ _ _ _).mpr (fun y hy=>hh (hit_ge_of_related r f x y hy))

theorem all_hit_exact_forces_sup (h : Q→R)
    (hh : ∀ S : Set Q,h (Hit (fun (_ : Unit) y=>y∈S) id ()) =
                         Hit (fun (_ : Unit) y=>y∈S) h ()) :
    ∀ S : Set Q,h (sSup S)=sSup (h '' S) := by
  intro S
  have he := hh S
  simpa [Hit] using he

def WeightedHit (mul : Q→Q→Q) (k : X→Y→Q) (f : Y→Q) (x : X) : Q :=
  sSup (Set.range (fun y=>mul (k x y) (f y)))

theorem weighted_grade_exact (h : Q→R) (mq : Q→Q→Q) (mr : R→R→R)
    (hs : ∀ S : Set Q,h (sSup S)=sSup (h '' S))
    (hm : ∀ a b,h (mq a b)=mr (h a) (h b))
    (k : X→Y→Q) (f : Y→Q) (x : X) :
    h (WeightedHit mq k f x)=WeightedHit mr (fun x y=>h (k x y)) (fun y=>h (f y)) x := by
  unfold WeightedHit
  rw [hs]
  have he : h '' Set.range (fun y=>mq (k x y) (f y))=
      Set.range (fun y=>mr (h (k x y)) (h (f y))) := by
    ext a
    constructor
    · rintro ⟨b,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(hm _ _).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨mq (k x y) (f y),⟨y,rfl⟩,hm _ _⟩
  rw [he]

theorem weighted_grade_lax (h : Q→R) (mq : Q→Q→Q) (mr : R→R→R)
    (hh : Monotone h) (hm : ∀ a b,mr (h a) (h b)≤h (mq a b))
    (k : X→Y→Q) (f : Y→Q) (x : X) :
    WeightedHit mr (fun x y=>h (k x y)) (fun y=>h (f y)) x≤h (WeightedHit mq k f x) := by
  apply sSup_le
  rintro _ ⟨y,rfl⟩
  exact (hm _ _).trans (hh (le_sSup ⟨y,rfl⟩))

end JoinGrade

section BooleanGrade
variable {X : Type u} {Y : Type v}

def BHit (r : X→Y→Prop) (P : Set Y) (x : X) : Prop :=
  ∃ y,r x y∧y∈P

theorem bhit_union (r : X→Y→Prop) (P Q : Set Y) (x : X) :
    BHit r (P∪Q) x↔BHit r P x∨BHit r Q x := by
  constructor
  · rintro ⟨y,hy,hp|hq⟩
    · exact Or.inl ⟨y,hy,hp⟩
    · exact Or.inr ⟨y,hy,hq⟩
  · rintro (⟨y,hy,hp⟩|⟨y,hy,hq⟩)
    · exact ⟨y,hy,Or.inl hp⟩
    · exact ⟨y,hy,Or.inr hq⟩

theorem bhit_meet_lax (r : X→Y→Prop) (P Q : Set Y) (x : X) :
    BHit r (P∩Q) x→BHit r P x∧BHit r Q x := by
  rintro ⟨y,hy,hp,hq⟩
  exact ⟨⟨y,hy,hp⟩,⟨y,hy,hq⟩⟩

theorem bhit_meet_exact_iff (r : X→Y→Prop) (x : X) :
    (∀ P Q : Set Y,BHit r (P∩Q) x↔BHit r P x∧BHit r Q x)↔
       ∀ y z, r x y → r x z → y=z := by
  constructor
  · intro h y z hy hz
    obtain ⟨w,hw,hy',hz'⟩ := (h {y} {z}).mpr ⟨⟨y,hy,rfl⟩,⟨z,hz,rfl⟩⟩
    exact hy'.symm.trans hz'
  · intro h P Q
    refine ⟨bhit_meet_lax r P Q x,?_⟩
    rintro ⟨⟨y,hy,hp⟩,⟨z,hz,hq⟩⟩
    have he := h y z hy hz
    exact ⟨y,hy,hp,he.symm ▸ hq⟩

end BooleanGrade

section FiniteMeasure
variable {X : Type u} [Fintype X]

structure Prob (p : X→ℝ) : Prop where
  nonneg : ∀ x,0≤p x
  total : ∑ x,p x=1

def Avg (p f : X→ℝ) : ℝ := ∑ x,p x*f x
def Variance (p f : X→ℝ) : ℝ := Avg p (fun x=>(f x-Avg p f)^2)

theorem avg_linearity_add (p f g : X→ℝ) :
    Avg p (fun x=>f x+g x)=Avg p f+Avg p g := by
  simp only [Avg,mul_add,Finset.sum_add_distrib]

theorem avg_linearity_smul (p f : X→ℝ) (a : ℝ) :
    Avg p (fun x=>a*f x)=a*Avg p f := by
  unfold Avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem avg_const (p : X→ℝ) (hp : Prob p) (c : ℝ) : Avg p (fun _=>c)=c := by
  unfold Avg
  rw [←Finset.sum_mul,hp.total,one_mul]

theorem avg_nonnegative (p f : X→ℝ) (hp : Prob p) (hf : ∀ x,0≤f x) : 0≤Avg p f :=
  Finset.sum_nonneg (fun x _=>mul_nonneg (hp.nonneg x) (hf x))

theorem avg_mono (p f g : X→ℝ) (hp : Prob p) (h : ∀ x,f x≤g x) : Avg p f≤Avg p g :=
  Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h x) (hp.nonneg x))

theorem avg_positive_iff (p f : X→ℝ) (hp : Prob p) (hf : ∀ x,0≤f x) :
    0<Avg p f↔∃ x,0<p x∧0<f x := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have he : Avg p f=0 := by
      unfold Avg
      apply Finset.sum_eq_zero
      intro x _
      by_cases hpx : 0<p x
      · have hfx : f x=0 := le_antisymm (hn x hpx) (hf x)
        simp [hfx]
      · have hp0 : p x=0 := le_antisymm (le_of_not_gt hpx) (hp.nonneg x)
        simp [hp0]
    linarith
  · rintro ⟨x,hpx,hfx⟩
    exact Finset.sum_pos' (fun x _=>mul_nonneg (hp.nonneg x) (hf x))
      ⟨x,Finset.mem_univ _,mul_pos hpx hfx⟩

theorem avg_support_nonempty (p : X→ℝ) (hp : Prob p) : ∃ x,0<p x := by
  have h : 0<Avg p (fun _=>1) := by rw [avg_const p hp];norm_num
  obtain ⟨x,hx,_⟩ := (avg_positive_iff p _ hp (fun _=>zero_le_one)).mp h
  exact ⟨x,hx⟩

theorem avg_constant_on_support (p f : X→ℝ) (hp : Prob p) (c : ℝ)
    (h : ∀ x,0<p x→f x=c) : Avg p f=c := by
  have he : Avg p f=Avg p (fun _=>c) := by
    unfold Avg
    apply Finset.sum_congr rfl
    intro x _
    by_cases hpx : 0<p x
    · rw [h x hpx]
    · have hp0 : p x=0 := le_antisymm (le_of_not_gt hpx) (hp.nonneg x)
      simp [hp0]
  rw [he,avg_const p hp]

theorem avg_upper_on_support (p f : X→ℝ) (hp : Prob p) (c : ℝ)
    (h : ∀ x,0<p x→f x≤c) : Avg p f≤c := by
  have he : Avg p f≤Avg p (fun _=>c) := by
    unfold Avg
    apply Finset.sum_le_sum
    intro x _
    by_cases hpx : 0<p x
    · exact mul_le_mul_of_nonneg_left (h x hpx) (hp.nonneg x)
    · have hp0 : p x=0 := le_antisymm (le_of_not_gt hpx) (hp.nonneg x)
      simp [hp0]
  rwa [avg_const p hp] at he

theorem avg_lower_on_support (p f : X→ℝ) (hp : Prob p) (c : ℝ)
    (h : ∀ x,0<p x→c≤f x) : c≤Avg p f := by
  have he : Avg p (fun _=>c)≤Avg p f := by
    unfold Avg
    apply Finset.sum_le_sum
    intro x _
    by_cases hpx : 0<p x
    · exact mul_le_mul_of_nonneg_left (h x hpx) (hp.nonneg x)
    · have hp0 : p x=0 := le_antisymm (le_of_not_gt hpx) (hp.nonneg x)
      simp [hp0]
  rwa [avg_const p hp] at he

theorem variance_nonnegative (p f : X→ℝ) (hp : Prob p) : 0≤Variance p f :=
  avg_nonnegative p _ hp (fun x=>sq_nonneg _)

theorem variance_zero_iff_average (p f : X→ℝ) (hp : Prob p) :
    Variance p f=0↔∀ x,0<p x→f x=Avg p f := by
  unfold Variance Avg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _=>mul_nonneg (hp.nonneg x) (sq_nonneg _))]
  constructor
  · intro h x hx
    have he := h x (Finset.mem_univ _)
    have hs : (f x-(∑ x,p x*f x))^2=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hx)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h x _
    by_cases hx : 0<p x
    · rw [h x hx,sub_self]
      norm_num
    · have hp0 : p x=0 := le_antisymm (le_of_not_gt hx) (hp.nonneg x)
      simp [hp0]

theorem variance_zero_iff_support_const (p f : X→ℝ) (hp : Prob p) :
    Variance p f=0↔∀ x y,0<p x→0<p y→f x=f y := by
  constructor
  · intro h x y hx hy
    have he := (variance_zero_iff_average p f hp).mp h
    exact (he x hx).trans (he y hy).symm
  · intro h
    obtain ⟨x,hx⟩ := avg_support_nonempty p hp
    have he : Avg p f=f x := avg_constant_on_support p f hp _ (fun y hy=>h y x hy hx)
    apply (variance_zero_iff_average p f hp).mpr
    intro y hy
    exact (h y x hy hx).trans he.symm

theorem avg_square_defect (p f : X→ℝ) (hp : Prob p) :
    Variance p f=Avg p (fun x=>f x^2)-(Avg p f)^2 := by
  let a := Avg p f
  have he : (fun x=>(f x-a)^2)=(fun x=>f x^2+((-2*a)*f x+a^2)) := by
    funext x; ring
  change Avg p (fun x=>(f x-a)^2)=Avg p (fun x=>f x^2)-a^2
  rw [he,avg_linearity_add,avg_linearity_add,avg_linearity_smul,avg_const p hp]
  change Avg p (fun x=>f x^2)+((-2*a)*a+a^2)=Avg p (fun x=>f x^2)-a^2
  ring

theorem square_inequality (p f : X→ℝ) (hp : Prob p) :
    (Avg p f)^2≤Avg p (fun x=>f x^2) := by
  have h := variance_nonnegative p f hp
  rw [avg_square_defect p f hp] at h
  linarith

theorem zero_variance_mul_exact (p f g : X→ℝ) (hp : Prob p) (hf : Variance p f=0) :
    Avg p (fun x=>f x*g x)=Avg p f*Avg p g := by
  have h := (variance_zero_iff_average p f hp).mp hf
  have he : Avg p (fun x=>f x*g x)=Avg p (fun x=>Avg p f*g x) := by
    unfold Avg
    apply Finset.sum_congr rfl
    intro x _
    by_cases hpx : 0<p x
    · have hx := h x hpx
      unfold Avg at hx
      change p x*(f x*g x)=p x*((∑ x,p x*f x)*g x)
      rw [hx]
    · have hp0 : p x=0 := le_antisymm (le_of_not_gt hpx) (hp.nonneg x)
      simp [hp0]
  rw [he,avg_linearity_smul]

theorem multiply_exact_forces_zero_variance (p f : X→ℝ) (hp : Prob p)
    (h : ∀ g : X→ℝ,Avg p (fun x=>f x*g x)=Avg p f*Avg p g) : Variance p f=0 := by
  rw [avg_square_defect p f hp]
  have he := h f
  simp only [pow_two] at *
  linarith

theorem zero_variance_unary_exact (p f : X→ℝ) (hp : Prob p) (hf : Variance p f=0)
    (φ : ℝ→ℝ) : Avg p (fun x=>φ (f x))=φ (Avg p f) :=
  avg_constant_on_support p _ hp _ (fun x hx=>congrArg φ ((variance_zero_iff_average p f hp).mp hf x hx))


theorem avg_pair_square (p f : X→ℝ) (hp : Prob p) (x : X) :
    Avg p (fun y=>(f x-f y)^2)=Avg p (fun y=>f y^2)+(-2*f x)*Avg p f+(f x)^2 := by
  have he : (fun y=>(f x-f y)^2)=(fun y=>(f y)^2+(-2*f x)*f y+(f x)^2) := by
    funext y; ring
  rw [he,avg_linearity_add,avg_linearity_add,avg_linearity_smul,avg_const p hp]

theorem covariance_pair_identity (p f : X→ℝ) (hp : Prob p) :
    Avg p (fun x=>Avg p (fun y=>(f x-f y)^2))=2*Variance p f := by
  have he : (fun x=>Avg p (fun y=>(f x-f y)^2))=
      (fun x=>Avg p (fun y=>f y^2)+(-2*Avg p f)*f x+(f x)^2) := by
    funext x
    rw [avg_pair_square p f hp]
    ring
  rw [he,avg_linearity_add,avg_linearity_add,avg_const p hp,avg_linearity_smul,avg_square_defect p f hp]
  ring

theorem pair_variance_lower (p f : X→ℝ) (hp : Prob p) (x y : X) :
    p x*p y*(f x-f y)^2≤2*Variance p f := by
  have hi : p y*(f x-f y)^2≤Avg p (fun z=>(f x-f z)^2) :=
    Finset.single_le_sum (f:=fun a=>p a*(f x-f a)^2) (fun a _=>mul_nonneg (hp.nonneg a) (sq_nonneg _)) (Finset.mem_univ y)
  have ho : p x*Avg p (fun z=>(f x-f z)^2)≤Avg p (fun a=>Avg p (fun z=>(f a-f z)^2)) :=
    Finset.single_le_sum (f:=fun a=>p a*Avg p (fun z=>(f a-f z)^2)) (fun a _=>mul_nonneg (hp.nonneg a)
      (avg_nonnegative p _ hp (fun z=>sq_nonneg _))) (Finset.mem_univ x)
  rw [covariance_pair_identity p f hp] at ho
  calc
    p x*p y*(f x-f y)^2=p x*(p y*(f x-f y)^2) := by ring
    _ ≤ p x*Avg p (fun z=>(f x-f z)^2) := mul_le_mul_of_nonneg_left hi (hp.nonneg x)
    _ ≤ 2*Variance p f := ho

section Families
variable {I : Type v}

def CoSupport (p : I→X→ℝ) (x y : X) : Prop := ∃ i,0<p i x∧0<p i y
def SupportEq (p : I→X→ℝ) := Relation.EqvGen (CoSupport p)
def ExactDomain (p : I→X→ℝ) (f : X→ℝ) : Prop := ∀ i,Variance (p i) f=0

theorem exact_domain_iff_cosupport_const (p : I→X→ℝ) (hp : ∀ i,Prob (p i)) (f : X→ℝ) :
    ExactDomain p f↔∀ x y,SupportEq p x y→f x=f y := by
  constructor
  · intro h x y he
    induction he with
    | rel a b hrel =>
      obtain ⟨i,ha,hb⟩ := hrel
      exact (variance_zero_iff_support_const (p i) f (hp i)).mp (h i) a b ha hb
    | refl x => rfl
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  · intro h i
    apply (variance_zero_iff_support_const (p i) f (hp i)).mpr
    exact fun x y hx hy=>h x y (Relation.EqvGen.rel x y ⟨i,hx,hy⟩)

theorem exact_domain_unary_closed (p : I→X→ℝ) (hp : ∀ i,Prob (p i)) (f : X→ℝ)
    (hf : ExactDomain p f) (φ : ℝ→ℝ) : ExactDomain p (fun x=>φ (f x)) := by
  apply (exact_domain_iff_cosupport_const p hp _).mpr
  exact fun x y h=>congrArg φ ((exact_domain_iff_cosupport_const p hp f).mp hf x y h)

theorem exact_domain_binary_closed (p : I→X→ℝ) (hp : ∀ i,Prob (p i)) (f g : X→ℝ)
    (hf : ExactDomain p f) (hg : ExactDomain p g) (φ : ℝ→ℝ→ℝ) :
    ExactDomain p (fun x=>φ (f x) (g x)) := by
  apply (exact_domain_iff_cosupport_const p hp _).mpr
  intro x y h
  rw [(exact_domain_iff_cosupport_const p hp f).mp hf x y h,
      (exact_domain_iff_cosupport_const p hp g).mp hg x y h]

theorem exact_domain_factor (p : I→X→ℝ) (hp : ∀ i,Prob (p i)) (f : X→ℝ)
    (hf : ExactDomain p f) :
    ∀ i g,Avg (p i) (fun x=>f x*g x)=Avg (p i) f*Avg (p i) g :=
  fun i g=>zero_variance_mul_exact (p i) f g (hp i) (hf i)

end Families

noncomputable def Tilt (p f : X→ℝ) (t : ℝ) : ℝ := Avg p (fun x=>Real.exp (t*f x))
noncomputable def LogMean (p f : X→ℝ) (t : ℝ) : ℝ := Real.log (Tilt p f t)/t

theorem tilt_positive (p f : X→ℝ) (hp : Prob p) (t : ℝ) : 0<Tilt p f t := by
  obtain ⟨x,hx⟩ := avg_support_nonempty p hp
  exact (avg_positive_iff p _ hp (fun x=>le_of_lt (Real.exp_pos _))).mpr ⟨x,hx,Real.exp_pos _⟩

theorem logmean_exponential (p f : X→ℝ) (hp : Prob p) (t : ℝ) (ht : t≠0) :
    Real.exp (t*LogMean p f t)=Tilt p f t := by
  unfold LogMean
  rw [mul_div_cancel₀ _ ht,Real.exp_log (tilt_positive p f hp t)]

theorem logmean_const (p : X→ℝ) (hp : Prob p) (c t : ℝ) (ht : t≠0) :
    LogMean p (fun _=>c) t=c := by
  unfold LogMean Tilt
  rw [avg_const p hp,Real.log_exp]
  field_simp

theorem logmean_mono (p f g : X→ℝ) (hp : Prob p) (t : ℝ) (ht : 0<t)
    (h : ∀ x,f x≤g x) : LogMean p f t≤LogMean p g t := by
  apply div_le_div_of_nonneg_right _ ht.le
  apply Real.log_le_log (tilt_positive p f hp t)
  exact avg_mono p _ _ hp (fun x=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x) ht.le))

theorem logmean_translate (p f : X→ℝ) (hp : Prob p) (t c : ℝ) (ht : t≠0) :
    LogMean p (fun x=>f x+c) t=LogMean p f t+c := by
  have he : Tilt p (fun x=>f x+c) t=Real.exp (t*c)*Tilt p f t := by
    unfold Tilt
    have hf : (fun x=>Real.exp (t*(f x+c)))=(fun x=>Real.exp (t*c)*Real.exp (t*f x)) := by
      funext x
      rw [mul_add,add_comm,Real.exp_add]
    rw [hf,avg_linearity_smul]
  unfold LogMean
  rw [he,Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (tilt_positive p f hp t)),Real.log_exp]
  field_simp
  ring

theorem logmean_upper_support (p f : X→ℝ) (hp : Prob p) (t c : ℝ) (ht : 0<t)
    (h : ∀ x,0<p x→f x≤c) : LogMean p f t≤c := by
  have hbound := avg_upper_on_support p (fun x=>Real.exp (t*f x)) hp (Real.exp (t*c))
    (fun x hx=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x hx) ht.le))
  have hh := Real.log_le_log (tilt_positive p f hp t) hbound
  rw [Real.log_exp] at hh
  exact (div_le_iff₀ ht).mpr (by simpa [mul_comm] using hh)

theorem logmean_lower_support (p f : X→ℝ) (hp : Prob p) (t c : ℝ) (ht : 0<t)
    (h : ∀ x,0<p x→c≤f x) : c≤LogMean p f t := by
  have hbound := avg_lower_on_support p (fun x=>Real.exp (t*f x)) hp (Real.exp (t*c))
    (fun x hx=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x hx) ht.le))
  have hh := Real.log_le_log (Real.exp_pos (t*c)) hbound
  rw [Real.log_exp] at hh
  exact (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hh)

theorem avg_le_logmean (p f : X→ℝ) (hp : Prob p) (t : ℝ) (ht : 0<t) :
    Avg p f≤LogMean p f t := by
  let a := Avg p f
  have h1 : Avg p (fun x=>1+t*(f x-a))=1 := by
    have he : (fun x=>1+t*(f x-a))=(fun x=>(1-t*a)+t*f x) := by funext x;ring
    rw [he,avg_linearity_add,avg_const p hp,avg_linearity_smul]
    change 1-t*a+t*a=1
    ring
  have hi := avg_mono p (fun x=>1+t*(f x-a)) (fun x=>Real.exp (t*(f x-a))) hp
    (fun x=>by simpa [add_comm] using Real.add_one_le_exp (t*(f x-a)))
  rw [h1] at hi
  have he : Avg p (fun x=>Real.exp (t*(f x-a)))=
      Real.exp (-t*a)*Tilt p f t := by
    have heq : (fun x=>Real.exp (t*(f x-a)))=(fun x=>Real.exp (-t*a)*Real.exp (t*f x)) := by
      funext x
      rw [←Real.exp_add]
      congr 1
      ring
    rw [heq,avg_linearity_smul]
    rfl
  rw [he] at hi
  have hpE : 0<Real.exp (t*a) := Real.exp_pos _
  have hh := mul_le_mul_of_nonneg_left hi hpE.le
  have hexp : Real.exp (t*a)*Real.exp (-t*a)=1 := by
    rw [←Real.exp_add]
    convert Real.exp_zero using 1
    ring
  rw [←mul_assoc,hexp,mul_one,one_mul] at hh
  have hlog := Real.log_le_log hpE hh
  rw [Real.log_exp] at hlog
  exact (le_div_iff₀ ht).mpr (by simpa [a,mul_comm] using hlog)

theorem logmean_exact_on_constant_support (p f : X→ℝ) (hp : Prob p) (t : ℝ)
    (ht : t≠0) (hf : Variance p f=0) : LogMean p f t=Avg p f := by
  unfold LogMean Tilt
  rw [zero_variance_unary_exact p f hp hf (fun x=>Real.exp (t*x)),Real.log_exp]
  field_simp

noncomputable def ExponentialJoin (t : ℝ) (a b : ℝ) : ℝ :=
  Real.log (Real.exp (t*a)+Real.exp (t*b))/t

theorem exp_join_reconstruction (t a b : ℝ) (ht : t≠0) :
    Real.exp (t*ExponentialJoin t a b)=Real.exp (t*a)+Real.exp (t*b) := by
  unfold ExponentialJoin
  rw [mul_div_cancel₀ _ ht,Real.exp_log (add_pos (Real.exp_pos _) (Real.exp_pos _))]

theorem logmean_grade_join (p f g : X→ℝ) (hp : Prob p) (t : ℝ) (ht : t≠0) :
    LogMean p (fun x=>ExponentialJoin t (f x) (g x)) t=
      ExponentialJoin t (LogMean p f t) (LogMean p g t) := by
  unfold LogMean ExponentialJoin
  have he : Tilt p (fun x=>Real.log (Real.exp (t*f x)+Real.exp (t*g x))/t) t
       =Tilt p f t+Tilt p g t := by
    unfold Tilt
    have hf : (fun x=>Real.exp (t*(Real.log (Real.exp (t*f x)+Real.exp (t*g x))/t)))=
       (fun x=>Real.exp (t*f x)+Real.exp (t*g x)) := by
      funext x
      exact exp_join_reconstruction t (f x) (g x) ht
    rw [hf,avg_linearity_add]
  rw [he]
  have hf := logmean_exponential p f hp t ht
  have hg := logmean_exponential p g hp t ht
  unfold LogMean at hf hg
  rw [hf,hg]


theorem avg_strict_on_support (p f g : X→ℝ) (hp : Prob p)
    (h : ∀ x,f x≤g x) (hs : ∃ x,0<p x∧f x<g x) :
    Avg p f<Avg p g := by
  have hpos : 0<Avg p (fun x=>g x-f x) :=
    (avg_positive_iff p _ hp (fun x=>sub_nonneg.mpr (h x))).mpr (by
      obtain ⟨x,hp,hfg⟩ := hs
      exact ⟨x,hp,sub_pos.mpr hfg⟩)
  have he : Avg p (fun x=>g x-f x)=Avg p g-Avg p f := by
    simp [Avg,mul_sub,Finset.sum_sub_distrib]
  rw [he] at hpos
  linarith

theorem logmean_eq_average_iff (p f : X→ℝ) (hp : Prob p) (t : ℝ) (ht : 0<t) :
    LogMean p f t=Avg p f↔Variance p f=0 := by
  constructor
  · intro he
    by_contra hv
    have hex : ∃ x,0<p x∧f x≠Avg p f := by
      by_contra! h
      exact hv ((variance_zero_iff_average p f hp).mpr h)
    let a := Avg p f
    have h1 : Avg p (fun x=>1+t*(f x-a))=1 := by
      have hh : (fun x=>1+t*(f x-a))=(fun x=>(1-t*a)+t*f x) := by funext x;ring
      rw [hh,avg_linearity_add,avg_const p hp,avg_linearity_smul]
      change 1-t*a+t*a=1
      ring
    have hs : Avg p (fun x=>1+t*(f x-a))<Avg p (fun x=>Real.exp (t*(f x-a))) := by
      apply avg_strict_on_support p _ _ hp
      · intro x;simpa [add_comm] using Real.add_one_le_exp (t*(f x-a))
      · obtain ⟨x,hpx,hx⟩ := hex
        refine ⟨x,hpx,?_⟩
        have hne : t*(f x-a)≠0 := mul_ne_zero (ne_of_gt ht) (sub_ne_zero.mpr hx)
        simpa [add_comm] using Real.add_one_lt_exp hne
    have htE : Tilt p f t=Real.exp (t*a) := by
      have h := logmean_exponential p f hp t (ne_of_gt ht)
      rw [he] at h
      exact h.symm
    have hc : Avg p (fun x=>Real.exp (t*(f x-a)))=1 := by
      have hf : (fun x=>Real.exp (t*(f x-a)))=(fun x=>Real.exp (-t*a)*Real.exp (t*f x)) := by
        funext x
        rw [←Real.exp_add]
        congr 1
        ring
      rw [hf,avg_linearity_smul]
      change Real.exp (-t*a)*Tilt p f t=1
      rw [htE,←Real.exp_add]
      convert Real.exp_zero using 1
      ring
    rw [h1,hc] at hs
    exact (lt_irrefl _ hs)
  · exact logmean_exact_on_constant_support p f hp t (ne_of_gt ht)

theorem logmean_uniform_difference (p f g : X→ℝ) (hp : Prob p) (t c : ℝ) (ht : 0<t)
    (h : ∀ x,|f x-g x|≤c) : |LogMean p f t-LogMean p g t|≤c := by
  have h1 := logmean_mono p f (fun x=>g x+c) hp t ht (fun x=>by
    have hh := (abs_sub_le_iff.mp (h x)).1
    linarith)
  rw [logmean_translate p g hp t c (ne_of_gt ht)] at h1
  have h2 := logmean_mono p g (fun x=>f x+c) hp t ht (fun x=>by
    have hh := (abs_sub_le_iff.mp (h x)).2
    linarith)
  rw [logmean_translate p f hp t c (ne_of_gt ht)] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def Mass (p : X→ℝ) (A : Finset X) : ℝ := ∑ x∈A,p x

theorem mass_nonnegative (p : X→ℝ) (hp : Prob p) (A : Finset X) : 0≤Mass p A :=
  Finset.sum_nonneg (fun x _=>hp.nonneg x)

theorem mass_at_most_one (p : X→ℝ) (hp : Prob p) (A : Finset X) : Mass p A≤1 := by
  rw [←hp.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>hp.nonneg x)

theorem mass_tilt_lower (p f : X→ℝ) (hp : Prob p) (A : Finset X)
    (t c : ℝ) (ht : 0<t) (h : ∀ x∈A,c≤f x) :
    Mass p A*Real.exp (t*c)≤Tilt p f t := by
  unfold Mass Tilt Avg
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x∈A,p x*Real.exp (t*f x) :=
      Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h x hx) ht.le)) (hp.nonneg x))
    _ ≤ ∑ x,p x*Real.exp (t*f x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>mul_nonneg (hp.nonneg x) (Real.exp_pos _).le)

theorem mass_logmean_lower (p f : X→ℝ) (hp : Prob p) (A : Finset X)
    (t c : ℝ) (ht : 0<t) (hm : 0<Mass p A) (h : ∀ x∈A,c≤f x) :
    c+Real.log (Mass p A)/t≤LogMean p f t := by
  have he := Real.log_le_log (mul_pos hm (Real.exp_pos _)) (mass_tilt_lower p f hp A t c ht h)
  rw [Real.log_mul (ne_of_gt hm) (Real.exp_ne_zero _),Real.log_exp] at he
  unfold LogMean
  apply (le_div_iff₀ ht).mpr
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt ht)]
  linarith

theorem rare_peak_tilt_upper (p f : X→ℝ) (hp : Prob p) (A : Finset X)
    (t c : ℝ) (ht : 0<t) (h1 : ∀ x∈A,f x≤c) (h0 : ∀ x∉A,f x=0) :
    Tilt p f t≤1+Mass p A*Real.exp (t*c) := by
  classical
  let g : X→ℝ := fun x=>if x∈A then Real.exp (t*c) else 0
  have h : ∀ x,Real.exp (t*f x)≤1+g x := by
    intro x
    by_cases hx : x∈A
    · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h1 x hx) ht.le)
      simp [g,hx]
      linarith
    · simp [g,hx,h0 x hx]
  have hA := avg_mono p _ _ hp h
  rw [avg_linearity_add,avg_const p hp] at hA
  have hg : Avg p g=Mass p A*Real.exp (t*c) := by
    unfold Avg Mass
    rw [Finset.sum_mul]
    have hf : (fun x=>p x*g x)=(fun x=>if x∈A then p x*Real.exp (t*c) else 0) := by
      funext x
      by_cases hx : x∈A <;> simp [g,hx]
    rw [hf,←Finset.sum_filter]
    have he : (Finset.univ.filter fun x=>x∈A)=A := by ext x;simp
    rw [he]
  rwa [hg] at hA

theorem rare_peak_logmean_upper (p f : X→ℝ) (hp : Prob p) (A : Finset X)
    (t c : ℝ) (ht : 0<t) (h1 : ∀ x∈A,f x≤c) (h0 : ∀ x∉A,f x=0) :
    LogMean p f t≤Real.log (1+Mass p A*Real.exp (t*c))/t :=
  div_le_div_of_nonneg_right (Real.log_le_log (tilt_positive p f hp t)
    (rare_peak_tilt_upper p f hp A t c ht h1 h0)) ht.le

theorem rare_peak_simple_bound (p f : X→ℝ) (hp : Prob p) (A : Finset X)
    (t c : ℝ) (ht : 0<t) (h1 : ∀ x∈A,f x≤c) (h0 : ∀ x∉A,f x=0) :
    LogMean p f t≤(Mass p A*Real.exp (t*c))/t := by
  apply (rare_peak_logmean_upper p f hp A t c ht h1 h0).trans
  apply div_le_div_of_nonneg_right _ ht.le
  have hpos : 0<1+Mass p A*Real.exp (t*c) := by
    have hn := mul_nonneg (mass_nonnegative p hp A) (Real.exp_pos (t*c)).le
    linarith
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

end FiniteMeasure

section FiniteComposition
variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def Mix (p : X→ℝ) (q : X→Y→ℝ) (y : Y) : ℝ := ∑ x,p x*q x y

theorem mix_average (p : X→ℝ) (q : X→Y→ℝ) (f : Y→ℝ) :
    Avg (Mix p q) f=Avg p (fun x=>Avg (q x) f) := by
  unfold Avg Mix
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem mix_prob (p : X→ℝ) (q : X→Y→ℝ) (hp : Prob p) (hq : ∀ x,Prob (q x)) :
    Prob (Mix p q) := by
  refine ⟨fun y=>Finset.sum_nonneg (fun x _=>mul_nonneg (hp.nonneg x) ((hq x).nonneg y)),?_⟩
  have h1 : Avg (Mix p q) (fun _=>1)=1 := by
    rw [mix_average]
    have he : (fun x=>Avg (q x) (fun _=>1))=(fun _=>1) := by
      funext x
      exact avg_const (q x) (hq x) 1
    rw [he,avg_const p hp]
  simpa [Avg] using h1

theorem mix_support_exact (p : X→ℝ) (q : X→Y→ℝ) (hp : Prob p)
    (hq : ∀ x,Prob (q x)) (y : Y) :
    0<Mix p q y↔∃ x,0<p x∧0<q x y :=
  avg_positive_iff p (fun x=>q x y) hp (fun x=>(hq x).nonneg y)

theorem logmean_composition (p : X→ℝ) (q : X→Y→ℝ) (hp : Prob p)
    (hq : ∀ x,Prob (q x)) (f : Y→ℝ) (t : ℝ) (ht : t≠0) :
    LogMean (Mix p q) f t=LogMean p (fun x=>LogMean (q x) f t) t := by
  unfold LogMean Tilt
  rw [mix_average]
  have he : (fun x=>Real.exp (t*(Real.log (Avg (q x) (fun y=>Real.exp (t*f y)))/t)))=
       (fun x=>Avg (q x) (fun y=>Real.exp (t*f y))) := by
    funext x
    exact logmean_exponential (q x) f (hq x) t ht
  rw [he]

noncomputable def PushWeight (p : X→ℝ) (q : X→Y) (y : Y) : ℝ := by
  classical
  exact ∑ x,if q x=y then p x else 0

theorem push_average (p : X→ℝ) (q : X→Y) (g : Y→ℝ) :
    Avg (PushWeight p q) g=Avg p (fun x=>g (q x)) := by
  classical
  unfold Avg PushWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun y=>(if q x=y then p x else 0)*g y)=
      (fun y=>if q x=y then p x*g y else 0) := by
    funext y
    split <;> simp_all
  rw [he,Finset.sum_ite_eq_of_mem _ (q x) _ (Finset.mem_univ _)]

theorem push_total (p : X→ℝ) (hp : Prob p) (q : X→Y) : Prob (PushWeight p q) := by
  classical
  refine ⟨fun y=>Finset.sum_nonneg (fun x _=>by
    change 0≤(if q x=y then p x else 0)
    split <;> simp [hp.nonneg]),?_⟩
  have h := push_average p q (fun _=>1)
  rw [avg_const p hp] at h
  simpa [Avg] using h

theorem avg_all_tests_determine_weights (p q : X→ℝ) :
    (∀ f : X→ℝ,Avg p f=Avg q f)↔p=q := by
  classical
  constructor
  · intro h
    funext x
    have he := h (fun y=>if y=x then 1 else 0)
    have hp : Avg p (fun y=>if y=x then 1 else 0)=p x := by
      unfold Avg
      simp [mul_ite]
    have hq : Avg q (fun y=>if y=x then 1 else 0)=q x := by
      unfold Avg
      simp [mul_ite]
    rwa [hp,hq] at he
  · intro h
    subst q
    intro f;rfl

theorem push_agreement_iff (p q : X→ℝ) (label : X→Y) :
    (∀ g : Y→ℝ,Avg p (fun x=>g (label x))=Avg q (fun x=>g (label x)))↔
      PushWeight p label=PushWeight q label := by
  rw [←avg_all_tests_determine_weights]
  simp_rw [push_average]

theorem logmean_all_tests_determine_weights (p q : X→ℝ) (hp : Prob p) (hq : Prob q)
    (t : ℝ) (ht : t≠0) :
    (∀ f : X→ℝ,LogMean p f t=LogMean q f t)↔p=q := by
  classical
  constructor
  · intro h
    apply (avg_all_tests_determine_weights p q).mp
    intro f
    let b := ∑ x,|f x|+1
    have hpos : ∀ x,0<f x+b := by
      intro x
      have hx : |f x|≤∑ y,|f y| :=
        Finset.single_le_sum (fun y _=>abs_nonneg (f y)) (Finset.mem_univ x)
      have hh := neg_abs_le (f x)
      dsimp [b]
      linarith
    let g := fun x=>Real.log (f x+b)/t
    have he := h g
    have hpE := logmean_exponential p g hp t ht
    have hqE := logmean_exponential q g hq t ht
    rw [he,hqE] at hpE
    have heq : (fun x=>Real.exp (t*g x))=(fun x=>f x+b) := by
      funext x
      dsimp [g]
      rw [mul_div_cancel₀ _ ht,Real.exp_log (hpos x)]
    unfold Tilt at hpE
    rw [heq] at hpE
    rw [avg_linearity_add q f (fun _=>b),avg_linearity_add p f (fun _=>b),avg_const p hp,avg_const q hq] at hpE
    linarith
  · intro he
    subst q
    intro f;rfl

end FiniteComposition

section IdempotentComparison
variable {R : Type u} [SemilatticeSup R]

theorem monotone_periodic_constant (h : ℝ→R) (hh : Monotone h)
    (c : ℝ) (hc : 0<c) (hper : ∀ a,h (a+c)=h a) (a b : ℝ) : h a=h b := by
  have hnat : ∀ (x : ℝ) (n : ℕ),h (x+(n:ℝ)*c)=h x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul,one_mul,←add_assoc,hper,ih]
  have go : ∀ x y : ℝ,x≤y→h x=h y := by
    intro x y hxy
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/c)
    have hn' : y-x<(n:ℝ)*c := (div_lt_iff₀ hc).mp hn
    have hle : y≤x+(n:ℝ)*c := by linarith
    have hhy := hh hle
    rw [hnat] at hhy
    exact le_antisymm (hh hxy) hhy
  rcases le_total a b with hab|hba
  · exact go a b hab
  · exact (go b a hba).symm

theorem exp_join_self (t a : ℝ) (ht : t≠0) :
    ExponentialJoin t a a=a+Real.log 2/t := by
  unfold ExponentialJoin
  rw [←two_mul,Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
  field_simp
  ring

theorem exp_join_idempotent_grade_collapses (h : ℝ→R) (hh : Monotone h)
    (t : ℝ) (ht : 0<t)
    (hex : ∀ a b,h (ExponentialJoin t a b)=h a⊔h b) (a b : ℝ) :
    h a=h b := by
  apply monotone_periodic_constant h hh (Real.log 2/t) (div_pos (Real.log_pos (by norm_num)) ht)
  · intro x
    have he := hex x x
    rw [exp_join_self t x (ne_of_gt ht),sup_idem] at he
    exact he

end IdempotentComparison

section FiniteOpenSupport
variable {A : Type u} {F : Type v} [PseudoMetricSpace F]

def OpenFailure (C : Set A→Set F) (bad : Set F) (S : Set A) : Prop :=
  ∃ f∈C S,f∈bad

theorem open_failure_finitely_supported (C : Set A→Set F) (bad : Set F)
    (ho : IsOpen bad)
    (hd : ∀ S f,f∈C S→∀ ε>0,∃ T : Finset A,(T : Set A)⊆S∧
                                            ∃ g∈C T,dist g f<ε)
    (S : Set A) (h : OpenFailure C bad S) :
    ∃ T : Finset A,(T : Set A)⊆S∧OpenFailure C bad T := by
  obtain ⟨f,hf,hb⟩ := h
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho f hb
  obtain ⟨T,hT,g,hg,hdist⟩ := hd S f hf ε hε
  exact ⟨T,hT,g,hg,hball (Metric.mem_ball.mpr hdist)⟩

end FiniteOpenSupport


section LowerContinuous
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {Q : Type w} [CompleteLattice Q]

def OrderLSC (f : Y→Q) : Prop := ∀ a,IsClosed {y | f y≤a}
def LowerContinuousRel (r : X→Y→Prop) : Prop :=
  ∀ U : Set Y,IsOpen U→IsOpen {x | BHit r U x}

theorem hit_preserves_order_lsc (r : X→Y→Prop) (hr : LowerContinuousRel r) (f : Y→Q)
    (hf : OrderLSC f) : ∀ a,IsClosed {x|Hit r f x≤a} := by
  classical
  intro a
  have he : {x|Hit r f x≤a}={x|BHit r ({y|f y≤a}ᶜ) x}ᶜ := by
    ext x
    change Hit r f x≤a ↔ ¬ BHit r {y|f y≤a}ᶜ x
    rw [hit_le_iff]
    exact ⟨fun h ⟨y,hy,hn⟩=>hn (h y hy),fun h y hy=>by
      by_contra hn
      exact h ⟨y,hy,hn⟩⟩
  rw [he]
  exact (hr _ (hf a).isOpen_compl).isClosed_compl

theorem order_lsc_sup_closure_exact (f : Y→Q) (hf : OrderLSC f) (S : Set Y) :
    sSup (f '' closure S)=sSup (f '' S) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨y,hy,rfl⟩
    have hS : S⊆{y|f y≤sSup (f '' S)} := by
      intro z hz
      exact le_sSup ⟨z,hz,rfl⟩
    exact closure_minimal hS (hf _) hy
  · exact sSup_le_sSup (Set.image_mono subset_closure)

end LowerContinuous

section FourPoint
noncomputable def WPlus (x : Fin 4) : ℝ := if x.val=0∨x.val=3 then 3/8 else 1/8
noncomputable def WMinus (x : Fin 4) : ℝ := if x.val=0∨x.val=3 then 1/8 else 3/8
def Row (x : Fin 4) : Bool := decide (2≤x.val)
def Col (x : Fin 4) : Bool := decide (x.val%2=1)
def RowObs (x : Fin 4) : ℝ := if Row x then 1 else 0
def ColObs (x : Fin 4) : ℝ := if Col x then 1 else 0

theorem four_plus_prob : Prob WPlus := by
  constructor
  · intro x
    unfold WPlus
    split <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num [WPlus]

theorem four_minus_prob : Prob WMinus := by
  constructor
  · intro x
    unfold WMinus
    split <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num [WMinus]

theorem four_full_support : ∀ x,0<WPlus x∧0<WMinus x := by
  intro x
  unfold WPlus WMinus
  split <;> norm_num

theorem four_row_agreement (g : Bool→ℝ) :
    Avg WPlus (fun x=>g (Row x))=Avg WMinus (fun x=>g (Row x)) := by
  unfold Avg
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  norm_num [WPlus,WMinus,Row]
  ring

theorem four_col_agreement (g : Bool→ℝ) :
    Avg WPlus (fun x=>g (Col x))=Avg WMinus (fun x=>g (Col x)) := by
  unfold Avg
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  norm_num [WPlus,WMinus,Col]
  ring

theorem four_product_disagreement :
    Avg WPlus (fun x=>RowObs x*ColObs x)≠Avg WMinus (fun x=>RowObs x*ColObs x) := by
  unfold Avg
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  norm_num [WPlus,WMinus,RowObs,ColObs,Row,Col]

theorem four_no_joint_product_closed_agreement (A : Set (Fin 4→ℝ))
    (hR : RowObs∈A) (hC : ColObs∈A)
    (hm : ∀ f∈A,∀ g∈A,(fun x=>f x*g x)∈A) :
    ¬∀ f∈A,Avg WPlus f=Avg WMinus f := by
  intro h
  exact four_product_disagreement (h _ (hm _ hR _ hC))

end FourPoint

section QuantitativeVariance
variable {X : Type u} [Fintype X]

noncomputable def TwoWeight (a b x : X) : ℝ := by
  classical
  exact (if x=a then 1/2 else 0)+(if x=b then 1/2 else 0)

theorem avg_two_weight (a b : X) (f : X→ℝ) :
    Avg (TwoWeight a b) f=(f a+f b)/2 := by
  classical
  unfold Avg TwoWeight
  simp only [add_mul,Finset.sum_add_distrib]
  simp [ite_mul]
  ring

theorem two_weight_prob (a b : X) : Prob (TwoWeight a b) := by
  classical
  constructor
  · intro x
    unfold TwoWeight
    split <;> split <;> norm_num
  · have h := avg_two_weight a b (fun _=>1)
    norm_num at h
    simpa [Avg] using h

theorem variance_two_weight (a b : X) (f : X→ℝ) :
    Variance (TwoWeight a b) f=(f a-f b)^2/4 := by
  rw [avg_square_defect _ f (two_weight_prob a b),avg_two_weight,avg_two_weight]
  ring

theorem two_weight_bound (a b : X) (f : X→ℝ) (r : ℝ) (hr : 0≤r)
    (h : Variance (TwoWeight a b) f≤r^2) : |f a-f b|≤2*r := by
  rw [variance_two_weight] at h
  have h0 : |f a-f b|^2=(f a-f b)^2 := sq_abs _
  by_contra! hn
  have hpos : 0≤|f a-f b| := abs_nonneg _
  nlinarith

section Mixture
variable {I : Type v} [Fintype I] {V : Type w}

theorem mixture_bounds_every_feasible (p : I→ℝ) (hp : Prob p) (q : I→V→ℝ)
    (r : V→ℝ) (c : ℝ) (hc : 0≤c)
    (hCS : ∀ f,(r f)^2≤c*Avg p (fun i=>q i f))
    (f : V) (h : ∀ i,q i f≤1) : (r f)^2≤c := by
  have hh := avg_upper_on_support p (fun i=>q i f) hp 1 (fun i _=>h i)
  exact (hCS f).trans (by simpa using mul_le_mul_of_nonneg_left hh hc)

theorem exact_mixture_certificate (p : I→ℝ) (hp : Prob p) (q : I→V→ℝ)
    (r : V→ℝ) (c : ℝ) (hc : 0≤c)
    (hCS : ∀ f,(r f)^2≤c*Avg p (fun i=>q i f))
    (fStar : V) (hStar : ∀ i,q i fStar≤1) (he : (r fStar)^2=c) :
    IsGreatest {x : ℝ|∃ f : V,(∀ i,q i f≤1)∧x=(r f)^2} c := by
  refine ⟨⟨fStar,hStar,he.symm⟩,?_⟩
  rintro x ⟨f,hf,rfl⟩
  exact mixture_bounds_every_feasible p hp q r c hc hCS f hf

end Mixture
end QuantitativeVariance

end MixedObservables
