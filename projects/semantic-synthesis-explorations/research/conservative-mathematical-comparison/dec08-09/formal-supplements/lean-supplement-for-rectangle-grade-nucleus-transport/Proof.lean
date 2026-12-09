import Mathlib
open scoped BigOperators
namespace RectangleGrade
section Basis
variable {I : Type*} [DecidableEq I]
def basis (a i:I) : ℝ := if i=a then 1 else 0

variable [Fintype I]
theorem basis_sum (a:I) : (∑ i,basis a i)=1 := by simp [basis]
theorem coefficient_basis (c:I→ℝ) (j:I) : (∑ i,c i*basis i j)=c j := by
  simp [basis,mul_ite,Finset.sum_ite_eq]
theorem coefficient_basis_rev (c:I→ℝ) (j:I) : (∑ i,basis i j*c i)=c j := by
  simp [basis,ite_mul,Finset.sum_ite_eq]
theorem basis_at_coefficient (c:I→ℝ) (i:I) : (∑ j,basis i j*c j)=c i := by
  simp [basis,ite_mul,Finset.sum_ite_eq']
theorem zero_vector_decompose (c:I→ℝ) (hc:(∑ i,c i)=0) (o j:I) :
    (∑ i,c i*(basis i j-basis o j))=c j := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hc,zero_mul,sub_zero]
  exact coefficient_basis c j
end Basis

section Rectangles
variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def switch (x x':X) (y y':Y) : X→Y→ℝ :=
  fun i j=>(basis x i-basis x' i)*(basis y j-basis y' j)

def Generators (R:X→Y→Prop) : Set (X→Y→ℝ) :=
  {d | ∃ x x' y y', R x y ∧ R x y' ∧ R x' y ∧ R x' y' ∧ d=switch x x' y y'}
def RectSpan (R:X→Y→Prop) : Submodule ℝ (X→Y→ℝ) :=
  Submodule.span ℝ (Generators R)

theorem switch_mem (R:X→Y→Prop) (x x':X) (y y':Y)
    (h1:R x y) (h2:R x y') (h3:R x' y) (h4:R x' y') :
    switch x x' y y'∈RectSpan R :=
  Submodule.subset_span ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩

theorem switch_transpose (x x':X) (y y':Y) :
    (fun j i=>switch x x' y y' i j)=switch y y' x x' := by
  funext j i
  exact mul_comm _ _

variable [Fintype X] [Fintype Y] [Fintype Z]
omit [Fintype X] in
theorem switch_zero_rows (x x':X) (y y':Y) (i:X) :
    (∑ j,switch x x' y y' i j)=0 := by
  unfold switch
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,basis_sum,basis_sum,sub_self,mul_zero]

omit [Fintype Y] in
theorem switch_zero_cols (x x':X) (y y':Y) (j:Y) :
    (∑ i,switch x x' y y' i j)=0 := by
  unfold switch
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,basis_sum,basis_sum,sub_self,zero_mul]

theorem zero_margins_decompose (d:X→Y→ℝ)
    (hr:∀ x,∑ y,d x y=0) (hc:∀ y,∑ x,d x y=0) (x0:X)(y0:Y) :
    d=∑ x,∑ y,d x y • switch x x0 y y0 := by
  funext i j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hrow : ∀ x:X, (∑ y,d x y*switch x x0 y y0 i j)=
      d x j*(basis x i-basis x0 i) := by
    intro x
    unfold switch
    calc
      (∑ y,d x y*((basis x i-basis x0 i)*(basis y j-basis y0 j))) =
          ∑ y,(d x y*(basis y j-basis y0 j))*(basis x i-basis x0 i) := by
            apply Finset.sum_congr rfl
            intro y hy
            ring
      _ = d x j*(basis x i-basis x0 i) := by
        rw [←Finset.sum_mul,zero_vector_decompose (d x) (hr x) y0 j]
  simp only [hrow,zero_vector_decompose (fun x=>d x j) (hc j) x0 i]

theorem zero_rectangle_in_span (R:X→Y→Prop) (P:Set X)(Q:Set Y)
    (hrect:∀ x∈P,∀ y∈Q,R x y) (x0:X)(y0:Y) (hx0:x0∈P)(hy0:y0∈Q)
    (d:X→Y→ℝ) (hr:∀ x,∑ y,d x y=0) (hc:∀ y,∑ x,d x y=0)
    (hsupp:∀ x y,d x y≠0→x∈P ∧ y∈Q) :
    d∈RectSpan R := by
  classical
  nth_rewrite 1 [zero_margins_decompose d hr hc x0 y0]
  apply Submodule.sum_mem
  intro x hx
  apply Submodule.sum_mem
  intro y hy
  by_cases h:d x y=0
  · simp [h]
  · obtain ⟨hp,hq⟩ := hsupp x y h
    exact (RectSpan R).smul_mem _ (switch_mem R x x0 y y0
      (hrect x hp y hq) (hrect x hp y0 hy0) (hrect x0 hx0 y hq) (hrect x0 hx0 y0 hy0))

def RelComp (R:X→Y→Prop) (S:Y→Z→Prop) : X→Z→Prop :=
  fun x z=>∃ y,R x y ∧ S y z

def matMul (d:X→Y→ℝ) (k:Y→Z→ℝ) : X→Z→ℝ :=
  fun x z=>∑ y,d x y*k y z

def mulRight (k:Y→Z→ℝ) : (X→Y→ℝ)→ₗ[ℝ](X→Z→ℝ) where
  toFun d := matMul d k
  map_add' d e := by
    funext x z
    simp [matMul,add_mul,Finset.sum_add_distrib]
  map_smul' a d := by
    funext x z
    simp only [matMul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp only [mul_assoc]
    rw [←Finset.mul_sum]

omit [Fintype X] [Fintype Z] [DecidableEq Z] in
theorem switch_mul (x x':X) (y y':Y) (k:Y→Z→ℝ) (i:X)(z:Z) :
    matMul (switch x x' y y') k i z=
      (basis x i-basis x' i)*(k y z-k y' z) := by
  unfold matMul switch
  simp only [mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  simp only [sub_mul,Finset.sum_sub_distrib,basis_at_coefficient]

omit [Fintype X] in
theorem switch_mul_span (R:X→Y→Prop)(S:Y→Z→Prop) (k:Y→Z→ℝ)
    (hk:∀ y,∑ z,k y z=1) (hs:∀ y z,k y z≠0→S y z)
    (x x':X)(y y':Y) (h1:R x y)(h2:R x y')(h3:R x' y)(h4:R x' y') :
    matMul (switch x x' y y') k∈RectSpan (RelComp R S) := by
  classical
  obtain ⟨z0,hz0⟩ : ∃ z0,k y z0≠0 := by
    by_contra hn
    push_neg at hn
    have he:(∑ z,k y z)=0 := Finset.sum_eq_zero (fun z _=>hn z)
    exact zero_ne_one (he.symm.trans (hk y))
  let c:Z→ℝ := fun z=>k y z-k y' z
  have hc:(∑ z,c z)=0 := by simp [c,Finset.sum_sub_distrib,hk]
  have he : matMul (switch x x' y y') k=∑ z,c z • switch x x' z z0 := by
    funext i j
    rw [switch_mul]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    unfold switch
    calc
      (basis x i-basis x' i)*(k y j-k y' j) =
          (∑ z,c z*(basis z j-basis z0 j))*(basis x i-basis x' i) := by
            rw [zero_vector_decompose c hc z0 j]
            dsimp [c]
            ring
      _ = ∑ z,c z*((basis x i-basis x' i)*(basis z j-basis z0 j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        ring
  rw [he]
  apply Submodule.sum_mem
  intro z hz
  by_cases hcz:c z=0
  · simp [hcz]
  · have hs' : S y z ∨ S y' z := by
      by_cases hky:k y z=0
      · right
        apply hs
        intro he
        exact hcz (by simp [c,hky,he])
      · exact Or.inl (hs _ _ hky)
    have hxz : RelComp R S x z := hs'.elim (fun h=>⟨y,h1,h⟩) (fun h=>⟨y',h2,h⟩)
    have hx'z : RelComp R S x' z := hs'.elim (fun h=>⟨y,h3,h⟩) (fun h=>⟨y',h4,h⟩)
    have hx0 : RelComp R S x z0 := ⟨y,h1,hs _ _ hz0⟩
    have hx'0 : RelComp R S x' z0 := ⟨y,h3,hs _ _ hz0⟩
    exact (RectSpan _).smul_mem _ (switch_mem _ x x' z z0 hxz hx0 hx'z hx'0)

omit [Fintype X] in
theorem rectspan_right_transport (R:X→Y→Prop)(S:Y→Z→Prop)(k:Y→Z→ℝ)
    (hk:∀ y,∑ z,k y z=1) (hs:∀ y z,k y z≠0→S y z)
    (d:X→Y→ℝ) (hd:d∈RectSpan R) : matMul d k∈RectSpan (RelComp R S) := by
  have he : RectSpan R ≤ Submodule.comap (mulRight k) (RectSpan (RelComp R S)) := by
    apply Submodule.span_le.mpr
    intro e he
    obtain ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩ := he
    exact switch_mul_span R S k hk hs x x' y y' h1 h2 h3 h4
  exact he hd


def transposeLin : (X→Y→ℝ)→ₗ[ℝ](Y→X→ℝ) where
  toFun d := fun y x=>d x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] in
theorem rectspan_transpose (R:X→Y→Prop) (d:X→Y→ℝ) (hd:d∈RectSpan R) :
    (fun y x=>d x y)∈RectSpan (fun y x=>R x y) := by
  have he : RectSpan R ≤ Submodule.comap transposeLin (RectSpan (fun y x=>R x y)) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩ := hv
    change (fun j i=>switch x x' y y' i j)∈RectSpan (fun y x=>R x y)
    rw [switch_transpose]
    exact switch_mem _ y y' x x' h1 h3 h2 h4
  exact he hd

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem transpose_mul (d:X→Y→ℝ)(k:Y→Z→ℝ) :
    (fun z x=>matMul d k x z)=matMul (fun z y=>k y z) (fun y x=>d x y) := by
  funext z x
  unfold matMul
  apply Finset.sum_congr rfl
  intro y hy
  ring

omit [Fintype Z] in
theorem rectspan_left_transport (R:X→Y→Prop)(S:Y→Z→Prop)(k:X→Y→ℝ)
    (hk:∀ y,∑ x,k x y=1) (hs:∀ x y,k x y≠0→R x y)
    (d:Y→Z→ℝ) (hd:d∈RectSpan S) : matMul k d∈RectSpan (RelComp R S) := by
  have ht := rectspan_transpose S d hd
  have hr := rectspan_right_transport (fun z y=>S y z) (fun y x=>R x y)
    (fun y x=>k x y) hk (fun y x h=>hs x y h) (fun z y=>d y z) ht
  have hrt := rectspan_transpose _ _ hr
  have he : (fun x z=>RelComp (fun z y=>S y z) (fun y x=>R x y) z x) =
      RelComp R S := by
    funext x z
    apply propext
    simp only [RelComp,and_comm]
  rw [he] at hrt
  rw [←transpose_mul k d] at hrt
  exact hrt

noncomputable def markov (m:Y→ℝ) (a:X→Y→ℝ) (b:Y→Z→ℝ) : X→Z→ℝ :=
  fun x z=>∑ y,a x y*b y z/m y

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem markov_difference (m:Y→ℝ) (a a0:X→Y→ℝ) (b b0:Y→Z→ℝ) :
    markov m a b-markov m a0 b0=
    matMul (a-a0) (fun y z=>b y z/m y)+matMul (fun x y=>a0 x y/m y) (b-b0) := by
  funext x z
  simp only [Pi.sub_apply,Pi.add_apply,markov,matMul]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [div_eq_mul_inv]
  ring

theorem markov_rectspan_difference (R:X→Y→Prop)(S:Y→Z→Prop)
    (m:Y→ℝ) (hm:∀ y,m y≠0) (a a0:X→Y→ℝ) (b b0:Y→Z→ℝ)
    (ha:∀ y,∑ x,a0 x y=m y) (hb:∀ y,∑ z,b y z=m y)
    (hsa:∀ x y,a0 x y≠0→R x y) (hsb:∀ y z,b y z≠0→S y z)
    (da:a-a0∈RectSpan R) (db:b-b0∈RectSpan S) :
    markov m a b-markov m a0 b0∈RectSpan (RelComp R S) := by
  have hR := rectspan_right_transport R S (fun y z=>b y z/m y) (by
    intro y
    rw [←Finset.sum_div,hb,div_self (hm y)])
    (by intro y z hn; apply hsb; intro he; exact hn (by simp [he])) (a-a0) da
  have hL := rectspan_left_transport R S (fun x y=>a0 x y/m y) (by
    intro y
    rw [←Finset.sum_div,ha,div_self (hm y)])
    (by intro x y hn; apply hsa; intro he; exact hn (by simp [he])) (b-b0) db
  rw [markov_difference]
  exact (RectSpan _).add_mem hR hL

omit [DecidableEq Y] [Fintype Y] in
theorem joint_deviation_one_middle (R:X→Y→Prop)(S:Y→Z→Prop)
    (m:Y→ℝ) (hm:∀ y,m y≠0) (a:X→Y→ℝ) (b:Y→Z→ℝ)
    (ha:∀ y,∑ x,a x y=m y) (hb:∀ y,∑ z,b y z=m y)
    (hsa:∀ x y,a x y≠0→R x y) (hsb:∀ y z,b y z≠0→S y z)
    (L:X→Y→Z→ℝ) (hL:∀ x y z,0≤L x y z)
    (hl:∀ x y,∑ z,L x y z=a x y) (hr:∀ y z,∑ x,L x y z=b y z)
    (y:Y) : (fun x z=>L x y z-a x y*b y z/m y)∈RectSpan (RelComp R S) := by
  let P:Set X := {x|a x y≠0}
  let Q:Set Z := {z|b y z≠0}
  obtain ⟨x0,hx0⟩ : P.Nonempty := by
    by_contra hn
    have he : ∀ x,a x y=0 := by
      intro x
      by_contra hne
      exact hn ⟨x,hne⟩
    have hs : (∑ x,a x y)=0 := by simp [he]
    exact hm y ((ha y).symm.trans hs)
  obtain ⟨z0,hz0⟩ : Q.Nonempty := by
    by_contra hn
    have he : ∀ z,b y z=0 := by
      intro z
      by_contra hne
      exact hn ⟨z,hne⟩
    have hs : (∑ z,b y z)=0 := by simp [he]
    exact hm y ((hb y).symm.trans hs)
  apply zero_rectangle_in_span (RelComp R S) P Q
    (fun x hx z hz=>⟨y,hsa x y hx,hsb y z hz⟩) x0 z0 hx0 hz0
  · intro x
    rw [Finset.sum_sub_distrib,hl,←Finset.sum_div,←Finset.mul_sum,hb,
      mul_div_cancel_right₀ _ (hm y),sub_self]
  · intro z
    rw [Finset.sum_sub_distrib,hr,←Finset.sum_div,←Finset.sum_mul,ha,
      mul_comm (m y),mul_div_cancel_right₀ _ (hm y),sub_self]
  · intro x z hn
    constructor
    · intro hz
      have hzero : (∑ z',L x y z')=0 := (hl x y).trans hz
      have hcell : L x y z=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _=>hL x y z')).mp hzero z (Finset.mem_univ z)
      exact hn (by simp [hz,hcell])
    · intro hz
      have hzero : (∑ x',L x' y z)=0 := (hr y z).trans hz
      have hcell : L x y z=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _=>hL x' y z)).mp hzero x (Finset.mem_univ x)
      exact hn (by simp [hz,hcell])

omit [DecidableEq Y] in
theorem joint_markov_deviation (R:X→Y→Prop)(S:Y→Z→Prop)
    (m:Y→ℝ) (hm:∀ y,m y≠0) (a:X→Y→ℝ) (b:Y→Z→ℝ)
    (ha:∀ y,∑ x,a x y=m y) (hb:∀ y,∑ z,b y z=m y)
    (hsa:∀ x y,a x y≠0→R x y) (hsb:∀ y z,b y z≠0→S y z)
    (L:X→Y→Z→ℝ) (hL:∀ x y z,0≤L x y z)
    (hl:∀ x y,∑ z,L x y z=a x y) (hr:∀ y z,∑ x,L x y z=b y z) :
    (fun x z=>∑ y,L x y z)-markov m a b∈RectSpan (RelComp R S) := by
  have he : (fun x z=>∑ y,L x y z)-markov m a b =
      ∑ y, (fun x z=>L x y z-a x y*b y z/m y) := by
    funext x z
    simp [markov,Finset.sum_apply,Finset.sum_sub_distrib]
  rw [he]
  apply Submodule.sum_mem
  intro y hy
  exact joint_deviation_one_middle R S m hm a b ha hb hsa hsb L hL hl hr y

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem markov_positive_on_path (m:Y→ℝ) (a:X→Y→ℝ) (b:Y→Z→ℝ)
    (ha:∀ x y,0≤a x y) (hb:∀ y z,0≤b y z) (hm:∀ y,0 < m y)
    (x:X)(y:Y)(z:Z) (h1:0<a x y)(h2:0<b y z) :
    0 < markov m a b x z := by
  unfold markov
  have hpos : 0<a x y*b y z/m y := div_pos (mul_pos h1 h2) (hm y)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun y' (_:y'∈Finset.univ)=>div_nonneg (mul_nonneg (ha x y') (hb y' z)) (hm y').le)
    (Finset.mem_univ y))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem joint_support_has_path (a:X→Y→ℝ)(b:Y→Z→ℝ)
    (L:X→Y→Z→ℝ)(hL:∀ x y z,0≤L x y z)
    (hl:∀ x y,∑ z,L x y z=a x y) (hr:∀ y z,∑ x,L x y z=b y z)
    (x:X)(z:Z)(hn:(∑ y,L x y z)≠0) :
    ∃ y,0<a x y ∧ 0<b y z := by
  obtain ⟨y,hy⟩ : ∃ y,L x y z≠0 := by
    by_contra h
    push_neg at h
    exact hn (Finset.sum_eq_zero (fun y _=>h y))
  have hpos : 0<L x y z := lt_of_le_of_ne (hL x y z) (Ne.symm hy)
  refine ⟨y,?_,?_⟩
  · rw [←hl x y]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun z' _=>hL x y z') (Finset.mem_univ z))
  · rw [←hr y z]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _=>hL x' y z) (Finset.mem_univ x))

omit [Fintype X] [Fintype Y] in
theorem rectangle_free_span_zero (R:X→Y→Prop)
    (h:∀ x x' y y',R x y→R x y'→R x' y→R x' y'→x=x' ∨ y=y') :
    RectSpan R=⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  intro d hd
  obtain ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩ := hd
  change switch x x' y y' = 0
  rcases h x x' y y' h1 h2 h3 h4 with he | he
  · subst x'
    funext i j
    simp [switch]
  · subst y'
    funext i j
    simp [switch]

theorem rectspan_zero_margins (R:X→Y→Prop)(d:X→Y→ℝ)(hd:d∈RectSpan R) :
    (∀ x,∑ y,d x y=0) ∧ (∀ y,∑ x,d x y=0) := by
  unfold RectSpan at hd
  induction hd using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩ := hv
    exact ⟨switch_zero_rows x x' y y',switch_zero_cols x x' y y'⟩
  | zero =>
    constructor <;> intro i <;> simp
  | add a b ha hb hia hib =>
    constructor
    · intro x
      simp [Finset.sum_add_distrib,hia.1 x,hib.1 x]
    · intro y
      simp [Finset.sum_add_distrib,hia.2 y,hib.2 y]
  | smul a v hv ih =>
    constructor
    · intro x
      simp [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,ih.1 x]
    · intro y
      simp [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,ih.2 y]

def grade (g d:X→Y→ℝ) : ℝ := ∑ x,∑ y,g x y*d x y

def gradeLin (g:X→Y→ℝ) : (X→Y→ℝ)→ₗ[ℝ]ℝ where
  toFun := grade g
  map_add' a b := by
    simp [grade,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    unfold grade
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    calc
      (∑ x,∑ y,g x y*(a*b x y)) =
          ∑ x,∑ y,a*(g x y*b x y) := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            ring
      _ = a*∑ x,∑ y,g x y*b x y := by simp [←Finset.mul_sum]

theorem grade_switch (g:X→Y→ℝ)(x x':X)(y y':Y) :
    grade g (switch x x' y y')=g x y-g x y'-g x' y+g x' y' := by
  change (∑ i:X,∑ j:Y,g i j*((basis x i-basis x' i)*(basis y j-basis y' j))) =
    g x y-g x y'-g x' y+g x' y'
  have h : ∀ i:X,
    (∑ j,g i j*((basis x i-basis x' i)*(basis y j-basis y' j))) =
      (basis x i-basis x' i)*(g i y-g i y') := by
    intro i
    calc
      (∑ j,g i j*((basis x i-basis x' i)*(basis y j-basis y' j))) =
          ∑ j,(basis x i-basis x' i)*(g i j*(basis y j-basis y' j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (basis x i-basis x' i)*(g i y-g i y') := by
        rw [←Finset.mul_sum]
        congr 1
        simp only [mul_sub,Finset.sum_sub_distrib]
        have h1 : (∑ j,g i j*basis y j)=g i y := by
          calc
            (∑ j,g i j*basis y j) = ∑ j,basis y j*g i j := by
              apply Finset.sum_congr rfl
              intro j hj
              exact mul_comm _ _
            _ = g i y := basis_at_coefficient (g i) y
        have h2 : (∑ j,g i j*basis y' j)=g i y' := by
          calc
            (∑ j,g i j*basis y' j) = ∑ j,basis y' j*g i j := by
              apply Finset.sum_congr rfl
              intro j hj
              exact mul_comm _ _
            _ = g i y' := basis_at_coefficient (g i) y'
        rw [h1,h2]
  simp only [h]
  simp only [sub_mul,Finset.sum_sub_distrib,basis_at_coefficient]
  ring

theorem grade_annihilator_iff_rectangles (R:X→Y→Prop)(g:X→Y→ℝ) :
    (∀ d∈RectSpan R,grade g d=0) ↔
      ∀ x x' y y', R x y→R x y'→R x' y→R x' y'→
        g x y+g x' y'=g x y'+g x' y := by
  constructor
  · intro h x x' y y' h1 h2 h3 h4
    have he := h _ (switch_mem R x x' y y' h1 h2 h3 h4)
    rw [grade_switch] at he
    linarith
  · intro h
    have he : RectSpan R ≤ LinearMap.ker (gradeLin g) := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨x,x',y,y',h1,h2,h3,h4,rfl⟩ := hv
      change grade g (switch x x' y y')=0
      rw [grade_switch]
      linarith [h x x' y y' h1 h2 h3 h4]
    intro d hd
    exact he hd
end Rectangles
end RectangleGrade
