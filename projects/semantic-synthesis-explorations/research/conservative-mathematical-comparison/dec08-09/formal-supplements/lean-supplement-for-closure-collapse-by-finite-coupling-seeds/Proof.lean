import Mathlib
open scoped BigOperators NNReal
namespace SeededCoupling
section Arrays
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Group U] [DecidableEq X]

def Joint {M : Type*} [Fintype M] (a:X→M→ℝ≥0) (b:M→Z→ℝ≥0)
    (c:X→Z→ℝ≥0) (L:X→M→Z→ℝ≥0) : Prop :=
  (∀ x m, ∑ z,L x m z=a x m) ∧
  (∀ m z, ∑ x,L x m z=b m z) ∧
  (∀ x z, ∑ m,L x m z=c x z)

def Compose {M : Type*} [Fintype M] (a:X→M→ℝ≥0) (b:M→Z→ℝ≥0) : Set (X→Z→ℝ≥0) :=
  {c | ∃L,Joint a b c L}

noncomputable def uniform : ℝ≥0 := (Fintype.card U : ℝ≥0)⁻¹

theorem uniform_sum : (∑ _ : U, uniform (U:=U)) = 1 := by
  have hn : (Fintype.card U : ℝ≥0)≠0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=U)
  simp [uniform,Finset.sum_const,nsmul_eq_mul,hn]

def delta (a x:X) : ℝ≥0 := if x=a then 1 else 0

theorem delta_sum (a:X) : (∑ x,delta a x)=1 := by
  simp [delta]

theorem delta_weighted_sum (a:X) (f:X→ℝ≥0) :
    (∑ x,delta a x*f x)=f a := by
  simp [delta,Finset.sum_ite_eq',ite_mul]

variable (F:Y→U→X) (m:Y→ℝ≥0) (b:Y→Z→ℝ≥0)

noncomputable def conditional (y:Y) (x:X) : ℝ≥0 :=
  uniform (U:=U) * ∑ u,delta (F y u) x

noncomputable def baseLeft (x:X) (y:Y) : ℝ≥0 := m y * conditional F y x
def baseRight (y:Y) (z:Z) : ℝ≥0 := m y*b y z

noncomputable def graphLeft (t:U) (x:X) (v:Y×U) : ℝ≥0 :=
  m v.1 * uniform (U:=U) * delta (F v.1 (v.2*t)) x
noncomputable def seededRight (v:Y×U) (z:Z) : ℝ≥0 :=
  uniform (U:=U) * baseRight m b v.1 z
noncomputable def independentLeft (x:X) (v:Y×U) : ℝ≥0 :=
  uniform (U:=U)*baseLeft F m x v.1

noncomputable def markovComposite (x:X) (z:Z) : ℝ≥0 :=
  ∑ y,baseLeft F m x y*b y z

omit [Fintype X] [Fintype Y] in
theorem shifted_seed_sum (y:Y) (x:X) (t:U) :
    (∑ u,delta (F y (u*t)) x) = ∑ u,delta (F y u) x :=
  Equiv.sum_comp (Equiv.mulRight t) (fun u=>delta (F y u) x)

omit [Fintype X] [Fintype Y] in
theorem shifted_parameter_sum (y:Y) (x:X) (u:U) :
    (∑ t,delta (F y (u*t)) x) = ∑ t,delta (F y t) x :=
  Equiv.sum_comp (Equiv.mulLeft u) (fun v=>delta (F y v) x)

omit [Fintype X] [Fintype Y] in
theorem graph_average (x:X) (v:Y×U) :
    (∑ t,uniform (U:=U)*graphLeft F m t x v)=independentLeft F m x v := by
  unfold graphLeft independentLeft baseLeft conditional
  simp only [←mul_assoc]
  rw [←Finset.mul_sum,shifted_parameter_sum]

omit [Fintype X] [Fintype Y] in
theorem graph_forget_seed (t:U) (x:X) (y:Y) :
    (∑ u,graphLeft F m t x (y,u))=baseLeft F m x y := by
  change (∑ u,m y * uniform (U:=U) * delta (F y (u*t)) x) =
    m y * (uniform (U:=U) * ∑ u,delta (F y u) x)
  rw [←Finset.mul_sum,shifted_seed_sum]
  ring

omit [Fintype Y] [Fintype Z] in
theorem right_forget_seed (y:Y) (z:Z) :
    (∑ u:U,seededRight (U:=U) m b (y,u) z)=baseRight m b y z := by
  change (∑ _ : U, uniform (U:=U)*baseRight m b y z)=baseRight m b y z
  rw [←Finset.sum_mul,uniform_sum,one_mul]

omit [Fintype X] [Fintype Y] in
theorem independent_forget_seed (x:X) (y:Y) :
    (∑ u:U,independentLeft F m x (y,u))=baseLeft F m x y := by
  change (∑ _ : U, uniform (U:=U)*baseLeft F m x y)=baseLeft F m x y
  rw [←Finset.sum_mul,uniform_sum,one_mul]


omit [Fintype Y] in
theorem conditional_normalized (y:Y) : (∑ x, conditional F y x)=1 := by
  unfold conditional
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp [delta_sum,Finset.sum_const,nsmul_eq_mul,uniform,
    show (Fintype.card U : ℝ≥0)≠0 by exact_mod_cast Fintype.card_ne_zero (α:=U)]

omit [Fintype Y] in
theorem graph_middle (t:U) (v:Y×U) :
    (∑ x,graphLeft F m t x v)=m v.1*uniform (U:=U) := by
  unfold graphLeft
  rw [←Finset.mul_sum,delta_sum,mul_one]

omit [Fintype Y] in
theorem independent_middle (v:Y×U) :
    (∑ x,independentLeft F m x v)=m v.1*uniform (U:=U) := by
  unfold independentLeft baseLeft
  rw [←Finset.mul_sum,←Finset.mul_sum,conditional_normalized,mul_one,mul_comm]

omit [Fintype X] in
theorem graph_same_source (t:U) (x:X) :
    (∑ v:Y×U,graphLeft F m t x v)=∑ y,baseLeft F m x y := by
  rw [Fintype.sum_prod_type]
  simp only [graph_forget_seed F m t x]

omit [Fintype X] in
theorem independent_same_source (x:X) :
    (∑ v:Y×U,independentLeft F m x v)=∑ y,baseLeft F m x y := by
  rw [Fintype.sum_prod_type]
  simp only [independent_forget_seed F m x]

omit [Fintype Y] [Group U] in
theorem right_same_middle (hb:∀ y:Y,∑ z,b y z=1) (v:Y×U) :
    (∑ z,seededRight (U:=U) m b v z)=m v.1*uniform (U:=U) := by
  unfold seededRight baseRight
  rw [←Finset.mul_sum,←Finset.mul_sum,hb,mul_one,mul_comm]

omit [Fintype Z] in
theorem right_same_target (z:Z) :
    (∑ v:Y×U,seededRight (U:=U) m b v z)=∑ y,baseRight m b y z := by
  rw [Fintype.sum_prod_type]
  simp only [right_forget_seed (U:=U) m b]


noncomputable def graphJoint (t:U) (x:X) (v:Y×U) (z:Z) : ℝ≥0 :=
  delta (F v.1 (v.2*t)) x * seededRight (U:=U) m b v z

omit [Fintype X] [Fintype Y] in
theorem graphJoint_left (hb:∀ y:Y,∑ z,b y z=1)
    (t:U) (x:X) (v:Y×U) :
    (∑ z,graphJoint F m b t x v z)=graphLeft F m t x v := by
  unfold graphJoint seededRight baseRight graphLeft
  simp only [←mul_assoc]
  rw [←Finset.mul_sum,hb,mul_one]
  ring

omit [Fintype Y] [Fintype Z] in
theorem graphJoint_right (t:U) (v:Y×U) (z:Z) :
    (∑ x,graphJoint F m b t x v z)=seededRight (U:=U) m b v z := by
  unfold graphJoint
  rw [←Finset.sum_mul,delta_sum,one_mul]

omit [Fintype X] [Fintype Z] in
theorem graphJoint_outer (t:U) (x:X) (z:Z) :
    (∑ v:Y×U,graphJoint F m b t x v z)=markovComposite F m b x z := by
  unfold markovComposite
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y hy
  have he : ∀ u:U,graphJoint F m b t x (y,u) z=
      graphLeft F m t x (y,u)*b y z := by
    intro u
    unfold graphJoint graphLeft seededRight baseRight
    ring
  simp only [he]
  rw [←Finset.sum_mul,graph_forget_seed]

theorem graphJoint_unique (t:U) (c:X→Z→ℝ≥0)
    (L:X→Y×U→Z→ℝ≥0)
    (h:Joint (graphLeft F m t) (seededRight (U:=U) m b) c L) :
    L=graphJoint F m b t := by
  funext x v z
  have off : ∀ x':X,x'≠F v.1 (v.2*t) → L x' v z=0 := by
    intro x' hne
    have hz : (∑ z',L x' v z')=0 := by
      rw [h.1]
      simp [graphLeft,delta,hne]
    exact Finset.sum_eq_zero_iff.mp hz z (Finset.mem_univ z)
  by_cases he:x=F v.1 (v.2*t)
  · have hs : (∑ x',L x' v z)=L (F v.1 (v.2*t)) v z := by
      apply Finset.sum_eq_single (F v.1 (v.2*t))
      · intro x' hx' hn
        exact off x' hn
      · simp
    rw [h.2.1] at hs
    rw [he]
    simp [graphJoint,delta,hs]
  · simp [off x he,graphJoint,delta,he]

theorem graph_comp_singleton (hb:∀ y:Y,∑ z,b y z=1) (t:U) :
    Compose (graphLeft F m t) (seededRight (U:=U) m b) =
      {markovComposite F m b} := by
  ext c
  constructor
  · rintro ⟨L,h⟩
    have he := graphJoint_unique F m b t c L h
    subst L
    change c=markovComposite F m b
    funext x z
    rw [←h.2.2,graphJoint_outer]
  · intro h
    change c=markovComposite F m b at h
    subst c
    exact ⟨graphJoint F m b t,graphJoint_left F m b hb t,
      graphJoint_right F m b t,graphJoint_outer F m b t⟩

noncomputable def forgetJoint (L:X→Y×U→Z→ℝ≥0) (x:X)(y:Y)(z:Z) : ℝ≥0 :=
  ∑ u,L x (y,u) z

theorem forgetJoint_valid (c:X→Z→ℝ≥0) (L:X→Y×U→Z→ℝ≥0)
    (h:Joint (independentLeft F m) (seededRight (U:=U) m b) c L) :
    Joint (baseLeft F m) (baseRight m b) c (forgetJoint L) := by
  constructor
  · intro x y
    unfold forgetJoint
    rw [Finset.sum_comm]
    simp only [h.1]
    exact independent_forget_seed F m x y
  · constructor
    · intro y z
      unfold forgetJoint
      rw [Finset.sum_comm]
      simp only [h.2.1]
      exact right_forget_seed (U:=U) m b y z
    · intro x z
      unfold forgetJoint
      calc
        (∑ y, ∑ u,L x (y,u) z) = ∑ v:Y×U,L x v z :=
          (Fintype.sum_prod_type (fun v:Y×U=>L x v z)).symm
        _ = c x z := h.2.2 x z

noncomputable def seedJoint (L:X→Y→Z→ℝ≥0) (x:X)(v:Y×U)(z:Z) : ℝ≥0 :=
  uniform (U:=U)*L x v.1 z

theorem seedJoint_valid (c:X→Z→ℝ≥0) (L:X→Y→Z→ℝ≥0)
    (h:Joint (baseLeft F m) (baseRight m b) c L) :
    Joint (independentLeft F m) (seededRight (U:=U) m b) c (seedJoint (U:=U) L) := by
  constructor
  · intro x v
    unfold seedJoint independentLeft
    rw [←Finset.mul_sum,h.1]
  · constructor
    · intro v z
      unfold seedJoint seededRight
      rw [←Finset.mul_sum,h.2.1]
    · intro x z
      unfold seedJoint
      rw [Fintype.sum_prod_type]
      simp only [←Finset.sum_mul,uniform_sum,one_mul]
      exact h.2.2 x z

theorem seeded_comp_exact :
    Compose (independentLeft F m) (seededRight (U:=U) m b) =
      Compose (baseLeft F m) (baseRight m b) := by
  ext c
  constructor
  · rintro ⟨L,h⟩
    exact ⟨forgetJoint L,forgetJoint_valid F m b c L h⟩
  · rintro ⟨L,h⟩
    exact ⟨seedJoint (U:=U) L,seedJoint_valid F m b c L h⟩


def SetCompose {M : Type*} [Fintype M] (A:Set (X→M→ℝ≥0)) (B:Set (M→Z→ℝ≥0)) :
    Set (X→Z→ℝ≥0) := {c|∃ a∈A,∃ b∈B,c∈Compose a b}

theorem graph_family_comp (hb:∀ y:Y,∑ z,b y z=1) :
    SetCompose (Set.range (graphLeft F m)) {seededRight (U:=U) m b} =
      {markovComposite F m b} := by
  ext c
  constructor
  · rintro ⟨a,⟨t,rfl⟩,b',hB,hc⟩
    change b'=seededRight (U:=U) m b at hB
    subst b'
    rw [graph_comp_singleton F m b hb t] at hc
    exact hc
  · intro hc
    refine ⟨graphLeft F m (1:U),⟨1,rfl⟩,seededRight (U:=U) m b,rfl,?_⟩
    rwa [graph_comp_singleton F m b hb]

theorem finite_mixture_nucleus_collapse (hb:∀ y:Y,∑ z,b y z=1)
    (ja:Set (X→Y×U→ℝ≥0)→Set (X→Y×U→ℝ≥0))
    (jb:Set ((Y×U)→Z→ℝ≥0)→Set ((Y×U)→Z→ℝ≥0))
    (jc:Set (X→Z→ℝ≥0)→Set (X→Z→ℝ≥0))
    (havg:∀ (k:U→X→Y×U→ℝ≥0) (A:Set (X→Y×U→ℝ≥0)),
      (∀ t,k t∈A)→(fun x v=>∑ t, uniform (U:=U)*k t x v)∈ja A)
    (hB:∀ d,d∈jb {d})
    (hmul:∀ A B,SetCompose (ja A) (jb B)⊆jc (SetCompose A B)) :
    Compose (baseLeft F m) (baseRight m b) ⊆ jc {markovComposite F m b} := by
  intro c hc
  let A := Set.range (graphLeft F m)
  let B : Set ((Y×U)→Z→ℝ≥0) := {seededRight (U:=U) m b}
  have hmean : independentLeft F m∈ja A := by
    have he : (fun x v=>∑ t,uniform (U:=U)*graphLeft F m t x v)=independentLeft F m :=
      funext (fun x=>funext (graph_average F m x))
    rw [←he]
    exact havg (graphLeft F m) A (fun t=>⟨t,rfl⟩)
  have hcomp : c∈Compose (independentLeft F m) (seededRight (U:=U) m b) := by
    rwa [seeded_comp_exact F m b]
  have hc' : c∈SetCompose (ja A) (jb B) :=
    ⟨independentLeft F m,hmean,seededRight (U:=U) m b,hB _,hcomp⟩
  have hh := hmul A B hc'
  change c∈jc (SetCompose (Set.range (graphLeft F m)) {seededRight (U:=U) m b}) at hh
  rwa [graph_family_comp F m b hb] at hh
end Arrays
end SeededCoupling
