import Mathlib
namespace IntrinsicNativeLaws
open scoped BigOperators

section Native
variable {I J K X Y : Type*}

def Pres (R : Set (J → X)) (f : (I → X) → X) : Prop :=
  ∀ x : I → J → X, (∀ i, x i ∈ R) → (fun j => f (fun i => x i j)) ∈ R

theorem pres_projection (R : Set (J → X)) (i : I) :
    Pres R (fun x : I → X => x i) := by
  intro x hx
  exact hx i

theorem pres_minor {R : Set (J → X)} {f : (I → X) → X} (h : Pres R f)
    (s : I → K) : Pres R (fun x : K → X => f (x ∘ s)) := by
  intro x hx
  exact h (x ∘ s) (fun i => hx (s i))

theorem pres_comp {R : Set (J → X)} {f : (I → X) → X}
    {g : I → (K → X) → X} (hf : Pres R f) (hg : ∀ i, Pres R (g i)) :
    Pres R (fun x : K → X => f (fun i => g i x)) := by
  intro x hx
  exact hf (fun i j => g i (fun k => x k j)) (fun i => hg i x hx)

theorem pres_product_context {A : Type*} (R : A → Set (J → X))
    (f : (I → X) → X) :
    Pres (⋂ a, R a) f ↔
    ∀ x : I → J → X, (∀ i a, x i ∈ R a) → ∀ a, (fun j => f (fun i => x i j)) ∈ R a := by
  simp [Pres, Set.mem_iInter]

def Commutes (q : X → Y) (f : (I → X) → X) (g : (I → Y) → Y) : Prop :=
  ∀ x, q (f x) = g (q ∘ x)

theorem descends_iff_kernel (q : X → Y) (f : (I → X) → X)
    (s : Y → X) (hs : ∀ y, q (s y) = y) :
    (∃ g : (I → Y) → Y, Commutes q f g) ↔
    ∀ x x' : I → X, (∀ i, q (x i) = q (x' i)) → q (f x) = q (f x') := by
  constructor
  · rintro ⟨g,hg⟩ x x' h
    rw [hg x,hg x']
    congr 1
    funext i
    exact h i
  · intro h
    refine ⟨fun y => q (f (s ∘ y)),?_⟩
    intro x
    apply h
    intro i
    exact (hs (q (x i))).symm

theorem descent_unique (q : X → Y) (f : (I → X) → X)
    (s : Y → X) (hs : ∀ y, q (s y) = y)
    (g h : (I → Y) → Y) (hg : Commutes q f g) (hh : Commutes q f h) : g = h := by
  funext y
  have he : q ∘ (s ∘ y) = y := funext (fun i => hs (y i))
  rw [← he, ← hg (s ∘ y), ← hh (s ∘ y)]

theorem descent_comp (q : X → Y) (f : (I → X) → X) (f' : (I → Y) → Y)
    (g : I → (K → X) → X) (g' : I → (K → Y) → Y)
    (hf : Commutes q f f') (hg : ∀ i, Commutes q (g i) (g' i)) :
    Commutes q (fun x => f (fun i => g i x)) (fun y => f' (fun i => g' i y)) := by
  intro x
  rw [hf]
  congr 1
  funext i
  exact hg i x

theorem graph_iff (q : X → Y) (f : (I → X) → X) (g : (I → Y) → Y) :
    (∀ z : I → X × Y, (∀ i, (z i).2 = q (z i).1) →
      g (fun i => (z i).2) = q (f (fun i => (z i).1))) ↔ Commutes q f g := by
  constructor
  · intro h x
    exact (h (fun i => (x i,q (x i))) (fun _ => rfl)).symm
  · intro h z hz
    rw [h]
    congr 1
    funext i
    exact hz i

theorem conjugate_commutes (e : X ≃ Y) (f : (I → X) → X) :
    Commutes e f (fun y => e (f (e.symm ∘ y))) := by
  intro x
  congr 2
  funext i
  exact (e.symm_apply_apply _).symm

end Native

section Independent
variable {ι : Type*} {D : ι → Type*}

def ProductVisible (R : Set ((i : ι) → D i)) : Set ((i : ι) → D i) :=
  {x | ∀ i, ∃ r ∈ R, r i = x i}

def IndependentSelectors (R : Set ((i : ι) → D i)) : Prop :=
  ∀ x : ι → ((i : ι) → D i), (∀ i, x i ∈ R) → (fun i => x i i) ∈ R

theorem selectors_product_iff (R : Set ((i : ι) → D i)) :
    IndependentSelectors R ↔ R = ProductVisible R := by
  classical
  constructor
  · intro h
    ext y
    constructor
    · intro hy i
      exact ⟨y,hy,rfl⟩
    · intro hy
      choose x hx he using hy
      have hv : (fun i => x i i) = y := funext he
      rw [← hv]
      exact h x hx
  · intro h x hx
    rw [h]
    intro i
    exact ⟨x i,hx i,rfl⟩

theorem pair_splice_product {A B : Type*} (R : Set (A × B)) :
    (∀ a a' b b', (a,b) ∈ R → (a',b') ∈ R → (a,b') ∈ R) ↔
      R = (Prod.fst '' R) ×ˢ (Prod.snd '' R) := by
  constructor
  · intro h
    ext p
    rcases p with ⟨a,b⟩
    constructor
    · intro hp
      exact ⟨⟨(a,b),hp,rfl⟩,⟨(a,b),hp,rfl⟩⟩
    · rintro ⟨⟨⟨x,y⟩,hx,he⟩,⟨⟨u,v⟩,hu,hh⟩⟩
      dsimp at he hh
      subst x
      subst v
      exact h a u y b hx hu
  · intro h a a' b b' ha hb
    rw [h]
    exact ⟨⟨(a,b),ha,rfl⟩,⟨(a',b'),hb,rfl⟩⟩
end Independent

section Scalar
variable {A B : Type*}
def Corner (c : A → B → ℝ) : Prop :=
  ∀ a a' b b', c a b + c a' b' = c a b' + c a' b

theorem opposite_swap_forces_corner (c : A → B → ℝ)
    (h : ∀ a a' b b', c a b' + c a' b ≤ c a b + c a' b') : Corner c := by
  intro a a' b b'
  exact le_antisymm (h a a' b' b) (h a a' b b')

theorem corner_additive_iff (c : A → B → ℝ) (a₀ : A) (b₀ : B) :
    Corner c ↔ ∀ a b, c a b = (c a b₀ - c a₀ b₀) + c a₀ b := by
  constructor
  · intro h a b
    linarith [h a a₀ b b₀]
  · intro h a a' b b'
    rw [h a b,h a' b',h a b',h a' b]
    ring

theorem additive_swap (c : A → ℝ) (d : B → ℝ) (a a' : A) (b b' : B) :
    (c a+d b')+(c a'+d b)=(c a+d b)+(c a'+d b') := by ring

theorem independent_anchor (u : A → ℝ) (v : B → ℝ) (a₀ : A) (b₀ : B)
    (ha : 0 ≤ u a₀) (hb : 0 ≤ v b₀)
    (h : ∀ a b, u a + v b ≤ 0) : (∀ a, u a ≤ 0) ∧ (∀ b, v b ≤ 0) := by
  constructor
  · intro a
    linarith [h a b₀]
  · intro b
    linarith [h a₀ b]

theorem independent_sup_budget (u : A → ℝ) (v : B → ℝ) (s t c : ℝ)
    (hu : ∀ a, u a ≤ s) (hv : ∀ b, v b ≤ t)
    (ha : ∃ a, u a = s) (hb : ∃ b, v b = t) :
    (∀ a b, c + u a + v b ≤ 0) ↔ c+s+t ≤ 0 := by
  constructor
  · intro h
    rcases ha with ⟨a,ha⟩
    rcases hb with ⟨b,hb⟩
    linarith [h a b]
  · intro h a b
    linarith [hu a,hv b]

theorem independent_sup_budget_approx (u : A → ℝ) (v : B → ℝ) (s t c : ℝ)
    (hu : ∀ a, u a ≤ s) (hv : ∀ b, v b ≤ t)
    (ha : ∀ ε>0, ∃ a, s-ε < u a)
    (hb : ∀ ε>0, ∃ b, t-ε < v b) :
    (∀ a b, c + u a + v b ≤ 0) ↔ c+s+t ≤ 0 := by
  constructor
  · intro h
    by_contra! hpos
    let ε := (c+s+t)/4
    have hp : 0 < ε := by dsimp [ε]; linarith
    rcases ha ε hp with ⟨a,ha⟩
    rcases hb ε hp with ⟨b,hb⟩
    dsimp [ε] at ha hb
    linarith [h a b]
  · intro h a b
    linarith [hu a,hv b]

theorem independent_finite_budget {ι : Type*} [Fintype ι] {D : ι → Type*}
    (u : (i : ι) → D i → ℝ) (s : ι → ℝ) (c : ℝ)
    (hu : ∀ i a, u i a ≤ s i) (ha : ∀ i, ∃ a, u i a = s i) :
    (∀ x : (i : ι) → D i, c + ∑ i, u i (x i) ≤ 0) ↔ c+∑ i, s i ≤ 0 := by
  classical
  constructor
  · intro h
    choose x hx using ha
    simpa only [hx] using h x
  · intro h x
    have hs : ∑ i, u i (x i) ≤ ∑ i, s i := Finset.sum_le_sum (fun i _ => hu i (x i))
    linarith

theorem gauge_sum (a d e h k : ℝ) :
    (a-h-k)+(d+h)+(e+k)=a+d+e := by ring

theorem neutral_debt {ι : Type*} [Fintype ι] (d : ι → ℝ) (h : ∀ i, 0 ≤ d i) :
    (∑ i, d i) ≤ 0 ↔ ∀ i, d i=0 := by
  classical
  constructor
  · intro hd i
    have hi : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
    linarith [h i]
  · intro hd
    simp [hd]

theorem normalized_debt_nonnegative {I K : Type*} [Fintype I] [Fintype K]
    (out : K → ℝ) (inp : I → ℝ) (w : K → ℝ) (p : I → ℝ)
    (hw : ∀ k, 0 ≤ w k) (ho : ∀ k, 0 ≤ out k) (hi : ∀ i, inp i = 0) :
    0 ≤ (∑ k, w k*out k) - ∑ i, p i*inp i := by
  simp [hi]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (ho k))

theorem free_interval_probe {I : Type*} [Fintype I] (d : ℝ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∀ x : I → ℝ, (∀ i, 0 ≤ x i) → d-∑ i, p i*x i ≤ d) ∧
    (∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ d-∑ i, p i*x i = d) := by
  constructor
  · intro x hx
    have hn : 0 ≤ ∑ i, p i*x i := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hx i))
    linarith
  · exact ⟨fun _ => 0,fun _=>le_rfl,by simp⟩

end Scalar

section Pareto
variable {I : Type*}
def Accept (S : Set (I → ℝ)) (a e : I → ℝ) : Prop :=
  ∃ d ∈ S, ∀ i, d i + e i ≤ a i

def Viable (S : Set (I → ℝ)) (a : I → ℝ) : Set (I → ℝ) :=
  {d | d ∈ S ∧ ∀ i, d i ≤ a i}

theorem accept_monotone_complement (S : Set (I → ℝ)) (a e f : I → ℝ)
    (h : ∀ i, f i ≤ e i) (he : Accept S a e) : Accept S a f := by
  rcases he with ⟨d,hd,hde⟩
  exact ⟨d,hd,fun i => by linarith [h i,hde i]⟩

theorem accept_monotone_debt (a e d d' : I → ℝ)
    (h : ∀ i, d' i ≤ d i) (hd : ∀ i, d i + e i ≤ a i) :
    ∀ i, d' i + e i ≤ a i := by
  intro i
  linarith [h i,hd i]

theorem accept_iff_viable (S : Set (I → ℝ)) (a e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    Accept S a e ↔ Accept (Viable S a) a e := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,⟨hd,fun i => by linarith [h i,he i]⟩,h⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd.1,h⟩

theorem saturated_acceptance_iff_domination (S T : Set (I → ℝ)) (a : I → ℝ) :
    (∀ e : I → ℝ, (∀ i, 0 ≤ e i) → Accept S a e → Accept T a e) ↔
      ∀ d ∈ Viable S a, ∃ d' ∈ T, ∀ i, d' i ≤ d i := by
  constructor
  · intro h d hd
    let e : I → ℝ := fun i => a i-d i
    have he : ∀ i, 0 ≤ e i := fun i => sub_nonneg.mpr (hd.2 i)
    have hh : Accept S a e := ⟨d,hd.1,fun i => by dsimp [e]; linarith⟩
    rcases h e he hh with ⟨d',hd',hh'⟩
    exact ⟨d',hd',fun i=>by have := hh' i; dsimp [e] at this; linarith⟩
  · intro h e he hh
    rcases hh with ⟨d,hd,hh⟩
    have hd' : d ∈ Viable S a := ⟨hd,fun i=>by linarith [he i,hh i]⟩
    rcases h d hd' with ⟨d',hd',hle⟩
    exact ⟨d',hd',accept_monotone_debt a e d d' hle hh⟩

def MinimalDebt (S : Set (I → ℝ)) : Set (I → ℝ) :=
  {d | d ∈ S ∧ ∀ e ∈ S, (∀ i, e i ≤ d i) → e = d}

theorem minimal_same_under_mutual_domination (S T : Set (I → ℝ))
    (hs : ∀ d ∈ S, ∃ e ∈ T, ∀ i,e i≤d i)
    (ht : ∀ e ∈ T, ∃ d ∈ S, ∀ i,d i≤e i) :
    MinimalDebt S = MinimalDebt T := by
  have sub : ∀ (U V : Set (I → ℝ)),
      (∀ d ∈ U, ∃ e ∈ V, ∀ i,e i≤d i) →
      (∀ e ∈ V, ∃ d ∈ U, ∀ i,d i≤e i) →
      MinimalDebt U ⊆ MinimalDebt V := by
    intro U V hU hV d hd
    rcases hU d hd.1 with ⟨e,he,hed⟩
    rcases hV e he with ⟨d',hd',hde⟩
    have heq : d'=d := hd.2 d' hd' (fun i => (hde i).trans (hed i))
    have heq' : e=d := funext (fun i=>le_antisymm (hed i) (heq ▸ hde i))
    subst e
    refine ⟨he,?_⟩
    intro e he hed
    rcases hV e he with ⟨d',hd',hde⟩
    have heq : d'=d := hd.2 d' hd' (fun i => (hde i).trans (hed i))
    exact funext (fun i=>le_antisymm (hed i) (heq ▸ hde i))
  exact Set.Subset.antisymm (sub S T hs ht) (sub T S ht hs)

theorem minimal_sets_recover_domination (S T : Set (I → ℝ))
    (hs : ∀ d ∈ S, ∃ e ∈ MinimalDebt S, ∀ i,e i≤d i)
    (ht : ∀ d ∈ T, ∃ e ∈ MinimalDebt T, ∀ i,e i≤d i) :
    MinimalDebt S = MinimalDebt T ↔
    (∀ d ∈ S, ∃ e ∈ T, ∀ i,e i≤d i) ∧ (∀ d ∈ T, ∃ e ∈ S, ∀ i,e i≤d i) := by
  constructor
  · intro h
    constructor
    · intro d hd
      rcases hs d hd with ⟨e,he,hle⟩
      rw [h] at he
      exact ⟨e,he.1,hle⟩
    · intro d hd
      rcases ht d hd with ⟨e,he,hle⟩
      rw [← h] at he
      exact ⟨e,he.1,hle⟩
  · rintro ⟨hS,hT⟩
    exact minimal_same_under_mutual_domination S T hS hT

end Pareto

section Boolean
variable {I J : Type*}

def PosRel : Set (J → Bool) := {r | ∃ j, r j=true}

theorem bool_cover_iff (f : (I → Bool) → Bool) :
    Pres (PosRel (J:=J)) f ↔
    ∀ z : J → I → Bool, (∀ j, f (z j)=false) → ∃ i, ∀ j, z j i=false := by
  constructor
  · intro h z hz
    by_contra! hn
    have hrow : ∀ i, (fun j => z j i) ∈ PosRel (J:=J) := by
      intro i
      rcases hn i with ⟨j,hj⟩
      exact ⟨j, Bool.eq_true_of_not_eq_false hj⟩
    rcases h (fun i j=>z j i) hrow with ⟨j,hj⟩
    change f (z j)=true at hj
    rw [hz j] at hj
    contradiction
  · intro h z hz
    by_contra! hn
    have hh : ∀ j, f (fun i=>z i j)=false := by
      intro j
      exact Bool.eq_false_of_not_eq_true (fun ht=>hn ⟨j,ht⟩)
    rcases h (fun j i=>z i j) hh with ⟨i,hi⟩
    rcases hz i with ⟨j,hj⟩
    rw [hi j] at hj
    contradiction

theorem bool_low_arity_iff [Nonempty I] (f : (I → Bool) → Bool)
    (q : J → I) (hq : Function.Surjective q) :
    Pres (PosRel (J:=J)) f ↔ ∃ i, ∀ x : I → Bool, f x=false → x i=false := by
  classical
  rw [bool_cover_iff]
  constructor
  · intro h
    by_contra! hn
    choose x hx hy using hn
    rcases h (fun j=>x (q j)) (fun j=>hx (q j)) with ⟨i,hi⟩
    rcases hq i with ⟨j,hj⟩
    have hh := hi j
    change x (q j) i=false at hh
    rw [hj] at hh
    exact hy i hh
  · rintro ⟨i,hi⟩ z hz
    exact ⟨i,fun j=>hi (z j) (hz j)⟩

theorem bool_same_low_arity [Nonempty I] {K : Type*}
    (f : (I → Bool) → Bool) (q : J → I) (r : K → I)
    (hq : Function.Surjective q) (hr : Function.Surjective r) :
    Pres (PosRel (J:=J)) f ↔ Pres (PosRel (J:=K)) f := by
  rw [bool_low_arity_iff f q hq,bool_low_arity_iff f r hr]

noncomputable def TwoTrue (x : I → Bool) : Bool :=
  by classical exact if ∃ i j, i≠j ∧ x i=true ∧ x j=true then true else false

theorem twoTrue_pres [Fintype I] [Fintype J] (hcard : Fintype.card J < Fintype.card I) :
    Pres (PosRel (J:=J)) (TwoTrue (I:=I)) := by
  classical
  intro z hz
  by_contra! hno
  have hf : ∀ j, TwoTrue (fun i=>z i j)=false := by
    intro j
    exact Bool.eq_false_of_not_eq_true (fun h=>hno ⟨j,h⟩)
  have hh : ∀ j i k, z i j=true → z k j=true → i=k := by
    intro j i k hi hk
    by_contra hn
    have hu := hf j
    have he : ∃ i' k', i'≠k' ∧ z i' j=true ∧ z k' j=true := ⟨i,k,hn,hi,hk⟩
    simp [TwoTrue,he] at hu
  have hrow : ∀ i, ∃ j, z i j=true := hz
  choose g hg using hrow
  have hinj : Function.Injective g := by
    intro i k he
    exact hh (g i) i k (hg i) (he.symm ▸ hg k)
  exact (not_le_of_gt hcard) (Fintype.card_le_of_injective g hinj)

theorem twoTrue_fails_same [Nonempty I] : ¬ Pres (PosRel (J:=I)) (TwoTrue (I:=I)) := by
  classical
  intro h
  let z : I → I → Bool := fun i j=>if i=j then true else false
  have hz : ∀ i, z i ∈ PosRel (J:=I) := fun i=>⟨i,by simp [z]⟩
  rcases h z hz with ⟨j,hj⟩
  have he : ¬ ∃ i k, i≠k ∧ z i j=true ∧ z k j=true := by
    rintro ⟨i,k,hne,hi,hk⟩
    have hi' : i=j := by simpa [z] using hi
    have hk' : k=j := by simpa [z] using hk
    exact hne (hi'.trans hk'.symm)
  simp [TwoTrue,he] at hj

end Boolean

section ExactSupport
variable {K : Type*} [Fintype K]

theorem positive_weight_saturation (w x : K → ℝ) (base : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hx : ∀ k,base≤x k) (hs : ∑ k,w k=1)
    (havg : ∑ k,w k*x k≤base) (k : K) (hk : 0<w k) :
    x k=base := by
  classical
  have hz : ∀ j,0≤w j*(x j-base) := fun j=>mul_nonneg (hw j) (sub_nonneg.mpr (hx j))
  have hsum : ∑ j,w j*(x j-base)≤0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    linarith
  have hk' : w k*(x k-base)≤∑ j,w j*(x j-base) :=
    Finset.single_le_sum (fun j _=>hz j) (Finset.mem_univ k)
  have hu : x k-base≤0 := nonpos_of_mul_nonpos_right (hk'.trans hsum) hk
  linarith [hx k]

theorem additive_bool_is_projection {I : Type*} [Fintype I] [DecidableEq I]
    (f : Finset I → ℝ)
    (hbin : ∀ s, f s=0 ∨ f s=1) (he : f ∅=0) (hu : f Finset.univ=1)
    (ha : ∀ s t, Disjoint s t → f (s∪t)=f s+f t) :
    ∃ i, ∀ s, f s=if i∈s then 1 else 0 := by
  classical
  have hf : ∀ s : Finset I, f s=∑ i∈s,f {i} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using he
    | @insert a s hs ih =>
      have hdis : Disjoint ({a}:Finset I) s := by simpa using hs
      calc
        f (insert a s) = f ({a} ∪ s) := by rw [Finset.singleton_union]
        _ = f {a}+f s := ha _ _ hdis
        _ = ∑ i∈insert a s,f {i} := by rw [Finset.sum_insert hs,← ih]
  have hsum : ∑ i : I,f {i}=1 := by rw [← hf Finset.univ,hu]
  have hex : ∃ i : I,f {i}=1 := by
    by_contra! hn
    have hzero : ∀ i:I, f {i}=0 := fun i=>(hbin {i}).resolve_right (hn i)
    simp [hzero] at hsum
  rcases hex with ⟨i,hi⟩
  have hz : ∀ j≠i, f {j}=0 := by
    intro j hj
    have hle : f {i}+f {j}≤∑ k : I,f {k} := by
      have hsub : ({i,j}:Finset I)⊆Finset.univ:=Finset.subset_univ _
      have hn : ∀ k:I, 0≤f {k} := fun k=>(hbin {k}).elim (fun h=>by rw [h]) (fun h=>by rw [h];norm_num)
      have hh : (∑ k∈({i,j}:Finset I),f {k}) ≤ ∑ k:I,f {k} := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _=>hn k)
      simpa [Ne.symm hj] using hh
    linarith [show 0≤f {j} from (hbin {j}).elim (fun h=>by rw [h]) (fun h=>by rw [h];norm_num),hsum,hi]
  refine ⟨i,fun s=>?_⟩
  rw [hf]
  by_cases h : i∈s
  · rw [if_pos h]
    rw [← Finset.sum_erase_add _ _ h]
    have he' : ∑ j∈s.erase i,f {j}=0 := Finset.sum_eq_zero (fun j hj=>hz j (Finset.ne_of_mem_erase hj))
    rw [he',hi,zero_add]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j hj=>hz j (fun he=>h (he ▸ hj)))

end ExactSupport

section Weighted
variable {I K H X : Type*} [Fintype I] [Fintype K] [Fintype H]

def Improves (c : X → ℝ) (f : K → (I → X) → X)
    (w : K → ℝ) (p : I → ℝ) : Prop :=
  ∀ x, (∑ k, w k*c (f k x)) ≤ ∑ i, p i*c (x i)

theorem weighted_single_projection [DecidableEq I] (c : X → ℝ) (i : I) :
    Improves c (fun _ : Unit => fun x : I → X => x i)
      (fun _=>1) (fun j=>if j=i then 1 else 0) := by
  classical
  intro x
  simp

theorem weighted_mix (c : X → ℝ) (f : K → (I → X) → X)
    (w v : K → ℝ) (p q : I → ℝ) (t : ℝ) (ht : 0≤t) (h1 : t≤1)
    (hw : Improves c f w p) (hv : Improves c f v q) :
    Improves c f (fun k=>t*w k+(1-t)*v k) (fun i=>t*p i+(1-t)*q i) := by
  intro x
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hw x) ht)
    (mul_le_mul_of_nonneg_left (hv x) (sub_nonneg.mpr h1))

theorem weighted_minor [DecidableEq H] (c : X → ℝ) (f : K → (I → X) → X)
    (w : K → ℝ) (p : I → ℝ) (q : H → ℝ) (s : I → H)
    (hs : ∀ j, q j = ∑ i∈Finset.univ.filter (fun i=>s i=j),p i)
    (h : Improves c f w p) :
    Improves c (fun k x=>f k (x∘s)) w q := by
  classical
  intro x
  have he : ∑ i,p i*c (x (s i)) = ∑ j,q j*c (x j) := by
    calc
      _ = ∑ i, ∑ j : H, if j=s i then p i*c (x j) else 0 := by simp
      _ = ∑ j : H, ∑ i, if j=s i then p i*c (x j) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hs,Finset.sum_mul,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : s i=j
        · simp [he]
        · simp [he,Ne.symm he]
  exact (h (x∘s)).trans (le_of_eq he)

theorem weighted_independent_inner (u : K → ℝ) (p : I → ℝ)
    (v : I → H → ℝ) (q : I → H → ℝ)
    (hu : ∀ i,0≤p i) (h : ∑ k,u k≤∑ i,p i*(∑ j,v i j))
    (he : ∀ i, ∑ j,v i j≤∑ j,q i j) :
    ∑ k,u k≤∑ i,p i*(∑ j,q i j) := by
  exact h.trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (he i) (hu i)))

end Weighted

section BooleanWeighted
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

def Bit (b : Bool) : ℝ := if b then 1 else 0
def Char (s : Finset I) : I→Bool := fun i=>if i∈s then true else false

theorem bit_nonneg (b : Bool) : 0 ≤ Bit b := by
  cases b <;> norm_num [Bit]

theorem bit_binary (b : Bool) : Bit b=0 ∨ Bit b=1 := by
  cases b <;> simp [Bit]

theorem char_unary_cost (p : I → ℝ) (s : Finset I) :
    (∑ i,p i*Bit (Char s i))=∑ i∈s,p i := by
  classical
  have hs : Finset.univ.filter (fun i=>i∈s)=s := by ext i; simp
  rw [← hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈s <;> simp [Char,Bit,hi,hs]

theorem disjoint_complement_weight (p : I → ℝ) (s t : Finset I) (hd : Disjoint s t) :
    (∑ i∈s,p i)+(∑ i∈t,p i)+(∑ i∈Finset.univ \ (s∪t),p i)=∑ i,p i := by
  rw [← Finset.sum_union hd,add_comm,Finset.sum_sdiff (Finset.subset_univ _)]

theorem partition_averages_force_each (f : K → Finset I → ℝ)
    (w : K → ℝ) (p : I → ℝ) (hw : ∀ k,0≤w k) (hsw : ∑ k,w k=1)
    (hsp : ∑ i,p i=1)
    (hMean : ∀ s,∑ k,w k*f k s≤∑ i∈s,p i)
    (hCover : ∀ k,0<w k → ∀ s t,Disjoint s t →
       1≤f k s+f k t+f k (Finset.univ \ (s∪t)))
    (k : K) (hk : 0<w k) (s t : Finset I) (hd : Disjoint s t) :
    f k s+f k t+f k (Finset.univ \ (s∪t))=1 := by
  classical
  let x : K→ℝ := fun j=>if 0<w j then f j s+f j t+f j (Finset.univ \ (s∪t)) else 1
  have hlow : ∀ j,1≤x j := by
    intro j
    by_cases h : 0<w j
    · simpa [x,h] using hCover j h s t hd
    · simp [x,h]
  have hprod : ∀ j,w j*x j=w j*(f j s+f j t+f j (Finset.univ \ (s∪t))) := by
    intro j
    by_cases h : 0<w j
    · simp [x,h]
    · have hz : w j=0 := le_antisymm (le_of_not_gt h) (hw j)
      simp [hz]
  have hab : ∑ j,w j*x j≤1 := by
    simp_rw [hprod,mul_add,Finset.sum_add_distrib]
    linarith [hMean s,hMean t,hMean (Finset.univ \ (s∪t)),disjoint_complement_weight p s t hd]
  simpa [x,hk] using positive_weight_saturation w x 1 hw hlow hsw hab k hk

theorem partition_identity_additive (f : Finset I → ℝ) (he : f ∅=0)
    (h : ∀ s t,Disjoint s t → f s+f t+f (Finset.univ \ (s∪t))=1) :
    ∀ s t,Disjoint s t → f (s∪t)=f s+f t := by
  intro s t hd
  have h1 := h s t hd
  have h2 := h (s∪t) ∅ (by simp)
  simp [he] at h2
  linarith

theorem partition_identity_projection (f : Finset I→ℝ)
    (he : f ∅=0) (hbin : ∀ s,f s=0 ∨ f s=1)
    (h : ∀ s t,Disjoint s t → f s+f t+f (Finset.univ \ (s∪t))=1) :
    ∃ i,∀ s,f s=if i∈s then 1 else 0 := by
  apply additive_bool_is_projection f hbin he
  · simpa [he] using h Finset.univ ∅ (by simp)
  · exact partition_identity_additive f he h

omit [Fintype I] [DecidableEq I] in
theorem pos_pres_ones {J : Type*} (f : (I→Bool)→Bool)
    (h : Pres (PosRel (J:=J)) f) (j : J) :
    f (fun _=>true)=true := by
  have hh := h (fun _ _=>true) (fun _=>⟨j,rfl⟩)
  rcases hh with ⟨k,hk⟩
  exact hk

theorem pos_partition_cover (n : ℕ) (f : (I→Bool)→Bool)
    (h : Pres (PosRel (J:=Fin (n+3))) f) (hz : f (fun _=>false)=false)
    (s t : Finset I) :
    1≤Bit (f (Char s))+Bit (f (Char t))+Bit (f (Char (Finset.univ \ (s∪t)))) := by
  classical
  let z : I→Fin (n+3)→Bool := fun i j =>
    if j.val=0 then Char s i else if j.val=1 then Char t i else if j.val=2 then Char (Finset.univ \ (s∪t)) i else false
  have hrow : ∀ i,z i∈PosRel (J:=Fin (n+3)) := by
    intro i
    by_cases hs : i∈s
    · exact ⟨⟨0,by omega⟩,by simp [z,Char,hs]⟩
    by_cases ht : i∈t
    · exact ⟨⟨1,by omega⟩,by simp [z,Char,ht]⟩
    · exact ⟨⟨2,by omega⟩,by simp [z,Char,hs,ht]⟩
  rcases h z hrow with ⟨j,hj⟩
  change f (fun i=>z i j)=true at hj
  by_cases h0 : j.val=0
  · have hh : (fun i=>z i j)=Char s := by funext i; exact if_pos h0
    rw [hh] at hj
    rw [hj]
    change 1 ≤ 1 + Bit (f (Char t)) + Bit (f (Char (Finset.univ \ (s∪t))))
    linarith [bit_nonneg (f (Char t)),bit_nonneg (f (Char (Finset.univ \ (s∪t))))]
  by_cases h1 : j.val=1
  · have hh : (fun i=>z i j)=Char t := by funext i; dsimp only [z]; rw [if_neg h0,if_pos h1]
    rw [hh] at hj
    rw [hj]
    change 1 ≤ Bit (f (Char s)) + 1 + Bit (f (Char (Finset.univ \ (s∪t))))
    linarith [bit_nonneg (f (Char s)),bit_nonneg (f (Char (Finset.univ \ (s∪t))))]
  by_cases h2 : j.val=2
  · have hh : (fun i=>z i j)=Char (Finset.univ \ (s∪t)) := by funext i; dsimp only [z]; rw [if_neg h0,if_neg h1,if_pos h2]
    rw [hh] at hj
    rw [hj]
    change 1 ≤ Bit (f (Char s)) + Bit (f (Char t)) + 1
    linarith [bit_nonneg (f (Char s)),bit_nonneg (f (Char t))]
  · have hh : (fun i=>z i j)=(fun _=>false) := by funext i; dsimp only [z]; rw [if_neg h0,if_neg h1,if_neg h2]
    rw [hh,hz] at hj
    contradiction

theorem weighted_bool_projection_collapse (n : ℕ)
    (f : K→(I→Bool)→Bool) (w : K→ℝ) (p : I→ℝ)
    (hw : ∀ k,0≤w k) (hsw : ∑ k,w k=1) (hsp : ∑ i,p i=1)
    (hR : ∀ k,0<w k → Pres (PosRel (J:=Fin (n+3))) (f k))
    (hMean : ∀ x : I→Bool,∑ k,w k*Bit (f k x)≤∑ i,p i*Bit (x i))
    (k : K) (hk : 0<w k) :
    ∃ i : I,∀ x : I→Bool,f k x=x i := by
  classical
  have hzero : ∀ k,0<w k → f k (fun _=>false)=false := by
    intro j hj
    have hsum := hMean (fun _=>false)
    simp [Bit] at hsum
    have hz := positive_weight_saturation w (fun l=> Bit (f l (fun _=>false))) 0 hw
      (fun l=>bit_nonneg _) hsw (by simpa [Bit] using hsum) j hj
    cases he : f j (fun _=>false) <;> simp [he,Bit] at hz ⊢
  let g : K→Finset I→ℝ := fun j s=>Bit (f j (Char s))
  have hMean' : ∀ s,∑ j,w j*g j s≤∑ i∈s,p i := by
    intro s
    simpa only [g,←char_unary_cost p s] using hMean (Char s)
  have hCover : ∀ j,0<w j → ∀ s t : Finset I, Disjoint s t →
      1≤g j s+g j t+g j (Finset.univ \ (s∪t)) := by
    intro j hj s t _
    exact pos_partition_cover n (f j) (hR j hj) (hzero j hj) s t
  have hp := partition_identity_projection (g k)
    (by have he : Char (∅ : Finset I)=(fun _=>false) := by funext i; simp [Char]
        change Bit (f k (Char ∅))=0
        rw [he,hzero k hk]
        rfl)
    (fun s=>bit_binary _)
    (fun s t hd=>partition_averages_force_each g w p hw hsw hsp hMean' hCover k hk s t hd)
  rcases hp with ⟨i,hi⟩
  refine ⟨i,fun x=>?_⟩
  let s : Finset I := Finset.univ.filter (fun j=>x j=true)
  have hchar : Char s=x := by
    funext j
    cases hx : x j <;> simp [Char,s,hx]
  have hh := hi s
  change Bit (f k (Char s)) = (if i∈s then 1 else 0) at hh
  rw [hchar] at hh
  cases h1 : f k x <;> cases h2 : x i <;> simp [Bit,s,h1,h2] at hh ⊢

end BooleanWeighted
section ActualObjective
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

def Pad (m : ℕ) (b : Bool) : Fin (m+1)→Bool :=
  fun j=>if j=0 then b else true

theorem pad_cost (m : ℕ) (b : Bool) :
    (∑ j,Bit (Pad m b j))=Bit b+m := by
  classical
  rw [Fin.sum_univ_succ]
  simp [Pad,Bit]

omit [DecidableEq I] in
theorem weighted_source_sum_implies_unary (n : ℕ)
    (f : K→(I→Bool)→Bool) (w : K→ℝ) (p : I→ℝ)
    (hw : ∀ k,0≤w k) (hsw : ∑ k,w k=1) (hsp : ∑ i,p i=1)
    (hR : ∀ k,0<w k → Pres (PosRel (J:=Fin (n+3))) (f k))
    (hC : ∀ z : I→Fin (n+3)→Bool, (∀ i,z i∈PosRel (J:=Fin (n+3))) →
       (∑ k,w k*(∑ j,Bit (f k (fun i=>z i j))))≤∑ i,p i*(∑ j,Bit (z i j))) :
    ∀ x : I→Bool,∑ k,w k*Bit (f k x)≤∑ i,p i*Bit (x i) := by
  classical
  intro x
  let z : I→Fin (n+3)→Bool := fun i=>Pad (n+2) (x i)
  have hrow : ∀ i,z i∈PosRel (J:=Fin (n+3)) := by
    intro i
    refine ⟨⟨1,by omega⟩,?_⟩
    simp [z,Pad]
  have hh := hC z hrow
  have hleft : (∑ k,w k*(∑ j,Bit (f k (fun i=>z i j)))) =
      ∑ k,w k*(Bit (f k x)+(n+2:ℕ)) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0<w k
    · have he : (fun j=>f k (fun i=>z i j))=Pad (n+2) (f k x) := by
        funext j
        by_cases h : j=0
        · simp only [Pad,h,if_true,z]
        · have hx : (fun i=>z i j)=(fun _=>true) := by funext i; simp [z,Pad,h]
          rw [hx,pos_pres_ones (f k) (hR k hk) (0:Fin (n+3))]
          simp [Pad,h]
      apply congrArg (fun t:ℝ=>w k*t)
      calc
        _ = ∑ j,Bit (Pad (n+2) (f k x) j) := Finset.sum_congr rfl (fun j _=>congrArg Bit (congrFun he j))
        _ = _ := pad_cost _ _
    · have hz : w k=0 := le_antisymm (le_of_not_gt hk) (hw k)
      simp [hz]
  have hright : (∑ i,p i*(∑ j,Bit (z i j)))=
      ∑ i,p i*(Bit (x i)+(n+2:ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show z i=Pad (n+2) (x i) from rfl,pad_cost]
  rw [hleft,hright] at hh
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hsw,hsp,one_mul] at hh
  linarith

theorem actual_sum_native_projection_collapse (n : ℕ)
    (f : K→(I→Bool)→Bool) (w : K→ℝ) (p : I→ℝ)
    (hw : ∀ k,0≤w k) (hsw : ∑ k,w k=1) (hsp : ∑ i,p i=1)
    (hR : ∀ k,0<w k → Pres (PosRel (J:=Fin (n+3))) (f k))
    (hC : ∀ z : I→Fin (n+3)→Bool, (∀ i,z i∈PosRel (J:=Fin (n+3))) →
       (∑ k,w k*(∑ j,Bit (f k (fun i=>z i j))))≤∑ i,p i*(∑ j,Bit (z i j)))
    (k : K) (hk : 0<w k) :
    ∃ i,∀ x : I→Bool,f k x=x i := by
  exact weighted_bool_projection_collapse n f w p hw hsw hsp hR
    (weighted_source_sum_implies_unary n f w p hw hsw hsp hR hC) k hk

omit [DecidableEq I] in
theorem projection_weights_equal (p q : I→ℝ) (hp : ∑ i,p i=1) (hq : ∑ i,q i=1)
    (h : ∀ i,q i≤p i) : q=p := by
  funext i
  have hnon : ∀ j,0≤p j-q j := fun j=>sub_nonneg.mpr (h j)
  have hsum : ∑ j,(p j-q j)=0 := by rw [Finset.sum_sub_distrib,hp,hq,sub_self]
  have hl : p i-q i≤∑ j,(p j-q j) :=Finset.single_le_sum (fun j _=>hnon j) (Finset.mem_univ i)
  linarith [h i]

end ActualObjective

section NativeBound
variable {I J K X : Type*}

theorem minor_failure_uses_actual_rows (R : Set (J→X)) (f : (I→X)→X)
    (q : I→K) (z : K→J→X) (hz : ∀ k,z k∈R)
    (h : (fun j=>f (fun i=>z (q i) j))∉R) :
    ¬Pres R (fun x : K→X=>f (x∘q)) := by
  intro hp
  exact h (hp z hz)

theorem same_sort_graph_restricts {I X Y : Type*}
    (q : X→Y) (f : (I→X)→X) (g : (I→Y)→Y) :
    (∀ t : I→X, (f t, g (fun i=>q (t i))) ∈ {z : X×Y | z.2=q z.1}) ↔ Commutes q f g := by
  constructor
  · intro h t
    exact (h t).symm
  · intro h t
    exact (h t).symm

end NativeBound

end IntrinsicNativeLaws
