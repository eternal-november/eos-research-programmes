import Mathlib

namespace Mosaic.Evidence

universe u v w t
variable {K : Type u} {J : Type v} {V : J → Type w} {O : Type t}

def Agrees (p : (j : J) → K → V j) (S : Set J) (a b : K) : Prop :=
  ∀ j ∈ S, p j a = p j b

theorem exact_iff_hits (p : (j : J) → K → V j) (S : Set J) (H : K → O) :
    (∀ a b, Agrees p S a b → H a = H b) ↔
    (∀ a b, H a ≠ H b → ∃ j ∈ S, p j a ≠ p j b) := by
  classical
  constructor
  · intro h a b hab
    by_contra hn
    push_neg at hn
    exact hab (h a b hn)
  · intro h a b hag
    by_contra bad
    obtain ⟨j,hj,hne⟩ := h a b bad
    exact hne (hag j hj)

def Observation (p : (j : J) → K → V j) (S : Set J) (a : K) :
    (j : S) → V j.1 := fun j => p j.1 a

theorem decoder_on_image_iff (p : (j : J) → K → V j) (S : Set J) (H : K → O) :
    (∃ d : Set.range (Observation p S) → O,
      ∀ a, d ⟨Observation p S a, ⟨a,rfl⟩⟩ = H a) ↔
    (∀ a b, Agrees p S a b → H a = H b) := by
  classical
  constructor
  · rintro ⟨d,hd⟩ a b hab
    rw [← hd a, ← hd b]
    apply congrArg d
    apply Subtype.ext
    funext j
    exact hab j.1 j.2
  · intro h
    refine ⟨fun v => H (Classical.choose v.property), ?_⟩
    intro a
    apply h
    intro j hj
    let z : Set.range (Observation p S) := ⟨Observation p S a, ⟨a,rfl⟩⟩
    exact congrFun (Classical.choose_spec z.property) ⟨j,hj⟩

end Mosaic.Evidence

namespace Mosaic.Rectangular

universe u v w

variable {X : Type u} {Y : Type v}

def Splices (R : X → Y → Prop) : Prop :=
  ∀ x y x' y', R x y → R x' y' → R x y'

def ProductOfProjections (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y ↔ (∃ y', R x y') ∧ (∃ x', R x' y)

theorem splice_iff_product (R : X → Y → Prop) : Splices R ↔ ProductOfProjections R := by
  constructor
  · intro sp x y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, ⟨x, h⟩⟩
    · rintro ⟨⟨y', hy⟩, ⟨x', hx⟩⟩
      exact sp x y' x' y hy hx
  · intro prod x y x' y' h h'
    exact (prod x y').mpr ⟨⟨y, h⟩, ⟨x', h'⟩⟩

def ZeroRectangle (R : X → Y → Prop) (c : X → Y → ℝ) : Prop :=
  ∀ x y x' y', R x y → R x' y' → R x y' → R x' y →
    c x y + c x' y' = c x y' + c x' y

def AdditiveOn (R : X → Y → Prop) (c : X → Y → ℝ) : Prop :=
  ∃ f : X → ℝ, ∃ g : Y → ℝ, ∀ x y, R x y → c x y = f x + g y

theorem additive_iff_zero_rectangle (R : X → Y → Prop) (c : X → Y → ℝ)
    (sp : Splices R) : AdditiveOn R c ↔ ZeroRectangle R c := by
  classical
  constructor
  · rintro ⟨f,g,h⟩ x y x' y' h₁ h₂ h₃ h₄
    rw [h _ _ h₁,h _ _ h₂,h _ _ h₃,h _ _ h₄]
    ring
  · intro rect
    by_cases base : ∃ x y, R x y
    · obtain ⟨a,b,hab⟩ := base
      refine ⟨fun x => c x b, fun y => c a y - c a b, ?_⟩
      intro x y hxy
      have eqn := rect x y a b hxy hab (sp x y a b hxy hab) (sp a b x y hab hxy)
      linarith
    · exact ⟨fun _ => 0, fun _ => 0, fun x y h => False.elim (base ⟨x,y,h⟩)⟩

theorem independent_iff (R : X → Y → Prop) (c : X → Y → ℝ) :
    ProductOfProjections R ∧ AdditiveOn R c ↔ Splices R ∧ ZeroRectangle R c := by
  constructor
  · rintro ⟨pr, ad⟩
    have sp := (splice_iff_product R).2 pr
    exact ⟨sp, (additive_iff_zero_rectangle R c sp).1 ad⟩
  · rintro ⟨sp, z⟩
    exact ⟨(splice_iff_product R).1 sp, (additive_iff_zero_rectangle R c sp).2 z⟩

-- One genuine witness may have many rivals at the same public coordinates.
def JointImage {W : Type w} (l : W → X) (r : W → Y) : X → Y → Prop :=
  fun x y => ∃ w, l w = x ∧ r w = y

theorem unique_recovery_iff {W : Type w} (l : W → X) (r : W → Y) :
    (∀ a b : W, ∃! t : W, l t = l a ∧ r t = r b) ↔
    Splices (JointImage l r) ∧ Function.Injective (fun w => (l w, r w)) := by
  constructor
  · intro h
    constructor
    · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
      obtain ⟨t,ht,_⟩ := h a b
      exact ⟨t,ht⟩
    · intro a b eqn
      have hl : l a = l b := congrArg Prod.fst eqn
      have hr : r a = r b := congrArg Prod.snd eqn
      obtain ⟨_, _, uniq⟩ := h a a
      exact (uniq a ⟨rfl,rfl⟩).trans (uniq b ⟨hl.symm,hr.symm⟩).symm
  · rintro ⟨sp,inj⟩ a b
    obtain ⟨t,ht⟩ := sp (l a) (r a) (l b) (r b) ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    refine ⟨t,ht,?_⟩
    rintro t' ⟨hl,hr⟩
    exact inj (Prod.ext (hl.trans ht.1.symm) (hr.trans ht.2.symm))

end Mosaic.Rectangular

namespace Mosaic.Circulation

universe u v w

-- E consists of actual records, so multiple parallel occurrences are allowed.
inductive Walk {E : Type u} {V : Type v} (src dst : E → V) (c : E → ℝ) :
    V → V → ℝ → Prop
  | nil (v) : Walk src dst c v v 0
  | edge (e) : Walk src dst c (src e) (dst e) (c e)
  | reverse {a b z} : Walk src dst c a b z → Walk src dst c b a (-z)
  | append {a b d z t} : Walk src dst c a b z → Walk src dst c b d t →
      Walk src dst c a d (z+t)

variable {E : Type u} {V : Type v} (src dst : E → V) (c : E → ℝ)

def componentSetoid : Setoid V where
  r a b := ∃ z, Walk src dst c a b z
  iseqv := {
    refl := fun a => ⟨0, .nil a⟩
    symm := fun ⟨z,h⟩ => ⟨-z, .reverse h⟩
    trans := fun ⟨z,h⟩ ⟨t,g⟩ => ⟨z+t, .append h g⟩ }

def ClosedSumsVanish : Prop := ∀ v z, Walk src dst c v v z → z = 0

theorem telescope (p : V → ℝ) (hp : ∀ e, c e = p (dst e) - p (src e))
    {a b z} (walk : Walk src dst c a b z) : z = p b - p a := by
  induction walk with
  | nil => ring
  | edge e => exact hp e
  | reverse _ ih => linarith
  | append _ _ ih₁ ih₂ => linarith

theorem potential_iff :
    (∃ p : V → ℝ, ∀ e, c e = p (dst e) - p (src e)) ↔ ClosedSumsVanish src dst c := by
  classical
  constructor
  · rintro ⟨p,hp⟩ v z walk
    simpa using telescope src dst c p hp walk
  · intro vanish
    let s := componentSetoid src dst c
    let cls (v : V) : Quotient s := Quotient.mk s v
    let base (v : V) := (cls v).out
    have reach : ∀ v, ∃ z, Walk src dst c (base v) v z := by
      intro v
      exact Quotient.exact (Quotient.out_eq (cls v))
    choose p path using reach
    refine ⟨p,?_⟩
    intro e
    have cq : cls (src e) = cls (dst e) :=
      Quotient.sound (show s.r (src e) (dst e) from ⟨c e, .edge e⟩)
    have same : base (src e) = base (dst e) := congrArg Quotient.out cq
    have back := Walk.reverse (path (dst e))
    rw [← same] at back
    have loop := Walk.append (Walk.append (path (src e)) (Walk.edge e)) back
    have hz := vanish _ _ loop
    linarith

theorem additive_on_records_iff {X : Type v} {Y : Type w}
    (l : E → X) (r : E → Y) (cost : E → ℝ) :
    (∃ f : X → ℝ, ∃ g : Y → ℝ, ∀ e, cost e = f (l e) + g (r e)) ↔
    ClosedSumsVanish (fun e => Sum.inl (l e)) (fun e => Sum.inr (r e)) cost := by
  rw [← potential_iff]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨Sum.elim (fun x => -f x) g, ?_⟩
    intro e
    simpa [add_comm] using h e
  · rintro ⟨p,h⟩
    refine ⟨fun x => -p (.inl x), fun y => p (.inr y), ?_⟩
    intro e
    linarith [h e]


def sixCycle (x y : Fin 3) : Prop := x = y ∨ y = x + 1

noncomputable def marked (x y : Fin 3) : ℝ := if x = 0 ∧ y = 0 then 1 else 0

theorem six_cycle_no_rectangle :
    ∀ x y u v : Fin 3, sixCycle x y → sixCycle u v → sixCycle x v → sixCycle u y →
      x = u ∨ y = v := by
  unfold sixCycle
  decide

theorem six_cycle_rectangles :
    ∀ x y u v, sixCycle x y → sixCycle u v → sixCycle x v → sixCycle u y →
      marked x y + marked u v = marked x v + marked u y := by
  intro x y u v a b d e
  rcases six_cycle_no_rectangle x y u v a b d e with h | h
  · subst u
    ring
  · subst v
    ring

theorem six_cycle_nonadditive :
    ¬ ∃ f g : Fin 3 → ℝ, ∀ x y, sixCycle x y → marked x y = f x + g y := by
  rintro ⟨f,g,h⟩
  have h00 := h 0 0 (by unfold sixCycle; decide)
  have h01 := h 0 1 (by unfold sixCycle; decide)
  have h11 := h 1 1 (by unfold sixCycle; decide)
  have h12 := h 1 2 (by unfold sixCycle; decide)
  have h22 := h 2 2 (by unfold sixCycle; decide)
  have h20 := h 2 0 (by unfold sixCycle; decide)
  norm_num [marked] at h00 h01 h11 h12 h22 h20
  linarith

end Mosaic.Circulation

namespace Mosaic.Incidence

universe u v w

theorem factors_iff_kernel {U : Type u} {V : Type v} {Z : Type w}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (D : U →ₗ[ℝ] V) (C : U →ₗ[ℝ] Z) :
    (∃ P : V →ₗ[ℝ] Z, P.comp D = C) ↔ D.ker ≤ C.ker := by
  constructor
  · rintro ⟨P, rfl⟩ x hx
    change P (D x) = 0
    rw [show D x = 0 from hx, map_zero]
  · intro h
    let q := D.ker.liftQ C h
    let g : D.range →ₗ[ℝ] Z := q.comp D.quotKerEquivRange.symm.toLinearMap
    obtain ⟨P,hP⟩ := g.exists_extend
    refine ⟨P, LinearMap.ext fun x => ?_⟩
    let y : D.range := ⟨D x, ⟨x,rfl⟩⟩
    have eq := LinearMap.congr_fun hP y
    change P (D x) = q (D.quotKerEquivRange.symm y) at eq
    rw [D.quotKerEquivRange_symm_apply_image x] at eq
    exact eq

variable {K : Type u} {W : Type v}

theorem prices_of_linear (P : (K →₀ ℝ) →ₗ[ℝ] ℝ) :
    Finsupp.linearCombination ℝ (fun k => P (Finsupp.single k 1)) = P := by
  apply Finsupp.lhom_ext
  intro i a
  rw [Finsupp.linearCombination_single, ← map_smul]
  simp

theorem additive_iff_balanced (d : W → (K →₀ ℝ)) (c : W → ℝ) :
    (∃ price : K → ℝ, ∀ w, Finsupp.linearCombination ℝ price (d w) = c w) ↔
    ∀ t : W →₀ ℝ, Finsupp.linearCombination ℝ d t = 0 →
      Finsupp.linearCombination ℝ c t = 0 := by
  constructor
  · rintro ⟨p,h⟩ t ht
    have eq : (fun w => Finsupp.linearCombination ℝ p (d w)) = c := funext h
    rw [← eq, ← Finsupp.linearCombination_linearCombination, ht, map_zero]
  · intro ht
    obtain ⟨P,hP⟩ := (factors_iff_kernel
      (Finsupp.linearCombination ℝ d) (Finsupp.linearCombination ℝ c)).2 ht
    refine ⟨fun k => P (Finsupp.single k 1), ?_⟩
    intro w
    rw [prices_of_linear]
    have eq := LinearMap.congr_fun hP (Finsupp.single w 1)
    simpa [LinearMap.comp_apply, Finsupp.linearCombination_single] using eq

theorem nonadditive_iff_certificate (d : W → (K →₀ ℝ)) (c : W → ℝ) :
    (¬ ∃ price : K → ℝ, ∀ w, Finsupp.linearCombination ℝ price (d w) = c w) ↔
    (∃ t : W →₀ ℝ, Finsupp.linearCombination ℝ d t = 0 ∧
      Finsupp.linearCombination ℝ c t ≠ 0) := by
  rw [additive_iff_balanced]
  push_neg
  rfl

end Mosaic.Incidence

namespace Mosaic.Incidence

universe u v

theorem approximate_factor_iff {U : Type u} {V : Type v}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (D : U →ₗ[ℝ] V) (C : U →ₗ[ℝ] ℝ) (N : U → ℝ)
    (hom : ∀ (a : ℝ), 0 < a → ∀ x, N (a • x) = a * N x)
    (add : ∀ x y, N (x+y) ≤ N x + N y) :
    (∃ P : V →ₗ[ℝ] ℝ, ∀ x, C x - P (D x) ≤ N x) ↔
    (∀ x, D x = 0 → C x ≤ N x) := by
  constructor
  · rintro ⟨P,h⟩ x hx
    simpa [hx] using h x
  · intro h
    let f : U →ₗ.[ℝ] ℝ := ⟨D.ker, C.domRestrict D.ker⟩
    have small : ∀ x : f.domain, f x ≤ N x := fun x => h x x.property
    obtain ⟨E, onKer, bound⟩ := exists_extension_of_le_sublinear f N hom add small
    have desc : D.ker ≤ (C - E).ker := by
      intro x hx
      have agree := onKer (⟨x,hx⟩ : f.domain)
      change E x = C x at agree
      exact sub_eq_zero.mpr agree.symm
    obtain ⟨P, hP⟩ := (factors_iff_kernel D (C - E)).2 desc
    refine ⟨P, fun x => ?_⟩
    have eq := LinearMap.congr_fun hP x
    change P (D x) = C x - E x at eq
    linarith [bound x]

end Mosaic.Incidence

namespace Mosaic.InfinitePatching

open Filter Set Topology

variable {I B : Type*} {D : I → Type*}

noncomputable def patch (block : I → B) (bs : Finset B) (x o : ∀ i, D i) : ∀ i, D i := by
  classical
  exact fun i => if block i ∈ bs then x i else o i

theorem patch_tendsto [∀ i, TopologicalSpace (D i)] (block : I → B) (x o : ∀ i, D i) :
    Tendsto (fun bs : Finset B => patch block bs x o) atTop (𝓝 x) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({block i} : Finset B)] with bs hbs
  have hm : block i ∈ bs := hbs (Finset.mem_singleton_self _)
  simp [patch, hm]

theorem closed_mem_of_patches [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (closedF : IsClosed F) (block : I → B) (x o : ∀ i, D i)
    (allPatches : ∀ bs, patch block bs x o ∈ F) : x ∈ F :=
  closedF.mem_of_tendsto (patch_tendsto block x o) (Eventually.of_forall allPatches)

def Realizes (F : Set (∀ i, D i)) (block : I → B) (x : ∀ i, D i) : Prop :=
  ∀ b, ∃ w ∈ F, ∀ i, block i = b → w i = x i

def ClosedUnderBlocks (F : Set (∀ i, D i)) (block : I → B) : Prop :=
  ∀ b (x o : ∀ i, D i), x ∈ F → o ∈ F → patch block {b} x o ∈ F

theorem all_finite_patches (F : Set (∀ i, D i)) (block : I → B)
    (glue : ClosedUnderBlocks F block) (x o : ∀ i, D i) (ho : o ∈ F)
    (realizes : Realizes F block x) (bs : Finset B) : patch block bs x o ∈ F := by
  classical
  induction bs using Finset.induction_on with
  | empty =>
    simpa only [patch, Finset.notMem_empty, ↓reduceIte] using ho
  | @insert b bs _ ih =>
    obtain ⟨w, hw, hmatch⟩ := realizes b
    have e : patch block (insert b bs) x o = patch block {b} w (patch block bs x o) := by
      funext i
      by_cases h : block i = b
      · simp [patch, h, hmatch i h]
      · simp [patch, h]
    rw [e]
    exact glue b w _ hw ih

theorem infinite_product_iff [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (closedF : IsClosed F) (hne : F.Nonempty)
    (block : I → B) (glue : ClosedUnderBlocks F block) (x : ∀ i, D i) :
    x ∈ F ↔ Realizes F block x := by
  constructor
  · intro hx b
    exact ⟨x,hx,fun _ _ => rfl⟩
  · intro real
    obtain ⟨o, ho⟩ := hne
    exact closed_mem_of_patches F closedF block x o (all_finite_patches F block glue x o ho real)


def ConservesBlocks (F : Set (∀ i, D i)) (block : I → B) (v : (∀ i, D i) → ℝ) : Prop :=
  ∀ b (x y : ∀ i, D i), x ∈ F → y ∈ F →
   v x + v y = v (patch block {b} x y) + v (patch block {b} y x)

theorem patch_cost_sum (F : Set (∀ i, D i)) (block : I → B)
    (v : (∀ i, D i) → ℝ) (glue : ClosedUnderBlocks F block)
    (rect : ConservesBlocks F block v) (x o : ∀ i, D i) (hx : x ∈ F) (ho : o ∈ F)
    (bs : Finset B) :
    ∑ b ∈ bs, (v (patch block {b} x o) - v o) = v (patch block bs x o) - v o := by
  classical
  induction bs using Finset.induction_on with
  | empty =>
    have he : patch block (∅ : Finset B) x o = o := by funext i; simp [patch]
    simp [he]
  | @insert b bs hbs ih =>
    let u := patch block (insert b bs) x o
    have hu : u ∈ F :=
      all_finite_patches F block glue x o ho (fun _ => ⟨x,hx,fun _ _ => rfl⟩) _
    have h₁ : patch block {b} u o = patch block {b} x o := by
      funext i
      by_cases eq : block i = b <;> simp [patch, u, eq]
    have h₂ : patch block {b} o u = patch block bs x o := by
      funext i
      by_cases eq : block i = b <;> simp [patch, u, eq, hbs]
    have he := rect b u o hu ho
    rw [h₁, h₂] at he
    rw [Finset.sum_insert hbs, ih]
    change _ = v u - v o
    linarith

theorem block_cost_hasSum [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (block : I → B)
    (v : (∀ i, D i) → ℝ) (cont : ContinuousOn v F) (glue : ClosedUnderBlocks F block)
    (rect : ConservesBlocks F block v) (x o : ∀ i, D i) (hx : x ∈ F) (ho : o ∈ F) :
    HasSum (fun b => v (patch block {b} x o) - v o) (v x - v o) := by
  have hwithin : Tendsto (fun bs : Finset B => patch block bs x o) atTop (𝓝[F] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨patch_tendsto block x o, Eventually.of_forall
      (all_finite_patches F block glue x o ho (fun _ => ⟨x,hx,fun _ _ => rfl⟩))⟩
  have hv := (cont x hx).tendsto.comp hwithin
  have hval : Tendsto (fun bs : Finset B => v (patch block bs x o) - v o) atTop
      (𝓝 (v x - v o)) := hv.sub_const _
  exact hval.congr' (Eventually.of_forall fun bs =>
    (patch_cost_sum F block v glue rect x o hx ho bs).symm)

end Mosaic.InfinitePatching

namespace Mosaic.ClosedCuts

open Set Filter Topology

variable {I J : Type*} {D : I → Type*}

noncomputable def splice (s : Set I) (x y : ∀ i, D i) : ∀ i, D i := by
  classical
  exact fun i => if i ∈ s then x i else y i

def Cut (F : Set (∀ i, D i)) (c : (∀ i, D i) → ℝ) (s : Set I) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, splice s x y ∈ F ∧
    c x + c y = c (splice s x y) + c (splice s y x)

def finiteMeet (s : J → Set I) (t : Finset J) : Set I :=
  {i | ∀ j ∈ t, i ∈ s j}

theorem meet_tendsto [∀ i, TopologicalSpace (D i)] (s : J → Set I)
    (x y : ∀ i, D i) :
    Tendsto (fun t : Finset J => splice (finiteMeet s t) x y) atTop
      (𝓝 (splice (⋂ j, s j) x y)) := by
  classical
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  by_cases good : ∀ j, i ∈ s j
  · exact Eventually.of_forall fun t => by
      have ht : i ∈ finiteMeet s t := fun j _ => good j
      simp [splice, ht, good]
  · push_neg at good
    obtain ⟨j, hj⟩ := good
    filter_upwards [eventually_ge_atTop ({j} : Finset J)] with t ht
    have hf : i ∉ finiteMeet s t := fun h => hj (h j (ht (Finset.mem_singleton_self j)))
    have hg : i ∉ ⋂ j, s j := fun h => hj ((mem_iInter.mp h) j)
    simp [splice, hf, hg]

theorem complete_meet [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (closedF : IsClosed F) (c : (∀ i, D i) → ℝ)
    (cont : ContinuousOn c F) (s : J → Set I)
    (h : ∀ t, Cut F c (finiteMeet s t)) : Cut F c (⋂ j, s j) := by
  intro x hx y hy
  have member (a b : ∀ i, D i) (ha : a ∈ F) (hb : b ∈ F) :
      splice (⋂ j, s j) a b ∈ F :=
    closedF.mem_of_tendsto (meet_tendsto s a b)
      (Eventually.of_forall fun t => (h t a ha b hb).1)
  refine ⟨member x y hx hy, ?_⟩
  have hc (a b : ∀ i, D i) (ha : a ∈ F) (hb : b ∈ F) :
      Tendsto (fun t : Finset J => c (splice (finiteMeet s t) a b)) atTop
       (𝓝 (c (splice (⋂ j, s j) a b))) := by
    apply (cont _ (member a b ha hb)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨meet_tendsto s a b,
      Eventually.of_forall fun t => (h t a ha b hb).1⟩
  apply tendsto_nhds_unique _ ((hc x y hx hy).add (hc y x hy hx))
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun t => (h t x hx y hy).2

theorem meet_two (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ)
    (s t : Set I) (hs : Cut F score s) (ht : Cut F score t) : Cut F score (s ∩ t) := by
  classical
  intro x hx y hy
  let a := splice s y x
  let b := splice s x y
  have ha : a ∈ F := (hs y hy x hx).1
  have hb : b ∈ F := (hs x hx y hy).1
  let c := splice t y b
  let d := splice t b y
  have hc : c ∈ F := (ht y hy b hb).1
  have hd : d ∈ F := (ht b hb y hy).1
  let e := splice s c a
  let f := splice s a c
  have hf : f ∈ F := (hs a ha c hc).1
  let g := splice t d f
  let k := splice t f d
  have hg : g ∈ F := (ht d hd f hf).1
  have hge : g = splice (s ∩ t) x y := by
    funext i
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [splice,a,b,c,d,f,g,hi,hj]
  have hee : e = splice (s ∩ t) y x := by
    funext i
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [splice,a,b,c,e,hi,hj]
  have hke : k = y := by
    funext i
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [splice,a,b,c,d,f,k,hi,hj]
  refine ⟨hge ▸ hg, ?_⟩
  have h1 : score x + score y = score b + score a := (hs x hx y hy).2
  have h2 : score b + score y = score d + score c := (ht b hb y hy).2
  have h3 : score a + score c = score f + score e := (hs a ha c hc).2
  have h4 : score d + score f = score g + score k := (ht d hd f hf).2
  rw [hee] at h3
  rw [hge, hke] at h4
  linarith

theorem univ_cut (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ) :
    Cut F score Set.univ := by
  intro x hx y hy
  have key (u w : ∀ i, D i) : splice Set.univ u w = u := by funext i; simp [splice]
  rw [key x y, key y x]
  exact ⟨hx,rfl⟩

theorem arbitrary_meet [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (closedF : IsClosed F) (c : (∀ i, D i) → ℝ)
    (cont : ContinuousOn c F) (s : J → Set I)
    (good : ∀ j, Cut F c (s j)) : Cut F c (⋂ j, s j) := by
  classical
  apply complete_meet F closedF c cont s
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have h : finiteMeet s (∅ : Finset J) = Set.univ := by ext; simp [finiteMeet]
    rw [h]
    exact univ_cut F c
  | @insert j t _ ih =>
    have h : finiteMeet s (insert j t) = s j ∩ finiteMeet s t := by ext; simp [finiteMeet]
    rw [h]
    exact meet_two F c _ _ (good j) ih

theorem compl_cut {F : Set (∀ i, D i)} {score : (∀ i, D i) → ℝ} {s : Set I}
    (h : Cut F score s) : Cut F score sᶜ := by
  classical
  intro x hx y hy
  have eq (a b : ∀ i, D i) : splice sᶜ a b = splice s b a := by
    funext i
    by_cases hi : i ∈ s <;> simp [splice, hi]
  rw [eq x y, eq y x]
  exact ⟨(h y hy x hx).1, (h x hx y hy).2.trans (add_comm _ _)⟩

def atom (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ) (i : I) : Set I :=
  {j | ∀ s, Cut F score s → i ∈ s → j ∈ s}

theorem atom_cut [∀ i, TopologicalSpace (D i)] (F : Set (∀ i, D i)) (closedF : IsClosed F)
    (score : (∀ i, D i) → ℝ) (cont : ContinuousOn score F) (i : I) :
    Cut F score (atom F score i) := by
  let A := {s : Set I // Cut F score s ∧ i ∈ s}
  have eq : atom F score i = ⋂ a : A, (a.1 : Set I) := by
    ext j
    constructor
    · intro h
      exact mem_iInter.mpr fun a => h a.1 a.2.1 a.2.2
    · intro h s hs hi
      exact mem_iInter.mp h (⟨s,hs,hi⟩ : A)
  rw [eq]
  exact arbitrary_meet F closedF score cont (fun a : A => a.1) (fun a => a.2.1)

theorem atom_membership_iff {F : Set (∀ i, D i)} {score : (∀ i, D i) → ℝ}
    {i j : I} : j ∈ atom F score i ↔ ∀ s, Cut F score s → (i ∈ s ↔ j ∈ s) := by
  constructor
  · intro hj s hs
    refine ⟨hj s hs, ?_⟩
    intro hjs
    by_contra his
    exact (hj sᶜ (compl_cut hs) his) hjs
  · intro h s hs his
    exact (h s hs).mp his

end Mosaic.ClosedCuts

namespace Mosaic.AtomFactorization

open Set
open Mosaic.ClosedCuts
open Mosaic.InfinitePatching

variable {I B : Type*} {D : I → Type*}

abbrev Blocks (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ) :=
  Set.range (atom F score)

def key (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ) (i : I) : Blocks F score :=
  ⟨atom F score i, ⟨i, rfl⟩⟩

theorem key_eq_iff (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ) (i j : I) :
    key F score i = key F score j ↔ ∀ s, Cut F score s → (i ∈ s ↔ j ∈ s) := by
  constructor
  · intro h
    have e := congrArg Subtype.val h
    have hj : j ∈ atom F score j := fun _ _ hj => hj
    have hi : j ∈ atom F score i := by
      change atom F score i = atom F score j at e
      rwa [e]
    exact atom_membership_iff.mp hi
  · intro h
    apply Subtype.ext
    ext k
    simp only [key, atom_membership_iff]
    constructor
    · intro hk s hs
      exact (h s hs).symm.trans (hk s hs)
    · intro hk s hs
      exact (h s hs).trans (hk s hs)

theorem key_mem (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ)
    (b : Blocks F score) (i : I) : key F score i = b ↔ i ∈ b.1 := by
  obtain ⟨s, j, rfl⟩ := b
  change key F score i = key F score j ↔ i ∈ atom F score j
  rw [eq_comm, key_eq_iff, atom_membership_iff]

theorem patch_eq_splice (F : Set (∀ i, D i)) (score : (∀ i, D i) → ℝ)
    (b : Blocks F score) (x y : ∀ i, D i) :
    patch (key F score) {b} x y = splice b.1 x y := by
  classical
  funext i
  simp [patch, splice, key_mem]

theorem canonical_partition [∀ i, TopologicalSpace (D i)]
    (F : Set (∀ i, D i)) (hF : IsClosed F) (o : ∀ i, D i) (ho : o ∈ F)
    (score : (∀ i, D i) → ℝ) (hc : ContinuousOn score F) :
    (∀ x, x ∈ F ↔ Realizes F (key F score) x) ∧
    (∀ x ∈ F, HasSum (fun b : Blocks F score => score (patch (key F score) {b} x o) - score o)
      (score x - score o)) ∧
    (∀ (β : I → B), (∀ b, Cut F score {i | β i = b}) →
      ∀ i j, key F score i = key F score j → β i = β j) := by
  have hb (b : Blocks F score) : Cut F score b.1 := by
    obtain ⟨s, i, rfl⟩ := b
    exact atom_cut F hF score hc i
  have glue : ClosedUnderBlocks F (key F score) := by
    intro b x y hx hy
    rw [patch_eq_splice]
    exact (hb b x hx y hy).1
  have rect : ConservesBlocks F (key F score) score := by
    intro b x y hx hy
    simp only [patch_eq_splice]
    exact (hb b x hx y hy).2
  refine ⟨infinite_product_iff F hF ⟨o,ho⟩ (key F score) glue,
    fun x hx => block_cost_hasSum F (key F score) score hc glue rect x o hx ho, ?_⟩
  intro β hβ i j h
  have same := (key_eq_iff F score i j).mp h {i | β i = β j} (hβ (β j))
  exact same.mpr rfl

end Mosaic.AtomFactorization

namespace Mosaic.RestrictedRecovery

universe u v w

/-- Coherent choices from compact fibers, with any closed edge condition. -/
theorem compact_edges_iff {I : Type u} {A : Type v} {F : I → Type w}
    [∀ i, TopologicalSpace (F i)] [∀ i, CompactSpace (F i)]
    (src dst : A → I) (ok : ∀ e, F (src e) × F (dst e) → Prop)
    (closed : ∀ e, IsClosed {q | ok e q}) :
    (∃ s : ∀ i, F i, ∀ e, ok e (s (src e), s (dst e))) ↔
      ∀ t : Finset A, ∃ s : ∀ i, F i, ∀ e ∈ t, ok e (s (src e), s (dst e)) := by
  constructor
  · rintro ⟨s, hs⟩ t
    exact ⟨s, fun e _ => hs e⟩
  · intro h
    let E : A → Set ((i : I) → F i) := fun e => {s | ok e (s (src e), s (dst e))}
    have hE (e : A) : IsClosed (E e) := (closed e).preimage
      ((continuous_apply (src e)).prodMk (continuous_apply (dst e)))
    have hfinite (t : Finset A) : (Set.univ ∩ ⋂ e ∈ t, E e).Nonempty := by
      obtain ⟨s, hs⟩ := h t
      refine ⟨s, Set.mem_univ _, Set.mem_iInter.mpr (fun e => Set.mem_iInter.mpr (fun he => ?_))⟩
      exact hs e he
    obtain ⟨s, _, hs⟩ := isCompact_univ.inter_iInter_nonempty E hE hfinite
    exact ⟨s, fun e => Set.mem_iInter.mp hs e⟩

theorem finite_edges_iff {I : Type u} {A : Type v} {F : I → Type w}
    [∀ i, Finite (F i)] (src dst : A → I) (ok : ∀ e, F (src e) × F (dst e) → Prop) :
    (∃ s : ∀ i, F i, ∀ e, ok e (s (src e), s (dst e))) ↔
      ∀ t : Finset A, ∃ s : ∀ i, F i, ∀ e ∈ t, ok e (s (src e), s (dst e)) := by
  letI : (i : I) → TopologicalSpace (F i) := fun _ => ⊥
  letI : (i : I) → DiscreteTopology (F i) := fun _ => ⟨rfl⟩
  exact compact_edges_iff src dst ok (fun _ => isClosed_discrete _)

/-- Natural recovery on the chosen arrows, with a qualified lift of each old record. -/
theorem natural_lifts_finite_test {I : Type u} (A : I → I → Type v)
    (W N : I → Type w) (wm : ∀ {i j}, A i j → W i → W j)
    (nm : ∀ {i j}, A i j → N i → N j)
    (d : ∀ i, N i → W i) (qualified : ∀ i, W i → N i → Prop)
    (fin : ∀ i x, Finite {n : N i // d i n = x ∧ qualified i x n}) :
    let Vertex := (i : I) × W i
    let Edge := (i : I) × (j : I) × A i j × W i
    let F := fun k : Vertex => {n : N k.1 // d k.1 n = k.2 ∧ qualified k.1 k.2 n}
    let src := fun e : Edge => (⟨e.1, e.2.2.2⟩ : Vertex)
    let dst := fun e : Edge => (⟨e.2.1, wm e.2.2.1 e.2.2.2⟩ : Vertex)
    let E := fun (e : Edge) (s : ∀ v, F v) =>
      nm e.2.2.1 (s (src e)).val = (s (dst e)).val
    (∃ s : ∀ v, F v, ∀ e, E e s) ↔
      ∀ t : Finset Edge, ∃ s : ∀ v, F v, ∀ e ∈ t, E e s := by
  dsimp only
  letI : (k : (i : I) × W i) → Finite {n : N k.1 // d k.1 n = k.2 ∧ qualified k.1 k.2 n} :=
    fun k => fin k.1 k.2
  exact finite_edges_iff (F := fun k : (i : I) × W i =>
    {n : N k.1 // d k.1 n = k.2 ∧ qualified k.1 k.2 n})
    (fun e : (i : I) × (j : I) × A i j × W i => ⟨e.1, e.2.2.2⟩)
    (fun e => ⟨e.2.1, wm e.2.2.1 e.2.2.2⟩)
    (fun e p => nm e.2.2.1 p.1.val = p.2.val)

/-- On one old orbit, reconstruction is controlled by its stabilizer. -/
theorem orbit_recovery_iff {G W N : Type*} [Group G] [MulAction G W] [MulAction G N]
    (d : N → W) (hd : ∀ (g : G) (y : N), d (g • y) = g • d y) (w : W)
    (orbit : ∀ x : W, ∃ g : G, g • w = x) :
    (∃ s : W → N, (∀ x, d (s x) = x) ∧ ∀ (g : G) (x : W), s (g • x) = g • s x) ↔
      ∃ y, d y = w ∧ ∀ g : G, g • w = w → g • y = y := by
  classical
  constructor
  · rintro ⟨s, ds, eqv⟩
    exact ⟨s w, ds w, fun g hg => (eqv g w).symm.trans (congrArg s hg)⟩
  · rintro ⟨y, dy, fixed⟩
    choose t ht using orbit
    have equal (a b : G) (h : a • w = b • w) : a • y = b • y := by
      have hw : (b⁻¹ * a) • w = w := by rw [mul_smul, h, inv_smul_smul]
      have hy := congrArg (fun z : N => b • z) (fixed _ hw)
      simpa only [mul_smul, smul_inv_smul] using hy
    refine ⟨fun x => t x • y, fun x => ?_, fun g x => ?_⟩
    · rw [hd, dy, ht]
    · change t (g • x) • y = g • t x • y
      rw [← mul_smul]
      exact equal _ _ (by rw [ht, mul_smul, ht])

theorem finite_chain_possible (bound : ℕ) :
    ∃ k : ℕ, ∀ n ≤ bound, n ≤ k := ⟨bound, fun _ h => h⟩

theorem unbounded_chain_impossible : ¬ ∃ k : ℕ, ∀ n : ℕ, n ≤ k := by
  rintro ⟨k, hk⟩
  exact Nat.not_succ_le_self k (hk (k+1))

theorem cospan_collision : ¬ ∃ b : Bool, false = b ∧ true = b := by decide

end Mosaic.RestrictedRecovery

namespace Mosaic.RestrictedProbes

universe u v r s t

/-- Transfer from genuinely generating old records requires every relation
    among their images. Identity and associativity are only used through the
    supplied postcomposition laws. -/
theorem probe_descent_iff {I : Type u} {A : I → I → Type v}
    {W : I → Type r} {N : I → Type s}
    (wm : ∀ {i j}, A i j → W i → W j)
    (nm : ∀ {i j}, A i j → N i → N j)
    (comp : ∀ {i j k}, A i j → A j k → A i k)
    (wc : ∀ {i j k} (f : A i j) (g : A j k) x, wm (comp f g) x = wm g (wm f x))
    (nc : ∀ {i j k} (f : A i j) (g : A j k) x, nm (comp f g) x = nm g (nm f x))
    (d : ∀ i, N i → W i)
    (dn : ∀ {i j} (f : A i j) x, d j (nm f x) = wm f (d i x))
    {B : Type t} (D : B → I) (w : (b : B) → W (D b))
    (gen : ∀ i (x : W i), ∃ (b : B) (f : A (D b) i), wm f (w b) = x) :
    (∃ enc : ∀ i, W i → N i,
      (∀ i x, d i (enc i x) = x) ∧
      ∀ {i j} (f : A i j) x, enc j (wm f x) = nm f (enc i x)) ↔
    ∃ y : (b : B) → N (D b),
      (∀ b, d (D b) (y b) = w b) ∧
      ∀ i b c (f : A (D b) i) (g : A (D c) i),
        wm f (w b) = wm g (w c) → nm f (y b) = nm g (y c) := by
  classical
  constructor
  · rintro ⟨enc, back, nat⟩
    refine ⟨fun b => enc _ (w b), fun b => back _ _, ?_⟩
    intro i b c f g eq
    exact (nat f (w b)).symm.trans ((congrArg (enc i) eq).trans (nat g (w c)))
  · rintro ⟨y, back, matchImages⟩
    choose b h wh using gen
    let enc := fun i (x : W i) => nm (h i x) (y (b i x))
    refine ⟨enc, ?_, ?_⟩
    · intro i x
      change d i (nm (h i x) (y (b i x))) = x
      rw [dn, back, wh]
    · intro i j f x
      change nm (h j (wm f x)) (y (b j (wm f x))) =
        nm f (nm (h i x) (y (b i x)))
      rw [← nc]
      exact matchImages j _ _ _ _ (by rw [wh, wc, wh])

theorem generating_probes_iff {I : Type u} {A : I → I → Type v}
    {W : I → Type r} (wm : ∀ {i j}, A i j → W i → W j)
    (id : ∀ i, A i i) (wid : ∀ i x, wm (id i) x = x)
    (comp : ∀ {i j k}, A i j → A j k → A i k)
    (wc : ∀ {i j k} (f : A i j) (g : A j k) x, wm (comp f g) x = wm g (wm f x))
    {B : Type t} (D : B → I) (w : (b : B) → W (D b)) :
    (∀ i (x : W i), ∃ (b : B) (f : A (D b) i), wm f (w b) = x) ↔
      ∀ P : ∀ i, W i → Prop, (∀ b, P _ (w b)) →
        (∀ {i j} (f : A i j) x, P i x → P j (wm f x)) → ∀ i x, P i x := by
  constructor
  · intro gen P onProbe closed i x
    obtain ⟨b, f, rfl⟩ := gen i x
    exact closed f _ (onProbe b)
  · intro test
    apply test (fun i x => ∃ (b : B) (f : A (D b) i), wm f (w b) = x)
    · exact fun b => ⟨b, id _, wid _ _⟩
    · rintro i j g x ⟨b, f, rfl⟩
      exact ⟨b, comp f g, wc f g _⟩

end Mosaic.RestrictedProbes

namespace Mosaic.BoundedRevision

abbrev Code := Nat.Partrec.Code
abbrev Old := Option ℕ
abbrev New := Option (ℕ × ℕ × ℕ)

def reduct : New → Old := Option.map Prod.fst

def valid (c : Code) : New → Prop
  | none => True
  | some (n, s, v) => Nat.Partrec.Code.evaln s c n = some v

def covers (c : Code) : Prop :=
  ∀ w : Old, ∃ z : New, valid c z ∧ reduct z = w

def total (f : ℕ →. ℕ) : Prop := ∀ n, (f n).Dom

theorem bounded_evaluator_primitive_recursive :
    Primrec (fun a : (ℕ × Code) × ℕ => Nat.Partrec.Code.evaln a.1.1 a.1.2 a.2) :=
  Nat.Partrec.Code.primrec_evaln

theorem input_lifts_iff (c : Code) (n : ℕ) :
    (∃ z : New, valid c z ∧ reduct z = some n) ↔ (c.eval n).Dom := by
  constructor
  · rintro ⟨z, hz, he⟩
    cases z with
    | none => cases he
    | some tup =>
      rcases tup with ⟨m, s, v⟩
      have hmn : m = n := Option.some.inj he
      subst m
      exact Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hz⟩
  · intro h
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨some (n, s, v), hs, rfl⟩

theorem covers_iff_total (c : Code) : covers c ↔ total c.eval := by
  constructor
  · exact fun h n => (input_lifts_iff c n).mp (h (some n))
  · intro h w
    cases w with
    | none => exact ⟨none, trivial, rfl⟩
    | some n => exact (input_lifts_iff c n).mpr (h n)

-- Both sources report a single public boundary and the attained cost zero.
theorem public_score_agrees (c : Code) (P : Unit × ℤ → Prop) :
    (∃ _w : Old, P ((), 0)) ↔ (∃ z : New, valid c z ∧ P ((), 0)) := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨none, trivial, h⟩
  · rintro ⟨_, _, h⟩
    exact ⟨none, h⟩

theorem no_computable_coverage_decider : ¬ ComputablePred covers := by
  intro h
  let T : Set (ℕ →. ℕ) := {f | total f}
  have e : covers = (fun c : Code => c.eval ∈ T) :=
    funext fun c => propext (covers_iff_total c)
  have trial : ComputablePred (fun c : Code => c.eval ∈ T) := e ▸ h
  have good : (pure 0 : ℕ →. ℕ) ∈ T := fun _ => trivial
  have bad : (fun _ : ℕ => (Part.none : Part ℕ)) ∈ T :=
    ComputablePred.rice T trial Nat.Partrec.zero Nat.Partrec.none good
  exact Part.not_none_dom (bad 0)

end Mosaic.BoundedRevision
