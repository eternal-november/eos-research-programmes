import Mathlib
set_option autoImplicit false

namespace NativeVocabulary

section Signatures
variable {H F : Type*} [AddCommMonoid F]
structure Sig (H F : Type*) [AddCommMonoid F] where
  mask : Set H
  cost : AddSubmonoid F

def join (p q : Sig H F) : Sig H F := ⟨p.mask ∪ q.mask, p.cost ⊔ q.cost⟩
def Below (p q : Sig H F) : Prop := p.mask ⊆ q.mask ∧ p.cost ≤ q.cost
def Ready (D : Set H) (p : Sig H F) : Prop := D ⊆ p.mask
def Allows (D : Set H) (p : Sig H F) (f : F) : Prop := Ready D p ∧ f ∈ p.cost

theorem below_refl (p : Sig H F) : Below p p := ⟨Set.Subset.rfl,le_rfl⟩
theorem below_trans {p q r : Sig H F} (hpq : Below p q) (hqr : Below q r) :
    Below p r := ⟨hpq.1.trans hqr.1,hpq.2.trans hqr.2⟩
theorem below_antisymm {p q : Sig H F} (h1 : Below p q) (h2 : Below q p) :
    p = q := by
  cases p; cases q
  congr
  · exact Set.Subset.antisymm h1.1 h2.1
  · exact le_antisymm h1.2 h2.2

theorem join_left (p q : Sig H F) : Below p (join p q) :=
  ⟨Set.subset_union_left,le_sup_left⟩
theorem join_right (p q : Sig H F) : Below q (join p q) :=
  ⟨Set.subset_union_right,le_sup_right⟩
theorem join_bound {p q r : Sig H F} (h1 : Below p r) (h2 : Below q r) :
    Below (join p q) r := ⟨Set.union_subset h1.1 h2.1,sup_le h1.2 h2.2⟩
theorem join_idem (p : Sig H F) : join p p = p :=
  below_antisymm (join_bound (below_refl p) (below_refl p)) (join_left p p)
theorem join_comm (p q : Sig H F) : join p q = join q p :=
  below_antisymm (join_bound (join_right q p) (join_left q p))
    (join_bound (join_right p q) (join_left p q))
theorem join_assoc (p q r : Sig H F) : join (join p q) r = join p (join q r) := by
  apply below_antisymm
  · apply join_bound
    · exact join_bound (join_left p _) (below_trans (join_left q r) (join_right p _))
    · exact below_trans (join_right q r) (join_right p _)
  · apply join_bound
    · exact below_trans (join_left p q) (join_left _ r)
    · exact join_bound (below_trans (join_right p q) (join_left _ r)) (join_right _ r)

theorem ready_mono {D : Set H} {p q : Sig H F} (inc : Below p q) (h : Ready D p) :
    Ready D q := h.trans inc.1
theorem allows_mono {D : Set H} {p q : Sig H F} (inc : Below p q)
    {f : F} (h : Allows D p f) : Allows D q f :=
  ⟨ready_mono inc h.1,inc.2 h.2⟩

theorem all_readouts_domination (p q : Sig H F) :
    (∀ D f, Allows D p f → Allows D q f) ↔ Below p q := by
  constructor
  · intro h
    constructor
    · exact (h p.mask 0 ⟨Set.Subset.rfl,p.cost.zero_mem⟩).1
    · intro f hf
      exact (h ∅ f ⟨Set.empty_subset _,hf⟩).2
  · intro h D f hf
    exact allows_mono h hf

theorem all_readouts_equality (p q : Sig H F) :
    (∀ D f, Allows D p f ↔ Allows D q f) ↔ p = q := by
  constructor
  · intro h
    exact below_antisymm
      ((all_readouts_domination p q).mp (fun D f => (h D f).mp))
      ((all_readouts_domination q p).mp (fun D f => (h D f).mpr))
  · rintro rfl D f
    exact Iff.rfl

theorem replace_after_bigger_context {p q a b : Sig H F}
    (inc : Below a b) (hc : (join p a).cost ≤ (join q a).cost) :
    (join p b).cost ≤ (join q b).cost := by
  apply sup_le
  · exact le_sup_left.trans (hc.trans (sup_le le_sup_left (inc.2.trans le_sup_right)))
  · exact le_sup_right

theorem context_condition (D : Set H) (p q b : Sig H F) :
    (∀ f, Allows D (join p b) f → Allows D (join q b) f) ↔
    (Ready D (join p b) →
        Ready D (join q b) ∧ (join p b).cost ≤ (join q b).cost) := by
  constructor
  · intro h ready
    constructor
    · exact (h 0 ⟨ready,(join p b).cost.zero_mem⟩).1
    · intro f hf
      exact (h f ⟨ready,hf⟩).2
  · intro h f hf
    exact ⟨(h hf.1).1,(h hf.1).2 hf.2⟩

theorem minimal_context_tests (D : Set H) (p q : Sig H F)
    (B M : Set (Sig H F)) (hmb : M ⊆ B)
    (small : ∀ b ∈ B, Ready D (join p b) → ∃ a ∈ M, Ready D (join p a) ∧ Below a b) :
    (∀ b ∈ B, ∀ f, Allows D (join p b) f → Allows D (join q b) f) ↔
    (∀ a ∈ M, Ready D (join p a) →
      Ready D (join q a) ∧ (join p a).cost ≤ (join q a).cost) := by
  constructor
  · intro h a ha
    exact (context_condition D p q a).mp (h a (hmb ha))
  · intro h b hb f hf
    obtain ⟨a,ha,hra,inc⟩ := small b hb hf.1
    have htest := h a ha hra
    refine ⟨?_,replace_after_bigger_context inc htest.2 hf.2⟩
    exact ready_mono (join_bound (join_left q b) (below_trans inc (join_right q b))) htest.1

theorem expansion_pointwise (D : Set H) (p n : Sig H F) :
    (∀ f, Allows D (join p n) f ↔ Allows D p f) ↔
    ((Ready D (join p n) → Ready D p) ∧
      (Ready D p → n.cost ≤ p.cost)) := by
  constructor
  · intro h
    constructor
    · intro hp
      exact ((h 0).mp ⟨hp,(join p n).cost.zero_mem⟩).1
    · intro hp f hf
      exact ((h f).mp ⟨ready_mono (join_left p n) hp,(show n.cost ≤ (join p n).cost from le_sup_right) hf⟩).2
  · intro h f
    constructor
    · intro hf
      have hr := h.1 hf.1
      exact ⟨hr,(sup_le le_rfl (h.2 hr)) hf.2⟩
    · exact allows_mono (join_left p n)

theorem expansion_all_contexts (D : Set H) (n : Sig H F) (B M : Set (Sig H F))
    (hmb : M ⊆ B)
    (small : ∀ b ∈ B, Ready D b → ∃ a ∈ M, Ready D a ∧ Below a b) :
    (∀ b ∈ B, ∀ f, Allows D (join b n) f ↔ Allows D b f) ↔
    ((∀ b ∈ B, Ready D (join b n) → Ready D b) ∧
      ∀ a ∈ M, Ready D a → n.cost ≤ a.cost) := by
  constructor
  · intro h
    exact ⟨fun b hb => ((expansion_pointwise D b n).mp (h b hb)).1,
      fun a ha => ((expansion_pointwise D a n).mp (h a (hmb ha))).2⟩
  · intro h b hb
    apply (expansion_pointwise D b n).mpr
    refine ⟨h.1 b hb,?_⟩
    intro hr
    obtain ⟨a,ha,hra,inc⟩ := small b hb hr
    exact (h.2 a ha hra).trans inc.2

theorem hidden_hard_change (D : Set H) (p n : Sig H F)
    (old : ¬ Ready D p) (new : Ready D (join p n)) :
    Allows D (join p n) 0 ∧ ¬ Allows D p 0 := by
  exact ⟨⟨new,(join p n).cost.zero_mem⟩,fun h => old h.1⟩

theorem hidden_cost_change (D : Set H) (p n : Sig H F)
    (old : Ready D p) {f : F} (hf : f ∈ n.cost) (bad : f ∉ p.cost) :
    Allows D (join p n) f ∧ ¬ Allows D p f := by
  exact ⟨⟨ready_mono (join_left p n) old,(show n.cost ≤ (join p n).cost from le_sup_right) hf⟩,fun h => bad h.2⟩

end Signatures

section Obstructions
variable {E : Type*}
def Hits (H : Set (Set E)) (S : Set E) : Prop := ∀ A ∈ H, (A ∩ S).Nonempty
def Surviving (H : Set (Set E)) (N : Set E) : Set (Set E) :=
  {A | A ∈ H ∧ Disjoint A N}

theorem expansion_deletes_edges (H : Set (Set E)) (S N : Set E) :
    Hits H (S ∪ N) ↔ Hits (Surviving H N) S := by
  constructor
  · intro h A ha
    obtain ⟨e,he,hso⟩ := h A ha.1
    rcases hso with hs | hn
    · exact ⟨e,he,hs⟩
    · exact False.elim ((Set.disjoint_left.mp ha.2) he hn)
  · intro h A ha
    by_cases d : Disjoint A N
    · obtain ⟨e,he,hs⟩ := h A ⟨ha,d⟩
      exact ⟨e,he,Or.inl hs⟩
    · rw [Set.not_disjoint_iff] at d
      obtain ⟨e,he,hn⟩ := d
      exact ⟨e,he,Or.inr hn⟩

theorem edge_implication_iff (H : Set (Set E)) (A : Set E) :
    (∀ S, Hits H S → (A ∩ S).Nonempty) ↔ ∃ B ∈ H, B ⊆ A := by
  classical
  constructor
  · intro h
    by_contra bad
    push_neg at bad
    have hs : Hits H Aᶜ := by
      intro B hb
      by_contra hn
      apply bad B hb
      intro e he
      by_contra ha
      exact hn ⟨e,he,ha⟩
    obtain ⟨e,he,hn⟩ := h _ hs
    exact hn he
  · rintro ⟨B,hb,inc⟩ S hs
    obtain ⟨e,he,hS⟩ := hs B hb
    exact ⟨e,inc he,hS⟩

theorem equal_hit_families (H K : Set (Set E)) :
    (∀ S, Hits H S ↔ Hits K S) ↔
    ((∀ A ∈ H, ∃ B ∈ K, B ⊆ A) ∧ (∀ B ∈ K, ∃ A ∈ H, A ⊆ B)) := by
  constructor
  · intro h
    constructor
    · intro A ha
      exact (edge_implication_iff K A).mp (fun S hs => ((h S).mpr hs) A ha)
    · intro B hb
      exact (edge_implication_iff H B).mp (fun S hs => ((h S).mp hs) B hb)
  · intro h S
    constructor
    · intro hs B hb
      obtain ⟨A,ha,inc⟩ := h.2 B hb
      obtain ⟨e,he,hS⟩ := hs A ha
      exact ⟨e,inc he,hS⟩
    · intro hs A ha
      obtain ⟨B,hb,inc⟩ := h.1 A ha
      obtain ⟨e,he,hS⟩ := hs B hb
      exact ⟨e,inc he,hS⟩

theorem edge_expansion_countermodel (H K : Set (Set E)) {A : Set E} (ha : A ∈ H)
    (bad : ¬ ∃ B ∈ K, B ⊆ A) :
    ¬ Hits H Aᶜ ∧ Hits K Aᶜ := by
  classical
  constructor
  · intro hs
    obtain ⟨e,he,hn⟩ := hs A ha
    exact hn he
  · intro B hb
    by_contra hn
    apply bad
    refine ⟨B,hb,?_⟩
    intro e he
    by_contra ha
    exact hn ⟨e,he,ha⟩

end Obstructions

section Irreducibles
variable {A : Type*} [SemilatticeSup A] [OrderBot A] [DecidableEq A]
def JIrred (x : A) : Prop := x ≠ ⊥ ∧ ∀ a b : A, a ⊔ b = x → a = x ∨ b = x

theorem irred_finite_generator {x : A} (h : JIrred x) (S : Finset A)
    (eq : S.sup id = x) : x ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (h.1 (by simpa using eq.symm))
  | @insert a S ha ih =>
    rw [Finset.sup_insert, id_eq] at eq
    rcases h.2 a (S.sup id) eq with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl h1.symm)
    · exact Finset.mem_insert.mpr (Or.inr (ih h2))

end Irreducibles

section LinearLift
variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable (P : U →ₗ[ℝ] V) (Q : U →ₗ[ℝ] W)

theorem kernel_necessary (L : V →ₗ[ℝ] W) (eq : L.comp P = Q) :
    LinearMap.ker P ≤ LinearMap.ker Q := by
  intro u hu
  change Q u = 0
  have hh : P u = 0 := hu
  rw [←eq,LinearMap.comp_apply,hh,map_zero]

theorem relation_consistency (ker : LinearMap.ker P ≤ LinearMap.ker Q)
    {x y : U} (h : P x = P y) : Q x = Q y := by
  have hp : x-y ∈ LinearMap.ker P := by
    change P (x-y) = 0
    rw [map_sub,h,sub_self]
  have hq : Q (x-y) = 0 := ker hp
  rw [map_sub,sub_eq_zero] at hq
  exact hq

theorem linear_lift_iff (surj : Function.Surjective P) :
    (∃ L : V →ₗ[ℝ] W, L.comp P = Q) ↔ LinearMap.ker P ≤ LinearMap.ker Q := by
  constructor
  · rintro ⟨L,h⟩
    exact kernel_necessary P Q L h
  · intro ker
    classical
    let pre : V → U := fun v => Classical.choose (surj v)
    have hp (v : V) : P (pre v) = v := Classical.choose_spec (surj v)
    let L : V →ₗ[ℝ] W := {
      toFun := fun v => Q (pre v)
      map_add' := by
        intro x y
        rw [←map_add]
        apply relation_consistency P Q ker
        rw [hp,map_add,hp,hp]
      map_smul' := by
        intro r x
        change Q (pre (r • x)) = r • Q (pre x)
        rw [←map_smul]
        apply relation_consistency P Q ker
        rw [hp,map_smul,hp] }
    refine ⟨L,?_⟩
    ext x
    change Q (pre (P x)) = Q x
    exact relation_consistency P Q ker (hp (P x))

theorem linear_lift_unique (surj : Function.Surjective P)
    (L M : V →ₗ[ℝ] W) (hL : L.comp P = Q) (hM : M.comp P = Q) : L = M := by
  ext v
  obtain ⟨x,rfl⟩ := surj v
  exact (LinearMap.congr_fun hL x).trans (LinearMap.congr_fun hM x).symm

theorem positive_lift_from_generator_surj
    (K : Set U) (C : Set V) (D : Set W)
    (covers : ∀ v ∈ C, ∃ u ∈ K, P u = v)
    (pos : ∀ u ∈ K, Q u ∈ D)
    (L : V →ₗ[ℝ] W) (eq : L.comp P = Q) : ∀ v ∈ C, L v ∈ D := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := covers v hv
  rw [show L (P u) = Q u from LinearMap.congr_fun eq u]
  exact pos u hu

end LinearLift

section FreeCone
variable {ι V W : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
def combo (v : ι → V) (a : ι → ℝ) : V := ∑ i, a i • v i

theorem combo_in_closed (K : Set V) (hz : (0 : V) ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ x ∈ K, r • x ∈ K)
    (v : ι → V) (hv : ∀ i, v i ∈ K)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    combo v a ∈ K := by
  classical
  unfold combo
  have aux (S : Finset ι) : (∑ i ∈ S, a i • v i) ∈ K := by
    induction S using Finset.induction_on with
    | empty => simpa using hz
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ (hsmul _ (ha i) _ (hv i)) _ ih
  exact aux Finset.univ

theorem combo_projects (p : V →ₗ[ℝ] W) (v : ι → V) (w : ι → W)
    (h : ∀ i, p (v i) = w i) (a : ι → ℝ) :
    p (combo v a) = combo w a := by
  simp only [combo,map_sum,map_smul,h]

theorem orthant_positive_lift (p : V →ₗ[ℝ] W) (K : Set V) (w : ι → W)
    (hz : (0 : V) ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ x ∈ K, r • x ∈ K)
    (pre : ∀ i, ∃ z ∈ K, p z = w i) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] V, (∀ a, (∀ i, 0 ≤ a i) → L a ∈ K) ∧
      ∀ a, p (L a) = combo w a := by
  classical
  choose v hv he using pre
  let L : (ι → ℝ) →ₗ[ℝ] V := {
    toFun := combo v
    map_add' := by
      intro a b
      simp only [combo,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c a
      simp only [combo,Pi.smul_apply,smul_eq_mul,←smul_smul,Finset.smul_sum,RingHom.id_apply]
      }
  exact ⟨L,fun a h => combo_in_closed K hz hadd hsmul v hv a h,combo_projects p v w he⟩

end FreeCone

section Lineality
def wedge (z : ℝ × ℝ) : Prop := |z.1| ≤ z.2

theorem wedge_surj (x : ℝ) : ∃ z : ℝ × ℝ, wedge z ∧ z.1 = x :=
  ⟨(x,|x|),le_rfl,rfl⟩

theorem pointed_wedge_no_line (z : ℝ × ℝ) (hp : wedge z) (hn : wedge (-z)) : z = 0 := by
  unfold wedge at hp hn
  change |(-z.1)| ≤ -z.2 at hn
  rw [abs_neg] at hn
  have habs : |z.1| = 0 := by linarith [abs_nonneg z.1]
  have hz : z.1 = 0 := abs_eq_zero.mp habs
  have h2 : z.2 = 0 := by linarith [abs_nonneg z.1]
  exact Prod.ext hz h2

theorem wedge_no_additive_section (L : ℝ →+ (ℝ × ℝ))
    (positive : ∀ x, wedge (L x)) :
    ¬ (∀ x, (L x).1 = x) := by
  intro h
  have hp := positive 1
  have hn := positive (-1)
  rw [map_neg] at hn
  have he := pointed_wedge_no_line (L 1) hp hn
  have h1 := h 1
  rw [he] at h1
  norm_num at h1

end Lineality

section Square
def squareMap (a : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  (a 0 - a 2,a 1 - a 3,a 0 + a 1 + a 2 + a 3)
def pos (a : Fin 4 → ℝ) : Prop := ∀ i, 0 ≤ a i
def v0 : ℝ × ℝ × ℝ := (1,0,1)
def v1 : ℝ × ℝ × ℝ := (0,1,1)
def v2 : ℝ × ℝ × ℝ := (-1,0,1)
def v3 : ℝ × ℝ × ℝ := (0,-1,1)
def basisVec (i : Fin 4) : Fin 4 → ℝ := fun j => if j=i then 1 else 0

theorem square_ray0_unique (a : Fin 4 → ℝ) (ha : pos a) (h : squareMap a = v0) :
    a = basisVec 0 := by
  have h0 : a 0 - a 2 = 1 := congrArg Prod.fst h
  have h1 : a 1 - a 3 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h2 : a 0 + a 1 + a 2 + a 3 = 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have e0 : a 0=1 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e1 : a 1=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e2 : a 2=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e3 : a 3=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  funext i
  fin_cases i <;> simp [basisVec,e0,e1,e2,e3]

theorem square_ray1_unique (a : Fin 4 → ℝ) (ha : pos a) (h : squareMap a = v1) :
    a = basisVec 1 := by
  have h0 : a 0 - a 2 = 0 := congrArg Prod.fst h
  have h1 : a 1 - a 3 = 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h2 : a 0 + a 1 + a 2 + a 3 = 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have e0 : a 0=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e1 : a 1=1 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e2 : a 2=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e3 : a 3=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  funext i
  fin_cases i <;> simp [basisVec,e0,e1,e2,e3]

theorem square_ray2_unique (a : Fin 4 → ℝ) (ha : pos a) (h : squareMap a = v2) :
    a = basisVec 2 := by
  have h0 : a 0 - a 2 = -1 := congrArg Prod.fst h
  have h1 : a 1 - a 3 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h2 : a 0 + a 1 + a 2 + a 3 = 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have e0 : a 0=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e1 : a 1=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e2 : a 2=1 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e3 : a 3=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  funext i
  fin_cases i <;> simp [basisVec,e0,e1,e2,e3]

theorem square_ray3_unique (a : Fin 4 → ℝ) (ha : pos a) (h : squareMap a = v3) :
    a = basisVec 3 := by
  have h0 : a 0 - a 2 = 0 := congrArg Prod.fst h
  have h1 : a 1 - a 3 = -1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h2 : a 0 + a 1 + a 2 + a 3 = 1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have e0 : a 0=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e1 : a 1=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e2 : a 2=0 := by linarith [ha 0,ha 1,ha 2,ha 3]
  have e3 : a 3=1 := by linarith [ha 0,ha 1,ha 2,ha 3]
  funext i
  fin_cases i <;> simp [basisVec,e0,e1,e2,e3]

theorem square_relation : v0 + v2 = v1 + v3 := by
  ext <;> norm_num [v0,v1,v2,v3]
theorem impossible_basis_relation : basisVec 0 + basisVec 2 ≠ basisVec 1 + basisVec 3 := by
  intro h
  have e := congrFun h (0 : Fin 4)
  have n1 : (0 : Fin 4) ≠ 1 := by decide
  have n2 : (0 : Fin 4) ≠ 2 := by decide
  have n3 : (0 : Fin 4) ≠ 3 := by decide
  simp [basisVec,n1,n2,n3] at e

theorem square_no_positive_section (L : (ℝ × ℝ × ℝ) →+ (Fin 4 → ℝ))
    (h0 : pos (L v0)) (h1 : pos (L v1)) (h2 : pos (L v2)) (h3 : pos (L v3))
    (eq0 : squareMap (L v0) = v0) (eq1 : squareMap (L v1) = v1)
    (eq2 : squareMap (L v2) = v2) (eq3 : squareMap (L v3) = v3) : False := by
  have ee := congrArg L square_relation
  simp only [map_add] at ee
  rw [square_ray0_unique _ h0 eq0,square_ray1_unique _ h1 eq1,
    square_ray2_unique _ h2 eq2,square_ray3_unique _ h3 eq3] at ee
  exact impossible_basis_relation ee

end Square

section MacroDormancy
variable {O N : Type*} (recipe : N → Set O)
def Expand (U : Set (O ⊕ N)) : Set O :=
  {x | Sum.inl x ∈ U ∨ ∃ n, Sum.inr n ∈ U ∧ x ∈ recipe n}

theorem expansion_removes_only_old (U : Set (O ⊕ N)) (t : O) :
    Expand recipe (U \ {Sum.inl t}) ⊆ Expand recipe U := by
  rintro x (h | ⟨n,hn,hr⟩)
  · exact Or.inl h.1
  · exact Or.inr ⟨n,hn.1,hr⟩

theorem expansion_retains_other_old (U : Set (O ⊕ N)) (t : O) :
    Expand recipe U \ {t} ⊆ Expand recipe (U \ {Sum.inl t}) := by
  rintro x ⟨(h | ⟨n,hn,hr⟩),other⟩
  · refine Or.inl ⟨h,?_⟩
    intro he
    exact other (Sum.inl.inj he)
  · exact Or.inr ⟨n,⟨hn,by simp⟩,hr⟩

theorem expansion_delete_dichotomy (U : Set (O ⊕ N)) (t : O) :
    Expand recipe (U \ {Sum.inl t}) = Expand recipe U ∨
    Expand recipe (U \ {Sum.inl t}) = Expand recipe U \ {t} := by
  classical
  by_cases ht : t ∈ Expand recipe (U \ {Sum.inl t})
  · apply Or.inl
    apply Set.Subset.antisymm (expansion_removes_only_old recipe U t)
    intro x hx
    by_cases eq : x=t
    · simpa [eq] using ht
    · exact expansion_retains_other_old recipe U t ⟨hx,eq⟩
  · apply Or.inr
    apply Set.Subset.antisymm ?_ (expansion_retains_other_old recipe U t)
    intro x hx
    refine ⟨expansion_removes_only_old recipe U t hx,?_⟩
    intro he
    exact ht (he ▸ hx)

theorem macro_cannot_activate_dormant (Good : Set O → Prop) (t : O)
    (dormant : ∀ U, Good U → Good (U \ {t})) (S : Set (O ⊕ N))
    (h : Good (Expand recipe S)) : Good (Expand recipe (S \ {Sum.inl t})) := by
  rcases expansion_delete_dichotomy recipe S t with eq | eq
  · rw [eq]; exact h
  · rw [eq]; exact dormant _ h

theorem macro_mandatory_occurrence (Good : Set O → Prop) (t : O)
    (mandatory : ∀ U, Good U → t ∈ U) (S : Set (O ⊕ N))
    (h : Good (Expand recipe S)) :
    Sum.inl t ∈ S ∨ ∃ n, Sum.inr n ∈ S ∧ t ∈ recipe n :=
  mandatory _ h

end MacroDormancy

section AntiExchange
variable {A T : Type*} [SemilatticeSup A]
def AntiEx (B : Set A) (v : T → A) : Prop :=
  ∀ p ∈ B, ∀ x y : T, x ≠ y → ¬ v x ≤ p → ¬ v y ≤ p → p ⊔ v x ≠ p ⊔ v y
def ExtendV (v : T → A) (n : A) : Option T → A
  | none => n
  | some t => v t
def ExtendB (B : Set A) (n : A) : Set A := B ∪ {p | ∃ q ∈ B, p = q ⊔ n}

theorem antiexchange_extension (B : Set A) (v : T → A) (n : A) :
    AntiEx (ExtendB B n) (ExtendV v n) ↔
      AntiEx B v ∧
      (∀ p ∈ B, ∀ x : T, ¬ v x ≤ p → ¬ n ≤ p → p ⊔ v x ≠ p ⊔ n) ∧
      (∀ p ∈ B, ∀ x y : T, x ≠ y → ¬ v x ≤ p ⊔ n → ¬ v y ≤ p ⊔ n →
        (p ⊔ n) ⊔ v x ≠ (p ⊔ n) ⊔ v y) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro p hp x y neq hx hy
      exact h p (Or.inl hp) (some x) (some y) (fun e => neq (Option.some.inj e)) hx hy
    · intro p hp x hx hn
      exact h p (Or.inl hp) (some x) none (by simp) hx hn
    · intro p hp x y neq hx hy
      exact h (p⊔n) (Or.inr ⟨p,hp,rfl⟩) (some x) (some y)
        (fun e => neq (Option.some.inj e)) hx hy
  · rintro ⟨old,one,both⟩ p (hp | ⟨q,hq,rfl⟩) x y neq hx hy
    · cases x <;> cases y
      · exact False.elim (neq rfl)
      · exact (one p hp _ hy hx).symm
      · exact one p hp _ hx hy
      · exact old p hp _ _ (fun e => neq (congrArg some e)) hx hy
    · cases x <;> cases y
      · exact False.elim (neq rfl)
      · exact False.elim (hx le_sup_right)
      · exact False.elim (hy le_sup_right)
      · exact both q hq _ _ (fun e => neq (congrArg some e)) hx hy

theorem nontrivial_macro_breaks_antiexchange (B : Set A) (v : T → A) (p : A) (x : T)
    (hp : p ∈ B) (hx : ¬ v x ≤ p) :
    ¬ AntiEx (ExtendB B (p⊔v x)) (ExtendV v (p⊔v x)) := by
  intro h
  have one := ((antiexchange_extension B v (p⊔v x)).mp h).2.1
  have hn : ¬ p ⊔ v x ≤ p := fun le => hx (le_sup_right.trans le)
  exact one p hp x hx hn (by simp)

end AntiExchange

section PosLineality
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
def Both (C : Set V) (x : V) : Prop := x ∈ C ∧ -x ∈ C

theorem positive_additive_preserves_both (C : Set V) (D : Set W) (L : V →+ W)
    (h : ∀ x ∈ C, L x ∈ D) {x : V} (hx : Both C x) : Both D (L x) := by
  refine ⟨h x hx.1,?_⟩
  rw [←map_neg]
  exact h _ hx.2

theorem positive_section_lifts_both (C : Set V) (D : Set W)
    (p : W →+ V) (L : V →+ W)
    (pos : ∀ x ∈ C, L x ∈ D) (sec : ∀ x ∈ C, p (L x) = x) :
    ∀ x, Both C x → ∃ y, Both D y ∧ p y = x := by
  intro x h
  exact ⟨L x,positive_additive_preserves_both C D L pos h,sec x h.1⟩

end PosLineality
end NativeVocabulary
