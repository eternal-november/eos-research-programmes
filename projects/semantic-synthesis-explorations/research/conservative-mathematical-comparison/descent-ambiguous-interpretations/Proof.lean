import Mathlib
namespace HeterogeneousDescent
universe u v w

structure IndexCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (i : Obj) → Hom i i
  comp : {i j k : Obj} → Hom j k → Hom i j → Hom i k
  id_left : ∀ {i j} (x : Hom i j), comp (id j) x = x
  id_right : ∀ {i j} (x : Hom i j), comp x (id i) = x
  assoc : ∀ {i j k l} (z : Hom k l) (y : Hom j k) (x : Hom i j),
    comp z (comp y x) = comp (comp z y) x

section Gauge
variable (J : IndexCat.{u,v}) (G : J.Obj → Type w) [∀ i, Group (G i)]
structure CrossedTransport where
  phi : {i j : J.Obj} → J.Hom i j → G i →* G j
  defect : {i j k : J.Obj} → J.Hom j k → J.Hom i j → G k
  phi_id : ∀ i (b : G i), phi (J.id i) b = b
  conjugacy : ∀ {i j k} (v : J.Hom j k) (u : J.Hom i j) (b : G i),
    phi v (phi u b) = defect v u * phi (J.comp v u) b * (defect v u)⁻¹

abbrev Cochain (J : IndexCat.{u,v}) (G : J.Obj → Type w) := ∀ {i j : J.Obj}, J.Hom i j → G j
abbrev Gauge (J : IndexCat.{u,v}) (G : J.Obj → Type w) := ∀ i : J.Obj, G i
namespace CrossedTransport
variable {J G} (D : CrossedTransport J G)

def Coherent (a : Cochain J G) : Prop :=
  (∀ i, a (J.id i) = 1) ∧
    ∀ {i j k} (v : J.Hom j k) (u : J.Hom i j),
      a (J.comp v u) = a v * D.phi v (a u) * D.defect v u

def gauge (b : Gauge J G) (a : Cochain J G) : Cochain J G :=
  fun {i j} u => b j * a u * (D.phi u (b i))⁻¹

theorem gauge_id_apply (a : Cochain J G) {i j} (u : J.Hom i j) :
    D.gauge (fun _ => 1) a u = a u := by
  simp [gauge]

theorem gauge_mul_apply (b c : Gauge J G) (a : Cochain J G)
    {i j} (u : J.Hom i j) :
    D.gauge b (D.gauge c a) u = D.gauge (fun i => b i * c i) a u := by
  simp only [gauge,map_mul,mul_inv_rev]
  group

theorem gauge_inv_apply (b : Gauge J G) (a : Cochain J G)
    {i j} (u : J.Hom i j) :
    D.gauge (fun i => (b i)⁻¹) (D.gauge b a) u = a u := by
  rw [D.gauge_mul_apply]
  simp [gauge]

theorem gauge_coherent (a : Cochain J G) (b : Gauge J G) (ha : D.Coherent a) :
    D.Coherent (D.gauge b a) := by
  constructor
  · intro i
    have hi : a (J.id i) = 1 := ha.1 i
    change b i * a (J.id i) * (D.phi (J.id i) (b i))⁻¹ = 1
    rw [hi,D.phi_id]
    simp
  · intro i j k v u
    change b k * a (J.comp v u) * (D.phi (J.comp v u) (b i))⁻¹ =
      (b k * a v * (D.phi v (b j))⁻¹) *
        D.phi v (b j * a u * (D.phi u (b i))⁻¹) * D.defect v u
    have hcoh : a (J.comp v u) = a v * D.phi v (a u) * D.defect v u := ha.2 v u
    rw [hcoh]
    simp only [map_mul,map_inv,D.conjugacy]
    group

theorem stabilizer_iff (a : Cochain J G) (b : Gauge J G) :
    (∀ {i j} (u : J.Hom i j), D.gauge b a u = a u) ↔
      (∀ {i j} (u : J.Hom i j), b j * a u = a u * D.phi u (b i)) := by
  constructor
  · intro h i j u
    have hh := congrArg (fun x => x * D.phi u (b i)) (h u)
    simpa [gauge,mul_assoc] using hh
  · intro h i j u
    change b j * a u * (D.phi u (b i))⁻¹ = a u
    rw [h u]
    group

theorem trivial_gauge_unique (a : Cochain J G) (h : ∀ i (x : G i), x = 1)
    (b : Gauge J G) : ∀ {i j} (u : J.Hom i j), D.gauge b a u = a u := by
  intro i j u
  change b j * a u * (D.phi u (b i))⁻¹ = a u
  rw [h j (b j),h i (b i)]
  simp

theorem trivial_cochains (a b : Cochain J G) (h : ∀ i (x : G i), x = 1) :
    ∀ {i j} (u : J.Hom i j), a u = b u :=
  by
    intro i j u
    exact (h j (a u)).trans (h j (b u)).symm

end CrossedTransport
end Gauge

section DefectFromSection
variable {E H : Type*} [Group E] [Group H]
variable (p : E →* H) (s : H → E)
def defect (v u : H) : E := s v * s u * (s (v*u))⁻¹
def phi (v : H) (x : E) : E := s v * x * (s v)⁻¹

theorem defect_kernel (hs : ∀ u, p (s u) = u) (v u : H) :
    p (defect s v u) = 1 := by
  simp only [defect,map_mul,map_inv,hs]
  group

theorem conjugacy_kernel (hs : ∀ u, p (s u) = u) (v : H) {x : E}
    (h : p x = 1) : p (phi s v x) = 1 := by
  simp [phi,hs,h]

theorem actual_defect_conjugacy (v u : H) (x : E) :
    phi s v (phi s u x) = defect s v u * phi s (v*u) x * (defect s v u)⁻¹ := by
  simp only [phi,defect,mul_inv_rev,inv_inv]
  group

theorem actual_defect_associativity (w v u : H) :
    defect s w v * defect s (w*v) u = phi s w (defect s v u) * defect s w (v*u) := by
  simp only [defect,phi]
  rw [mul_assoc w v u]
  group

def corrected (a : H → E) (u : H) : E := a u * s u

theorem corrected_mul_iff (a : H → E) (v u : H) :
    corrected s a (v*u) = corrected s a v * corrected s a u ↔
      a (v*u) = a v * phi s v (a u) * defect s v u := by
  constructor
  · intro h
    have h' := congrArg (fun z => z * (s (v*u))⁻¹) h
    simp only [corrected] at h'
    calc
      a (v*u) = (a (v*u) * s (v*u)) * (s (v*u))⁻¹ := by group
      _ = _ := h'
      _ = _ := by simp only [phi,defect]; group
  · intro h
    simp only [corrected, h,phi,defect]
    group

theorem section_split_iff_correction (hs : ∀ u, p (s u) = u) :
    (∃ t : H →* E, ∀ u, p (t u) = u) ↔
    ∃ a : H → E, (∀ u, p (a u) = 1) ∧
      corrected s a 1 = 1 ∧ ∀ v u, a (v*u) = a v * phi s v (a u) * defect s v u := by
  constructor
  · rintro ⟨t,ht⟩
    let a : H → E := fun u => t u * (s u)⁻¹
    have ha : ∀ u, corrected s a u = t u := by intro u; simp [corrected,a]
    refine ⟨a,?_,?_,?_⟩
    · intro u
      simp [a,ht,hs]
    · rw [ha,map_one]
    · intro v u
      apply (corrected_mul_iff s a v u).1
      rw [ha,ha,ha,map_mul]
  · rintro ⟨a,ha,hone,hc⟩
    let t : H →* E :=
      { toFun := corrected s a
        map_one' := hone
        map_mul' := fun v u => (corrected_mul_iff s a v u).2 (hc v u) }
    refine ⟨t,fun u => ?_⟩
    change p (a u * s u) = u
    simp [ha,hs]

omit [Group H] in
theorem normalized_correction_unique (a b : H → E)
    (e : ∀ x, corrected s a x = corrected s b x) : a = b := by
  funext x
  exact mul_right_cancel (e x)

theorem impossible_odd_double (x : Fin 4) (h : x.val % 2 = 1) :
    (x.val + x.val) % 4 ≠ 0 := by
  omega

end DefectFromSection

section WitnessHolonomy
variable {I : Type u} (W : I → Type w)
structure Graph where
  Edge : Type v
  src : Edge → I
  tgt : Edge → I

variable (G : Graph.{u,v} (I := I))
structure Transport where
  edge : (e : G.Edge) → W (G.src e) ≃ W (G.tgt e)

namespace Transport
variable {G W} (T : Transport W G)
def Compatible (x : (i : I) → W i) : Prop :=
  ∀ e, T.edge e (x (G.src e)) = x (G.tgt e)

inductive Path (G : Graph.{u,v} (I := I)) : I → I → Type (max u v) where
  | nil (i : I) : Path G i i
  | forward {i : I} (e : G.Edge) (p : Path G i (G.src e)) : Path G i (G.tgt e)
  | backward {i : I} (e : G.Edge) (p : Path G i (G.tgt e)) : Path G i (G.src e)

def pathEquiv (T : Transport W G) {i j : I} (p : Path G i j) : W i ≃ W j :=
  match p with
  | .nil _ => Equiv.refl _
  | .forward e p => (pathEquiv T p).trans (T.edge e)
  | .backward e p => (pathEquiv T p).trans (T.edge e).symm

theorem compatible_path (x : (i : I) → W i) (h : T.Compatible x)
    {i j : I} (p : Path G i j) :
    T.pathEquiv p (x i) = x j := by
  induction p with
  | nil => rfl
  | forward e p ih =>
    change T.edge e (T.pathEquiv p (x i)) = x (G.tgt e)
    rw [ih,h e]
  | backward e p ih =>
    change (T.edge e).symm (T.pathEquiv p (x i)) = x (G.src e)
    rw [ih,← h e]
    exact (T.edge e).symm_apply_apply _

variable (root : I) (paths : (i : I) → Path G root i)

def rootTuple (x : W root) : (i : I) → W i :=
  fun i => T.pathEquiv (paths i) x

def holonomy (e : G.Edge) : W root ≃ W root :=
  ((T.pathEquiv (paths (G.src e))).trans (T.edge e)).trans
    (T.pathEquiv (paths (G.tgt e))).symm

def Fixed (x : W root) : Prop := ∀ e, T.holonomy root paths e x = x

theorem compatible_forces_tuple (x : (i : I) → W i) (h : T.Compatible x) :
    x = T.rootTuple root paths (x root) := by
  funext i
  exact (T.compatible_path x h (paths i)).symm

theorem fixed_iff_compatible (x : W root) :
    T.Fixed root paths x ↔ T.Compatible (T.rootTuple root paths x) := by
  constructor
  · intro H e
    change T.edge e (T.pathEquiv (paths (G.src e)) x) =
      T.pathEquiv (paths (G.tgt e)) x
    apply (T.pathEquiv (paths (G.tgt e))).symm.injective
    rw [(T.pathEquiv (paths (G.tgt e))).symm_apply_apply]
    exact H e
  · intro H e
    change (T.pathEquiv (paths (G.tgt e))).symm
      (T.edge e (T.pathEquiv (paths (G.src e)) x)) = x
    have hh : T.edge e (T.pathEquiv (paths (G.src e)) x) = T.pathEquiv (paths (G.tgt e)) x := H e
    rw [hh]
    exact (T.pathEquiv (paths (G.tgt e))).symm_apply_apply _

theorem rootTuple_at_root (hroot : paths root = .nil root) (x : W root) :
    T.rootTuple root paths x root = x := by
  change T.pathEquiv (paths root) x = x
  rw [hroot]
  rfl

def fixedEquiv (hroot : paths root = .nil root) :
    {x : (i : I) → W i // T.Compatible x} ≃ {z : W root // T.Fixed root paths z} where
  toFun x := ⟨x.1 root, (T.fixed_iff_compatible root paths _).2
      (T.compatible_forces_tuple root paths x.1 x.2 ▸ x.2)⟩
  invFun z := ⟨T.rootTuple root paths z.1,(T.fixed_iff_compatible root paths z.1).1 z.2⟩
  left_inv x := by
    apply Subtype.ext
    exact (T.compatible_forces_tuple root paths x.1 x.2).symm
  right_inv z := by
    apply Subtype.ext
    exact T.rootTuple_at_root root paths hroot z.1

include paths in
theorem projection_injective :
    Function.Injective (fun x : {x : (i : I) → W i // T.Compatible x} => x.1 root) := by
  intro x y h
  change x.1 root = y.1 root at h
  apply Subtype.ext
  rw [T.compatible_forces_tuple root paths x.1 x.2,
      T.compatible_forces_tuple root paths y.1 y.2,h]

theorem projection_range (hroot : paths root = .nil root) :
    Set.range (fun x : {x : (i : I) → W i // T.Compatible x} => x.1 root) =
      {z | T.Fixed root paths z} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact (T.fixedEquiv root paths hroot x).2
  · intro H
    exact ⟨(T.fixedEquiv root paths hroot).symm ⟨z,H⟩,
      T.rootTuple_at_root root paths hroot z⟩

theorem projection_surj_iff_trivial (hroot : paths root = .nil root) :
    Function.Surjective (fun x : {x : (i : I) → W i // T.Compatible x} => x.1 root) ↔
    ∀ e (x : W root), T.holonomy root paths e x = x := by
  constructor
  · intro H e x
    obtain ⟨z,rfl⟩ := H x
    exact (T.fixedEquiv root paths hroot z).2 e
  · intro H x
    let z : {x : (i : I) → W i // T.Compatible x} :=
      (T.fixedEquiv root paths hroot).symm ⟨x,fun e => H e x⟩
    exact ⟨z,T.rootTuple_at_root root paths hroot x⟩

theorem fixed_nonempty_iff (hroot : paths root = .nil root) :
    Nonempty {x : (i : I) → W i // T.Compatible x} ↔
      ∃ x : W root, T.Fixed root paths x := by
  constructor
  · rintro ⟨x⟩
    exact ⟨(T.fixedEquiv root paths hroot x).1,(T.fixedEquiv root paths hroot x).2⟩
  · rintro ⟨x,H⟩
    exact ⟨(T.fixedEquiv root paths hroot).symm ⟨x,H⟩⟩

end Transport
end WitnessHolonomy

section InfiniteDefect
theorem recurrence_mod_pow (b : ℕ → ℤ)
    (h : ∀ n, b n = 4 * b (n+1) - 1) :
    ∀ n, 3 * b 0 - 1 = (4 : ℤ)^n * (3 * b n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih,h n,pow_succ]
    ring

theorem powers_divide_forces_zero (x : ℤ) (h : ∀ n : ℕ, (4 : ℤ)^n ∣ x) :
    x = 0 := by
  by_contra H
  let n := Int.natAbs x
  have hlt : Int.natAbs x < (4 : ℕ)^n := Nat.lt_pow_self (by decide)
  obtain ⟨k,hk⟩ := h n
  have hk' : k ≠ 0 := by
    intro e
    exact H (by simp [hk,e])
  have hg : Int.natAbs x = (4 : ℕ)^n * Int.natAbs k := by
    rw [hk,Int.natAbs_mul,Int.natAbs_pow]
    norm_num
  have hp : 0 < Int.natAbs k := Int.natAbs_pos.mpr hk'
  have he : (4 : ℕ)^n ≤ (4 : ℕ)^n * Int.natAbs k := by
    exact Nat.le_mul_of_pos_right _ hp
  omega

theorem no_global_recurrence : ¬ ∃ b : ℕ → ℤ, ∀ n, b n = 4 * b (n+1) - 1 := by
  rintro ⟨b,h⟩
  have H : ∀ n : ℕ, (4 : ℤ)^n ∣ 3 * b 0 - 1 :=
    fun n => ⟨3*b n-1, recurrence_mod_pow b h n⟩
  have he := powers_divide_forces_zero _ H
  omega

def chainAcc : ℕ → ℤ
  | 0 => 0
  | n+1 => 4 * chainAcc n - 1

def finiteChain (N : ℕ) : ℕ → ℤ :=
  fun n => chainAcc (N-n)

theorem finite_chain_solves (N n : ℕ) (h : n < N) :
    finiteChain N n = 4 * finiteChain N (n+1) - 1 := by
  have he : N - n = N - (n+1) + 1 := by omega
  unfold finiteChain
  rw [he]
  rfl

theorem all_finite_not_global :
    (∀ N : ℕ, ∃ b : ℕ → ℤ, ∀ n < N, b n = 4 * b (n+1)-1) ∧
    ¬ ∃ b : ℕ → ℤ, ∀ n, b n = 4 * b (n+1)-1 :=
  ⟨fun N => ⟨finiteChain N,finite_chain_solves N⟩,no_global_recurrence⟩

end InfiniteDefect

section SparseSeams
variable {Local Observed NativeRecord : Type*}
def Constraint (f g : Local → NativeRecord) (x : Local) : Prop := f x = g x
def ObservedConstraint (e : NativeRecord → Observed) (f g : Local → NativeRecord) (x : Local) : Prop :=
  e (f x) = e (g x)

theorem native_implies_observed (e : NativeRecord → Observed) (f g : Local → NativeRecord) (x : Local)
    (h : Constraint f g x) : ObservedConstraint e f g x :=
  congrArg e h

theorem faithful_seam_iff (e : NativeRecord → Observed) (he : Function.Injective e)
    (f g : Local → NativeRecord) (x : Local) :
    ObservedConstraint e f g x ↔ Constraint f g x :=
  ⟨fun h => he h,native_implies_observed e f g x⟩

theorem actual_seam_kernel_iff (e : NativeRecord → Observed) (f g : Local → NativeRecord) :
    {x | ObservedConstraint e f g x} = {x | Constraint f g x} ↔
    ∀ x, e (f x) = e (g x) → f x = g x := by
  constructor
  · intro h x hx
    have H : x ∈ {x | ObservedConstraint e f g x} := hx
    rw [h] at H
    exact H
  · intro h
    ext x
    exact ⟨h x,native_implies_observed e f g x⟩

theorem missing_seam_counterexample :
    ∃ f g : Fin 2 → Fin 2, f ≠ g ∧
      (fun _ => (() : Unit)) ∘ f = (fun _ => (() : Unit)) ∘ g := by
  refine ⟨id,fun _ => 0,?_,rfl⟩
  intro h
  have H := congrFun h 1
  exact (by decide : (1 : Fin 2) ≠ 0) H

end SparseSeams

section LocalBranch
variable {I : Type u} {G : Type v} (V : I → Type w)
variable (src tgt : G → I) (compat : (e : G) → V (src e) → V (tgt e) → Prop)
def BranchCompatible (x : (i : I) → V i) : Prop :=
  ∀ e, compat e (x (src e)) (x (tgt e))

theorem branch_failure_witness (x : (i : I) → V i)
    (h : ¬ BranchCompatible V src tgt compat x) :
    ∃ e, ¬ compat e (x (src e)) (x (tgt e)) := by
  classical
  exact not_forall.mp h

theorem finite_global_failure_cover [Fintype ((i : I) → V i)]
    (h : ∀ x, ¬ BranchCompatible V src tgt compat x) :
    ∃ L : Finset G, ∀ x : (i : I) → V i, ∃ e ∈ L, ¬ compat e (x (src e)) (x (tgt e)) := by
  classical
  choose f hf using fun x => branch_failure_witness V src tgt compat x (h x)
  refine ⟨Finset.univ.image f,fun x => ?_⟩
  exact ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,hf x⟩

end LocalBranch
section CompatibleRecords
variable {I : Type u} (A B : I → Type w)
variable {E : Type v} (src tgt : E → I)
variable (ta : (e : E) → A (src e) → A (tgt e))
variable (tb : (e : E) → B (src e) → B (tgt e))
def LimitA := {x : (i : I) → A i // ∀ e, ta e (x (src e)) = x (tgt e)}
def LimitB := {x : (i : I) → B i // ∀ e, tb e (x (src e)) = x (tgt e)}

variable (e : (i : I) → A i ≃ B i)
variable (comm : ∀ t x, e (tgt t) (ta t x) = tb t (e (src t) x))

include comm in
theorem equiv_sends_compatible (x : LimitA A src tgt ta) :
    ∀ t, tb t (e (src t) (x.1 (src t))) = e (tgt t) (x.1 (tgt t)) := by
  intro t
  rw [← comm t,x.2 t]

include comm in
theorem equiv_reflects_compatible (y : LimitB B src tgt tb) :
    ∀ t, ta t ((e (src t)).symm (y.1 (src t))) =
      (e (tgt t)).symm (y.1 (tgt t)) := by
  intro t
  apply (e (tgt t)).injective
  rw [comm t,Equiv.apply_symm_apply,y.2 t,Equiv.apply_symm_apply]

def limitEquiv : LimitA A src tgt ta ≃ LimitB B src tgt tb where
  toFun x := ⟨fun i => e i (x.1 i),equiv_sends_compatible A B src tgt ta tb e comm x⟩
  invFun y := ⟨fun i => (e i).symm (y.1 i),
    equiv_reflects_compatible A B src tgt ta tb e comm y⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact (e i).symm_apply_apply _
  right_inv y := by
    apply Subtype.ext
    funext i
    exact (e i).apply_symm_apply _

theorem limitEquiv_local (x : LimitA A src tgt ta) (i : I) :
    (limitEquiv A B src tgt ta tb e comm x).1 i = e i (x.1 i) := rfl

end CompatibleRecords

section GlobalObservation
variable {I : Type u} (N O : I → Type w) (eval : (i : I) → N i → O i)
def familyEval (x : (i : I) → N i) : (i : I) → O i :=
  fun i => eval i (x i)

theorem family_eval_injective (h : ∀ i, Function.Injective (eval i)) :
    Function.Injective (familyEval N O eval) := by
  intro x y H
  funext i
  exact h i (congrFun H i)

theorem family_eval_surj (h : ∀ i, Function.Surjective (eval i)) :
    Function.Surjective (familyEval N O eval) := by
  classical
  intro y
  let x : (i : I) → N i := fun i => Classical.choose (h i (y i))
  refine ⟨x,?_⟩
  funext i
  exact Classical.choose_spec (h i (y i))

variable (Q : ((i : I) → N i) → Prop) (P : ((i : I) → O i) → Prop)
variable (sound : ∀ x, Q x → P (familyEval N O eval x))

def restrictEval : {x : (i : I) → N i // Q x} → {y : (i : I) → O i // P y} :=
  fun x => ⟨familyEval N O eval x.1,sound x.1 x.2⟩

theorem restricted_eval_inj (h : ∀ i, Function.Injective (eval i)) :
    Function.Injective (restrictEval N O eval Q P sound) := by
  intro x y H
  apply Subtype.ext
  exact family_eval_injective N O eval h (congrArg Subtype.val H)

theorem restricted_eval_surj (h : ∀ i, Function.Surjective (eval i))
    (complete : ∀ x, P (familyEval N O eval x) → Q x) :
    Function.Surjective (restrictEval N O eval Q P sound) := by
  intro y
  obtain ⟨x,hx⟩ := family_eval_surj N O eval h y.1
  have hQ : Q x := complete x (hx.symm ▸ y.2)
  exact ⟨⟨x,hQ⟩,Subtype.ext hx⟩

theorem global_fullness_iff_reflects_seams
    (h : ∀ i, Function.Bijective (eval i)) :
    Function.Surjective (restrictEval N O eval Q P sound) ↔
      ∀ x, P (familyEval N O eval x) → Q x := by
  constructor
  · intro H x hp
    obtain ⟨z,hz⟩ := H ⟨familyEval N O eval x,hp⟩
    have h' : z.1 = x := family_eval_injective N O eval (fun i => (h i).1)
      (congrArg Subtype.val hz)
    exact h' ▸ z.2
  · intro H
    exact restricted_eval_surj N O eval Q P sound (fun i => (h i).2) H

end GlobalObservation

section ProductMate
theorem pair_exponent_card : Fintype.card ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) = 16 := by decide
theorem product_exponent_card : Fintype.card ((Fin 2 × Fin 2) → (Fin 2 × Fin 2)) = 256 := by simp

def productMate (f : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    (Fin 2 × Fin 2) → (Fin 2 × Fin 2) :=
  fun x => (f.1 x.1,f.2 x.2)

theorem productMate_injective : Function.Injective productMate := by
  intro x y h
  apply Prod.ext
  · funext a
    exact congrArg Prod.fst (congrFun h (a,0))
  · funext a
    exact congrArg Prod.snd (congrFun h (0,a))

theorem productMate_not_surjective : ¬ Function.Surjective productMate := by
  intro h
  obtain ⟨f,hf⟩ := h Prod.swap
  have h0 := congrArg Prod.fst (congrFun hf (0,0))
  have h1 := congrArg Prod.fst (congrFun hf (0,1))
  exact (by decide : (0:Fin 2) ≠ 1) (h0.symm.trans h1)

theorem swap_no_fixed (x : Fin 2) : x + 1 ≠ x := by
  fin_cases x <;> decide

end ProductMate

end HeterogeneousDescent
