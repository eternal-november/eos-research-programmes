import Mathlib

namespace MarkedCombination

open Set
open scoped Pointwise

variable {G X Y Z I B A : Type*}

section Cosets

variable [Group G]

theorem avoid_finitely_many_infinite_index_cosets
    (s : Finset I) (H : I → Subgroup G) (a : I → G)
    (hinf : ∀ i ∈ s, ¬ (H i).FiniteIndex) :
    ∃ g : G, ∀ i ∈ s, g ∉ a i • (H i : Set G) := by
  classical
  by_contra hn
  push_neg at hn
  have hcover : (⋃ i ∈ s, a i • (H i : Set G)) = Set.univ := by
    ext g
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨i,hi,hg⟩ := hn g
    exact ⟨i,hi,hg⟩
  obtain ⟨i,hi,hfi,_⟩ := Subgroup.exists_index_le_card_of_leftCoset_cover hcover
  exact hinf i hi hfi

variable [MulAction G X]

theorem mover_coset (x y : X) (a g : G) (ha : a • x = y) :
    g • x = y ↔ g ∈ a • (MulAction.stabilizer G x : Set G) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change g • x = y ↔ a⁻¹ * g ∈ MulAction.stabilizer G x
  rw [MulAction.mem_stabilizer_iff,mul_smul]
  constructor
  · intro h
    rw [h,← ha,inv_smul_smul]
  · intro h
    have hh := congrArg (fun z : X => a • z) h
    simpa [ha] using hh

theorem finite_index_stabilizer_iff_finite_orbit (x : X) :
    (MulAction.stabilizer G x).FiniteIndex ↔ Finite (MulAction.orbit G x) := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  exact (Equiv.finite_iff (MulAction.orbitEquivQuotientStabilizer G x)).symm

theorem avoid_finitely_many_actual_labels
    (s : Finset I) (x y : I → X)
    (hinf : ∀ i ∈ s, (MulAction.orbit G (x i)).Infinite) :
    ∃ g : G, ∀ i ∈ s, g • x i ≠ y i := by
  classical
  let a : I → G := fun i =>
    if h : ∃ g : G, g • x i = y i then Classical.choose h else 1
  have ha (i : I) (h : ∃ g : G, g • x i = y i) : a i • x i = y i := by
    simp only [a,dif_pos h]
    exact Classical.choose_spec h
  have hH : ∀ i ∈ s, ¬ (MulAction.stabilizer G (x i)).FiniteIndex := by
    intro i hi h
    have hf := (finite_index_stabilizer_iff_finite_orbit (G:=G) (x i)).mp h
    exact (Set.infinite_coe_iff.mpr (hinf i hi)).not_finite hf
  obtain ⟨g,hg⟩ := avoid_finitely_many_infinite_index_cosets s
    (fun i => MulAction.stabilizer G (x i)) a hH
  refine ⟨g,?_⟩
  intro i hi h
  exact hg i hi ((mover_coset (x i) (y i) (a i) g (ha i ⟨g,h⟩)).mp h)

end Cosets

def sharedElementary (probe : X → Y → Prop) (x y : X) : Prop :=
  ∀ p : Y, probe x p ↔ probe y p

theorem sharedElementary_refl (probe : X → Y → Prop) (x : X) :
    sharedElementary probe x x := by
  intro p
  rfl

theorem sharedElementary_symm (probe : X → Y → Prop) {x y : X}
    (h : sharedElementary probe x y) :
    sharedElementary probe y x := fun p => (h p).symm

theorem sharedElementary_trans (probe : X → Y → Prop) {x y z : X}
    (h : sharedElementary probe x y) (h' : sharedElementary probe y z) :
    sharedElementary probe x z := fun p => (h p).trans (h' p)

theorem complete_type_separator (probe : X → Y → Prop) {x y : X}
    (h : ¬ sharedElementary probe x y) :
    ∃ p, ¬ (probe x p ↔ probe y p) := by
  classical
  by_contra hn
  apply h
  intro p
  by_contra h'
  exact hn ⟨p,h'⟩

theorem finite_atomic_menu_exact (probe : X → Y → Prop) (atom : X → Z → Prop)
    (covers : ∀ p, ∃ c : (Z → Prop) → Prop, ∀ x, probe x p ↔ c (atom x))
    {x y : X} (h : atom x = atom y) :
    sharedElementary probe x y := by
  intro p
  obtain ⟨c,hc⟩ := covers p
  rw [hc x,hc y,h]

theorem finite_atomic_menu_iff (probe : X → Y → Prop) (atom : X → Z → Prop)
    (covers : ∀ p, ∃ c : (Z → Prop) → Prop, ∀ x, probe x p ↔ c (atom x))
    (included : ∀ z, ∃ p, ∀ x, atom x z ↔ probe x p)
    (x y : X) :
    sharedElementary probe x y ↔ atom x = atom y := by
  constructor
  · intro h
    funext z
    obtain ⟨p,hp⟩ := included z
    exact propext ((hp x).trans ((h p).trans (hp y).symm))
  · exact finite_atomic_menu_exact probe atom covers

def outsideDisjoint (U V C : Set X) : Prop :=
  ∀ x, x ∈ U → x ∈ V → x ∈ C

theorem exact_intersection (U V C : Set X)
    (h1 : C ⊆ U) (h2 : C ⊆ V) (hout : outsideDisjoint U V C) :
    U ∩ V = C := by
  ext x
  exact ⟨fun h => hout x h.1 h.2,fun h => ⟨h1 h,h2 h⟩⟩

theorem outside_disjoint_iff (U V C : Set X) :
    outsideDisjoint U V C ↔ U ∩ V ⊆ C := by
  exact ⟨fun h _ hx => h _ hx.1 hx.2,fun h _ hx hy => h ⟨hx,hy⟩⟩

theorem outside_parts_disjoint (U V C : Set X) (h : outsideDisjoint U V C) :
    Disjoint (U \ C) (V \ C) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hx.2 (h x hx.1 hy.1)

theorem full_disjoint_outside_iff (U V C : Set X) :
    outsideDisjoint U V C ↔ Disjoint (U \ C) (V \ C) := by
  constructor
  · exact outside_parts_disjoint U V C
  · intro h x hx hy
    by_contra hn
    exact (Set.disjoint_left.mp h) ⟨hx,hn⟩ ⟨hy,hn⟩

theorem cross_equality_only_core (f : X → B) (g : Y → B)
    (core : Set B) (hout : outsideDisjoint (range f) (range g) core)
    (x : X) (y : Y) :
    f x = g y ↔ f x ∈ core ∧ g y ∈ core ∧ f x = g y := by
  constructor
  · intro h
    have hc := hout (f x) ⟨x,rfl⟩ (h ▸ show g y ∈ range g from ⟨y,rfl⟩)
    exact ⟨hc,h ▸ hc,h⟩
  · exact fun h => h.2.2

theorem cross_inequality_if_outside (f : X → B) (g : Y → B)
    (core : Set B) (hout : outsideDisjoint (range f) (range g) core)
    (x : X) (y : Y) (h : f x ∉ core ∨ g y ∉ core) : f x ≠ g y := by
  intro he
  obtain ⟨hx,hy,_⟩ := (cross_equality_only_core f g core hout x y).mp he
  exact h.elim (fun hx' => hx' hx) (fun hy' => hy' hy)

theorem old_distinction_obstruction (U V C : Set X) (h1 : C ⊆ U) (h2 : C ⊆ V)
    {a : Set X} (h : outsideDisjoint U V a) : C ⊆ a := by
  intro x hx
  exact h x (h1 hx) (h2 hx)

theorem core_union_marks (U V C : Set X) :
    (U ∪ V) ∩ C = (U ∩ C) ∪ (V ∩ C) := by
  ext x
  simp only [mem_union,mem_inter_iff]
  tauto

theorem noncore_union_disjoint (U V C : Set X) (h : outsideDisjoint U V C) :
    ((U ∪ V) \ C) = (U \ C) ∪ (V \ C) ∧ Disjoint (U \ C) (V \ C) := by
  constructor
  · ext x
    simp only [mem_union,mem_diff]
    tauto
  · exact outside_parts_disjoint U V C h

section Gauge

variable [Group G] [MulAction G X]

theorem gauge_rebase_action (g h : G) (x : X) :
    (g * h⁻¹) • (h • x) = g • x := by
  rw [mul_smul,inv_smul_smul]

theorem gauge_rebase_identity (g h k l : G) (x y : X) :
    g • x = k • y ↔
      (g * h⁻¹) • (h • x) = (k * l⁻¹) • (l • y) := by
  simp only [gauge_rebase_action]

theorem gauge_rebase_inequality (g h k l : G) (x y : X) :
    g • x ≠ k • y ↔
      (g * h⁻¹) • (h • x) ≠ (k * l⁻¹) • (l • y) := by
  simp only [gauge_rebase_action]

theorem orbit_invariance (g : G) (x : X) :
    MulAction.orbit G (g • x) = MulAction.orbit G x := by
  ext y
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h,hg⟩
    exact ⟨h*g,by rw [mul_smul,hg]⟩
  · rintro ⟨h,hh⟩
    exact ⟨h*g⁻¹,by simpa [gauge_rebase_action] using hh⟩

end Gauge

def matching (q : G → Z) (localOK : I → Z → Prop) : Prop :=
  ∃ g : I → G, ∀ i, localOK i (q (g i))

theorem finite_restriction_lift (q : G → Z) (surj : Function.Surjective q)
    (condition : (I → Z) → Prop) :
    (∃ g : I → G, condition (fun i => q (g i))) ↔
    ∃ z : I → Z, condition z := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨fun i => q (g i),hg⟩
  · rintro ⟨z,hz⟩
    choose g hg using (fun i => surj (z i))
    refine ⟨g,?_⟩
    have h : (fun i => q (g i)) = z := funext hg
    rwa [h]

theorem finite_restriction_image (q : G → Z) (condition : (I → Z) → Prop) :
    (∃ g : I → G, condition (fun i => q (g i))) ↔
    ∃ z : I → Z, (∀ i, z i ∈ range q) ∧ condition z := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨fun i => q (g i),fun i => ⟨g i,rfl⟩,hg⟩
  · rintro ⟨z,hz,hcond⟩
    choose g hg using hz
    refine ⟨g,?_⟩
    have he : (fun i => q (g i)) = z := funext hg
    rwa [he]

theorem cross_constraints_from_restriction (q : G → Z)
    (condition : (I → Z) → Prop) (s : Set Z) (h : s = range q) :
    (∃ g : I → G, condition (fun i => q (g i))) ↔
    ∃ z : I → Z, (∀ i, z i ∈ s) ∧ condition z := by
  rw [h]
  exact finite_restriction_image q condition

section Evidence

variable {Q : I → Type*} {E : I → Type*}

def Accepted (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (x : X) : Prop :=
  ∃ e : (i : I) → E i, ∀ i, check i (r i x) (e i)

theorem evidence_exact (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (x : X) :
    Accepted r check x ↔ ∀ i, ∃ e : E i, check i (r i x) e := by
  classical
  constructor
  · rintro ⟨e,he⟩ i
    exact ⟨e i,he i⟩
  · intro h
    choose e he using h
    exact ⟨e,he⟩

theorem actual_joint_evidence (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (base : X → Prop) :
    (∃ x, base x ∧ Accepted r check x) ↔
      ∃ x, base x ∧ ∀ i, ∃ e : E i, check i (r i x) e := by
  exact exists_congr (fun x => and_congr_right (fun _ => evidence_exact r check x))

theorem reject_candidate (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (x : X)
    (i : I) (h : ∀ e : E i, ¬ check i (r i x) e) :
    ¬ Accepted r check x := by
  rintro ⟨e,he⟩
  exact h (e i) (he i)

theorem negative_complete_cover (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (base : X → Prop)
    (reject : ∀ x, base x → ∃ i, ∀ e : E i, ¬ check i (r i x) e) :
    ¬ ∃ x, base x ∧ Accepted r check x := by
  rintro ⟨x,hb,he⟩
  obtain ⟨i,hi⟩ := reject x hb
  exact reject_candidate r check x i hi he

theorem negative_complete_iff (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (base : X → Prop) :
    (¬ ∃ x, base x ∧ Accepted r check x) ↔
      ∀ x, base x → ∃ i, ∀ e : E i, ¬ check i (r i x) e := by
  classical
  constructor
  · intro h x hb
    by_contra hn
    push_neg at hn
    exact h ⟨x,hb,(evidence_exact r check x).mpr hn⟩
  · exact negative_complete_cover r check base

theorem retain_actual_evidence_labels (r : (i : I) → X → Q i)
    (check : (i : I) → Q i → E i → Prop) (x : X)
    (e e' : {u : (i : I) → E i // ∀ i, check i (r i x) (u i)})
    (h : e = e') :
    ∀ i, e.val i = e'.val i := by
  exact fun i => congrArg (fun u => u.val i) h

end Evidence

section Pigeonhole

variable [Fintype X] [Fintype Y]

theorem finite_algebraic_collision (f : X → Y)
    (h : Fintype.card Y < Fintype.card X) :
    ∃ x y : X, x ≠ y ∧ f x = f y := by
  classical
  by_contra hn
  push_neg at hn
  have hinj : Function.Injective f := fun a b he => by
    by_contra hne
    exact hn a b hne he
  exact (Nat.not_le_of_lt h) (Fintype.card_le_of_injective f hinj)

end Pigeonhole

section Graph

def adjacent (p q : ℤ) : Prop := q = p + 1 ∨ q = p - 1

theorem adjacent_reflection (p q : ℤ) :
    adjacent (-p) (-q) ↔ adjacent p q := by
  unfold adjacent
  omega

theorem adjacent_symmetric (p q : ℤ) : adjacent p q ↔ adjacent q p := by
  unfold adjacent
  omega

theorem two_root_neighbors (x : ℤ) : adjacent 0 x ↔ x = 1 ∨ x = -1 := by
  unfold adjacent
  omega

theorem root_reflection (x : ℤ) : -x = 0 ↔ x = 0 := by omega

theorem actual_two_distinct_neighbors : (1 : ℤ) ≠ -1 := by omega

theorem abs_reflection_distance (x y : ℤ) : |(-x) - (-y)| = |x-y| := by
  have h : -x - -y = -(x-y) := by ring
  rw [h,abs_neg]

theorem both_marks_in_ball_bound (r c h : ℤ)
    (hroot : |c| ≤ r) (hmark : |h-c| ≤ r) :
    |h| ≤ 2*r := by
  have hc := abs_le.mp hroot
  have hh := abs_le.mp hmark
  exact abs_le.mpr (by omega)

theorem remote_mark_outside_named_balls (r c x h : ℤ)
    (hc : |c| ≤ r+1) (hx : |x-c| ≤ r)
    (hh : 2*r+1 < h) : x ≠ h ∧ -x ≠ h := by
  have hc' := abs_le.mp hc
  have hx' := abs_le.mp hx
  omega

theorem positive_marker_blocks_swap (h : ℤ) (hh : 0 < h) :
    |1 - h| ≠ |(-1)-h| := by
  have h1 : (1:ℤ) - h ≤ 0 := by omega
  have h2 : (-1:ℤ) - h ≤ 0 := by omega
  rw [abs_of_nonpos h1,abs_of_nonpos h2]
  omega

theorem no_isometric_rooted_marker_swap (f : ℤ → ℤ) (h : ℤ) (hh : 0 < h)
    (dist : ∀ x y, |f x - f y| = |x-y|)
    (fixed : f h = h) : f 1 ≠ -1 := by
  intro hs
  have hd := dist 1 h
  rw [fixed,hs] at hd
  exact (positive_marker_blocks_swap h hh) hd.symm

theorem marker_not_reflected (h : ℤ) (hh : 0 < h) :
    (-h : ℤ) ≠ h := by omega

theorem bounded_cutoff_cert (event : ℕ → Prop) (b : ℕ)
    (bound : ∀ h, event h → h ≤ b) :
    (∃ h, event h) ↔ ∃ h ≤ b, event h := by
  exact ⟨fun ⟨h,he⟩ => ⟨h,bound h he,he⟩,
         fun ⟨h,_,he⟩ => ⟨h,he⟩⟩

theorem nonempty_marker_orbit_blocked (f : ℤ → ℤ) (h : ℤ)
    (hh : 0 < h) (dist : ∀ x y, |f x - f y| = |x-y|)
    (fixed : f h = h) (root : f 0 = 0) :
    f 1 = 1 := by
  have hd := dist 1 0
  rw [root,sub_zero] at hd
  norm_num at hd
  have H := abs_le.mp (le_of_eq hd)
  have hne := no_isometric_rooted_marker_swap f h hh dist fixed
  have hn0 : f 1 ≠ 0 := by
    intro h0
    simp [h0] at hd
  omega

end Graph

end MarkedCombination
