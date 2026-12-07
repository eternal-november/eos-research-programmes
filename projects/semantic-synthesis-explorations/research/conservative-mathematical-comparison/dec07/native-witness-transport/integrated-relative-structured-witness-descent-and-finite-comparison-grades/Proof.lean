import Mathlib
namespace NativeDescent
universe u v w z
variable {I : Type u} {E : Type v} {G : I → Type w} [∀ i, Group (G i)]

structure Arrows (I : Type u) (E : Type v) (G : I → Type w) [∀ i, Group (G i)] where
  src : E → I
  tgt : E → I
  hom : ∀ e, G (src e) →* G (tgt e)

variable (D : Arrows I E G)

def JointGroup : Subgroup (∀ i, G i) where
  carrier := {g | ∀ e, D.hom e (g (D.src e)) = g (D.tgt e)}
  one_mem' := by
    intro e
    simp
  mul_mem' := by
    intro g h hg hh e
    change D.hom e (g (D.src e) * h (D.src e)) = g (D.tgt e) * h (D.tgt e)
    rw [map_mul, hg e, hh e]
  inv_mem' := by
    intro g hg e
    change D.hom e ((g (D.src e))⁻¹) = (g (D.tgt e))⁻¹
    rw [map_inv, hg e]

def Affine (c : ∀ e, G (D.tgt e)) (g : ∀ i, G i) : Prop :=
  ∀ e, g (D.tgt e) = c e * D.hom e (g (D.src e))

theorem jointGroup_iff (x : ∀ i, G i) :
    x ∈ JointGroup D ↔ ∀ e, D.hom e (x (D.src e)) = x (D.tgt e) := Iff.rfl

theorem affine_action (c : ∀ e, G (D.tgt e)) (x h : ∀ i, G i)
    (hx : Affine D c x) (hh : h ∈ JointGroup D) :
    Affine D c (x*h) := by
  intro e
  change x (D.tgt e) * h (D.tgt e) =
    c e * D.hom e (x (D.src e) * h (D.src e))
  rw [map_mul, hh e, ← mul_assoc, ← hx e]

theorem affine_division (c : ∀ e, G (D.tgt e)) (x y : ∀ i, G i)
    (hx : Affine D c x) (hy : Affine D c y) :
    x⁻¹*y ∈ JointGroup D := by
  intro e
  change D.hom e ((x (D.src e))⁻¹ * y (D.src e)) =
      (x (D.tgt e))⁻¹ * y (D.tgt e)
  rw [map_mul, map_inv, hx e, hy e]
  group

theorem affine_coset_iff (c : ∀ e, G (D.tgt e)) (x y : ∀ i, G i)
    (hx : Affine D c x) :
    Affine D c y ↔ x⁻¹*y ∈ JointGroup D := by
  constructor
  · exact affine_division D c x y hx
  · intro h
    have hr := affine_action D c x (x⁻¹*y) hx h
    simpa [mul_assoc] using hr

theorem affine_unique_translation (c : ∀ e, G (D.tgt e)) (x y : ∀ i, G i)
    (hx : Affine D c x) (hy : Affine D c y) :
    ∃! h : ∀ i, G i, h ∈ JointGroup D ∧ x*h=y := by
  refine ⟨x⁻¹*y, ⟨affine_division D c x y hx hy, by simp [mul_assoc]⟩, ?_⟩
  intro h hh
  exact (eq_inv_mul_iff_mul_eq).mpr hh.2

def Rebase (c : ∀ e, G (D.tgt e)) (a : ∀ i, G i) (e : E) :
    G (D.tgt e) :=
  (a (D.tgt e))⁻¹ * c e * D.hom e (a (D.src e))

theorem rebase_neutral_iff (c : ∀ e, G (D.tgt e)) (a : ∀ i, G i) :
    Affine D c a ↔ ∀ e, Rebase D c a e = 1 := by
  constructor
  · intro h e
    have he := h e
    unfold Rebase
    nth_rw 1 [he]
    group
  · intro h e
    have he := h e
    unfold Rebase at he
    calc
      a (D.tgt e) = a (D.tgt e) * Rebase D c a e := by rw [h e, mul_one]
      _ = c e * D.hom e (a (D.src e)) := by unfold Rebase; group

theorem rebase_comp (c : ∀ e, G (D.tgt e)) (a b : ∀ i, G i) :
    Rebase D (Rebase D c a) b = Rebase D c (a*b) := by
  funext e
  unfold Rebase
  simp only [Pi.mul_apply, map_mul]
  group

theorem rebase_solves (c : ∀ e, G (D.tgt e)) (a b : ∀ i, G i) :
    Affine D (Rebase D c a) b ↔ Affine D c (a*b) := by
  rw [rebase_neutral_iff, rebase_neutral_iff, rebase_comp]

section Relative
variable {T : I → Type z} [∀ i, Group (T i)]
variable (q : ∀ i, G i →* T i)

def GradeKernel : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i, q i (x i) = 1}
  one_mem' := by
    intro i
    simp
  mul_mem' := by
    intro x y hx hy i
    change q i (x i * y i) = 1
    rw [map_mul, hx i, hy i, mul_one]
  inv_mem' := by
    intro x hx i
    change q i ((x i)⁻¹) = 1
    rw [map_inv, hx i, inv_one]

def RelativeGroup : Subgroup (∀ i, G i) :=
  JointGroup D ⊓ GradeKernel q

def GradeAt (y : ∀ i, T i) (x : ∀ i, G i) : Prop :=
  ∀ i, q i (x i) = y i

def RelAffine (c : ∀ e, G (D.tgt e)) (y : ∀ i, T i)
    (x : ∀ i, G i) : Prop :=
  Affine D c x ∧ GradeAt q y x

theorem grade_division (y : ∀ i, T i) (x z' : ∀ i, G i)
    (hx : GradeAt q y x) :
    GradeAt q y z' ↔ x⁻¹*z' ∈ GradeKernel q := by
  constructor
  · intro hz i
    change q i ((x i)⁻¹*z' i) = 1
    rw [map_mul,map_inv,hx i,hz i,inv_mul_cancel]
  · intro h i
    have hi := h i
    change q i ((x i)⁻¹*z' i) = 1 at hi
    rw [map_mul,map_inv,hx i] at hi
    calc q i (z' i) = y i * ((y i)⁻¹ * q i (z' i)) := by group
         _ = y i := by rw [hi,mul_one]

theorem relative_affine_fibre (c : ∀ e, G (D.tgt e)) (y : ∀ i, T i)
    (x z' : ∀ i, G i) (hx : RelAffine D q c y x) :
    RelAffine D q c y z' ↔ x⁻¹*z' ∈ RelativeGroup D q := by
  rw [RelAffine, RelativeGroup, Subgroup.mem_inf]
  exact and_congr (affine_coset_iff D c x z' hx.1) (grade_division q y x z' hx.2)

theorem relative_mark_action (c : ∀ e, G (D.tgt e)) (y : ∀ i, T i)
    (x h : ∀ i, G i) (hx : RelAffine D q c y x)
    (hh : h ∈ RelativeGroup D q) :
    RelAffine D q c y (x*h) := by
  apply (relative_affine_fibre D q c y x (x*h) hx).mpr
  simpa [mul_assoc] using hh

theorem relative_requires_each_mark (c : ∀ e, G (D.tgt e)) (y : ∀ i, T i)
    (h : ∃ x, RelAffine D q c y x) :
    ∀ i, ∃ g : G i, q i g = y i := by
  obtain ⟨x,hx⟩ := h
  exact fun i => ⟨x i,hx.2 i⟩

theorem relative_rebase_exact (c : ∀ e, G (D.tgt e)) (y : ∀ i, T i)
    (a : ∀ i, G i) (ha : GradeAt q y a) :
    (∃ x, RelAffine D q c y x) ↔
      ∃ h : ∀ i, G i, h ∈ GradeKernel q ∧ Affine D (Rebase D c a) h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨a⁻¹*x,(grade_division q y a x ha).mp hx.2,?_⟩
    apply (rebase_solves D c a (a⁻¹*x)).mpr
    simpa [mul_assoc] using hx.1
  · rintro ⟨h,hk,haff⟩
    refine ⟨a*h,(rebase_solves D c a h).mp haff,?_⟩
    apply (grade_division q y a (a*h) ha).mpr
    simpa [mul_assoc] using hk

end Relative
end NativeDescent
namespace NativeDescent
universe u v w
variable {G : Type u} [Group G]

def Coset (a : G) (H : Subgroup G) : Set G := {x | a⁻¹*x ∈ H}

theorem coset_eq_left_translate (a : G) (H : Subgroup G) :
    Coset a H = (fun h => a*h) '' (H : Set G) := by
  ext x
  constructor
  · intro hx
    exact ⟨a⁻¹*x,hx,by group⟩
  · rintro ⟨h,hh,rfl⟩
    change a⁻¹*(a*h) ∈ H
    simpa using hh

theorem coset_reanchor (H : Subgroup G) (a b : G) (hb : b ∈ Coset a H) :
    Coset a H = Coset b H := by
  ext x
  change a⁻¹*x ∈ H ↔ b⁻¹*x ∈ H
  change a⁻¹*b ∈ H at hb
  constructor
  · intro hx
    have h0 := H.mul_mem (H.inv_mem hb) hx
    simpa [mul_assoc] using h0
  · intro hx
    have h0 := H.mul_mem hb hx
    simpa [mul_assoc] using h0

theorem coset_intersection_actual {I : Type v} (a : I → G)
    (S : I → Subgroup G) (x : G) (hx : ∀ i, x ∈ Coset (a i) (S i)) :
    (⋂ i, Coset (a i) (S i)) = Coset x (iInf S) := by
  ext z
  simp only [Set.mem_iInter]
  change (∀ i, z ∈ Coset (a i) (S i)) ↔ x⁻¹*z ∈ iInf S
  rw [Subgroup.mem_iInf]
  constructor
  · intro hz i
    have h := hz i
    rw [coset_reanchor (S i) (a i) x (hx i)] at h
    exact h
  · intro h i
    rw [coset_reanchor (S i) (a i) x (hx i)]
    exact h i

theorem coset_intersection_member {I : Type v} (a : I → G)
    (S : I → Subgroup G) (x y : G) (hx : ∀ i, x ∈ Coset (a i) (S i)) :
    (∀ i, y ∈ Coset (a i) (S i)) ↔ x⁻¹*y ∈ iInf S := by
  rw [← Set.mem_iInter, coset_intersection_actual a S x hx]
  rfl

theorem coset_image {T : Type v} [Group T] (q : G →* T) (a : G) (H : Subgroup G) :
    q '' Coset a H = Coset (q a) (H.map q) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (q a)⁻¹*q x ∈ H.map q
    rw [←map_inv, ←map_mul]
    exact Subgroup.mem_map.mpr ⟨a⁻¹*x,hx,rfl⟩
  · intro hy
    change (q a)⁻¹*y ∈ H.map q at hy
    rcases Subgroup.mem_map.mp hy with ⟨h,hh,he⟩
    refine ⟨a*h,?_,?_⟩
    · change a⁻¹*(a*h) ∈ H
      simpa using hh
    · rw [map_mul,he]
      group

theorem same_anchor_coset_iff (a : G) (H K : Subgroup G) :
    Coset a H = Coset a K ↔ H=K := by
  constructor
  · intro h
    ext x
    have he : a*x ∈ Coset a H ↔ a*x ∈ Coset a K := by rw [h]
    change (a⁻¹*(a*x) ∈ H ↔ a⁻¹*(a*x) ∈ K) at he
    simpa using he
  · rintro rfl
    rfl

theorem image_first_grade_exact {T : Type v} [Group T] (q : G →* T)
    (a : G) (H : Subgroup G) (K : Subgroup T) :
    q '' Coset a H = Coset (q a) K ↔ H.map q = K := by
  rw [coset_image, same_anchor_coset_iff]

theorem coset_pair_nonempty (a b : G) (H K : Subgroup G) :
    (Coset a H ∩ Coset b K).Nonempty ↔ ∃ h ∈ H, ∃ k ∈ K, a⁻¹*b=h*k := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    change a⁻¹*x ∈ H at hx
    change b⁻¹*x ∈ K at hx'
    refine ⟨a⁻¹*x,hx,(b⁻¹*x)⁻¹,K.inv_mem hx',?_⟩
    group
  · rintro ⟨h,hh,k,hk,he⟩
    refine ⟨a*h,?_⟩
    constructor
    · change a⁻¹*(a*h) ∈ H
      simpa using hh
    · change b⁻¹*(a*h) ∈ K
      have h0 : b = a*h*k := by
        calc b = a*(a⁻¹*b) := by group
          _ = a*h*k := by rw [he,mul_assoc]
      rw [h0]
      have h1 : (a*h*k)⁻¹*(a*h)=k⁻¹ := by group
      rw [h1]
      exact K.inv_mem hk

theorem finite_probe_pair_product {T : Type v} [Group T] (q : G →* T)
    (a b : G) (H K : Subgroup G) :
    ((q '' Coset a H) ∩ (q '' Coset b K)).Nonempty ↔
      ∃ h ∈ H, ∃ k ∈ K, q (a⁻¹*b) = q (h*k) := by
  rw [coset_image,coset_image,coset_pair_nonempty]
  constructor
  · rintro ⟨u,hu,v',hv,he⟩
    obtain ⟨h,hh,rfl⟩ := Subgroup.mem_map.mp hu
    obtain ⟨k,hk,rfl⟩ := Subgroup.mem_map.mp hv
    exact ⟨h,hh,k,hk,by simpa using he⟩
  · rintro ⟨h,hh,k,hk,he⟩
    exact ⟨q h,Subgroup.mem_map.mpr ⟨h,hh,rfl⟩,
      q k,Subgroup.mem_map.mpr ⟨k,hk,rfl⟩,by simpa using he⟩

section Mark
variable {X : Type v} [MulAction G X]

theorem actual_mark_coset (a : G) (x y : X) (h : a • x = y) :
    {g : G | g • x = y} = Coset a (MulAction.stabilizer G x) := by
  ext g
  change g • x = y ↔ a⁻¹*g ∈ MulAction.stabilizer G x
  rw [MulAction.mem_stabilizer_iff, mul_smul, ←h]
  constructor
  · intro he
    rw [he, inv_smul_smul]
  · intro he
    calc
      g • x = a • (a⁻¹ • (g • x)) := by simp
      _ = a • x := by rw [he]

theorem actual_mark_neq_coset (a : G) (x y : X) (h : a • x = y) (g : G) :
    g • x ≠ y ↔ g ∉ Coset a (MulAction.stabilizer G x) := by
  have he := actual_mark_coset a x y h
  rw [← he]
  rfl

theorem cross_mark_branch (a b : G) (x y : X) :
    a • x = b • y ↔ ∃ z : X, a • x = z ∧ b • y = z := by
  constructor
  · intro h
    exact ⟨a•x,rfl,h.symm⟩
  · rintro ⟨z,h,h'⟩
    exact h.trans h'.symm

end Mark

section Finite
variable {I : Type u} {Y : Type v} [DecidableEq Y]

theorem stabilized_finite_projection [Nonempty I] (S : I → Finset Y)
    (hd : ∀ i j, ∃ k, S k ⊆ S i ∧ S k ⊆ S j) :
    ∃ i, ∀ y, y ∈ S i ↔ ∀ j, y ∈ S j := by
  classical
  let p : ℕ → Prop := fun n => ∃ i, (S i).card = n
  have hn : ∃ n, p n := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨(S i).card,i,rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hn
  refine ⟨i,fun y => ⟨?_,fun h=>h i⟩⟩
  intro hy j
  rcases hd i j with ⟨k,hki,hkj⟩
  have hc : (S i).card ≤ (S k).card := by
    rw [hi]
    exact Nat.find_min' hn ⟨k,rfl⟩
  have ee := Finset.eq_of_subset_of_card_le hki hc
  exact hkj (ee.symm ▸ hy)

theorem finite_projection_refutation [Nonempty I] (S : I → Finset Y)
    (hd : ∀ i j, ∃ k, S k ⊆ S i ∧ S k ⊆ S j)
    (target : Y) (h : ¬ ∀ i, target ∈ S i) :
    ∃ j, target ∉ S j := by
  obtain ⟨j,hj⟩ := stabilized_finite_projection S hd
  exact ⟨j,fun h0=>h ((hj target).mp h0)⟩

theorem finite_projection_has_exact_deeper_menu [Nonempty I] (S : I → Finset Y)
    (hd : ∀ i j, ∃ k, S k ⊆ S i ∧ S k ⊆ S j)
    (i₀ : I) :
    ∃ k, S k ⊆ S i₀ ∧ ∀ y, y ∈ S k ↔ ∀ j, y ∈ S j := by
  obtain ⟨i,hi⟩ := stabilized_finite_projection S hd
  exact ⟨i,fun y hy => (hi y).mp hy i₀,hi⟩

end Finite
end NativeDescent
namespace NativeDescent
universe u v w
section Probes
variable {G : Type u} [Group G] {I : Type v} {T : I → Type w} [∀ i, Group (T i)]

def PairProductDetect (q : ∀ i, G →* T i) (H K : Subgroup G) : Prop :=
  ∀ z : G, (∀ i, ∃ h ∈ H, ∃ k ∈ K, q i z = q i (h*k)) →
    ∃ h ∈ H, ∃ k ∈ K, z=h*k

theorem finite_pair_exact_iff (q : ∀ i, G →* T i) (H K : Subgroup G) :
    PairProductDetect q H K ↔
      ∀ a b : G,
        (∀ i, ((q i '' Coset a H) ∩ (q i '' Coset b K)).Nonempty) →
          (Coset a H ∩ Coset b K).Nonempty := by
  constructor
  · intro h a b ha
    have hb : ∀ i, ∃ u ∈ H, ∃ v' ∈ K, q i (a⁻¹*b) = q i (u*v') :=
      fun i => (finite_probe_pair_product (q i) a b H K).mp (ha i)
    exact (coset_pair_nonempty a b H K).mpr (h (a⁻¹*b) hb)
  · intro h z hz
    have hh : (Coset (1:G) H ∩ Coset z K).Nonempty := h 1 z
      (fun i => (finite_probe_pair_product (q i) 1 z H K).mpr (by simpa using hz i))
    simpa using (coset_pair_nonempty (1:G) z H K).mp hh

theorem native_neq_detected (q : ∀ i, G →* T i)
    (h : ∀ x, (∀ i, q i x = 1) → x = 1) (a b : G) (hab : a ≠ b) :
    ∃ i, q i a ≠ q i b := by
  classical
  by_contra hn
  push_neg at hn
  have hh : a⁻¹*b = 1 := h _ (by
    intro i
    rw [map_mul, map_inv, hn i, inv_mul_cancel])
  apply hab
  calc
    a = a*(a⁻¹*b) := by rw [hh,mul_one]
    _ = b := by group

theorem exact_quotient_kernel_meet (q : ∀ i, G →* T i) (a b : G) :
    (∀ i, q i a = q i b) ↔ a⁻¹*b ∈ iInf (fun i => (q i).ker) := by
  rw [Subgroup.mem_iInf]
  constructor
  · intro h i
    apply MonoidHom.mem_ker.mpr
    rw [map_mul,map_inv,h i,inv_mul_cancel]
  · intro h i
    have hi := MonoidHom.mem_ker.mp (h i)
    rw [map_mul,map_inv] at hi
    calc q i a = q i a * ((q i a)⁻¹*q i b) := by rw [hi,mul_one]
       _ = q i b := by group
end Probes

theorem moving_nonzero_finite_marks (n : ℕ) :
    ∃ r : ℕ, 0<r ∧ r<2^(n+1) ∧ 2^(n+1) ∣ 2*r := by
  refine ⟨2^n, Nat.pow_pos (by decide), ?_, ?_⟩
  · rw [pow_succ]
    have h : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
    omega
  · rw [pow_succ,mul_comm]

theorem actual_axes_intersection_zero (x y : ℤ) (h0 : y=0) (h2 : y=2*x) :
    x=0 ∧ y=0 := by omega

theorem one_third_every_finite_two_power (n : ℕ) :
    ∃ x : ZMod (2^n), (3 : ZMod (2^n))*x=1 := by
  have hu : IsUnit ((3:ℕ) : ZMod (2^n)) :=
    (ZMod.isUnit_iff_coprime 3 (2^n)).mpr ((by decide : Nat.Coprime 3 2).pow_right n)
  exact hu.exists_right_inv

theorem powers_two_separate_integer (x : ℤ) (h : ∀ n : ℕ, (2:ℤ)^n ∣ x) :
    x=0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h x.natAbs)
  rw [Int.natAbs_pow]
  change x.natAbs < 2^x.natAbs
  exact Nat.lt_pow_self (by decide)

theorem no_actual_one_third (x : ℤ) :
    ¬ ∀ n : ℕ, (2:ℤ)^n ∣ 3*x-1 := by
  intro h
  have he := powers_two_separate_integer (3*x-1) h
  omega

section Conj
variable {G : Type u} [Group G]

theorem conjugation_power (t a : G) (n : ℕ) :
    (t*a*t⁻¹)^n = t*a^n*t⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    group

theorem conjugation_order (t a : G) :
    orderOf (t*a*t⁻¹) = orderOf a := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [conjugation_power,pow_orderOf_eq_one]
    group
  · have h := pow_orderOf_eq_one (t*a*t⁻¹)
    rw [conjugation_power] at h
    apply orderOf_dvd_of_pow_eq_one
    calc
      a ^ orderOf (t*a*t⁻¹) =
        t⁻¹*(t*(a^orderOf (t*a*t⁻¹))*t⁻¹)*t := by group
      _ = 1 := by rw [h]; group

theorem finite_two_three_relation_odd [Finite G] (t a : G)
    (h : t*(a^2)*t⁻¹=a^3) :
    orderOf a % 2 = 1 := by
  let n := orderOf a
  have hn : 0<n := orderOf_pos a
  have he : n/(n.gcd 2) = n/(n.gcd 3) := by
    have h0 := conjugation_order t (a^2)
    rw [h,orderOf_pow,orderOf_pow] at h0
    exact h0.symm
  have h2 : n.gcd 2 * (n/(n.gcd 2)) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n 2)
  have h3 : n.gcd 3 * (n/(n.gcd 3)) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n 3)
  have hk : 0 < n/(n.gcd 2) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hz' : 0 = n := by simpa only [hz,mul_zero] using h2
    exact (Nat.ne_of_gt hn) hz'.symm
  have hEq : n.gcd 2 = n.gcd 3 := Nat.mul_right_cancel hk (by rw [h2, he,h3])
  have hd2 := Nat.gcd_dvd_right n 2
  have hd3 : n.gcd 2 ∣ 3 := hEq ▸ Nat.gcd_dvd_right n 3
  have hg : n.gcd 2=1 := Nat.dvd_one.mp (by
    have h0 : n.gcd 2 ∣ Nat.gcd 2 3 := Nat.dvd_gcd hd2 hd3
    have hh : Nat.gcd 2 3 = 1 := by decide
    rw [hh] at h0
    exact h0)
  change n%2=1
  by_contra hN
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hgg : n.gcd 2=2 := Nat.gcd_eq_right hdiv
  omega

theorem finite_two_three_relation_commutes [Finite G] (t a : G)
    (h : t*(a^2)*t⁻¹=a^3) :
    Commute (t*a*t⁻¹) a := by
  let n := orderOf a
  let m := (n+1)/2
  have hn : n%2=1 := finite_two_three_relation_odd t a h
  have hm : 2*m=n+1 := by dsimp [m]; omega
  have hp : (a^2)^m=a := by
    rw [←pow_mul,hm,pow_succ]
    change a^orderOf a * a = a
    rw [pow_orderOf_eq_one,one_mul]
  have hq : t*a*t⁻¹ = (a^3)^m := by
    calc t*a*t⁻¹ = t*((a^2)^m)*t⁻¹ := by rw [hp]
      _ = (a^3)^m := by rw [←conjugation_power,h]
  rw [hq,←pow_mul]
  exact (Commute.refl a).pow_left _
end Conj
end NativeDescent
namespace NativeDescent
universe u v w
variable {I : Type u} {Y : Type v} [Fintype Y] [DecidableEq Y]

theorem stabilized_finite_union [Nonempty I] (S : I → Finset Y)
    (hd : ∀ i j, ∃ k, S i ⊆ S k ∧ S j ⊆ S k) :
    ∃ i, ∀ y, y ∈ S i ↔ ∃ j, y ∈ S j := by
  classical
  let C : I → Finset Y := fun i => Finset.univ \ S i
  have hc : ∀ i j, ∃ k, C k ⊆ C i ∧ C k ⊆ C j := by
    intro i j
    obtain ⟨k,hki,hkj⟩ := hd i j
    refine ⟨k,?_,?_⟩
    · intro y hy
      simp [C] at hy ⊢
      exact fun h => hy (hki h)
    · intro y hy
      simp [C] at hy ⊢
      exact fun h => hy (hkj h)
  obtain ⟨i,hi⟩ := stabilized_finite_projection C hc
  refine ⟨i,fun y=>?_⟩
  have he : (y ∉ S i) ↔ ∀ j, y ∉ S j := by
    simpa [C] using hi y
  simpa only [not_forall,not_not] using not_congr he

theorem marked_image_from_certificate {X : Type w} (S : Set X) (Neg : Set X)
    (q : X → Y) :
    q '' {x ∈ S | q x ∉ q '' Neg} = (q '' S) \ (q '' Neg) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hn⟩
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,hn⟩,rfl⟩

theorem marked_image_safe {X : Type w} (S : Set X) (Neg : Set X) (q : X → Y) :
    (q '' S) \ (q '' Neg) ⊆ q '' (S \ Neg) := by
  rw [← marked_image_from_certificate S Neg q]
  rintro y ⟨x,⟨hx,hn⟩,rfl⟩
  exact ⟨x,⟨hx,fun h=>hn ⟨x,h,rfl⟩⟩,rfl⟩

end NativeDescent
