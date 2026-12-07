import Mathlib

namespace ProofComparison

section Products
variable {K B H : Type*} [Group K] [Group B] [Group H]

def twist (a : B → K →* K) (c : B → B → K)
    (u v : K × B) : K × B := (u.1 * a u.2 v.1 * c u.2 v.2, u.2 * v.2)

def ActLaw (a : B → K →* K) (c : B → B → K) :=
  ∀ x y k, c x y * a (x*y) k = a x (a y k) * c x y

def PairLaw (a : B → K →* K) (c : B → B → K) :=
  ∀ x y z, c x y * c (x*y) z = a x (c y z) * c x (y*z)

theorem normalized_left (a : B → K →* K) (c : B → B → K)
    (ha : ∀ k, a 1 k = k) (hc : ∀ x, c 1 x = 1) (u : K × B) :
    twist a c (1,1) u = u := by
  rcases u with ⟨k,x⟩
  simp [twist,ha,hc]

theorem normalized_right (a : B → K →* K) (c : B → B → K)
    (hc : ∀ x, c x 1 = 1) (u : K × B) :
    twist a c u (1,1) = u := by
  rcases u with ⟨k,x⟩
  simp [twist,hc]

theorem component_projection (a : B → K →* K) (c : B → B → K)
    (u v : K × B) : (twist a c u v).2 = u.2 * v.2 := rfl

theorem coherent_assoc (a : B → K →* K) (c : B → B → K)
    (ha : ActLaw a c) (hc : PairLaw a c) (u v w : K × B) :
    twist a c (twist a c u v) w = twist a c u (twist a c v w) := by
  rcases u with ⟨k,x⟩
  rcases v with ⟨l,y⟩
  rcases w with ⟨m,z⟩
  apply Prod.ext
  · change k * a x l * c x y * a (x*y) m * c (x*y) z =
      k * a x (l * a y m * c y z) * c x (y*z)
    simp only [map_mul]
    calc
      _ = k * a x l * (c x y * a (x*y) m) * c (x*y) z := by group
      _ = k * a x l * (a x (a y m) * c x y) * c (x*y) z := by rw [ha]
      _ = k * a x l * a x (a y m) * (c x y * c (x*y) z) := by group
      _ = _ := by rw [hc]; group
  · exact mul_assoc x y z

theorem assoc_forces_pair (a : B → K →* K) (c : B → B → K)
    (h : ∀ u v w, twist a c (twist a c u v) w = twist a c u (twist a c v w)) :
    PairLaw a c := by
  intro x y z
  simpa [twist] using congrArg Prod.fst (h (1,x) (1,y) (1,z))

theorem assoc_forces_act (a : B → K →* K) (c : B → B → K) (h1 : ∀ x, c x 1 = 1)
    (h : ∀ u v w, twist a c (twist a c u v) w = twist a c u (twist a c v w)) :
    ActLaw a c := by
  intro x y k
  simpa [twist,h1] using congrArg Prod.fst (h (1,x) (1,y) (k,1))

theorem exact_associativity (a : B → K →* K) (c : B → B → K)
    (h1 : ∀ x, c x 1 = 1) :
    (∀ u v w, twist a c (twist a c u v) w = twist a c u (twist a c v w))
    ↔ ActLaw a c ∧ PairLaw a c :=
  ⟨fun h => ⟨assoc_forces_act a c h1 h, assoc_forces_pair a c h⟩,
    fun ⟨ha,hc⟩ => coherent_assoc a c ha hc⟩

theorem realizes_twist (a : B → K →* K) (c : B → B → K)
    (r : K →* H) (t : B → H)
    (ht : ∀ x k, t x * r k = r (a x k) * t x)
    (hc : ∀ x y, t x * t y = r (c x y) * t (x*y)) (u v : K × B) :
    r (twist a c u v).1 * t (twist a c u v).2 =
      (r u.1 * t u.2) * (r v.1 * t v.2) := by
  rcases u with ⟨k,x⟩
  rcases v with ⟨l,y⟩
  simp only [twist, map_mul]
  calc
    _ = r k * r (a x l) * (r (c x y) * t (x*y)) := by group
    _ = r k * r (a x l) * (t x * t y) := by rw [← hc]
    _ = r k * (r (a x l) * t x) * t y := by group
    _ = _ := by rw [← ht]; group

theorem representation_forces_pair (a : B → K →* K) (c : B → B → K)
    (r : K →* H) (t : B → H)
    (ht : ∀ x k, t x * r k = r (a x k) * t x)
    (hc : ∀ x y, t x * t y = r (c x y) * t (x*y)) (x y z : B) :
    r (c x y * c (x*y) z) = r (a x (c y z) * c x (y*z)) := by
  apply mul_right_cancel (b := t (x*(y*z)))
  rw [map_mul, map_mul, ← mul_assoc x y z, mul_assoc, ← hc, ← mul_assoc, ← hc,
    mul_assoc x y z, mul_assoc (r (a x (c y z))), ← hc, ← mul_assoc, ← ht, mul_assoc, hc y z]
  group

theorem representation_forces_action (a : B → K →* K) (c : B → B → K)
    (r : K →* H) (t : B → H)
    (ht : ∀ x k, t x * r k = r (a x k) * t x)
    (hc : ∀ x y, t x * t y = r (c x y) * t (x*y)) (x y : B) (k : K) :
    r (c x y * a (x*y) k) = r (a x (a y k) * c x y) := by
  apply mul_right_cancel (b := t (x*y))
  rw [map_mul, map_mul]
  calc
    _ = r (c x y) * (r (a (x*y) k) * t (x*y)) := by group
    _ = r (c x y) * (t (x*y) * r k) := by rw [ht]
    _ = (t x * t y) * r k := by rw [hc]; group
    _ = t x * (r (a y k) * t y) := by rw [← ht]; group
    _ = r (a x (a y k)) * (t x * t y) := by rw [← mul_assoc, ht]; group
    _ = _ := by rw [hc]; group

omit [Group B] in
theorem rep_conjugates_kernel (a : B → K →* K) (r : K →* H) (t : B → H)
    (ht : ∀ x k, t x * r k = r (a x k) * t x) (x : B) (k : K) :
    r (a x k) = 1 ↔ r k = 1 := by
  constructor
  · intro h
    have q := ht x k
    rw [h,one_mul] at q
    exact mul_left_cancel (q.trans (mul_one _).symm)
  · intro h
    have q := ht x k
    rw [h,mul_one] at q
    exact mul_right_cancel (q.symm.trans (one_mul _).symm)

theorem equality_marks_as_differences (r : K →* H) (u v : K) :
    r u = r v ↔ r (u⁻¹*v) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one]

end Products

section Quotients
variable {K B : Type*} [Group K] [Group B]

structure Good (a : B → K →* K) (c : B → B → K) (R : Con K) : Prop where
  stable : ∀ x k l, R (a x k) (a x l) ↔ R k l
  act : ∀ x y k, R (c x y * a (x*y) k) (a x (a y k) * c x y)
  pair : ∀ x y z, R (c x y * c (x*y) z) (a x (c y z) * c x (y*z))

def leastC (a : B → K →* K) (c : B → B → K) : Con K where
  r := fun k l => ∀ R : Con K, Good a c R → R k l
  iseqv := ⟨fun k R _ => R.refl k, fun h R g => R.symm (h R g),
    fun h j R g => R.trans (h R g) (j R g)⟩
  mul' := fun h j R g => R.mul (h R g) (j R g)

theorem leastC_good (a : B → K →* K) (c : B → B → K) :
    Good a c (leastC a c) where
  stable x k l := ⟨fun h R g => (g.stable x k l).mp (h R g),
    fun h R g => (g.stable x k l).mpr (h R g)⟩
  act x y k _R g := g.act x y k
  pair x y z _R g := g.pair x y z

theorem leastC_universal (a : B → K →* K) (c : B → B → K) (R : Con K)
    (h : Good a c R) : leastC a c ≤ R := fun _ _ hkl => hkl R h

def qa (a : B → K →* K) (c : B → B → K) (x : B) :
    (leastC a c).Quotient →* (leastC a c).Quotient :=
  (leastC a c).lift ((leastC a c).mk'.comp (a x)) (by
    intro k l h
    exact (leastC a c).eq.mpr (((leastC_good a c).stable x k l).mpr h))

def qc (a : B → K →* K) (c : B → B → K) (x y : B) :
    (leastC a c).Quotient := (leastC a c).mk' (c x y)

theorem qa_mk (a : B → K →* K) (c : B → B → K) (x : B) (k : K) :
    qa a c x ((leastC a c).mk' k) = (leastC a c).mk' (a x k) := rfl

theorem reflected_action (a : B → K →* K) (c : B → B → K) :
    ActLaw (qa a c) (qc a c) := by
  intro x y k
  obtain ⟨l,rfl⟩ := Con.mk'_surjective (c := leastC a c) k
  simp only [qa_mk,qc,← map_mul]
  exact (leastC a c).eq.mpr ((leastC_good a c).act x y l)

theorem reflected_pairs (a : B → K →* K) (c : B → B → K) :
    PairLaw (qa a c) (qc a c) := by
  intro x y z
  simp only [qc,qa_mk,← map_mul]
  exact (leastC a c).eq.mpr ((leastC_good a c).pair x y z)

theorem reflected_associativity (a : B → K →* K) (c : B → B → K)
    (u v w : (leastC a c).Quotient × B) :
    twist (qa a c) (qc a c) (twist (qa a c) (qc a c) u v) w =
    twist (qa a c) (qc a c) u (twist (qa a c) (qc a c) v w) :=
  coherent_assoc _ _ (reflected_action a c) (reflected_pairs a c) u v w

theorem realized_kernel_good {H : Type*} [Group H] (a : B → K →* K) (c : B → B → K)
    (r : K →* H) (t : B → H)
    (ht : ∀ x k, t x * r k = r (a x k) * t x)
    (hc : ∀ x y, t x * t y = r (c x y) * t (x*y)) :
    Good a c (Con.ker r) where
  stable x k l := by
    change r (a x k) = r (a x l) ↔ r k = r l
    constructor
    · intro h
      apply mul_left_cancel (a := t x)
      rw [ht, ht, h]
    · intro h
      apply mul_right_cancel (b := t x)
      rw [← ht, ← ht, h]
  act x y k := representation_forces_action a c r t ht hc x y k
  pair x y z := representation_forces_pair a c r t ht hc x y z

theorem literal_quotient_exact (a : B → K →* K) (c : B → B → K) (k l : K) :
    (leastC a c).mk' k = (leastC a c).mk' l ↔
      ∀ R : Con K, Good a c R → R k l := (leastC a c).eq

end Quotients

section Reflection
variable {X : Type*} (admiss : (X → X → Prop) → Prop)

def forced (x y : X) : Prop := ∀ R, admiss R → R x y

theorem forced_least {R : X → X → Prop} (h : admiss R) {x y : X}
    (hxy : forced admiss x y) : R x y := hxy R h

theorem forced_refl (hr : ∀ R, admiss R → ∀ x, R x x) (x : X) :
    forced admiss x x := fun R h => hr R h x

theorem forced_symm (hr : ∀ R, admiss R → ∀ x y, R x y → R y x) {x y : X}
    (hxy : forced admiss x y) : forced admiss y x :=
  fun R h => hr R h x y (hxy R h)

theorem forced_trans (hr : ∀ R, admiss R → ∀ x y z, R x y → R y z → R x z)
    {x y z : X} (hxy : forced admiss x y) (hyz : forced admiss y z) :
    forced admiss x z := fun R h => hr R h x y z (hxy R h) (hyz R h)

theorem forced_operations {Y : Type*} (op : Y → X → X)
    (hop : ∀ R, admiss R → ∀ i x y, R x y → R (op i x) (op i y))
    (i : Y) {x y : X} (hxy : forced admiss x y) :
    forced admiss (op i x) (op i y) := fun R h => hop R h i x y (hxy R h)

theorem forced_seed {x y : X} (hseed : ∀ R, admiss R → R x y) :
    forced admiss x y := hseed

theorem forced_mark_obstruction {x y : X} (hxy : forced admiss x y) :
    ¬ ∃ R, admiss R ∧ ¬ R x y := by
  rintro ⟨R,hr,hn⟩
  exact hn (hxy R hr)

end Reflection

section Costs
variable {A I : Type*} (detect : I → A → Prop)

def covers (M : Set A) (ports : List I) : Prop :=
  ∀ a ∈ M, ∃ i ∈ ports, detect i a

theorem covers_union (M N : Set A) (ports : List I) :
    covers detect (M ∪ N) ports ↔ covers detect M ports ∧ covers detect N ports := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h,k⟩ a (ha|ha)
    · exact h a ha
    · exact k a ha

theorem covers_append (M : Set A) (xs ys : List I)
    (h : covers detect M xs) : covers detect M (xs++ys) := by
  intro a ha
  obtain ⟨i,hi,hd⟩ := h a ha
  exact ⟨i,List.mem_append_left _ hi,hd⟩

def charge (w : I → Nat) (s : List I) := (s.map w).sum

theorem charge_append (w : I → Nat) (xs ys : List I) :
    charge w (xs++ys) = charge w xs + charge w ys := by simp [charge]

theorem cyclic_refinement_cost (o b s : Nat) (h : b ≤ s) :
    o*b ≤ o*s := Nat.mul_le_mul_left o h

theorem two_cyclic_parts (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a+b ≤ a*b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith

theorem cyclic_parts_bound (q : List Nat) (h : ∀ a ∈ q, 2 ≤ a) :
    q.sum ≤ q.prod := by
  induction q with
  | nil => simp
  | cons x q ih =>
    have hx : 2 ≤ x := h x (by simp)
    have ht : ∀ a ∈ q, 2 ≤ a := fun a ha => h a (by simp [ha])
    cases q with
    | nil => simp
    | cons y r =>
      have hm : 2 ≤ (y::r).sum := by
        have hy := ht y (by simp)
        simp only [List.sum_cons]
        omega
      simpa only [List.sum_cons, List.prod_cons] using
        (two_cyclic_parts x (y::r).sum hx hm).trans
          (Nat.mul_le_mul_left x (ih ht))

theorem quadratic_rank_charge (p k : Nat) : p * p^k = p^(k+1) := by
  rw [pow_succ, Nat.mul_comm]

end Costs

section Gauge
variable {K B : Type*} [Group K] [Group B]

def gaugeAct (a : B → K →* K) (h : B → K) (x : B) (k : K) :=
  h x * a x k * (h x)⁻¹

def gaugePair (a : B → K →* K) (c : B → B → K) (h : B → K) (x y : B) :=
  h x * a x (h y) * c x y * (h (x*y))⁻¹

omit [Group B] in
theorem gaugeAct_mul (a : B → K →* K) (h : B → K) (x : B) (k l : K) :
    gaugeAct a h x (k*l) = gaugeAct a h x k * gaugeAct a h x l := by
  simp only [gaugeAct,map_mul]
  group

theorem gauge_recoordinates (a : B → K →* K) (c : B → B → K) (h : B → K)
    (k l : K) (x y : B) :
    (k * gaugeAct a h x l * gaugePair a c h x y) * h (x*y) =
      (k*h x) * a x (l*h y) * c x y := by
  simp only [gaugeAct,gaugePair,map_mul]
  group

omit [Group K] [Group B] in
theorem normal_form_unique (k l : K) (x y : B) :
    (k,x) = (l,y) ↔ k=l ∧ x=y := by simp

omit [Group B] in
theorem mark_gauge_preserved (h : B → K) (x : B) (k l : K) :
    k*h x = l*h x ↔ k=l := mul_left_inj _

end Gauge

section NativeKernel
variable {K H : Type*}

def orbitUndetected (U : Set K) (conj : H → K → K) (k : K) :=
  ∀ g, conj g k ∈ U

theorem orbit_detected_iff (U : Set K) (conj : H → K → K) (k : K) :
    ¬orbitUndetected U conj k ↔ ∃ g, conj g k ∉ U := by
  classical
  simp only [orbitUndetected,not_forall]

theorem orbit_mono (U V : Set K) (h : U ⊆ V) (conj : H → K → K) {k : K}
    (hk : orbitUndetected U conj k) : orbitUndetected V conj k :=
  fun g => h (hk g)

theorem core_identity_test [One H] (U : Set K) (conj : H → K → K) (h : conj 1 = id)
    {k : K} (hk : orbitUndetected U conj k) : k ∈ U := by simpa [h] using hk 1

theorem core_central [One H] (U : Set K) (k : K) :
    orbitUndetected U (fun (_ : H) x => x) k ↔ k ∈ U :=
  ⟨fun h => h 1, fun h _ => h⟩

theorem orbit_family_kernel (I : Type*) (U : I → Set K) (conj : H → K → K) (k : K) :
    orbitUndetected (⋂ i, U i) conj k ↔ ∀ i, orbitUndetected (U i) conj k := by
  simp only [orbitUndetected,Set.mem_iInter]
  exact forall_comm

end NativeKernel


section Population
variable {I : Type*}

def admissibleCounts (s : Set Nat) (n : Nat) : Prop :=
  ∃ xs : List Nat, (∀ a ∈ xs, a ∈ s) ∧ xs.sum = n

theorem admissible_zero (s : Set Nat) : admissibleCounts s 0 :=
  ⟨[], by simp, rfl⟩

theorem admissible_single (s : Set Nat) (n : Nat) (h : n ∈ s) :
    admissibleCounts s n := ⟨[n],by simpa,by simp⟩

theorem admissible_add (s : Set Nat) {m n : Nat}
    (hm : admissibleCounts s m) (hn : admissibleCounts s n) : admissibleCounts s (m+n) := by
  obtain ⟨xs,hx,rfl⟩ := hm
  obtain ⟨ys,hy,rfl⟩ := hn
  refine ⟨xs++ys, ?_, by simp⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hx a h
  · exact hy a h

theorem admissible_scale (s : Set Nat) {m : Nat} (h : admissibleCounts s m) (q : Nat) :
    admissibleCounts s (q*m) := by
  induction q with
  | zero => simpa using admissible_zero s
  | succ q ih => simpa [Nat.succ_mul] using admissible_add s ih h

theorem every_admissible_divisible (s : Set Nat) (g n : Nat) (h : ∀ k ∈ s, g ∣ k)
    (hn : admissibleCounts s n) : g ∣ n := by
  obtain ⟨xs,hx,rfl⟩ := hn
  induction xs with
  | nil => simp
  | cons v xs ih =>
    apply dvd_add (h v (hx v (by simp)))
    exact ih (fun a ha => hx a (by simp [ha]))

theorem principal_population (s : Set Nat) (g n : Nat) (hg : g ∈ s)
    (hd : ∀ k ∈ s, g ∣ k) : admissibleCounts s n ↔ g ∣ n := by
  constructor
  · exact every_admissible_divisible s g n hd
  · rintro ⟨q,hq⟩
    rw [hq,Nat.mul_comm]
    exact admissible_scale s (admissible_single s g hg) q

def reaches (represented : I → Nat) (target : I → Nat) : Prop :=
  ∀ i, target i ≤ represented i

theorem exact_population_iff (represented target : I → Nat) :
    represented = target ↔ reaches represented target ∧ reaches target represented := by
  constructor
  · rintro rfl
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  · rintro ⟨h,k⟩
    exact funext (fun i => Nat.le_antisymm (k i) (h i))

theorem one_constant_profile (target : I → Nat) (n : Nat) :
    reaches (fun _ => n) target ↔ ∀ i, target i ≤ n := Iff.rfl

end Population
end ProofComparison
