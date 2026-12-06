import Mathlib
open scoped BigOperators
noncomputable section
namespace CoupledRepresentation

section Sieve

variable {J X : Type*} [Fintype J] [Nonempty J]
variable {K V : J → Type*}
variable [∀ j, Field (K j)] [∀ j, AddCommGroup (V j)]
variable [∀ j, Module (K j) (V j)] [∀ j, FiniteDimensional (K j) (V j)]

def room (S : ∀ j, Submodule (K j) (V j)) : ℕ :=
  ∑ j, (Module.finrank (K j) (V j) - Module.finrank (K j) (S j))

def Good (u : ∀ j, X → V j) (S : ∀ j, Submodule (K j) (V j)) (x : X) : Prop :=
  ∀ j, u j x ∉ S j

def Fits (S : ∀ j, Submodule (K j) (V j))
    (f : ∀ j, V j →ₗ[K j] K j) : Prop :=
  ∀ j, S j ≤ (f j).ker

def Passes (u : ∀ j, X → V j) (f : ∀ j, V j →ₗ[K j] K j)
    (x : X) : Prop :=
  ∀ j, f j (u j x) ≠ 0

def grow (S : ∀ j, Submodule (K j) (V j)) (j : J) (v : V j) :
    ∀ i, Submodule (K i) (V i) := by
  classical
  exact Function.update S j (S j ⊔ Submodule.span (K j) {v})

omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem grow_self (S : ∀ j, Submodule (K j) (V j)) (j : J) (v : V j) :
    grow S j v j = S j ⊔ Submodule.span (K j) {v} := by
  classical
  exact Function.update_self _ _ _

omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem grow_other (S : ∀ j, Submodule (K j) (V j)) (j i : J) (v : V j)
    (hne : i ≠ j) : grow S j v i = S i := by
  classical
  exact Function.update_of_ne hne _ _

omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem passes_good (u : ∀ j, X → V j) (S : ∀ j, Submodule (K j) (V j))
    (f : ∀ j, V j →ₗ[K j] K j) (x : X)
    (hf : Fits S f) (hp : Passes u f x) :
    Good u S x := by
  intro j hj
  exact hp j (LinearMap.mem_ker.mp (hf j hj))

omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem grow_fits_of_failed (S : ∀ j, Submodule (K j) (V j))
    (f : ∀ j, V j →ₗ[K j] K j) (j : J) (v : V j)
    (hf : Fits S f) (hz : f j v = 0) :
    Fits (grow S j v) f := by
  intro i
  by_cases hi : i = j
  · subst i
    rw [grow_self]
    exact sup_le (hf j) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (LinearMap.mem_ker.mpr hz))
  · rw [grow_other S j i v hi]
    exact hf i

omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem grow_proper (S : ∀ j, Submodule (K j) (V j))
    (j : J) (v : V j) (hn : v ∉ S j) :
    S j < grow S j v j := by
  rw [grow_self]
  apply lt_of_le_not_ge le_sup_left
  intro h
  exact hn (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

omit [Nonempty J] in
theorem grow_room_lt (S : ∀ j, Submodule (K j) (V j))
    (j : J) (v : V j) (hn : v ∉ S j) :
    room (grow S j v) < room S := by
  classical
  unfold room
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i = j
    · subst i
      have hlt := Submodule.finrank_lt_finrank_of_lt (grow_proper S j v hn)
      omega
    · rw [grow_other S j i v hi]
  · refine ⟨j,Finset.mem_univ j,?_⟩
    have hlt := Submodule.finrank_lt_finrank_of_lt (grow_proper S j v hn)
    have hle := Submodule.finrank_le (grow S j v j)
    omega

theorem good_room_pos (u : ∀ j, X → V j) (S : ∀ j, Submodule (K j) (V j))
    (x : X) (hg : Good u S x) :
    0 < room S := by
  classical
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have htop : S j ≠ ⊤ := by
    intro he
    exact hg j (he ▸ Submodule.mem_top)
  have hlt := Submodule.finrank_lt htop
  have hpos : 0 < Module.finrank (K j) (V j) - Module.finrank (K j) (S j) := by
    omega
  unfold room
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i =>
    Module.finrank (K i) (V i) - Module.finrank (K i) (S i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j))

def Preserves {Cost : Type*} [LE Cost] (u : ∀ j, X → V j)
    (S : ∀ j, Submodule (K j) (V j))
    (c : X → Cost) (C R : Finset X) : Prop :=
  ∀ f : ∀ j, V j →ₗ[K j] K j, Fits S f →
    ∀ x ∈ C, Passes u f x → ∃ r ∈ R, Passes u f r ∧ c r ≤ c x

-- The independent-field sieve uses actual kernels and source records; no
-- common coefficient field (or chosen exterior test) occurs in the proof.
theorem mixed_field_sieve {Cost : Type*} [LinearOrder Cost]
    (u : ∀ j, X → V j) (c : X → Cost) :
    ∀ (n : ℕ) (S : ∀ j, Submodule (K j) (V j)) (C : Finset X),
    room S ≤ n → ∃ R : Finset X, R ⊆ C ∧
      R.card ≤ (Fintype.card J + 1)^n ∧ Preserves u S c C R := by
  classical
  intro n
  induction n with
  | zero =>
    intro S C hroom
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro f hf x _ hp
    have hn := good_room_pos u S x (passes_good u S f x hf hp)
    omega
  | succ n ih =>
    intro S C hroom
    let Eligible := C.filter (Good u S)
    by_cases he : Eligible.Nonempty
    · obtain ⟨x0,hx0,hmin⟩ := Finset.exists_min_image Eligible c he
      have hxC : x0 ∈ C := (Finset.mem_filter.mp hx0).1
      have hxG : Good u S x0 := (Finset.mem_filter.mp hx0).2
      have hsub : ∀ j, ∃ R : Finset X, R ⊆ C ∧
          R.card ≤ (Fintype.card J + 1)^n ∧
          Preserves u (grow S j (u j x0)) c C R := by
        intro j
        apply ih (grow S j (u j x0)) C
        have hh := grow_room_lt S j (u j x0) (hxG j)
        omega
      choose branches hbrSub hbrCard hbrPres using hsub
      let R := insert x0 (Finset.univ.biUnion branches)
      refine ⟨R, ?_, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with hEq | hmem
        · simpa [hEq] using hxC
        · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hmem
          exact hbrSub j hj
      · have h1 := Finset.card_insert_le x0 (Finset.univ.biUnion branches)
        have h2 : (Finset.univ.biUnion branches).card ≤
            Fintype.card J * (Fintype.card J + 1)^n := by
          calc
            _ ≤ ∑ j, (branches j).card := Finset.card_biUnion_le
            _ ≤ ∑ _j : J, (Fintype.card J + 1)^n :=
              Finset.sum_le_sum (fun j _ => hbrCard j)
            _ = _ := by simp
        have hlo : 1 ≤ (Fintype.card J + 1)^n := Nat.one_le_pow _ _ (by omega)
        change (insert x0 (Finset.univ.biUnion branches)).card ≤ _
        rw [Nat.pow_succ]
        nlinarith
      · intro f hf x hx hp
        have hgood := passes_good u S f x hf hp
        by_cases hpass0 : Passes u f x0
        · exact ⟨x0,Finset.mem_insert_self _ _,hpass0,
            hmin x (Finset.mem_filter.mpr ⟨hx,hgood⟩)⟩
        · have hfail : ∃ j, f j (u j x0) = 0 := by
            unfold Passes at hpass0
            push_neg at hpass0
            exact hpass0
          obtain ⟨j,hj⟩ := hfail
          obtain ⟨r,hr,hpr,hcost⟩ := hbrPres j f
            (grow_fits_of_failed S f j (u j x0) hf hj) x hx hp
          exact ⟨r,Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hr⟩), hpr,hcost⟩
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      intro f hf x hx hp
      exact False.elim (he ⟨x,Finset.mem_filter.mpr
        ⟨hx,passes_good u S f x hf hp⟩⟩)

end Sieve

section Boundary

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- Exact two-sided span and independence from actual boundary intersection.
theorem boundary_complement_forward
    (A B U W : Submodule K V)
    (hU : U ≤ A) (hW : W ≤ B)
    (hspan : U ⊔ W = A ⊔ B) (hdis : Disjoint U W) :
    U ⊔ (A ⊓ B) = A ∧ W ⊔ (A ⊓ B) = B ∧
    ((U ⊓ (A ⊓ B)) ⊔ (W ⊓ (A ⊓ B)) = A ⊓ B) ∧
    Disjoint (U ⊓ (A ⊓ B)) (W ⊓ (A ⊓ B)) := by
  have coverU : U ⊔ (A ⊓ B) = A := by
    apply le_antisymm (sup_le hU inf_le_left)
    intro x hx
    have hx' : x ∈ U ⊔ W := by rw [hspan]; exact Submodule.mem_sup_left hx
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hx'
    have hwA : w ∈ A := by
      have hsub : x - u ∈ A := A.sub_mem hx (hU hu)
      have eq : x-u=w := by rw [← he]; abel
      simpa [eq] using hsub
    exact Submodule.mem_sup.mpr ⟨u,hu,w,⟨hwA,hW hw⟩,he⟩
  have coverW : W ⊔ (A ⊓ B) = B := by
    apply le_antisymm (sup_le hW inf_le_right)
    intro x hx
    have hx' : x ∈ U ⊔ W := by rw [hspan]; exact Submodule.mem_sup_right hx
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hx'
    have huB : u ∈ B := by
      have hsub : x-w ∈ B := B.sub_mem hx (hW hw)
      have eq : x-w=u := by rw [← he]; abel
      simpa [eq] using hsub
    exact Submodule.mem_sup.mpr ⟨w,hw,u,⟨hU hu,huB⟩,by rw [add_comm,he]⟩
  refine ⟨coverU,coverW,?_,?_⟩
  · apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro x hx
    have hx' : x ∈ U ⊔ W := by
      rw [hspan]; exact Submodule.mem_sup_left hx.1
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hx'
    have huB : u ∈ B := by
      have hsub := B.sub_mem hx.2 (hW hw)
      have eq : x-w=u := by rw [← he]; abel
      simpa [eq] using hsub
    have hwA : w ∈ A := by
      have hsub := A.sub_mem hx.1 (hU hu)
      have eq : x-u=w := by rw [← he]; abel
      simpa [eq] using hsub
    exact Submodule.mem_sup.mpr ⟨u,⟨hu,⟨hU hu,huB⟩⟩,w,⟨hw,⟨hwA,hW hw⟩⟩,he⟩
  · rw [Submodule.disjoint_def] at *
    intro x hx hy
    exact hdis x hx.1 hy.1

theorem boundary_complement_reverse
    (A B U W : Submodule K V)
    (hU : U ≤ A) (hW : W ≤ B)
    (hcoverU : U ⊔ (A ⊓ B) = A) (hcoverW : W ⊔ (A ⊓ B) = B)
    (hspan : (U ⊓ (A ⊓ B)) ⊔ (W ⊓ (A ⊓ B)) = A ⊓ B)
    (hdis : Disjoint (U ⊓ (A ⊓ B)) (W ⊓ (A ⊓ B))) :
    U ⊔ W = A ⊔ B ∧ Disjoint U W := by
  have hI : A ⊓ B ≤ U ⊔ W := by
    rw [← hspan]
    exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
  refine ⟨le_antisymm (sup_le (hU.trans le_sup_left) (hW.trans le_sup_right)) ?_, ?_⟩
  · apply sup_le
    · rw [← hcoverU]
      exact sup_le le_sup_left hI
    · rw [← hcoverW]
      exact sup_le le_sup_right hI
  · rw [Submodule.disjoint_def] at *
    intro x hu hw
    exact hdis x ⟨hu,⟨hU hu,hW hw⟩⟩ ⟨hw,⟨hU hu,hW hw⟩⟩

theorem exact_two_sided_boundary
    (A B U W : Submodule K V) (hU : U ≤ A) (hW : W ≤ B) :
    (U ⊔ W = A ⊔ B ∧ Disjoint U W) ↔
    (U ⊔ (A ⊓ B) = A ∧ W ⊔ (A ⊓ B) = B ∧
    ((U ⊓ (A ⊓ B)) ⊔ (W ⊓ (A ⊓ B)) = A ⊓ B) ∧
    Disjoint (U ⊓ (A ⊓ B)) (W ⊓ (A ⊓ B))) :=
  ⟨fun h => boundary_complement_forward A B U W hU hW h.1 h.2,
    fun h => boundary_complement_reverse A B U W hU hW h.1 h.2.1 h.2.2.1 h.2.2.2⟩

theorem child_intersection
    (A B D U W : Submodule K V) (hU : U ≤ A) (hW : W ≤ B) :
    U ⊓ W = (U ⊓ (A ⊓ (B ⊔ D))) ⊓ (W ⊓ (B ⊓ (A ⊔ D))) := by
  apply le_antisymm
  · intro x hx
    exact ⟨⟨hx.1,⟨hU hx.1,Submodule.mem_sup_left (hW hx.2)⟩⟩,
      ⟨hx.2,⟨hW hx.2,Submodule.mem_sup_left (hU hx.1)⟩⟩⟩
  · intro x hx
    exact ⟨hx.1.1,hx.2.1⟩

theorem child_independent_iff
    (A B D U W : Submodule K V) (hU : U ≤ A) (hW : W ≤ B) :
    Disjoint U W ↔
    Disjoint (U ⊓ (A ⊓ (B ⊔ D))) (W ⊓ (B ⊓ (A ⊔ D))) := by
  rw [disjoint_iff,disjoint_iff,child_intersection A B D U W hU hW]

theorem parent_boundary
    (A B D U W : Submodule K V) (hU : U ≤ A) (hW : W ≤ B) :
    (U ⊔ W) ⊓ ((A ⊔ B) ⊓ D) =
      ((U ⊓ (A ⊓ (B ⊔ D))) ⊔ (W ⊓ (B ⊓ (A ⊔ D)))) ⊓ ((A ⊔ B) ⊓ D) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hx.1
    have huB : u ∈ B ⊔ D := by
      have hs : x-w ∈ B ⊔ D :=
        (B ⊔ D).sub_mem (Submodule.mem_sup_right hx.2.2)
          (Submodule.mem_sup_left (hW hw))
      have eq : x-w=u := by rw [← he]; abel
      simpa [eq] using hs
    have hwA : w ∈ A ⊔ D := by
      have hs : x-u ∈ A ⊔ D :=
        (A ⊔ D).sub_mem (Submodule.mem_sup_right hx.2.2)
          (Submodule.mem_sup_left (hU hu))
      have eq : x-u=w := by rw [← he]; abel
      simpa [eq] using hs
    exact ⟨Submodule.mem_sup.mpr ⟨u,⟨hu,⟨hU hu,huB⟩⟩,
      w,⟨hw,⟨hW hw,hwA⟩⟩,he⟩,hx.2⟩
  · intro x hx
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hx.1
    exact ⟨Submodule.mem_sup.mpr ⟨u,hu.1,w,hw.1,he⟩,hx.2⟩

variable [FiniteDimensional K V]

theorem covered_rank
    (A I U : Submodule K V) (hcover : U ⊔ I = A) :
    Module.finrank K U + Module.finrank K I =
      Module.finrank K A + Module.finrank K (U ⊓ I : Submodule K V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U I
  rw [hcover] at h
  omega

theorem independent_parent_rank
    (A B D U W : Submodule K V)
    (hcoverU : U ⊔ (A ⊓ (B ⊔ D)) = A)
    (hcoverW : W ⊔ (B ⊓ (A ⊔ D)) = B)
    (hdis : Disjoint U W) :
    Module.finrank K (U ⊔ W : Submodule K V) +
      Module.finrank K (A ⊓ (B ⊔ D) : Submodule K V) +
      Module.finrank K (B ⊓ (A ⊔ D) : Submodule K V) =
    Module.finrank K A + Module.finrank K B +
      Module.finrank K (U ⊓ (A ⊓ (B ⊔ D)) : Submodule K V) +
      Module.finrank K (W ⊓ (B ⊓ (A ⊔ D)) : Submodule K V) := by
  have hu := covered_rank A (A ⊓ (B ⊔ D)) U hcoverU
  have hw := covered_rank B (B ⊓ (A ⊔ D)) W hcoverW
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hd := (disjoint_iff.mp hdis)
  rw [hd,finrank_bot] at hh
  omega

theorem coverage_by_rank
    (A I U : Submodule K V) (hU : U ≤ A) (hI : I ≤ A) :
    U ⊔ I = A ↔ Module.finrank K U + Module.finrank K I =
      Module.finrank K A + Module.finrank K (U ⊓ I : Submodule K V) := by
  constructor
  · exact covered_rank A I U
  · intro h
    have hr := Submodule.finrank_sup_add_finrank_inf_eq U I
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hI)
    omega

end Boundary

section Spectral

variable {P H : Type*} [Fintype P] [Fintype H]

def transRead (Z : P → H → ℝ) (u : P → ℝ) : H → ℝ :=
  fun h => ∑ p, u p * Z p h

-- A centered incidence Gram certificate controls actual squared row transforms.
theorem gram_centered_energy [DecidableEq P] (Z : P → H → ℝ) (u : P → ℝ) (l a : ℝ)
    (hs : ∑ p, u p = 0)
    (hg : ∀ p p', ∑ h, Z p h * Z p' h =
      l * (if p = p' then 1 else 0) + a) :
    ∑ h, (transRead Z u h)^2 = l * ∑ p, (u p)^2 := by
  classical
  have hinner : ∀ p, ∑ p', u p' * (∑ h, Z p h * Z p' h) = l * u p := by
    intro p
    simp only [hg,mul_add,Finset.sum_add_distrib]
    have h1 : ∑ p', u p' * (l * (if p = p' then 1 else 0)) = l * u p := by
      calc
        _ = ∑ p', if p = p' then l * u p' else 0 := by
          apply Finset.sum_congr rfl
          intro p' _
          split <;> ring
        _ = _ := by simp
    rw [h1,← Finset.sum_mul,hs,zero_mul,add_zero]
  calc
    ∑ h, (transRead Z u h)^2 =
        ∑ h, ∑ p, ∑ p', u p * (u p' * (Z p h * Z p' h)) := by
      apply Finset.sum_congr rfl
      intro h _
      unfold transRead
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p' _
      ring
    _ = ∑ p, ∑ h, ∑ p', u p * (u p' * (Z p h * Z p' h)) := Finset.sum_comm
    _ = ∑ p, ∑ p', ∑ h, u p * (u p' * (Z p h * Z p' h)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ p, u p * (∑ p', u p' * (∑ h, Z p h * Z p' h)) := by
      simp only [Finset.mul_sum]
    _ = l * ∑ p, u p ^ 2 := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [hinner]
      ring

def centered {A : Type*} [Fintype A] (u : A → ℝ) : A → ℝ :=
  fun i => u i - (∑ a, u a) / (Fintype.card A : ℝ)

theorem centered_sum {A : Type*} [Fintype A] [Nonempty A] (u : A → ℝ) :
    ∑ i, centered u i = 0 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold centered
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem centered_binary_energy {A : Type*} [Fintype A] [Nonempty A]
    (u : A → ℝ) (hu : ∀ i, (u i)^2 = u i) :
    ∑ i, (centered u i)^2 ≤ ∑ i, u i := by
  let c : ℝ := (Fintype.card A : ℝ)
  let s : ℝ := ∑ i, u i
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have he : ∑ i, (centered u i)^2 = s - s^2/c := by
    unfold centered
    change ∑ i, (u i - s / c)^2 = s - s^2/c
    calc
      _ = ∑ i, ((u i)^2 - (2*(s/c))*u i + (s/c)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (u i)^2 - ∑ i, (2*(s/c))*u i + ∑ _i : A, (s/c)^2 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      _ = s - s^2/c := by
        simp only [hu,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change s - (2*(s/c))*s + c*(s/c)^2 = s-s^2/c
        field_simp
        ring
  rw [he]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hc.le)

omit [Fintype H] in
theorem trans_center (Z : P → H → ℝ) (u : P → ℝ) (d : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d) (h : H) :
    transRead Z (centered u) h = transRead Z u h -
      ((∑ p, u p) / (Fintype.card P : ℝ)) * d := by
  unfold transRead centered
  simp [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hcol]

theorem trans_sum (Z : P → H → ℝ) (u : P → ℝ) (d : ℝ)
    (hrow : ∀ p, ∑ h, Z p h = d) :
    ∑ h, transRead Z u h = d * ∑ p, u p := by
  unfold transRead
  rw [Finset.sum_comm]
  calc
    _ = ∑ p, u p * (∑ h, Z p h) := by simp only [Finset.mul_sum]
    _ = d * ∑ p, u p := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [hrow,mul_comm]

end Spectral

section Rectangle

variable {P H : Type*} [Fintype P] [Fintype H] [Nonempty P] [Nonempty H]

omit [Nonempty H] in
theorem centered_rectangle_pairing
    (Z : P → H → ℝ) (u : P → ℝ) (v : H → ℝ) (d : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d)
    (hrow : ∀ p, ∑ h, Z p h = d)
    (hzero : ∑ h, transRead Z u h * v h = 0) :
    ∑ h, transRead Z (centered u) h * centered v h =
      -(((∑ p, u p) / (Fintype.card P : ℝ)) * d * ∑ h, v h) := by
  have hsum : ∑ h, transRead Z (centered u) h = 0 := by
    rw [trans_sum Z (centered u) d hrow,centered_sum,mul_zero]
  calc
    _ = ∑ h, transRead Z (centered u) h * v h := by
      -- Only the right argument is centered in this expansion.
      change ∑ h, transRead Z (centered u) h *
        (v h - (∑ h', v h') / (Fintype.card H : ℝ)) =
        ∑ h, transRead Z (centered u) h * v h
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,zero_mul,sub_zero]
    _ = ∑ h, (transRead Z u h -
        ((∑ p, u p) / (Fintype.card P : ℝ)) * d) * v h := by
      apply Finset.sum_congr rfl
      intro h _
      rw [trans_center Z u d hcol]
    _ = _ := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hzero,zero_sub]

-- For an actual 0/1 rectangle disjoint from a regular incidence matrix with
-- the asserted Gram identity, this is the squared expander-mixing bound.
theorem spectral_rectangle_bound [DecidableEq P]
    (Z : P → H → ℝ) (u : P → ℝ) (v : H → ℝ) (d l a : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d)
    (hrow : ∀ p, ∑ h, Z p h = d)
    (hg : ∀ p p', ∑ h, Z p h * Z p' h =
      l * (if p = p' then 1 else 0) + a)
    (hl : 0 ≤ l)
    (hu : ∀ i, (u i)^2 = u i) (hv : ∀ i, (v i)^2 = v i)
    (hα : 0 < ∑ p, u p) (hβ : 0 < ∑ h, v h)
    (hz : ∑ h, transRead Z u h * v h = 0) :
    d^2 * (∑ p, u p) * (∑ h, v h) ≤ l * (Fintype.card P : ℝ)^2 := by
  let α : ℝ := ∑ p, u p
  let β : ℝ := ∑ h, v h
  let n : ℝ := (Fintype.card P : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (transRead Z (centered u)) (centered v)
  rw [centered_rectangle_pairing Z u v d hcol hrow hz] at hC
  rw [gram_centered_energy Z (centered u) l a (centered_sum u) hg] at hC
  change (-(α / n * d * β))^2 ≤
    (l * ∑ p, (centered u p)^2) * ∑ h, (centered v h)^2 at hC
  have hA := centered_binary_energy u hu
  have hB := centered_binary_energy v hv
  have hnon : 0 ≤ ∑ h, (centered v h)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod : (l * ∑ p, (centered u p)^2) * ∑ h, (centered v h)^2 ≤
      (l*α)*β := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA hl) hB hnon
      (mul_nonneg hl hα.le)
  have hsq : ((α*d*β)/n)^2 ≤ l*α*β := by
    have hEq : (-(α / n * d * β))^2 = ((α*d*β)/n)^2 := by ring
    rw [hEq] at hC
    exact hC.trans hprod
  rw [div_pow] at hsq
  have hmul := (div_le_iff₀ (sq_pos_of_pos hn)).mp hsq
  have hcancel : (d^2 * α * β) * (α*β) ≤ (l*n^2)*(α*β) := by
    convert hmul using 1 <;> ring
  exact le_of_mul_le_mul_right hcancel (mul_pos hα hβ)

end Rectangle

section Coverage

variable {P H S : Type*} [Fintype S]

-- Every positive slot contributes one actual rectangle, and covering the
-- genuine compatibility relation incurs its count, even with overlaps.
theorem rectangle_cover_card [DecidableEq P] [DecidableEq H]
    (C : Finset (P × H)) (L : S → Finset P) (R : S → Finset H)
    (hcover : ∀ p ∈ C, ∃ s, p.1 ∈ L s ∧ p.2 ∈ R s)
    (B : ℕ) (hB : ∀ s, (L s).card * (R s).card ≤ B) :
    C.card ≤ Fintype.card S * B := by
  classical
  have sub : C ⊆ Finset.univ.biUnion (fun s => (L s).product (R s)) := by
    intro p hp
    obtain ⟨s,hl,hr⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,Finset.mem_product.mpr ⟨hl,hr⟩⟩
  calc
    C.card ≤ (Finset.univ.biUnion (fun s => (L s).product (R s))).card :=
      Finset.card_le_card sub
    _ ≤ ∑ s, ((L s).product (R s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : S, B := by
      apply Finset.sum_le_sum
      intro s _
      have hc := Finset.card_product (L s) (R s)
      change ((L s).product (R s)).card = (L s).card * (R s).card at hc
      rw [hc]
      exact hB s
    _ = _ := by simp

-- The observed row quotient cardinal lower bound separates distinct genuine
-- compatibility profiles, independently of any latent pairing.
theorem row_image_width {X Y B : Type*} [Fintype X] [Fintype B]
    (C : X → Y → Prop) (code : X → B) (decode : B → Y → Prop)
    (hex : ∀ x y, C x y ↔ decode (code x) y)
    (hsep : ∀ x x', x ≠ x' → ∃ y, ¬ (C x y ↔ C x' y)) :
    Fintype.card X ≤ Fintype.card B := by
  apply Fintype.card_le_of_injective code
  intro x x' he
  by_contra hne
  obtain ⟨y,hy⟩ := hsep x x' hne
  exact hy ((hex x y).trans (he ▸ (hex x' y).symm))

end Coverage

section ActualPositiveCover

variable {P H S : Type*} [Fintype P] [Fintype H] [Fintype S]
variable [DecidableEq P] [DecidableEq H] [Nonempty P] [Nonempty H]

def indicator {A : Type*} [DecidableEq A] (s : Finset A) (i : A) : ℝ :=
  if i ∈ s then 1 else 0

theorem indicator_binary {A : Type*} [DecidableEq A] (s : Finset A) :
    ∀ i, (indicator s i)^2 = indicator s i := by
  intro i
  by_cases hi : i ∈ s <;> simp [indicator,hi]

theorem indicator_sum {A : Type*} [Fintype A] [DecidableEq A] (s : Finset A) :
    ∑ i, indicator s i = (s.card : ℝ) := by
  classical
  unfold indicator
  rw [← Finset.sum_filter]
  simp

omit [Nonempty P] [Nonempty H] in
theorem incidence_rectangle_zero (Z : P → H → ℝ) (A : Finset P) (B : Finset H)
    (hz : ∀ p ∈ A, ∀ h ∈ B, Z p h = 0) :
    ∑ h, transRead Z (indicator A) h * indicator B h = 0 := by
  apply Finset.sum_eq_zero
  intro h _
  by_cases hh : h ∈ B
  · have hsum : transRead Z (indicator A) h = 0 := by
      unfold transRead
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : p ∈ A
      · rw [hz p hp h hh,mul_zero]
      · simp [indicator,hp]
    rw [hsum,zero_mul]
  · simp [indicator,hh]

theorem actual_rectangle_area_bound
    (Z : P → H → ℝ) (A : Finset P) (B : Finset H) (d l a : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d) (hrow : ∀ p, ∑ h, Z p h = d)
    (hg : ∀ p p', ∑ h, Z p h * Z p' h =
      l * (if p = p' then 1 else 0) + a)
    (hl : 0 ≤ l) (hz : ∀ p ∈ A, ∀ h ∈ B, Z p h = 0) :
    d^2 * (A.card : ℝ) * (B.card : ℝ) ≤ l * (Fintype.card P : ℝ)^2 := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · have h1 : 0 < ∑ p, indicator A p := by
        rw [indicator_sum]
        exact_mod_cast Finset.card_pos.mpr ha
      have h2 : 0 < ∑ h, indicator B h := by
        rw [indicator_sum]
        exact_mod_cast Finset.card_pos.mpr hb
      have hh := spectral_rectangle_bound Z (indicator A) (indicator B)
        d l a hcol hrow hg hl (indicator_binary A) (indicator_binary B)
        h1 h2 (incidence_rectangle_zero Z A B hz)
      simpa only [indicator_sum] using hh
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
      simp [h0,mul_nonneg hl (sq_nonneg _)]
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    simp [h0,mul_nonneg hl (sq_nonneg _)]

-- Each actual positive factor slot has genuine left/right supports. No
-- positivity cancellation can cancel a forbidden incidence. This proves the
-- complete count lower bound from the regular Gram incidence certificate.
theorem spectral_positive_cover_bound
    (Z : P → H → ℝ) (C : Finset (P × H))
    (L : S → Finset P) (R : S → Finset H) (d l a : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d) (hrow : ∀ p, ∑ h, Z p h = d)
    (hg : ∀ p p', ∑ h, Z p h * Z p' h =
      l * (if p = p' then 1 else 0) + a)
    (hl : 0 ≤ l)
    (hcover : ∀ p ∈ C, ∃ s, p.1 ∈ L s ∧ p.2 ∈ R s)
    (hslots : ∀ s p, p ∈ L s → ∀ h, h ∈ R s → Z p h = 0) :
    d^2 * (C.card : ℝ) ≤ (Fintype.card S : ℝ) * l * (Fintype.card P : ℝ)^2 := by
  classical
  have sub : C ⊆ Finset.univ.biUnion (fun s => (L s).product (R s)) := by
    intro p hp
    obtain ⟨s,ha,hb⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have hnat : C.card ≤ ∑ s, ((L s).product (R s)).card :=
    (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have hr : (C.card : ℝ) ≤ ∑ s, (((L s).product (R s)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    _ ≤ d^2 * ∑ s, (((L s).product (R s)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = ∑ s, d^2 * (((L s).product (R s)).card : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ _s : S, l * (Fintype.card P : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro s _
      have hc := Finset.card_product (L s) (R s)
      change ((L s).product (R s)).card = (L s).card * (R s).card at hc
      rw [hc,Nat.cast_mul,← mul_assoc]
      exact actual_rectangle_area_bound Z (L s) (R s) d l a hcol hrow hg hl (hslots s)
    _ = _ := by simp [mul_assoc]

end ActualPositiveCover

section JointSelection

-- Generic weighted actual record preservation, at one common completion.
def Rep {X Y : Type*} (C : X → Y → Prop) (c : X → ℚ)
    (A B : Set X) : Prop :=
  B ⊆ A ∧ ∀ x ∈ A, ∀ y, C x y → ∃ x' ∈ B, C x' y ∧ c x' ≤ c x

theorem rep_trans {X Y : Type*} (C : X → Y → Prop) (c : X → ℚ)
    (A B D : Set X) (h1 : Rep C c A B) (h2 : Rep C c B D) :
    Rep C c A D := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  intro x hx y hy
  obtain ⟨x',hx',hy',hc⟩ := h1.2 x hx y hy
  obtain ⟨x'',hx'',hy'',hc'⟩ := h2.2 x' hx' y hy'
  exact ⟨x'',hx'',hy'',hc'.trans hc⟩

-- Replacing the second child must use the already replaced first child's
-- actual record, not two independently selected exterior continuations.
theorem joint_replacement {X₁ X₂ Y : Type*}
    (C : X₁ → X₂ → Y → Prop) (c₁ : X₁ → ℚ) (c₂ : X₂ → ℚ)
    (A₁ B₁ : Set X₁) (A₂ B₂ : Set X₂)
    (h1 : Rep (fun x (e : X₂ × Y) => C x e.1 e.2) c₁ A₁ B₁)
    (h2 : Rep (fun x (e : X₁ × Y) => C e.1 x e.2) c₂ A₂ B₂) :
    Rep (fun (x : X₁ × X₂) y => C x.1 x.2 y)
      (fun x => c₁ x.1 + c₂ x.2)
      (Set.prod A₁ A₂) (Set.prod B₁ B₂) := by
  refine ⟨?_,?_⟩
  · intro p hp
    exact ⟨h1.1 hp.1,h2.1 hp.2⟩
  · intro p hp y hC
    obtain ⟨x,hx,hcx,hcostx⟩ := h1.2 p.1 hp.1 (p.2,y) hC
    obtain ⟨z,hz,hcz,hcostz⟩ := h2.2 p.2 hp.2 (x,y) hcx
    exact ⟨(x,z),⟨hx,hz⟩,hcz,add_le_add hcostx hcostz⟩

theorem rep_reflects_feasible {X Y : Type*} (C : X → Y → Prop) (c : X → ℚ)
    (A B : Set X) (h : Rep C c A B) (y : Y) :
    (∃ x ∈ A, C x y) ↔ ∃ x ∈ B, C x y := by
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨x',hx',hy',_⟩ := h.2 x hx y hy
    exact ⟨x',hx',hy'⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,h.1 hx,hy⟩

theorem rep_reflects_lower {X Y : Type*} (C : X → Y → Prop) (c : X → ℚ)
    (A B : Set X) (h : Rep C c A B) (y : Y) (v : ℚ) :
    (∀ x ∈ A, C x y → v ≤ c x) ↔ ∀ x ∈ B, C x y → v ≤ c x := by
  constructor
  · intro H x hx hy
    exact H x (h.1 hx) hy
  · intro H x hx hy
    obtain ⟨x',hx',hy',hc⟩ := h.2 x hx y hy
    exact (H x' hx' hy').trans hc

theorem rep_returns_original_minimizer {X Y : Type*} (C : X → Y → Prop)
    (c : X → ℚ) (A B : Set X) (h : Rep C c A B) (y : Y)
    (x : X) (hx : x ∈ B) (hc : C x y)
    (hm : ∀ z ∈ B, C z y → c x ≤ c z) :
    x ∈ A ∧ C x y ∧ ∀ z ∈ A, C z y → c x ≤ c z :=
  ⟨h.1 hx,hc,(rep_reflects_lower C c A B h y (c x)).mpr hm⟩

end JointSelection

section ExactSieveBudget

variable {J X : Type*} [Fintype J] [Nonempty J]
variable {K V : J → Type*}
variable [∀ j, Field (K j)] [∀ j, AddCommGroup (V j)]
variable [∀ j, Module (K j) (V j)] [∀ j, FiniteDimensional (K j) (V j)]

def deficit (S : ∀ j, Submodule (K j) (V j)) (i : J) : ℕ :=
  Module.finrank (K i) (V i) - Module.finrank (K i) (S i)

def dec (d : J → ℕ) (j : J) (i : J) : ℕ := by
  classical
  exact if i = j then d i - 1 else d i

omit [Fintype J] [Nonempty J] in
theorem grow_rank_exact (S : ∀ j, Submodule (K j) (V j))
    (j : J) (v : V j) (hn : v ∉ S j) :
    Module.finrank (K j) (grow S j v j) = Module.finrank (K j) (S j) + 1 := by
  have hnon : v ≠ 0 := by
    intro he
    exact hn (he ▸ (S j).zero_mem)
  have hlt := Submodule.finrank_lt_finrank_of_lt (grow_proper S j v hn)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (S j) (Submodule.span (K j) {v})
  rw [finrank_span_singleton hnon,← grow_self S j v] at hs
  omega

omit [Fintype J] [Nonempty J] in
theorem grow_deficit_exact (S : ∀ j, Submodule (K j) (V j))
    (j : J) (v : V j) (hn : v ∉ S j) :
    deficit (grow S j v) = dec (deficit S) j := by
  classical
  funext i
  by_cases hi : i = j
  · subst i
    have hh : dec (deficit S) j j = deficit S j - 1 := by simp [dec]
    rw [hh]
    unfold deficit
    rw [grow_rank_exact S j v hn]
    omega
  · have hh : dec (deficit S) j i = deficit S i := by simp [dec,hi]
    rw [hh]
    unfold deficit
    rw [grow_other S j i v hi]

omit [Fintype J] [Nonempty J] in
theorem good_deficit_positive (u : ∀ j, X → V j)
    (S : ∀ j, Submodule (K j) (V j)) (x : X) (hg : Good u S x) :
    ∀ j, 0 < deficit S j := by
  intro j
  have htop : S j ≠ ⊤ := by
    intro he
    exact hg j (he ▸ Submodule.mem_top)
  have hr := Submodule.finrank_lt htop
  unfold deficit
  omega

-- The exact recurrence of the written proof is expressed as a verified bound
-- on the deficit-vector tree. Any function obeying that recursion gives the
-- corresponding count, without a common field or a uniform dimension merge.
omit [Nonempty J] in
theorem mixed_field_sieve_exact_budget {Cost : Type*} [LinearOrder Cost]
    (u : ∀ j, X → V j) (c : X → Cost) (bound : (J → ℕ) → ℕ)
    (hbound : ∀ d, (∀ j, 0 < d j) →
        1 + ∑ j, bound (dec d j) ≤ bound d) :
    ∀ n (S : ∀ j, Submodule (K j) (V j)) (C : Finset X), room S = n →
      ∃ R : Finset X, R ⊆ C ∧ R.card ≤ bound (deficit S) ∧ Preserves u S c C R := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S C hr
    let Eligible := C.filter (Good u S)
    by_cases he : Eligible.Nonempty
    · obtain ⟨x0,hx0,hmin⟩ := Finset.exists_min_image Eligible c he
      have hxC : x0 ∈ C := (Finset.mem_filter.mp hx0).1
      have hxG : Good u S x0 := (Finset.mem_filter.mp hx0).2
      have hsub : ∀ j, ∃ R : Finset X, R ⊆ C ∧
          R.card ≤ bound (dec (deficit S) j) ∧
          Preserves u (grow S j (u j x0)) c C R := by
        intro j
        have hlt := grow_room_lt S j (u j x0) (hxG j)
        rw [hr] at hlt
        obtain ⟨R,hR1,hR2,hR3⟩ := ih _ hlt (grow S j (u j x0)) C rfl
        rw [grow_deficit_exact S j (u j x0) (hxG j)] at hR2
        exact ⟨R,hR1,hR2,hR3⟩
      choose branches hbrSub hbrCard hbrPres using hsub
      let R := insert x0 (Finset.univ.biUnion branches)
      refine ⟨R, ?_, ?_, ?_⟩
      · intro r hr'
        rcases Finset.mem_insert.mp hr' with hEq | hmem
        · simpa [hEq] using hxC
        · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hmem
          exact hbrSub j hj
      · have h1 := Finset.card_insert_le x0 (Finset.univ.biUnion branches)
        have h2 : (Finset.univ.biUnion branches).card ≤ ∑ j, bound (dec (deficit S) j) :=
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => hbrCard j)))
        have hB := hbound (deficit S) (good_deficit_positive u S x0 hxG)
        change (insert x0 (Finset.univ.biUnion branches)).card ≤ _
        omega
      · intro f hf x hx hp
        have hgood := passes_good u S f x hf hp
        by_cases hpass0 : Passes u f x0
        · exact ⟨x0,Finset.mem_insert_self _ _,hpass0,
            hmin x (Finset.mem_filter.mpr ⟨hx,hgood⟩)⟩
        · have hfail : ∃ j, f j (u j x0) = 0 := by
            unfold Passes at hpass0
            push_neg at hpass0
            exact hpass0
          obtain ⟨j,hj⟩ := hfail
          obtain ⟨r,hr',hpr,hcost⟩ := hbrPres j f
            (grow_fits_of_failed S f j (u j x0) hf hj) x hx hp
          exact ⟨r,Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hr'⟩), hpr,hcost⟩
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      intro f hf x hx hp
      exact False.elim (he ⟨x,Finset.mem_filter.mpr
        ⟨hx,passes_good u S f x hf hp⟩⟩)

-- At the original unconditioned boundary no directions were yet killed.
omit [Fintype J] [Nonempty J] [∀ j, FiniteDimensional (K j) (V j)] in
theorem initial_deficit :
    deficit (K := K) (V := V) (fun _ => ⊥) =
      fun j => Module.finrank (K j) (V j) := by
  funext j
  simp [deficit,finrank_bot]

omit [Nonempty J] in
theorem mixed_field_actual_records {Cost : Type*} [LinearOrder Cost]
    (u : ∀ j, X → V j) (c : X → Cost) (C : Finset X)
    (bound : (J → ℕ) → ℕ)
    (hbound : ∀ d, (∀ j, 0 < d j) →
        1 + ∑ j, bound (dec d j) ≤ bound d) :
    ∃ R : Finset X, R ⊆ C ∧ R.card ≤ bound (fun j => Module.finrank (K j) (V j)) ∧
      ∀ f : ∀ j, V j →ₗ[K j] K j, ∀ x ∈ C, Passes u f x →
        ∃ r ∈ R, Passes u f r ∧ c r ≤ c x := by
  obtain ⟨R,h1,h2,h3⟩ := mixed_field_sieve_exact_budget u c bound hbound
    (room (K := K) (V := V) (fun _ => ⊥)) (fun _ => ⊥) C rfl
  rw [initial_deficit] at h2
  exact ⟨R,h1,h2,fun f => h3 f (fun _ => bot_le)⟩

end ExactSieveBudget

section FactorComparison

def pairDot {K I : Type*} [Field K] [Fintype I] (u v : I → K) : K :=
  ∑ i, u i * v i

theorem common_field_tensor_pair {K I J : Type*}
    [Field K] [Fintype I] [Fintype J]
    (u v : I → K) (x y : J → K) :
    pairDot (fun (p : I × J) => u p.1*x p.2) (fun p => v p.1*y p.2) =
      pairDot u v * pairDot x y := by
  unfold pairDot
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem common_field_tensor_nonzero {K I J : Type*}
    [Field K] [Fintype I] [Fintype J]
    (u v : I → K) (x y : J → K) :
    pairDot (fun (p : I × J) => u p.1*x p.2) (fun p => v p.1*y p.2) ≠ 0 ↔
      pairDot u v ≠ 0 ∧ pairDot x y ≠ 0 := by
  rw [common_field_tensor_pair]
  exact mul_ne_zero_iff

theorem positive_product_slot_iff {S : Type*} [Fintype S] (u v : S → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s) :
    0 < ∑ s, u s * v s ↔ ∃ s, 0 < u s ∧ 0 < v s := by
  constructor
  · intro hp
    obtain ⟨s,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp)
    have hu0 : u s ≠ 0 := by intro h; exact hn (by rw [h,zero_mul])
    have hv0 : v s ≠ 0 := by intro h; exact hn (by rw [h,mul_zero])
    exact ⟨s,lt_of_le_of_ne (hu s) hu0.symm,lt_of_le_of_ne (hv s) hv0.symm⟩
  · rintro ⟨s,hu0,hv0⟩
    exact lt_of_lt_of_le (mul_pos hu0 hv0)
      (Finset.single_le_sum (fun i _ => mul_nonneg (hu i) (hv i)) (Finset.mem_univ s))

-- Actual nonnegative factors need enough slots even if their positive
-- magnitudes are arbitrary. Only their original support is constrained.
theorem positive_factor_gram_width {P H S : Type*}
    [Fintype P] [Fintype H] [Fintype S]
    [DecidableEq P] [DecidableEq H] [Nonempty P] [Nonempty H]
    (Z : P → H → ℝ) (C : Finset (P × H))
    (A : P → S → ℝ) (B : H → S → ℝ) (d l a : ℝ)
    (hcol : ∀ h, ∑ p, Z p h = d) (hrow : ∀ p, ∑ h, Z p h = d)
    (hg : ∀ p p', ∑ h, Z p h * Z p' h =
      l * (if p = p' then 1 else 0) + a)
    (hl : 0 ≤ l) (hA : ∀ p s, 0 ≤ A p s) (hB : ∀ h s, 0 ≤ B h s)
    (hTrue : ∀ ph ∈ C, Z ph.1 ph.2 = 0)
    (hex : ∀ p h, Z p h = 0 ↔ 0 < ∑ s, A p s * B h s) :
    d^2 * (C.card : ℝ) ≤ (Fintype.card S : ℝ) * l * (Fintype.card P : ℝ)^2 := by
  classical
  let L : S → Finset P := fun s => Finset.univ.filter (fun p => 0 < A p s)
  let R : S → Finset H := fun s => Finset.univ.filter (fun h => 0 < B h s)
  apply spectral_positive_cover_bound Z C L R d l a hcol hrow hg hl
  · intro ph hp
    obtain ⟨s,ha,hb⟩ := (positive_product_slot_iff (A ph.1) (B ph.2)
      (hA ph.1) (hB ph.2)).mp ((hex ph.1 ph.2).mp (hTrue ph hp))
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  · intro s p hp h hh
    exact (hex p h).mpr ((positive_product_slot_iff (A p) (B h) (hA p) (hB h)).mpr
      ⟨s,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hh).2⟩)

end FactorComparison

end CoupledRepresentation
