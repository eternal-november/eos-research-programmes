import Mathlib

namespace Keystone

variable {A M B : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup B] [Module A B]

/-- A denominator chart for a map whose image spans after localization.
The denominators need only act injectively on the base, not on B. -/
structure Chart (p : M →ₗ[A] B) where
  den : B → A
  num : B → M
  regular : ∀ x, Function.Injective (fun z : A => den x * z)
  agrees : ∀ x, p (num x) = den x • x

theorem unique_extension {p : M →ₗ[A] B} (C : Chart p)
    (L K : B →ₗ[A] A) (h : L.comp p = K.comp p) : L = K := by
  apply LinearMap.ext
  intro x
  apply C.regular x
  have he := DFunLike.congr_fun h (C.num x)
  simpa only [LinearMap.comp_apply, C.agrees, map_smul, smul_eq_mul] using he

theorem extend_iff {p : M →ₗ[A] B} (C : Chart p) (f : M →ₗ[A] A) :
    (∃! L : B →ₗ[A] A, L.comp p = f) ↔
    (∀ c, p c = 0 → f c = 0) ∧ (∀ x, C.den x ∣ f (C.num x)) := by
  constructor
  · rintro ⟨L, rfl, _⟩
    constructor
    · intro c h
      simp [h]
    · intro x
      exact ⟨L x, by simp [C.agrees, smul_eq_mul]⟩
  rintro ⟨hker, hdiv⟩
  choose y hy using hdiv
  have same (c e : M) (he : p c = p e) : f c = f e := by
    have h := hker (c - e) (by rw [map_sub, he, sub_self])
    rwa [map_sub, sub_eq_zero] at h
  have allrep (x : B) (d : A) (c : M) (hc : p c = d • x) :
      f c = d * y x := by
    apply C.regular x
    have h := same (C.den x • c) (d • C.num x) (by
      rw [map_smul, map_smul, hc, C.agrees, smul_smul, smul_smul, mul_comm])
    simpa only [map_smul, smul_eq_mul, hy x, mul_left_comm] using h
  have add (x z : B) : y (x + z) = y x + y z := by
    have h := allrep (x + z) (C.den x * C.den z)
        (C.den z • C.num x + C.den x • C.num z) (by
          rw [map_add, map_smul, map_smul, C.agrees, C.agrees, smul_smul,
            smul_smul, mul_comm (C.den z), smul_add])
    simp only [map_add, map_smul, smul_eq_mul, hy] at h
    apply C.regular z
    apply C.regular x
    change C.den x * (C.den z * y (x + z)) = C.den x * (C.den z * (y x + y z))
    rw [← mul_assoc, ← h]
    ring
  have sm (a : A) (x : B) : y (a • x) = a • y x := by
    have h := allrep (a • x) (C.den x) (a • C.num x) (by
      rw [map_smul, C.agrees, smul_smul, smul_smul, mul_comm])
    apply C.regular x
    simpa only [map_smul, smul_eq_mul, hy x, mul_left_comm] using h.symm
  let L : B →ₗ[A] A := { toFun := y, map_add' := add, map_smul' := sm }
  have hL : L.comp p = f := by
    apply LinearMap.ext
    intro c
    change y (p c) = f c
    simpa using (allrep (p c) 1 c (by simp)).symm
  exact ⟨L, hL, fun K hK => unique_extension C K L (hK.trans hL.symm)⟩

theorem generators_suffice {p : M →ₗ[A] B} (C : Chart p)
    (G : Set B) (hg : Submodule.span A G = ⊤) (f : M →ₗ[A] A) :
    (∃! L : B →ₗ[A] A, L.comp p = f) ↔
    (∀ c, p c = 0 → f c = 0) ∧ (∀ x ∈ G, C.den x ∣ f (C.num x)) := by
  rw [extend_iff C]
  constructor
  · exact fun h => ⟨h.1, fun x _ => h.2 x⟩
  rintro ⟨hk, hd⟩
  refine ⟨hk, ?_⟩
  intro x
  have hx : x ∈ Submodule.span A G := by simp [hg]
  have H : ∃ (d : A) (c : M) (y : A), Function.Injective (fun z : A => d * z) ∧
      p c = d • x ∧ f c = d * y := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hd x hx
      exact ⟨C.den x, C.num x, y, C.regular x, C.agrees x, hy⟩
    | zero => exact ⟨1, 0, 0, by simp [Function.Injective], by simp, by simp⟩
    | add x z _ _ ix iz =>
      obtain ⟨d,c,y,r,s,t⟩ := ix
      obtain ⟨e,b,w,q,u,v⟩ := iz
      refine ⟨d*e, e • c + d • b, y+w, ?_, ?_, ?_⟩
      · intro l j h
        apply q
        apply r
        simpa only [mul_assoc] using h
      · rw [map_add, map_smul, map_smul, s, u, smul_smul, smul_smul, mul_comm e, smul_add]
      · rw [map_add, map_smul, map_smul, t, v, smul_eq_mul, smul_eq_mul]
        ring
    | smul a x _ ix =>
      obtain ⟨d,c,y,r,s,t⟩ := ix
      refine ⟨d, a • c, a*y, r, ?_, ?_⟩
      · rw [map_smul, s, smul_smul, smul_smul, mul_comm]
      · rw [map_smul, smul_eq_mul, t, mul_left_comm]
  obtain ⟨d,c,y,r,s,t⟩ := H
  refine ⟨y, r ?_⟩
  have h := hk (d • C.num x - C.den x • c) (by
    rw [map_sub, map_smul, map_smul, C.agrees, s, smul_smul, smul_smul, mul_comm, sub_self])
  simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero, t, mul_left_comm] using h

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V]

theorem finite_tests [IsArtinian k V] (U : ι → Submodule k V) :
    ∃ S : Finset ι, ∀ v : V, (∀ i ∈ S, v ∈ U i) ↔ (∀ i, v ∈ U i) := by
  classical
  let D := Set.range (fun s : Finset ι => s.inf U)
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal D ⟨_, ∅, rfl⟩
  refine ⟨S, fun v => ⟨?_, fun h i _ => h i⟩⟩
  intro h i
  have he : (insert i S).inf U = S.inf U := by
    by_contra hn
    apply hmin _ ⟨insert i S, rfl⟩
    exact lt_of_le_of_ne (by change (insert i S).inf U ≤ S.inf U; rw [Finset.inf_insert]; exact inf_le_right) hn
  have hv : v ∈ (insert i S).inf U := by
    rw [he]
    exact Submodule.mem_finsetInf.mpr h
  exact Submodule.mem_finsetInf.mp hv i (by simp)

variable [Algebra k A]

/-- The condition d divides a candidate reading is linear over k. -/
def test (F : V →ₗ[k] (M →ₗ[A] A)) (d : A) (c : M) : Submodule k V where
  carrier := {v | d ∣ F v c}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change d ∣ F (v + w) c
    rw [map_add, LinearMap.add_apply]
    exact dvd_add hv hw
  smul_mem' := by
    rintro a v ⟨u,hu⟩
    change d ∣ F (a • v) c
    refine ⟨a • u, ?_⟩
    rw [map_smul, LinearMap.smul_apply, hu, Algebra.mul_smul_comm]

/-- Uniformly over an Artinian family, finitely many syzygy and generator
tests exactly characterize unique simultaneous linear extension. -/
theorem finite_extension_test [IsArtinian k V]
    {p : M →ₗ[A] B} (C : Chart p) (G : Set B) (hg : Submodule.span A G = ⊤)
    (F : V →ₗ[k] (M →ₗ[A] A)) :
    ∃ (R : Finset ↥p.ker) (S : Finset ↥G), ∀ v : V,
      (∃! L : B →ₗ[A] A, L.comp p = F v) ↔
      (∀ c ∈ R, F v c.val = 0) ∧ (∀ x ∈ S, C.den x.val ∣ F v (C.num x.val)) := by
  obtain ⟨R, hR⟩ := finite_tests (fun c : ↥p.ker => test F 0 c.val)
  obtain ⟨S, hS⟩ := finite_tests (fun x : ↥G => test F (C.den x.val) (C.num x.val))
  refine ⟨R, S, fun v => ?_⟩
  rw [generators_suffice C G hg]
  constructor
  · rintro ⟨hr,hs⟩
    exact ⟨fun c _ => hr c.val c.property, fun x _ => hs x.val x.property⟩
  · rintro ⟨hr,hs⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      have h0 := (hR v).mp (fun b hb => zero_dvd_iff.mpr (hr b hb)) ⟨c,hc⟩
      exact zero_dvd_iff.mp h0
    · intro x hx
      exact (hS v).mp hs ⟨x,hx⟩

variable {E : Type*} [CommRing E] [Algebra A E]

/-- Pair with elements of the generically spanning image. -/
def paired (p : M →ₗ[A] E) (L : E →ₗ[A] A) : E →ₗ[A] (M →ₗ[A] A) where
  toFun b := L.comp ((LinearMap.mulLeft A b).comp p)
  map_add' b c := by
    apply LinearMap.ext
    intro x
    change L ((b+c) * p x) = L (b * p x) + L (c * p x)
    rw [add_mul, map_add]
  map_smul' a b := by
    apply LinearMap.ext
    intro x
    change L ((a • b) * p x) = a • L (b * p x)
    rw [Algebra.smul_mul_assoc, map_smul]

theorem detects_pairing {p : M →ₗ[A] E} (C : Chart p) (L : E →ₗ[A] A) (b : E) :
    b ∈ (paired p L).ker ↔ ∀ x, L (b*x) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    apply C.regular x
    have he := DFunLike.congr_fun h (C.num x)
    change L (b * p (C.num x)) = 0 at he
    simpa only [C.agrees, Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_zero] using he
  · intro h
    exact LinearMap.ext fun x => h (p x)

theorem finite_pairing_quotient [IsNoetherianRing A] [Module.Finite A M]
    {p : M →ₗ[A] E} (C : Chart p) (L : E →ₗ[A] A) :
    ∃ J : Submodule A E, (∀ b, b ∈ J ↔ ∀ x, L (b*x) = 0) ∧ Module.Finite A (E ⧸ J) := by
  refine ⟨(paired p L).ker, detects_pairing C L, ?_⟩
  exact Module.Finite.equiv (paired p L).quotKerEquivRange.symm

theorem finite_returns [IsNoetherianRing A] [Module.Finite A M]
    {p : M →ₗ[A] B} (C : Chart p) : Module.Finite A (Module.Dual A B) := by
  apply Module.Finite.of_injective (LinearMap.lcomp A A p)
  intro L K h
  exact unique_extension C L K h

/-- Common finite quotient for all linear returns, also for nonreduced rings. -/
theorem finite_common_quotient [IsNoetherianRing A] [Module.Finite A M]
    {p : M →ₗ[A] E} (C : Chart p) :
    ∃ I : Submodule A E, (∀ b, b ∈ I ↔ ∀ L : E →ₗ[A] A, L b = 0) ∧
      (∀ b ∈ I, ∀ x : E, x*b ∈ I) ∧ Module.Finite A (E ⧸ I) := by
  haveI : Module.Finite A (Module.Dual A E) := finite_returns C
  let ev := Module.Dual.eval A E
  have hi (b : E) : b ∈ ev.ker ↔ ∀ L : E →ₗ[A] A, L b = 0 := by
    constructor
    · intro hb L
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hb) L
    · intro hb
      exact LinearMap.mem_ker.mpr (LinearMap.ext hb)
  refine ⟨ev.ker, hi, ?_, Module.Finite.equiv ev.quotKerEquivRange.symm⟩
  intro b hb x
  exact (hi _).mpr fun L => (hi _).mp hb (L.comp (LinearMap.mulLeft A x))

end Keystone
