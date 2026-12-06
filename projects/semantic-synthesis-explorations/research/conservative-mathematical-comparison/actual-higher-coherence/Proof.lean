import Mathlib

namespace HeterogeneousCoherence

section ExactLinear
variable {F U V W X : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

def Obstruction (d : V →ₗ[F] W) (r : W) : W ⧸ d.range :=
  d.range.mkQ r

theorem obstruction_zero_iff (d : V →ₗ[F] W) (r : W) :
    Obstruction d r = 0 ↔ ∃ v, d v = r := by
  exact (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range

theorem anchored_obstruction_zero_iff (d : V →ₗ[F] W) (A : Submodule F V)
    (a : V) (r : W) :
    Obstruction (d.domRestrict A) (r - d a) = 0 ↔
      ∃ v, v - a ∈ A ∧ d v = r := by
  rw [obstruction_zero_iff]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨a + x,?_,?_⟩
    · have he : a + (x : V) - a = x := by abel
      rw [he]; exact x.property
    · rw [map_add]
      change d a + d (x : V) = r
      change d (x : V) = r - d a at hx
      rw [hx]; abel
  · rintro ⟨v,hv,he⟩
    refine ⟨⟨v-a,hv⟩,?_⟩
    change d (v-a) = r - d a
    rw [map_sub,he]

theorem obstruction_linearity (d : V →ₗ[F] W) (r s : W) (c : F) :
    Obstruction d (r + c • s) = Obstruction d r + c • Obstruction d s := by
  simp [Obstruction,map_add,map_smul]

theorem fiber_difference_iff (d : V →ₗ[F] W) (v a : V) (r : W)
    (ha : d a = r) : d v = r ↔ v-a ∈ d.ker := by
  change d v = r ↔ d (v-a) = 0
  rw [map_sub,ha,sub_eq_zero]

theorem anchor_fiber_iff (d : V →ₗ[F] W) (a : V) (r : W) (ha : d a = r)
    (S : Submodule F V) (v : V) :
    (d v = r ∧ v-a∈S) ↔ v-a ∈ S ⊓ d.ker := by
  rw [Submodule.mem_inf,← fiber_difference_iff d v a r ha]
  exact and_comm

theorem exact_linear_alternative (d : V →ₗ[F] W) (r : W) :
    (∃ v, d v = r) ∨ ∃ f : Module.Dual F W,
      (∀ v, f (d v)=0) ∧ f r ≠ 0 := by
  classical
  by_cases h : ∃ v, d v = r
  · exact Or.inl h
  · right
    let Q := W ⧸ d.range
    let q : W →ₗ[F] Q := d.range.mkQ
    have hq : q r ≠ 0 := by
      intro he
      exact h ((obstruction_zero_iff d r).mp he)
    let l : F →ₗ[F] Q := LinearMap.toSpanSingleton F Q (q r)
    have hi : Function.Injective l := smul_left_injective F hq
    obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective hi (LinearMap.id : F →ₗ[F] F)
    refine ⟨f.comp q,?_,?_⟩
    · intro v
      change f (q (d v)) = 0
      have hqv : q (d v) = 0 := (Submodule.Quotient.mk_eq_zero d.range).mpr ⟨v,rfl⟩
      rw [hqv,map_zero]
    · have he := DFunLike.congr_fun hf 1
      rw [LinearMap.dualMap_apply,LinearMap.id_apply] at he
      simp only [l,LinearMap.toSpanSingleton_apply,one_smul] at he
      change f (q r) ≠ 0
      rw [he]; exact one_ne_zero

theorem exclusion_certificate_sound (d : V →ₗ[F] W) (r : W)
    (f : Module.Dual F W) (h : ∀ v, f (d v)=0) (hn : f r ≠ 0) :
    ¬∃ v, d v = r := by
  rintro ⟨v,rfl⟩
  exact hn (h v)

theorem moving_anchor_repair (d : V →ₗ[F] W) (a : U →ₗ[F] W)
    (u : U) (S : Submodule F U) :
    (∃ t∈S, ∃ v, d v = a (u+t)) ↔
      ∃ t∈S, Obstruction d (a u) + Obstruction d (a t) = 0 := by
  constructor
  · rintro ⟨t,ht,v,hv⟩
    refine ⟨t,ht,?_⟩
    have h := (obstruction_zero_iff d _).mpr ⟨v,hv⟩
    simpa [Obstruction,map_add] using h
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,(obstruction_zero_iff d _).mp ?_⟩
    simpa [Obstruction,map_add] using h

theorem projection_of_joint_solution (a : U →ₗ[F] W) (d : V →ₗ[F] W)
    (u : U) :
    (∃ v, d v = a u) ↔ u ∈ (d.range.mkQ.comp a).ker := by
  rw [← obstruction_zero_iff d (a u)]
  rfl

theorem upper_residual_is_cycle
    (d₀ : V →ₗ[F] W) (d₁ : U →ₗ[F] X)
    (e₀ : U →ₗ[F] V) (e₁ : X →ₗ[F] W)
    (x : U) (hcomm : d₀.comp e₀ = e₁.comp d₁)
    (a : X) (hprev : d₁ x = a) (hface : e₁ a = 0) :
    d₀ (e₀ x) = 0 := by
  have h := DFunLike.congr_fun hcomm x
  simpa [LinearMap.comp_apply,hprev,hface] using h

theorem exact_cycle_filling (d : V →ₗ[F] W) (e : W →ₗ[F] X)
    (hexact : d.range = e.ker) (w : W) (hw : e w = 0) :
    ∃ v, d v = w := by
  apply LinearMap.mem_range.mp
  rw [hexact]
  exact hw

theorem total_square_cancel
    (dδ δd δδ dd : W)
    (hcomm : dδ = δd) (hδ : δδ = 0) (hd : dd = 0) :
    dd - dδ + δd - δδ = 0 := by
  rw [hcomm,hδ,hd]
  abel

end ExactLinear

section Faces
variable {F I : Type*} [Field F]
variable {A B C : I → Type*}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]
variable [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]

def FaceOne (f : ∀ i j, A i →ₗ[F] A j) (g : ∀ i j, B i →ₗ[F] B j)
    (h : ∀ i, A i →ₗ[F] B i) (i j : I) : A i →ₗ[F] B j :=
  (h j).comp (f i j) - (g i j).comp (h i)

def FaceTwo (f : ∀ i j, A i →ₗ[F] A j) (g : ∀ i j, B i →ₗ[F] B j)
    (h : ∀ i j, A i →ₗ[F] B j) (i j k : I) : A i →ₗ[F] B k :=
  (h j k).comp (f i j) - h i k + (g j k).comp (h i j)

def FaceThree (f : ∀ i j, A i →ₗ[F] A j) (g : ∀ i j, B i →ₗ[F] B j)
    (h : ∀ (i j k : I), A i →ₗ[F] B k) (i j k l : I) : A i →ₗ[F] B l :=
  (h j k l).comp (f i j) - h i k l + h i j l - (g k l).comp (h i j k)

theorem face_two_face_one_zero (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (h : ∀ i, A i →ₗ[F] B i)
    (i j k : I) (hf : f i k = (f j k).comp (f i j))
    (hg : g i k = (g j k).comp (g i j)) :
    FaceTwo f g (FaceOne f g h) i j k = 0 := by
  ext x
  simp [FaceTwo,FaceOne,LinearMap.comp_apply,hf,hg,map_sub]

theorem face_three_face_two_zero (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (h : ∀ i j, A i →ₗ[F] B j)
    (i j k l : I) (hf : f i k = (f j k).comp (f i j))
    (hg : g j l = (g k l).comp (g j k)) :
    FaceThree f g (FaceTwo f g h) i j k l = 0 := by
  ext x
  simp [FaceThree,FaceTwo,LinearMap.comp_apply,hf,hg,map_sub,map_add]
  abel

theorem face_one_add (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (h h' : ∀ i, A i →ₗ[F] B i)
    (i j : I) :
    FaceOne f g (fun k => h k + h' k) i j =
      FaceOne f g h i j + FaceOne f g h' i j := by
  ext x
  simp [FaceOne,map_add]
  abel

theorem face_two_add (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (h h' : ∀ i j, A i →ₗ[F] B j)
    (i j k : I) :
    FaceTwo f g (fun l m => h l m + h' l m) i j k =
      FaceTwo f g h i j k + FaceTwo f g h' i j k := by
  ext x
  simp [FaceTwo,map_add]
  abel

theorem face_one_product (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (k : ∀ i j, C i →ₗ[F] C j)
    (h : ∀ i, A i →ₗ[F] B i) (l : ∀ i, B i →ₗ[F] C i)
    (i j : I) :
    FaceOne f k (fun i => (l i).comp (h i)) i j =
      (l j).comp (FaceOne f g h i j) + (FaceOne g k l i j).comp (h i) := by
  ext x
  simp [FaceOne,map_sub]

theorem face_two_prefix_product
    (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (k : ∀ i j, C i →ₗ[F] C j)
    (h : ∀ i j, A i →ₗ[F] B j) (l : ∀ i, B i →ₗ[F] C i)
    (i j m : I) :
    FaceTwo f k (fun i j => (l j).comp (h i j)) i j m =
      (l m).comp (FaceTwo f g h i j m) -
        (FaceOne g k l j m).comp (h i j) := by
  ext x
  simp [FaceTwo,FaceOne,map_add,map_sub]
  abel

theorem face_two_suffix_product
    (f : ∀ i j, A i →ₗ[F] A j)
    (g : ∀ i j, B i →ₗ[F] B j) (k : ∀ i j, C i →ₗ[F] C j)
    (h : ∀ i, A i →ₗ[F] B i) (l : ∀ i j, B i →ₗ[F] C j)
    (i j m : I) :
    FaceTwo f k (fun i j => (l i j).comp (h i)) i j m =
      (l j m).comp (FaceOne f g h i j) +
        (FaceTwo g k l i j m).comp (h i) := by
  ext x
  simp [FaceTwo,FaceOne,map_add,map_sub]
  abel

end Faces

section InternalDifferential
variable {F A B C : Type*} [Field F]
variable [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
variable [AddCommGroup C] [Module F C]

def Boundary (da : Module.End F A) (db : Module.End F B)
    (sign : F) (h : A →ₗ[F] B) : A →ₗ[F] B :=
  db.comp h - sign • h.comp da

theorem boundary_square (da : Module.End F A) (db : Module.End F B)
    (s : F) (h : A →ₗ[F] B)
    (ha : ∀ x, da (da x) = 0) (hb : ∀ x, db (db x) = 0) :
    Boundary da db (-s) (Boundary da db s h) = 0 := by
  ext x
  simp [Boundary,map_sub,map_smul,ha,hb]

theorem boundary_add (da : Module.End F A) (db : Module.End F B)
    (s : F) (h k : A →ₗ[F] B) :
    Boundary da db s (h+k) = Boundary da db s h+Boundary da db s k := by
  ext x
  simp [Boundary,map_add,smul_add]
  abel

theorem boundary_leibniz (da : Module.End F A) (db : Module.End F B)
    (dc : Module.End F C) (s t : F)
    (h : A →ₗ[F] B) (k : B →ₗ[F] C) :
    Boundary da dc (t*s) (k.comp h) =
      (Boundary db dc t k).comp h + t • k.comp (Boundary da db s h) := by
  ext x
  simp [Boundary,map_sub,map_smul,smul_smul,smul_sub]

theorem boundary_postcomp_chain (da : Module.End F A) (db : Module.End F B)
    (dc : Module.End F C) (s : F) (h : A →ₗ[F] B) (k : B →ₗ[F] C)
    (hk : ∀ x, dc (k x) = k (db x)) :
    Boundary da dc s (k.comp h) = k.comp (Boundary da db s h) := by
  ext x
  simp [Boundary,hk,map_sub,map_smul]

theorem boundary_precomp_chain (da : Module.End F A) (db : Module.End F B)
    (dc : Module.End F C) (s : F) (h : A →ₗ[F] B) (k : B →ₗ[F] C)
    (hh : ∀ x, db (h x) = h (da x)) :
    Boundary da dc s (k.comp h) = (Boundary db dc s k).comp h := by
  ext x
  simp [Boundary,hh]

theorem actual_inverse_closed
    (d : A →ₗ[F] A) (e : B →ₗ[F] B)
    (f : A →ₗ[F] B) (g : B →ₗ[F] A)
    (hl : g.comp f = LinearMap.id) (hr : f.comp g = LinearMap.id)
    (hc : e.comp f = f.comp d) :
    d.comp g = g.comp e := by
  ext x
  have h1 := DFunLike.congr_fun hl (d (g x))
  have h2 := DFunLike.congr_fun hc (g x)
  have h3 := DFunLike.congr_fun hr x
  simp only [LinearMap.comp_apply,LinearMap.id_apply] at h1 h2 h3 ⊢
  rw [h3] at h2
  rw [← h2] at h1
  exact h1.symm

theorem convolution_association_exponents (j k l s t : ℤ) :
    l*(k+t) + (k+l)*(j+s) = k*(j+s) + l*(j+k+s+t) := by ring

theorem convolution_internal_right_exponents (j k s t : ℤ) :
    k*(s+j)+k+t = t+k*((s-1)+j)+2*k := by ring

theorem convolution_face_left_exponents (j k s t : ℤ) :
    t+s+k*(s+j)+j = t+(k+1)*(s+j) := by ring

theorem convolution_face_right_exponents (j k s t : ℤ) :
    t+s+k*(s+j) = t+s+k*((s-1)+(j+1)) := by ring

end InternalDifferential

section TwistedAlgebra
variable {R : Type*} [Ring R]

theorem twisted_square_even (a b h da db dh ddh : R) :
    (ddh+db*h-b*dh-dh*a-h*da) +
      b*(dh+b*h-h*a)+(dh+b*h-h*a)*a
      = ddh+(db+b*b)*h-h*(da+a*a) := by noncomm_ring

theorem twisted_square_odd (a b h da db dh ddh : R) :
    (ddh+db*h-b*dh+dh*a-h*da) +
      b*(dh+b*h+h*a)-(dh+b*h+h*a)*a
      = ddh+(db+b*b)*h-h*(da+a*a) := by noncomm_ring

theorem twisted_composition_even_even (a b c g h dg dh : R) :
    dg*h+g*dh+c*(g*h)-(g*h)*a =
      (dg+c*g-g*b)*h+g*(dh+b*h-h*a) := by noncomm_ring

theorem twisted_composition_even_odd (a b c g h dg dh : R) :
    dg*h+g*dh+c*(g*h)+(g*h)*a =
      (dg+c*g-g*b)*h+g*(dh+b*h+h*a) := by noncomm_ring

theorem twisted_composition_odd_even (a b c g h dg dh : R) :
    dg*h-g*dh+c*(g*h)+(g*h)*a =
      (dg+c*g+g*b)*h-g*(dh+b*h-h*a) := by noncomm_ring

theorem twisted_composition_odd_odd (a b c g h dg dh : R) :
    dg*h-g*dh+c*(g*h)-(g*h)*a =
      (dg+c*g+g*b)*h-g*(dh+b*h+h*a) := by noncomm_ring

end TwistedAlgebra

section PolynomialRanks
variable {F σ J : Type*} [Field F]

theorem simultaneous_polynomial_nonvanish [Infinite F] [Fintype J]
    (p : J → MvPolynomial σ F)
    (h : ∀ j, p j ≠ 0) : ∃ x : σ → F, ∀ j, MvPolynomial.eval x (p j) ≠ 0 := by
  classical
  let P : MvPolynomial σ F := ∏ j, p j
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => h j
  have hex : ∃ x : σ → F, MvPolynomial.eval x P ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hp
    exact MvPolynomial.funext (fun x => by simpa using hno x)
  obtain ⟨x,hx⟩ := hex
  refine ⟨x,?_⟩
  have hprod : (∏ j, MvPolynomial.eval x (p j)) ≠ 0 := by
    simpa [P,MvPolynomial.eval_prod] using hx
  exact fun j => Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)

theorem actual_witness_polynomials [Infinite F] [Fintype J]
    (p : J → MvPolynomial σ F)
    (h : ∀ j, ∃ x : σ → F, MvPolynomial.eval x (p j) ≠ 0) :
    ∃ x : σ → F, ∀ j, MvPolynomial.eval x (p j) ≠ 0 := by
  apply simultaneous_polynomial_nonvanish
  intro j hj
  obtain ⟨x,hx⟩ := h j
  exact hx (by simp [hj])

theorem simultaneous_selected_minors [Infinite F] [Fintype J]
    {M : J → Type*} (p : (j : J) → M j → MvPolynomial σ F)
    (h : ∀ j, ∃ m : M j, ∃ x : σ → F, MvPolynomial.eval x (p j m) ≠ 0) :
    ∃ x : σ → F, ∀ j, ∃ m : M j, MvPolynomial.eval x (p j m) ≠ 0 := by
  classical
  choose m x hm using h
  obtain ⟨y,hy⟩ := actual_witness_polynomials (fun j => p j (m j)) (fun j => ⟨x j,hm j⟩)
  exact ⟨y,fun j => ⟨m j,hy j⟩⟩

theorem finite_line_nonvanish [Fintype F] [Fintype J] (p : J → Polynomial F)
    (h : ∀ j, p j ≠ 0)
    (hdeg : (∑ j, (p j).natDegree) < Fintype.card F) :
    ∃ x : F, ∀ j, (p j).eval x ≠ 0 := by
  classical
  let P := ∏ j, p j
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => h j
  have hd : P.natDegree < Fintype.card F :=
    (Polynomial.natDegree_prod_le Finset.univ p).trans_lt hdeg
  have hx : ∃ x : F, P.eval x ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun x : F => x) Function.injective_id hno hd)
  obtain ⟨x,hx⟩ := hx
  refine ⟨x,?_⟩
  have hprod : (∏ j, (p j).eval x) ≠ 0 := by
    simpa [P,Polynomial.eval_prod] using hx
  exact fun j => Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)

theorem affine_binary_rank_obstruction : ¬∃ x : ZMod 2, x ≠ 0 ∧ x-1 ≠ 0 := by
  decide

theorem homogeneous_binary_rank_obstruction :
    ¬∃ v : ZMod 2 × ZMod 2, v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1+v.2 ≠ 0 := by
  decide

theorem binary_each_rank_possible :
    (∃ v : ZMod 2 × ZMod 2, v.1 ≠ 0) ∧
    (∃ v : ZMod 2 × ZMod 2, v.2 ≠ 0) ∧
    (∃ v : ZMod 2 × ZMod 2, v.1+v.2 ≠ 0) := by
  decide

end PolynomialRanks

section NativeMarks
variable {F U V W : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]

theorem mark_inclusion_linear (P : Submodule F U) (Q : Submodule F V)
    (f g : U →ₗ[F] V) (hf : P.map f ≤ Q) (hg : P.map g ≤ Q)
    (a b : F) : P.map (a • f + b • g) ≤ Q := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  exact Q.add_mem (Q.smul_mem _ (hf (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)))
    (Q.smul_mem _ (hg (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)))

theorem marked_composition (P : Submodule F U) (Q : Submodule F V) (R : Submodule F W)
    (f : U →ₗ[F] V) (g : V →ₗ[F] W)
    (hf : P.map f ≤ Q) (hg : Q.map g ≤ R) :
    P.map (g.comp f) ≤ R := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
  exact hg (Submodule.mem_map.mpr ⟨f a,hf (Submodule.mem_map.mpr ⟨a,ha,rfl⟩),rfl⟩)

theorem marked_injective_composition (P : Submodule F U) (Q : Submodule F V)
    (f : U →ₗ[F] V) (g : V →ₗ[F] W)
    (hf : P.map f ≤ Q) (hi : Set.InjOn f P) (hj : Set.InjOn g Q) :
    Set.InjOn (g.comp f) P := by
  intro x hx y hy he
  apply hi hx hy
  apply hj (hf (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    (hf (Submodule.mem_map.mpr ⟨y,hy,rfl⟩))
  exact he

theorem mark_equal_of_dim (P : Submodule F U) (Q : Submodule F V)
    [FiniteDimensional F V] (f : U →ₗ[F] V)
    (hle : P.map f ≤ Q)
    (h : Module.finrank F ↥Q ≤ Module.finrank F ↥(P.map f)) :
    P.map f = Q := Submodule.eq_of_le_of_finrank_le hle h

def MarkedLine (f : F × F → F × F) : Prop :=
  ∀ x, x.2 = 0 → (f x).2 = 0

def Shear (v : F × F) : F × F := (v.1 + v.2,v.2)
def Unshear (v : F × F) : F × F := (v.1 - v.2,v.2)
def Swap (v : F × F) : F × F := (v.2,v.1)

theorem shear_left_inverse : Function.LeftInverse (Unshear : F × F → F × F) Shear := by
  intro v; ext <;> simp [Shear,Unshear]
theorem shear_right_inverse : Function.RightInverse (Unshear : F × F → F × F) Shear := by
  intro v; ext <;> simp [Shear,Unshear]
theorem swap_involution : Function.Involutive (Swap : F × F → F × F) := by
  intro v; cases v; rfl
theorem shear_preserves_mark : MarkedLine (Shear : F × F → F × F) := by
  intro x hx; exact hx
theorem unshear_preserves_mark : MarkedLine (Unshear : F × F → F × F) := by
  intro x hx; exact hx
theorem conjugate_does_not_preserve_mark :
    ¬ MarkedLine ((Swap : F × F → F × F) ∘ Shear ∘ Swap) := by
  intro h
  have he := h (1,0) rfl
  simpa [Swap,Shear] using he

end NativeMarks

section NilpotentInverse
variable {R : Type*} [Ring R]

def GeomInverse (w : R) : ℕ → R
  | 0 => 0
  | n+1 => 1 - w * GeomInverse w n

theorem geom_commute (w : R) (n : ℕ) :
    w * GeomInverse w n = GeomInverse w n * w := by
  induction n with
  | zero => simp [GeomInverse]
  | succ n ih =>
    simp [GeomInverse,mul_sub,sub_mul,mul_assoc]
    rw [← ih]

theorem geom_left (w : R) (n : ℕ) :
    (1+w) * GeomInverse w n = 1 - (-w)^n := by
  induction n with
  | zero => simp [GeomInverse]
  | succ n ih =>
    rw [GeomInverse,mul_sub,mul_one]
    have h : (1+w)*w = w*(1+w) := by noncomm_ring
    rw [← mul_assoc,h,mul_assoc,ih,pow_succ']
    noncomm_ring

theorem geom_right (w : R) (n : ℕ) :
    GeomInverse w n * (1+w) = 1 - (-w)^n := by
  have h := geom_left w n
  rw [add_mul,one_mul,geom_commute] at h
  rw [mul_add,mul_one]
  exact h

theorem actual_nilpotent_two_sided_inverse (w : R) (n : ℕ) (hn : (-w)^n = 0) :
    (1+w) * GeomInverse w n = 1 ∧ GeomInverse w n * (1+w) = 1 := by
  rw [geom_left,geom_right,hn,sub_zero]
  exact ⟨rfl,rfl⟩

end NilpotentInverse

section ExplicitObstruction
variable {F : Type*} [Field F]

theorem diamond_every_edge_homotopy (lam : F) :
    ∃ ha hb : F, ∃ hab : F × F, ha = -lam ∧ hb = -lam ∧ hab.1+hab.2 = -lam := by
  exact ⟨-lam,-lam,(-lam,0),rfl,rfl,by simp⟩

theorem diamond_unavoidable_two_face (lam ha hb : F) (hab : F × F)
    (hae : ha = -lam) (_hbe : hb = -lam)
    (hleft : hab = (ha,0)) (hright : hab = (0,hb)) :
    lam = 0 := by
  have he := congrArg Prod.fst (hleft.symm.trans hright)
  have hh : ha = 0 := he
  simpa [hae] using hh

theorem diamond_rank_collapse :
    ¬∃ ha hb : F, ∃ hab : F × F,
      ha = -1 ∧ hb = -1 ∧ hab.1 + hab.2 = -1 ∧
      hab = (ha,0) ∧ hab = (0,hb) := by
  rintro ⟨ha,hb,hab,hae,hbe,_,hl,hr⟩
  exact one_ne_zero (diamond_unavoidable_two_face 1 ha hb hab hae hbe hl hr)

theorem weighted_residual_certificate {J W : Type*} [Fintype J]
    [AddCommGroup W] [Module F W]
    (w : J → F) (r : J → W) (h : (∑ j, w j • r j) ≠ 0) :
    ∃ j, r j ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  exact h (by simp [hn])

theorem weight_sum_original_lift {J V W : Type*} [Fintype J]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (d : V →ₗ[F] W) (w : J → F) (r : J → W)
    (h : ∀ j, ∃ v, d v = r j) :
    ∃ v, d v = ∑ j, w j • r j := by
  classical
  choose v hv using h
  refine ⟨∑ j, w j • v j, ?_⟩
  simp [map_sum,map_smul,hv]

end ExplicitObstruction

section FiniteFlagSums
variable {I W F : Type*} [DecidableEq I] [Fintype I]
variable [AddCommGroup W] [Field F] [Module F W]

theorem signed_permutation_cancellation (i j : I) (hij : i ≠ j)
    (f : Equiv.Perm I → W)
    (h : ∀ σ, f (σ * Equiv.swap i j) = f σ) :
    (∑ σ : Equiv.Perm I, (↑(σ.sign) : ℤ) • f σ) = 0 := by
  classical
  let τ : Equiv.Perm I → Equiv.Perm I := fun σ => σ * Equiv.swap i j
  apply Finset.sum_involution (fun σ _ => τ σ)
  · intro σ hσ
    have hsign : (↑((τ σ).sign) : ℤ) = -(↑σ.sign : ℤ) := by
      simp [τ,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hij]
    rw [hsign, show f (τ σ) = f σ from h σ,neg_zsmul]
    exact add_neg_cancel _
  · intro σ _ _
    intro he
    have hx := congrArg (fun p : Equiv.Perm I => p i) he
    apply hij
    have hx' : σ j = σ i := by simpa [τ,Equiv.Perm.mul_apply] using hx
    exact (σ.injective hx').symm
  · intro σ _; exact Finset.mem_univ _
  · intro σ _
    ext x
    simp [τ,Equiv.Perm.mul_apply]

theorem coefficient_sign_flags (w : Finset I → F) (lam : F)
    (h0 : w ∅ = lam) (h : ∀ S i, i ∈ S → w S = -w (S.erase i)) :
    ∀ S : Finset I, w S = (-1 : F)^S.card * lam := by
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert i S hi ih =>
    rw [h (insert i S) i (Finset.mem_insert_self _ _)]
    rw [Finset.erase_insert hi,ih,Finset.card_insert_of_notMem hi,pow_succ]
    ring

theorem truncated_top_coefficient_obstruction (w : Finset I → F) (lam : F)
    (h0 : w ∅ = lam) (h : ∀ S i, i ∈ S → w S = -w (S.erase i))
    (hfinal : w Finset.univ = 0) :
    lam = 0 := by
  have he := coefficient_sign_flags w lam h0 h Finset.univ
  rw [hfinal] at he
  have hpow : (-1 : F)^Fintype.card I ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have he' : (-1 : F)^Fintype.card I * lam = 0 := by simpa using he.symm
  exact (mul_eq_zero.mp he').resolve_left hpow

end FiniteFlagSums

section ActualMatrixGrades
variable {F σ J : Type*} [Field F] [Infinite F] [Fintype J]
variable {N : J → Type*} [∀ j, DecidableEq (N j)] [∀ j, Fintype (N j)]

theorem simultaneous_square_determinants
    (M : ∀ j, Matrix (N j) (N j) (MvPolynomial σ F))
    (h : ∀ j, ∃ x : σ → F, ((MvPolynomial.eval x).mapMatrix (M j)).det ≠ 0) :
    ∃ x : σ → F, ∀ j, ((MvPolynomial.eval x).mapMatrix (M j)).det ≠ 0 := by
  have hp : ∀ j, ∃ x : σ → F, MvPolynomial.eval x (M j).det ≠ 0 := by
    intro j
    obtain ⟨x,hx⟩ := h j
    exact ⟨x,by simpa only [RingHom.map_det] using hx⟩
  obtain ⟨x,hx⟩ := actual_witness_polynomials (fun j => (M j).det) hp
  exact ⟨x,fun j => by simpa only [RingHom.map_det] using hx j⟩

theorem simultaneous_actual_two_sided_inverses
    (M : ∀ j, Matrix (N j) (N j) (MvPolynomial σ F))
    (h : ∀ j, ∃ x : σ → F, ((MvPolynomial.eval x).mapMatrix (M j)).det ≠ 0) :
    ∃ x : σ → F, ∀ j, ∃ B : Matrix (N j) (N j) F,
      ((MvPolynomial.eval x).mapMatrix (M j)) * B = 1 ∧
      B * ((MvPolynomial.eval x).mapMatrix (M j)) = 1 := by
  classical
  obtain ⟨x,hx⟩ := simultaneous_square_determinants M h
  refine ⟨x,fun j => ?_⟩
  let A := (MvPolynomial.eval x).mapMatrix (M j)
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (hx j)
  exact ⟨A⁻¹,Matrix.mul_nonsing_inv _ ha, Matrix.nonsing_inv_mul _ ha⟩

end ActualMatrixGrades

end HeterogeneousCoherence
