import Mathlib

open Set
namespace AlgebraicCommonDoctrine
section Paths
variable {X : Type*}

def Reach (r : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x=y
  | n+1, x, y => Reach r n x y ∨ ∃ z,Reach r n x z ∧ r z y

theorem reach_zero (r : X → X → Prop) (x y : X) : Reach r 0 x y ↔ x=y := Iff.rfl

theorem reach_step (r : X → X → Prop) (n : ℕ) (x y : X) :
    Reach r (n+1) x y ↔ Reach r n x y ∨ ∃ z,Reach r n x z ∧ r z y := Iff.rfl

theorem reach_refl (r : X → X → Prop) (n : ℕ) (x : X) : Reach r n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

theorem reach_succ_mono (r : X → X → Prop) (n : ℕ) {x y : X}
    (h : Reach r n x y) : Reach r (n+1) x y := Or.inl h

theorem reach_mono (r : X → X → Prop) {m n : ℕ} (h : m≤n) {x y : X}
    (hr : Reach r m x y) : Reach r n x y := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

theorem reach_tail (r : X → X → Prop) (n : ℕ) {x y z : X}
    (h : Reach r n x y) (he : r y z) : Reach r (n+1) x z := Or.inr ⟨y,h,he⟩

theorem reach_concat (r : X → X → Prop) (m n : ℕ) {x y z : X}
    (hxy : Reach r m x y) (hyz : Reach r n y z) : Reach r (m+n) x z := by
  induction n generalizing z with
  | zero =>
    have he : y=z := hyz
    simpa [he] using hxy
  | succ n ih =>
    rcases hyz with h | ⟨w,hw,he⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨w,ih hw,he⟩

theorem reach_to_rtc (r : X → X → Prop) (n : ℕ) {x y : X}
    (h : Reach r n x y) : Relation.ReflTransGen r x y := by
  induction n generalizing y with
  | zero =>
    have he : x=y := h
    subst y
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rcases h with h | ⟨z,hz,he⟩
    · exact ih h
    · exact (ih hz).tail he

theorem rtc_to_some_reach (r : X → X → Prop) {x y : X}
    (h : Relation.ReflTransGen r x y) : ∃ n,Reach r n x y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ he ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,reach_tail r n hn he⟩

theorem reach_union_rtc (r : X → X → Prop) (x y : X) :
    (∃ n,Reach r n x y) ↔ Relation.ReflTransGen r x y :=
  ⟨fun ⟨n,h⟩=>reach_to_rtc r n h,rtc_to_some_reach r⟩

theorem reach_stage_eq_future (r : X → X → Prop) (n : ℕ) (x : X)
    (h : ∀ y,Reach r (n+1) x y → Reach r n x y) (m : ℕ) :
    ∀ y,Reach r (n+m) x y → Reach r n x y := by
  induction m with
  | zero => simpa
  | succ m ih =>
    intro y hy
    rcases hy with hy | ⟨z,hz,he⟩
    · exact ih y hy
    · exact h y (reach_tail r n (ih z hz) he)

theorem reach_stage_eq_all (r : X → X → Prop) (n : ℕ) (x : X)
    (h : ∀ y,Reach r (n+1) x y → Reach r n x y) (y : X) :
    Reach r n x y ↔ Relation.ReflTransGen r x y := by
  constructor
  · exact reach_to_rtc r n
  · intro hy
    obtain ⟨m,hm⟩ := rtc_to_some_reach r hy
    exact reach_stage_eq_future r n x h m y (reach_mono r (by omega) hm)

theorem global_stage_eq_iff_all (r : X → X → Prop) (n : ℕ) :
    (∀ x y,Reach r (n+1) x y → Reach r n x y) ↔
      ∀ x y,Reach r n x y ↔ Relation.ReflTransGen r x y := by
  exact ⟨fun h x=>reach_stage_eq_all r n x (h x),
    fun h x y hy=>(h x y).mpr (reach_to_rtc r (n+1) hy)⟩

noncomputable def FiniteBall (r : X → X → Prop) (x : X) (S : Finset X) (n : ℕ) :
    Finset X := by
  classical
  exact S.filter (Reach r n x)

theorem finiteBall_mem (r : X → X → Prop) (x : X) (S : Finset X) (n : ℕ) (y : X) :
    y∈FiniteBall r x S n ↔ y∈S ∧ Reach r n x y := by
  classical
  simp [FiniteBall]

theorem finiteBall_mono (r : X → X → Prop) (x : X) (S : Finset X) {m n : ℕ}
    (h : m≤n) : FiniteBall r x S m ⊆ FiniteBall r x S n := by
  intro y hy
  obtain ⟨hs,hr⟩ := (finiteBall_mem r x S m y).mp hy
  exact (finiteBall_mem r x S n y).mpr ⟨hs,reach_mono r h hr⟩

theorem finiteBall_initial (r : X → X → Prop) (x : X) (S : Finset X) (hx : x∈S) :
    (FiniteBall r x S 0).card=1 := by
  classical
  have he : FiniteBall r x S 0={x} := by
    ext y
    rw [finiteBall_mem,reach_zero]
    constructor
    · rintro ⟨_,rfl⟩
      simp
    · intro h
      have h' := Finset.mem_singleton.mp h
      subst y
      exact ⟨hx,rfl⟩
  simp [he]

theorem finiteBall_card_bound (r : X → X → Prop) (x : X) (S : Finset X) (n : ℕ) :
    (FiniteBall r x S n).card≤S.card :=
  Finset.card_le_card (fun y hy=>(finiteBall_mem r x S n y).mp hy |>.1)

theorem finiteBall_eq_imp_stage (r : X → X → Prop) (x : X) (S : Finset X)
    (hS : ∀ y,Relation.ReflTransGen r x y → y∈S) (n : ℕ)
    (he : FiniteBall r x S n=FiniteBall r x S (n+1)) :
    ∀ y,Reach r (n+1) x y → Reach r n x y := by
  intro y hy
  have hmem := (finiteBall_mem r x S (n+1) y).mpr ⟨hS y (reach_to_rtc r (n+1) hy),hy⟩
  rw [←he] at hmem
  exact (finiteBall_mem r x S n y).mp hmem |>.2

theorem finiteBall_growth (r : X → X → Prop) (x : X) (S : Finset X)
    (hx : x∈S) (n : ℕ)
    (hne : ∀ j<n,FiniteBall r x S j≠FiniteBall r x S (j+1)) :
    n+1≤(FiniteBall r x S n).card := by
  induction n with
  | zero => rw [finiteBall_initial r x S hx]
  | succ n ih =>
    have hi := ih (fun j hj=>hne j (by omega))
    have hlt : (FiniteBall r x S n).card < (FiniteBall r x S (n+1)).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
        ⟨finiteBall_mono r x S (Nat.le_succ n),hne n (Nat.lt_succ_self _)⟩)
    change n+1+1≤(FiniteBall r x S (n+1)).card
    omega

theorem finite_reach_stabilizes (r : X → X → Prop) (x : X) (S : Finset X)
    (hS : ∀ y,Relation.ReflTransGen r x y → y∈S) (y : X) :
    Reach r (S.card-1) x y ↔ Relation.ReflTransGen r x y := by
  have hx : x∈S := hS x Relation.ReflTransGen.refl
  have hex : ∃ j<S.card,FiniteBall r x S j=FiniteBall r x S (j+1) := by
    by_contra h
    push_neg at h
    have hl := finiteBall_growth r x S hx S.card h
    have hu := finiteBall_card_bound r x S S.card
    omega
  obtain ⟨j,hj,he⟩ := hex
  constructor
  · exact reach_to_rtc r _
  · intro hy
    have hj' : j≤S.card-1 := by omega
    exact reach_mono r hj' ((reach_stage_eq_all r j x (finiteBall_eq_imp_stage r x S hS j he) y).mpr hy)

theorem uniform_bound_stabilization (r : X → X → Prop) (N : ℕ)
    (hS : ∀ x,∃ S : Finset X,S.card≤N ∧ ∀ y,Relation.ReflTransGen r x y → y∈S) :
    ∀ x y,Reach r (N-1) x y ↔ Relation.ReflTransGen r x y := by
  intro x y
  obtain ⟨S,hcard,hs⟩ := hS x
  constructor
  · exact reach_to_rtc r _
  · intro h
    exact reach_mono r (Nat.sub_le_sub_right hcard 1) ((finite_reach_stabilizes r x S hs y).mpr h)

theorem compatible_finite_fibers_bound {Y : Type*} (r : X → X → Prop) (q : X → Y)
    (hq : ∀ x y,r x y → q x=q y) (N : ℕ)
    (hf : ∀ x,∃ S : Finset X,S.card≤N ∧ ∀ y,q y=q x → y∈S) :
    ∀ x y,Reach r (N-1) x y ↔ Relation.ReflTransGen r x y := by
  apply uniform_bound_stabilization
  intro x
  obtain ⟨S,hcard,hs⟩ := hf x
  refine ⟨S,hcard,?_⟩
  intro y hr
  apply hs y
  induction hr with
  | refl => rfl
  | tail _ he ih => exact (hq _ _ he).symm.trans ih

end Paths


section ObservableRelation
variable {X Y I V : Type*}

def Compatible (r : X → X → Prop) (f : X → V) : Prop :=
  ∀ x y,r x y → f x=f y

theorem compatible_rtc_iff (r : X → X → Prop) (f : X → V) :
    Compatible r f ↔ ∀ x y,Relation.ReflTransGen r x y → f x=f y := by
  constructor
  · intro h x y hy
    induction hy with
    | refl => rfl
    | tail _ he ih => exact ih.trans (h _ _ he)
  · intro h x y hr
    exact h x y (Relation.ReflTransGen.single hr)

def ObservableEq (F : Set (X → V)) (x y : X) : Prop :=
  ∀ f∈F,f x=f y

theorem observableEq_refl (F : Set (X → V)) (x : X) : ObservableEq F x x :=
  fun _ _=>rfl

theorem observableEq_symm (F : Set (X → V)) {x y : X}
    (h : ObservableEq F x y) : ObservableEq F y x :=
  fun f hf=>(h f hf).symm

theorem observableEq_trans (F : Set (X → V)) {x y z : X}
    (h : ObservableEq F x y) (h' : ObservableEq F y z) : ObservableEq F x z :=
  fun f hf=>(h f hf).trans (h' f hf)

theorem path_implies_observable_eq (r : X → X → Prop) (F : Set (X → V))
    (hF : ∀ f∈F,Compatible r f) {x y : X}
    (h : Relation.ReflTransGen r x y) : ObservableEq F x y :=
  fun f hf => (compatible_rtc_iff r f).mp (hF f hf) x y h

theorem exact_class_profile_iff (r : X → X → Prop) (F : Set (X → V))
    (hF : ∀ f∈F,Compatible r f) :
    (∀ x y,ObservableEq F x y ↔ Relation.ReflTransGen r x y) ↔
      ∀ x y,¬ Relation.ReflTransGen r x y → ∃ f∈F,f x≠f y := by
  classical
  constructor
  · intro h x y hxy
    by_contra hn
    apply hxy
    apply (h x y).mp
    intro f hf
    by_contra hneq
    exact hn ⟨f,hf,hneq⟩
  · intro h x y
    constructor
    · intro he
      by_contra hn
      obtain ⟨f,hf,hne⟩ := h x y hn
      exact hne (he f hf)
    · exact path_implies_observable_eq r F hF

def KernelEq (q : X → Y) (x y : X) : Prop := q x=q y

theorem compatible_quotient_contains_paths (r : X → X → Prop) (q : X → Y)
    (hq : Compatible r q) : ∀ x y,Relation.ReflTransGen r x y → KernelEq q x y :=
  (compatible_rtc_iff r q).mp hq

theorem factor_through_surjective_exact (q : X → Y) (f : X → V)
    (hq : Function.Surjective q)
    (hf : ∀ x y,KernelEq q x y → f x=f y) :
    ∃! g : Y → V,∀ x,g (q x)=f x := by
  classical
  have hq' := hq
  choose p hp using hq'
  let g := fun y=>f (p y)
  refine ⟨g,?_,?_⟩
  · intro x
    exact hf _ _ (hp (q x))
  · intro g' hg'
    funext y
    obtain ⟨x,rfl⟩ := hq y
    exact (hg' x).trans (hf _ _ (hp (q x))).symm

end ObservableRelation

section CommonRing
variable {A B C R S : Type*}
variable [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing S]

def EqualizerRing (l r : B →+* C) : Subring B where
  carrier := {x | l x=r x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro x y hx hy; change l x=r x at hx; change l y=r y at hy; simp [hx,hy]
  mul_mem' := by intro x y hx hy; change l x=r x at hx; change l y=r y at hy; simp [hx,hy]
  neg_mem' := by intro x hx; change l x=r x at hx; simp [hx]

theorem equalizer_membership (l r : B →+* C) (x : B) :
    x∈EqualizerRing l r ↔ l x=r x := Iff.rfl

theorem compatible_ring_factor (l r : B →+* C) (f : A →+* B)
    (h : ∀ a,l (f a)=r (f a)) :
    ∃! g : A →+* EqualizerRing l r,
      ∀ a,(g a : B)=f a := by
  let g : A →+* EqualizerRing l r :=
    RingHom.codRestrict f (EqualizerRing l r) (fun a=>h a)
  refine ⟨g,fun _=>rfl,?_⟩
  intro g' hg'
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact hg' a

theorem noetherian_span_finite_subset [IsNoetherianRing R] (D : Set R) :
    ∃ T : Finset R,(T : Set R)⊆D ∧ Ideal.span (T : Set R)=Ideal.span D := by
  classical
  have hfg := IsNoetherian.noetherian (Ideal.span D : Submodule R R)
  obtain ⟨L,hL⟩ := hfg
  have hmem : ∀ x∈L,x∈Ideal.span D := by
    intro x hx
    rw [←hL]
    exact Submodule.subset_span hx
  have hsmall : ∀ x∈L,∃ U : Finset R,(U : Set R)⊆D ∧ x∈Ideal.span (U : Set R) :=
    fun x hx=>Submodule.mem_span_finite_of_mem_span (hmem x hx)
  choose U hUD hU using hsmall
  let T := L.attach.biUnion fun x=>U x x.property
  have hTD : (T : Set R)⊆D := by
    intro x hx
    obtain ⟨y,_,hxy⟩ := Finset.mem_biUnion.mp hx
    exact hUD y y.property hxy
  refine ⟨T,hTD,le_antisymm (Ideal.span_mono hTD) ?_⟩
  change (Ideal.span D : Submodule R R) ≤ Ideal.span (T : Set R)
  rw [←hL]
  apply Submodule.span_le.mpr
  intro x hx
  apply (Ideal.span_mono ?_ : Ideal.span (U x hx : Set R) ≤ Ideal.span (T : Set R)) (hU x hx)
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,hy⟩

theorem finite_difference_test_exact [IsNoetherianRing R] (f g : B →+* R)
    (D : Set B) :
    ∃ L : Finset B,(L : Set B)⊆D ∧
      Ideal.span ((fun b=>f b-g b) '' (L : Set B)) =
      Ideal.span ((fun b=>f b-g b) '' D) := by
  classical
  let h := fun b=>f b-g b
  obtain ⟨T,hT,he⟩ := noetherian_span_finite_subset (h '' D)
  have hsmall : ∀ t∈T,∃ b∈D,h b=t := fun t ht=>hT ht
  choose b hb hbt using hsmall
  let L := T.attach.image fun (t : {t // t∈T})=>b t.val t.property
  have hLD : (L : Set B)⊆D := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact hb t.val t.property
  have hi : h '' (L : Set B)=(T : Set R) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      rw [hbt u.val u.property]
      exact u.property
    · intro ht
      exact ⟨b t ht,Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_attach _ _,rfl⟩,hbt t ht⟩
  exact ⟨L,hLD,by change Ideal.span (h '' (L : Set B))=Ideal.span (h '' D); rw [hi,he]⟩

theorem same_difference_ideal_same_probe (f g : B →+* R) (D E : Set B)
    (h : Ideal.span ((fun b=>f b-g b) '' D) =
      Ideal.span ((fun b=>f b-g b) '' E))
    (q : R →+* S) :
    (∀ b∈D,q (f b)=q (g b)) ↔ ∀ b∈E,q (f b)=q (g b) := by
  have aux : ∀ F : Set B,
    (∀ b∈F,q (f b)=q (g b)) ↔
      Ideal.span ((fun b=>f b-g b) '' F)≤RingHom.ker q := by
    intro F
    rw [Ideal.span_le]
    constructor
    · intro hf x hx
      obtain ⟨b,hb,rfl⟩ := hx
      change f b-g b ∈ RingHom.ker q
      rw [RingHom.mem_ker,map_sub,hf b hb,sub_self]
    · intro h b hb
      have hz := h (show f b-g b∈(fun b=>f b-g b) '' F from ⟨b,hb,rfl⟩)
      change f b-g b ∈ RingHom.ker q at hz
      rw [RingHom.mem_ker,map_sub,sub_eq_zero] at hz
      exact hz
  rw [aux D,aux E,h]

theorem noetherian_finite_tests_all_probes [IsNoetherianRing R] (f g : B →+* R)
    (D : Set B) :
    ∃ L : Finset B,(L : Set B)⊆D ∧
      ∀ q : R →+* S,(∀ b∈L,q (f b)=q (g b)) ↔ ∀ b∈D,q (f b)=q (g b) := by
  obtain ⟨L,hL,he⟩ := finite_difference_test_exact f g D
  exact ⟨L,hL,same_difference_ideal_same_probe f g (L : Set B) D he⟩

end CommonRing


section IntegralSections
variable {A B : Type*} [CommRing A] [CommRing B]
variable [Nontrivial A] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]

theorem integral_retraction_kernel_zero (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    RingHom.ker s=⊥ := by
  apply Ideal.eq_bot_of_comap_eq_bot (R:=A) (S:=B)
  ext a
  rw [Ideal.mem_comap,RingHom.mem_ker,hs a,Ideal.mem_bot]

theorem integral_retraction_injective (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    Function.Injective s := by
  intro x y h
  have he : x-y∈RingHom.ker s := by
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [integral_retraction_kernel_zero s hs,Ideal.mem_bot,sub_eq_zero] at he
  exact he

theorem integral_retraction_bijective (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    Function.Bijective s :=
  ⟨integral_retraction_injective s hs,fun a=>⟨algebraMap A B a,hs a⟩⟩

theorem integral_section_is_two_sided (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    Function.RightInverse s (algebraMap A B) := by
  intro x
  apply integral_retraction_injective s hs
  exact hs (s x)

theorem integral_retractions_unique (s t : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B))
    (ht : Function.LeftInverse t (algebraMap A B)) : s=t := by
  apply RingHom.ext
  intro b
  rw [←integral_section_is_two_sided s hs b]
  rw [hs (s b),ht (s b)]

end IntegralSections

section PolynomialGrade
variable {K : Type*} [Field K]

theorem root_iff_mutual_power_divisibility (P Q : Polynomial K) (d : ℕ)
    (hQP : Q∣P) (hPQ : P∣Q^d) (x : K) :
    P.IsRoot x ↔ Q.IsRoot x := by
  rw [Polynomial.IsRoot.def,Polynomial.IsRoot.def]
  constructor
  · intro h
    have he := Polynomial.eval_dvd (x:=x) hPQ
    rw [h,zero_dvd_iff,Polynomial.eval_pow] at he
    exact pow_eq_zero he
  · intro h
    have he := Polynomial.eval_dvd (x:=x) hQP
    rwa [h,zero_dvd_iff] at he

theorem specialized_roots_same {R : Type*} [CommRing R] (p q : Polynomial R) (d : ℕ)
    (hpq : q∣p) (hqp : p∣q^d) (f : R→+*K) (x : K) :
    (p.map f).IsRoot x ↔ (q.map f).IsRoot x := by
  apply root_iff_mutual_power_divisibility _ _ d
  · obtain ⟨r,hr⟩ := hpq
    exact ⟨r.map f,by rw [hr,Polynomial.map_mul]⟩
  · obtain ⟨r,hr⟩ := hqp
    exact ⟨r.map f,by rw [←Polynomial.map_pow,hr,Polynomial.map_mul]⟩

theorem injective_root_bound {X : Type*} (S : Finset X) (f : X→K) (p : Polynomial K)
    (hp : p≠0) (hinj : Set.InjOn f (S : Set X))
    (hr : ∀ x∈S,p.IsRoot (f x)) : S.card≤p.natDegree := by
  classical
  have hsub : S.image f ⊆ p.roots.toFinset := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hr x hx))
  calc
    S.card=(S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _≤p.roots.toFinset.card := Finset.card_le_card hsub
    _≤p.roots.card := Multiset.toFinset_card_le _
    _≤p.natDegree := Polynomial.card_roots' _

theorem monic_injective_root_bound {X : Type*} (S : Finset X) (f : X→K)
    (p : Polynomial K) (hp : p.Monic)
    (hinj : Set.InjOn f (S : Set X))
    (hr : ∀ x∈S,p.IsRoot (f x)) : S.card≤p.natDegree :=
  injective_root_bound S f p hp.ne_zero hinj hr

theorem class_polynomials_distinguish {X : Type*} (r : X→X→Prop)
    (F : Set (X→K)) (p : (X→K)→X→Polynomial K)
    (hr : ∀ f∈F,∀ x a,(p f x).IsRoot a ↔ ∃ y,Relation.ReflTransGen r x y ∧ f y=a)
    (hsep : ∀ x y,¬ Relation.ReflTransGen r x y →
      ∃ f∈F,(∀ z,Relation.ReflTransGen r x z → f z=0) ∧
        (∀ z,Relation.ReflTransGen r y z → f z=1))
    (x y : X) (hxy : ¬ Relation.ReflTransGen r x y) :
    ∃ f∈F,p f x≠p f y := by
  obtain ⟨f,hf,hx,hy⟩ := hsep x y hxy
  refine ⟨f,hf,?_⟩
  intro he
  have hz : (p f x).IsRoot 0 := (hr f hf x 0).mpr
    ⟨x,Relation.ReflTransGen.refl,hx x Relation.ReflTransGen.refl⟩
  rw [he] at hz
  obtain ⟨z,hz,hfz⟩ := (hr f hf y 0).mp hz
  exact zero_ne_one (hfz.symm.trans (hy z hz))

theorem root_support_fiber_size_bound {X : Type*} (r : X→X→Prop)
    (F : Set (X→K)) (p : (X→K)→X→Polynomial K) (d : ℕ)
    (hmon : ∀ f∈F,∀ x,(p f x).Monic)
    (hdegree : ∀ f∈F,∀ x,(p f x).natDegree≤d)
    (hroot : ∀ f∈F,∀ x y,Relation.ReflTransGen r x y → (p f x).IsRoot (f y))
    (hsep : ∀ S : Finset X,∃ f∈F,Set.InjOn f (S : Set X))
    (x : X) (S : Finset X) (hS : ∀ y∈S,Relation.ReflTransGen r x y) :
    S.card≤d := by
  obtain ⟨f,hf,hinj⟩ := hsep S
  exact (monic_injective_root_bound S f (p f x) (hmon f hf x) hinj
    (fun y hy=>hroot f hf x y (hS y hy))).trans (hdegree f hf x)

end PolynomialGrade

section ActualWitnesses
variable {B W K : Type*}

def SectionOn (f : W→B) (A : Set B) (s : B→W) : Prop :=
  ∀ b∈A,f (s b)=b

def AllowedSection (f : W→B) (A : Set B) (L : Set W) (s : B→W) : Prop :=
  SectionOn f A s ∧ ∀ b∈A,s b∈L

theorem sections_patch (f : W→B) (A C : Set B) (L : Set W)
    (s t : B→W) (hs : AllowedSection f A L s) (ht : AllowedSection f C L t) :
    ∃ u,AllowedSection f (A∪C) L u := by
  classical
  let u := fun b=>if b∈A then s b else t b
  refine ⟨u,?_,?_⟩
  · intro b hb
    by_cases h : b∈A
    · simpa [u,h] using hs.1 b h
    · have hC : b∈C := hb.elim (fun ha=>False.elim (h ha)) id
      simpa [u,h] using ht.1 b hC
  · intro b hb
    by_cases h : b∈A
    · simpa [u,h] using hs.2 b h
    · have hC : b∈C := hb.elim (fun ha=>False.elim (h ha)) id
      simpa [u,h] using ht.2 b hC

theorem finite_section_component_choice (f : W→B) (A : Set B)
    (S : Set (B→W)) (L : B→Set W)
    (hsec : ∀s∈S,SectionOn f A s) :
    (∃s∈S,∀b∈A,s b∈L b) ↔
      ∃s,SectionOn f A s ∧ s∈S ∧ ∀b∈A,s b∈L b := by
  exact ⟨fun ⟨s,hs,hL⟩=>⟨s,hsec s hs,hs,hL⟩,fun ⟨s,_,hs,hL⟩=>⟨s,hs,hL⟩⟩

def FixedRecord (a : K→W→W) (w : W) : Prop := ∀ k,a k w=w

theorem fixed_witness_exact_image (f : W→B) (a : K→W→W) (b : B) :
    b∈f '' {w | FixedRecord a w} ↔ ∃ w,f w=b ∧ FixedRecord a w := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,rfl,hw⟩
  · rintro ⟨w,hw,hfix⟩
    exact ⟨w,hfix,hw⟩

theorem fixed_target_marginals_not_enough
    {A C : Type*} (f : W→A) (g : W→C) (act : K→W→W)
    (a : A) (c : C)
    (ha : ∃w,f w=a ∧ FixedRecord act w)
    (hc : ∃w,g w=c ∧ FixedRecord act w)
    (hbad : ∀w,f w=a → g w=c → ¬ FixedRecord act w) :
    a∈f '' {w | FixedRecord act w} ∧
      c∈g '' {w | FixedRecord act w} ∧
      (a,c)∉(fun w=>(f w,g w)) '' {w | FixedRecord act w} := by
  refine ⟨(fixed_witness_exact_image f act a).mpr ha,(fixed_witness_exact_image g act c).mpr hc,?_⟩
  rintro ⟨w,hw,he⟩
  exact hbad w (congrArg Prod.fst he) (congrArg Prod.snd he) hw

end ActualWitnesses


section ComponentSections
variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
variable [Algebra A B] [Algebra.IsIntegral A B]

theorem prime_below_section_kernel_exact (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B))
    (J : Ideal B) [J.IsPrime] (hJ : J≤RingHom.ker s) :
    J=RingHom.ker s := by
  letI : Algebra.IsIntegral A (B ⧸ J) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ A J) (Ideal.Quotient.mkₐ_surjective A J)
  letI : IsDomain (B ⧸ J) := Ideal.Quotient.isDomain J
  let t : B ⧸ J→+*A := Ideal.Quotient.lift J s
    (fun x hx=>RingHom.mem_ker.mp (hJ hx))
  have ht : Function.LeftInverse t (algebraMap A (B ⧸ J)) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A B (B ⧸ J),Ideal.Quotient.algebraMap_eq]
    change s (algebraMap A B a)=a
    exact hs a
  have tinj := integral_retraction_injective t ht
  apply le_antisymm hJ
  intro x hx
  have hzero : s x=0 := RingHom.mem_ker.mp hx
  have he : (Ideal.Quotient.mk J) x=0 := by
    apply tinj
    change s x=t 0
    rw [hzero,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem section_kernel_is_minimal_prime (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    RingHom.ker s∈(⊥:Ideal B).minimalPrimes := by
  letI : (RingHom.ker s).IsPrime := RingHom.ker_isPrime s
  refine ⟨⟨inferInstance,bot_le⟩,?_⟩
  intro J hJ hle
  letI : J.IsPrime := hJ.1
  exact (prime_below_section_kernel_exact s hs J hle).ge

theorem section_exact_component_bijective (s : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B)) :
    Function.Bijective (algebraMap A (B ⧸ RingHom.ker s)) := by
  let t : B ⧸ RingHom.ker s→+*A := Ideal.Quotient.lift _ s (fun x hx=>RingHom.mem_ker.mp hx)
  have ht : Function.LeftInverse t (algebraMap A (B ⧸ RingHom.ker s)) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A B (B ⧸ RingHom.ker s),Ideal.Quotient.algebraMap_eq]
    exact hs a
  refine ⟨ht.injective,?_⟩
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  use s b
  rw [IsScalarTower.algebraMap_apply A B (B ⧸ RingHom.ker s),Ideal.Quotient.algebraMap_eq]
  have hzero : algebraMap A B (s b)-b∈RingHom.ker s := by
    rw [RingHom.mem_ker,map_sub,hs,sub_self]
  have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hzero
  rwa [map_sub,sub_eq_zero] at hq

theorem sections_same_kernel_equal (s t : B→+*A)
    (hs : Function.LeftInverse s (algebraMap A B))
    (ht : Function.LeftInverse t (algebraMap A B))
    (he : RingHom.ker s=RingHom.ker t) : s=t := by
  apply RingHom.ext
  intro b
  have hz : algebraMap A B (s b)-b ∈RingHom.ker s := by
    rw [RingHom.mem_ker,map_sub,hs,sub_self]
  rw [he,RingHom.mem_ker,map_sub,ht,sub_eq_zero] at hz
  exact hz

end ComponentSections

section NormalBirational
variable {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [Field K]
variable [Algebra A B] [Algebra.IsIntegral A B] [Algebra A K] [IsFractionRing A K]
variable [IsIntegrallyClosed A]

theorem normal_integral_embedding_surjective (e : B→ₐ[A] K)
    (he : Function.Injective e) : Function.Surjective (algebraMap A B) := by
  intro b
  have hi : IsIntegral A (e b) := (Algebra.IsIntegral.isIntegral (R:=A) b).map e
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨a,he (by simpa using ha)⟩

theorem normal_integral_birational_bijective (e : B→ₐ[A] K)
    (he : Function.Injective e) : Function.Bijective (algebraMap A B) := by
  refine ⟨?_,normal_integral_embedding_surjective e he⟩
  intro a a' h
  apply IsFractionRing.injective A K
  simpa only [AlgHom.commutes] using congrArg e h

end NormalBirational

section InfiniteTranslation
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem polynomial_constant_from_integer_values (p : Polynomial R) (c : R)
    (h : ∀ n : ℤ,p.eval (n:R)=c) : p=Polynomial.C c := by
  have he : p-Polynomial.C c=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Int.cast_injective (α:=R))).mono
    rintro x ⟨n,rfl⟩
    rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self]
  exact sub_eq_zero.mp he

theorem integer_step_bound (x y : ℤ) (n : ℕ)
    (h : Reach (fun a b : ℤ=>b=a+1 ∨ b=a-1) n x y) :
    x-(n:ℤ)≤y ∧ y≤x+(n:ℤ) := by
  induction n generalizing y with
  | zero =>
    have he : x=y := h
    subst y
    simp
  | succ n ih =>
    rcases h with h | ⟨z,hz,he⟩
    · obtain ⟨hlo,hhi⟩ := ih y h
      push_cast
      omega
    · obtain ⟨hlo,hhi⟩ := ih z hz
      rcases he with h | h <;> push_cast <;> omega

theorem integer_positive_walk (x : ℤ) (n : ℕ) :
    Reach (fun a b : ℤ=>b=a+1∨b=a-1) n x (x+(n:ℤ)) := by
  induction n with
  | zero => simp [Reach]
  | succ n ih =>
    apply reach_tail _ n ih
    left
    push_cast
    ring

theorem integer_step_never_stable (n : ℕ) :
    ¬ ∀ x y : ℤ,Reach (fun a b : ℤ=>b=a+1∨b=a-1) (n+1) x y →
      Reach (fun a b : ℤ=>b=a+1∨b=a-1) n x y := by
  intro h
  have hr := h 0 ((n+1:ℕ):ℤ) (by simpa using integer_positive_walk 0 (n+1))
  have hb := integer_step_bound 0 _ n hr
  push_cast at hb
  omega

end InfiniteTranslation

section GenericBoundary
variable {X I : Type*} [TopologicalSpace X]

theorem dense_component_test_global (C : I→Set X) (A R : Set X)
    (hR : IsClosed R) (hD : ∀ i,C i⊆closure (C i∩A))
    (hGood : ∀ i,C i∩A⊆R) :
    (⋃ i,C i)⊆R := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact closure_minimal (hGood i) hR (hD i hi)

end GenericBoundary


section RelativeLinearGrades
variable {K V Z W B : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

def FiberSeparates (q : W→B) (v : W→V) (L : V→ₗ[K]Z) : Prop :=
  ∀ x y,q x=q y → L (v x)=L (v y) → x=y

def ActualDifferences (q : W→B) (v : W→V) : Set V :=
  {d | ∃ x y,q x=q y ∧ x≠y ∧ d=v x-v y}

theorem exact_fiber_difference_test (q : W→B) (v : W→V) (L : V→ₗ[K]Z) :
    FiberSeparates q v L ↔ ∀ d∈ActualDifferences q v,L d≠0 := by
  constructor
  · intro h d hd hz
    obtain ⟨x,y,hq,hne,rfl⟩ := hd
    rw [map_sub,sub_eq_zero] at hz
    exact hne (h x y hq hz)
  · intro h x y hq hL
    by_contra hn
    exact h _ ⟨x,y,hq,hn,rfl⟩ (by rw [map_sub,hL,sub_self])

theorem original_collision_cannot_repair (q : W→B) (v : W→V) (L : V→ₗ[K] Z)
    (x y : W) (hq : q x=q y) (hv : v x=v y) (hne : x≠y) :
    ¬ FiberSeparates q v L :=
  fun h=>hne (h x y hq (congrArg L hv))

theorem covered_ray_directions_force_injective (q : W→B) (v : W→V) (L : V→ₗ[K] Z)
    (hCover : ∀ d : V,d≠0 → ∃ a : K,a≠0 ∧ a • d∈ActualDifferences q v)
    (hsep : FiberSeparates q v L) : Function.Injective L := by
  intro x y he
  by_contra hn
  have hne : x-y≠0 := sub_ne_zero.mpr hn
  obtain ⟨a,_,ha⟩ := hCover (x-y) hne
  have hz : L (a • (x-y))=0 := by rw [map_smul,map_sub,he,sub_self,smul_zero]
  exact ((exact_fiber_difference_test q v L).mp hsep _ ha) hz

theorem tangent_restriction_iff (T : Submodule K V) (L : V→ₗ[K] Z) :
    Function.Injective (L.comp T.subtype) ↔ Disjoint L.ker T := by
  rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff,Submodule.disjoint_def]
  constructor
  · intro h x hx ht
    let y : T := ⟨x,ht⟩
    have hy : y∈(L.comp T.subtype).ker := by
      apply LinearMap.mem_ker.mpr
      exact LinearMap.mem_ker.mp hx
    exact congrArg Subtype.val (h y hy)
  · intro h x hx
    apply Subtype.ext
    exact h x.1 (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)) x.2

theorem exact_cotangent_generation_iff (T : Submodule K V) (L : V→ₗ[K] Z) :
    Function.Surjective (L.comp T.subtype).dualMap ↔ Disjoint L.ker T :=
  LinearMap.dualMap_surjective_iff.trans (tangent_restriction_iff T L)

theorem point_and_cotangent_grade_exact (q : W→B) (v : W→V)
    (T : W→Submodule K V) (L : V→ₗ[K] Z) :
    (FiberSeparates q v L ∧ ∀ w,Function.Surjective (L.comp (T w).subtype).dualMap) ↔
      (∀ d∈ActualDifferences q v,L d≠0) ∧ ∀ w,Disjoint L.ker (T w) := by
  rw [exact_fiber_difference_test]
  exact and_congr_right fun _=>forall_congr' fun w=>exact_cotangent_generation_iff (T w) L

theorem full_relative_tangent_forces_injective (T : Submodule K V) (L : V→ₗ[K] Z)
    (hT : T=⊤) (h : Function.Surjective (L.comp T.subtype).dualMap) :
    Function.Injective L := by
  have hd := (exact_cotangent_generation_iff T L).mp h
  rw [hT,disjoint_top] at hd
  exact LinearMap.ker_eq_bot.mp hd

end RelativeLinearGrades

section FiniteModuleGrade
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]

theorem finite_noetherian_kernel_presentation [IsNoetherian R M] (d : M→ₗ[R]N) :
    (LinearMap.ker d).FG := IsNoetherian.noetherian _

end FiniteModuleGrade

end AlgebraicCommonDoctrine
