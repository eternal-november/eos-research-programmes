import Mathlib
set_option autoImplicit false
namespace InvariantSecondJet

section Gauge
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def GaugeEq (N : AddSubgroup A) (x y : A) : Prop := y - x ∈ N

theorem gauge_refl (N : AddSubgroup A) (x : A) : GaugeEq N x x := by
  simp [GaugeEq]

theorem gauge_symm (N : AddSubgroup A) {x y : A} (h : GaugeEq N x y) :
    GaugeEq N y x := by
  have e : x-y = -(y-x) := by abel
  rw [GaugeEq,e]
  exact N.neg_mem h

theorem gauge_trans (N : AddSubgroup A) {x y z : A}
    (h : GaugeEq N x y) (k : GaugeEq N y z) : GaugeEq N x z := by
  have e : z-x = (y-x)+(z-y) := by abel
  rw [GaugeEq,e]
  exact N.add_mem h k

def gaugeSetoid (N : AddSubgroup A) : Setoid A where
  r := GaugeEq N
  iseqv := ⟨gauge_refl N,gauge_symm N,gauge_trans N⟩

theorem gauge_translation (N : AddSubgroup A) (x y : A) :
    GaugeEq N x y ↔ ∃ n ∈ N, y = x+n := by
  constructor
  · intro h
    exact ⟨y-x,h,by abel⟩
  · rintro ⟨n,hn,rfl⟩
    simpa [GaugeEq] using hn

theorem gauge_same_shift (N : AddSubgroup A) (x y c : A) :
    GaugeEq N (x+c) (y+c) ↔ GaugeEq N x y := by
  unfold GaugeEq
  have e : (y+c)-(x+c)=y-x := by abel
  rw [e]

theorem gauge_universal (N : AddSubgroup A) {Y : Type*} (f : A → Y) :
    (∃ g : Quotient (gaugeSetoid N) → Y, ∀ x, g (Quotient.mk _ x)=f x) ↔
    ∀ x y, GaugeEq N x y → f x=f y := by
  constructor
  · rintro ⟨g,hg⟩ x y h
    rw [←hg x,←hg y]
    exact congrArg g (Quotient.sound h)
  · intro h
    exact ⟨Quotient.lift f h,fun _ => rfl⟩

theorem gauge_factor_unique (N : AddSubgroup A) {Y : Type*}
    (f g : Quotient (gaugeSetoid N) → Y)
    (h : ∀ x : A, f (Quotient.mk _ x)=g (Quotient.mk _ x)) : f=g := by
  funext z
  refine Quotient.inductionOn z h

def Respects (N : AddSubgroup A) (M : AddSubgroup B) (L : A →+ B) : Prop :=
  ∀ n ∈ N, L n ∈ M

theorem affine_difference (L : A →+ B) (x y : A) (c : B) :
    (L y+c)-(L x+c)=L (y-x) := by
  rw [map_sub]
  abel

theorem affine_gauge_iff (N : AddSubgroup A) (M : AddSubgroup B) (L : A →+ B)
    (c : B) :
    (∀ x y, GaugeEq N x y → GaugeEq M (L x+c) (L y+c)) ↔ Respects N M L := by
  constructor
  · intro h n hn
    have e := h 0 n (by simpa [GaugeEq] using hn)
    simpa [GaugeEq,affine_difference] using e
  · intro h x y e
    rw [GaugeEq,affine_difference]
    exact h (y-x) e

theorem affine_choice_independent (M : AddSubgroup B) (L : A →+ B) {c d : B}
    (h : GaugeEq M c d) (x : A) : GaugeEq M (L x+c) (L x+d) := by
  unfold GaugeEq at *
  have e : (L x+d)-(L x+c)=d-c := by abel
  rwa [e]

theorem affine_comp (L : A →+ B) (J : B →+ C) (c : B) (d : C) (x : A) :
    J (L x+c)+d = (J.comp L) x + (J c+d) := by
  rw [map_add]
  change J (L x)+J c+d=J (L x)+(J c+d)
  abel

theorem affine_origin_change (L : A →+ B) (c : B) (x o : A) :
    (L x+c)-(L o+c)=L (x-o) := affine_difference L o x c

theorem covariant_origin_criterion (L : A →+ B) (c o : B) (t : A) :
    (∀ x, (L x+c)-o=L (x-t)) ↔ c=o-L t := by
  constructor
  · intro h
    have e := h 0
    simp at e
    calc c = (c-o)+o := by abel
      _ = o-L t := by rw [e]; abel
  · intro h x
    rw [h,map_sub]
    abel

end Gauge

section Cone
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def AddCone (K : Set A) : Prop := 0 ∈ K ∧ ∀ x y, x ∈ K → y ∈ K → x+y ∈ K

def QLe (N : AddSubgroup A) (K : Set A) (x y : A) : Prop :=
  ∃ n ∈ N, y-x+n ∈ K

theorem qle_refl (N : AddSubgroup A) (K : Set A) (h : AddCone K) (x : A) :
    QLe N K x x := by
  exact ⟨0,N.zero_mem,by simpa using h.1⟩

theorem qle_trans (N : AddSubgroup A) (K : Set A) (hc : AddCone K)
    {x y z : A} (h : QLe N K x y) (k : QLe N K y z) : QLe N K x z := by
  rcases h with ⟨n,hn,hx⟩
  rcases k with ⟨m,hm,hy⟩
  refine ⟨n+m,N.add_mem hn hm,?_⟩
  have e : z-x+(n+m)=(y-x+n)+(z-y+m) := by abel
  rw [e]
  exact hc.2 _ _ hx hy

theorem qle_gauge_forward (N : AddSubgroup A) (K : Set A) {x x' y y' : A}
    (hx : GaugeEq N x x') (hy : GaugeEq N y y') (h : QLe N K x y) :
    QLe N K x' y' := by
  rcases h with ⟨n,hn,he⟩
  refine ⟨n+(x'-x)-(y'-y),N.sub_mem (N.add_mem hn hx) hy,?_⟩
  have e : y'-x'+(n+(x'-x)-(y'-y))=y-x+n := by abel
  rwa [e]

theorem qle_gauge_iff (N : AddSubgroup A) (K : Set A) {x x' y y' : A}
    (hx : GaugeEq N x x') (hy : GaugeEq N y y') :
    QLe N K x y ↔ QLe N K x' y' := by
  exact ⟨qle_gauge_forward N K hx hy,
    qle_gauge_forward N K (gauge_symm N hx) (gauge_symm N hy)⟩

theorem qle_extends (N : AddSubgroup A) (K : Set A) {x y : A} (h : y-x ∈ K) :
    QLe N K x y := ⟨0,N.zero_mem,by simpa using h⟩

theorem qle_affine (N : AddSubgroup A) (M : AddSubgroup B) (K : Set A) (J : Set B)
    (L : A →+ B) (c : B) (hN : Respects N M L) (hK : ∀ v ∈ K, L v ∈ J)
    {x y : A} (h : QLe N K x y) : QLe M J (L x+c) (L y+c) := by
  rcases h with ⟨n,hn,hv⟩
  refine ⟨L n,hN n hn,?_⟩
  rw [affine_difference,←map_add]
  exact hK _ hv

theorem qle_translate (N : AddSubgroup A) (K : Set A) (x y c : A) :
    QLe N K (x+c) (y+c) ↔ QLe N K x y := by
  unfold QLe
  have e : (y+c)-(x+c)=y-x := by abel
  rw [e]

theorem qle_reflection_iff (N : AddSubgroup A) (M : AddSubgroup B)
    (K : Set A) (J : Set B) (L : A →+ B) (c : B) :
    (∀ x y, QLe M J (L x+c) (L y+c) → QLe N K x y) ↔
    ∀ z, (∃ m ∈ M, L z+m ∈ J) → ∃ n ∈ N, z+n ∈ K := by
  constructor
  · intro h z hz
    have h0 : QLe M J (L 0+c) (L z+c) := by
      unfold QLe
      rw [affine_difference,sub_zero]
      exact hz
    have hx := h 0 z h0
    simpa [QLe] using hx
  · intro h x y he
    unfold QLe at *
    rw [affine_difference] at he
    exact h (y-x) he

theorem cone_shift_iff (K : Set A) (hc : AddCone K) (v : A) :
    (∀ x, x ∈ K ↔ x+v ∈ K) ↔ v ∈ K ∧ -v ∈ K := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa using (h 0).mp hc.1
    · apply (h (-v)).mpr
      simpa using hc.1
  · rintro ⟨hv,hn⟩ x
    constructor
    · intro hx
      exact hc.2 _ _ hx hv
    · intro hx
      have e := hc.2 _ _ hx hn
      simpa using e

theorem pointed_sign_shift_forces_zero (N : AddSubgroup A) (K : Set A)
    (hc : AddCone K) (hp : ∀ v ∈ K, -v ∈ K → v=0) :
    (∀ n ∈ N, ∀ x, x ∈ K ↔ x+n ∈ K) ↔ ∀ n ∈ N, n=0 := by
  constructor
  · intro h n hn
    have v := (cone_shift_iff K hc n).mp (h n hn)
    exact hp n v.1 v.2
  · intro h n hn x
    rw [h n hn,add_zero]

end Cone

section JetRecord
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
def QuadResponse (L : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (p : V) : W :=
  L p+B p p

theorem quad_shift (L : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hs : ∀ x y, B x y = B y x) (p h : V) :
    QuadResponse L B (p+h) - QuadResponse L B p =
      L h + (2:ℝ) • B p h + B h h := by
  simp only [QuadResponse,map_add,LinearMap.add_apply,hs h p,two_smul]
  abel

theorem quadratic_invisible_direction (L : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hs : ∀ x y, B x y=B y x) (h : V) :
    (∀ p, QuadResponse L B (p+h)=QuadResponse L B p) ↔
      L h=0 ∧ ∀ p, B p h=0 := by
  constructor
  · intro inv
    have base := quad_shift L B hs 0 h
    rw [inv 0,sub_self] at base
    have hb : L h+B h h=0 := by simpa using base.symm
    have van (p : V) : B p h=0 := by
      have e := quad_shift L B hs p h
      rw [inv p,sub_self] at e
      have q : (2:ℝ) • B p h = 0 := by
        calc
          (2:ℝ) • B p h = (2:ℝ) • B p h + 0 := by simp
          _ = (2:ℝ) • B p h+(L h+B h h) := by rw [hb]
          _ = L h+(2:ℝ) • B p h+B h h := by abel
          _ = 0 := e.symm
      exact (smul_eq_zero.mp q).resolve_left (by norm_num)
    exact ⟨by simpa [van h] using hb,van⟩
  · rintro ⟨hl,hb⟩ p
    have e := quad_shift L B hs p h
    rw [hl,hb p,hb h] at e
    simp at e
    exact sub_eq_zero.mp e

theorem quadratic_record_iff (L : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hs : ∀ x y, B x y=B y x) (R : V →ₗ[ℝ] U) :
    (∀ p q, R p=R q → QuadResponse L B p=QuadResponse L B q) ↔
    ∀ h, R h=0 → L h=0 ∧ ∀ p, B p h=0 := by
  constructor
  · intro keep h hh
    apply (quadratic_invisible_direction L B hs h).mp
    intro p
    apply keep
    rw [map_add,hh,add_zero]
  · intro invisible p q e
    have h0 : R (q-p)=0 := by rw [map_sub,←e,sub_self]
    have h := (quadratic_invisible_direction L B hs (q-p)).mpr (invisible _ h0) p
    have hp : p+(q-p)=q := by abel
    rw [hp] at h
    exact h.symm

theorem quadratic_linear_part_necessary (L : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hs : ∀ x y, B x y=B y x)
    (h : V) (hyp : ∀ p, QuadResponse L B (p+h)=QuadResponse L B p) : L h=0 :=
  ((quadratic_invisible_direction L B hs h).mp hyp).1

theorem quadratic_radical_necessary (L : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hs : ∀ x y, B x y=B y x)
    (h p : V) (hyp : ∀ p, QuadResponse L B (p+h)=QuadResponse L B p) :
    B p h=0 := ((quadratic_invisible_direction L B hs h).mp hyp).2 p

theorem quadratic_zero_record_iff (L : V →ₗ[ℝ] W)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (hs : ∀ x y, B x y=B y x) :
    (∀ p q, QuadResponse L B p=QuadResponse L B q) ↔
    (∀ h, L h=0) ∧ (∀ p h, B p h=0) := by
  constructor
  · intro e
    refine ⟨?_,?_⟩
    · intro h
      exact quadratic_linear_part_necessary L B hs h (fun p => e _ _)
    · intro p h
      exact quadratic_radical_necessary L B hs h p (fun p => e _ _)
  · rintro ⟨hl,hb⟩ p q
    simp [QuadResponse,hl,hb]

end JetRecord

section Planar
def Q2 (a b c x y : ℝ) : ℝ := a*x^2+b*x*y+c*y^2

def FourLine (a b c d e f : ℝ) : Prop :=
  Q2 d e f 1 0=0 ∧ Q2 a b c 0 1=0 ∧
  Q2 a b c 1 1=Q2 d e f 1 1 ∧
  Q2 a b c 1 (-1)+Q2 d e f 1 (-1)=0

theorem four_line_coefficients (a b c d e f : ℝ) :
    FourLine a b c d e f ↔ c=0 ∧ d=0 ∧ e=a ∧ f=b := by
  unfold FourLine Q2
  norm_num
  constructor
  · rintro ⟨hd,hc,h1,h2⟩
    exact ⟨hc,hd,by linarith,by linarith⟩
  · rintro ⟨hc,hd,he,hf⟩
    exact ⟨hd,hc,by linarith,by linarith⟩

theorem four_line_radial_first (a b c d e f x y : ℝ) (h : FourLine a b c d e f) :
    Q2 a b c x y=x*(a*x+b*y) := by
  rcases (four_line_coefficients _ _ _ _ _ _).mp h with ⟨hc,_,_,_⟩
  rw [hc]
  unfold Q2
  ring

theorem four_line_radial_second (a b c d e f x y : ℝ) (h : FourLine a b c d e f) :
    Q2 d e f x y=y*(a*x+b*y) := by
  rcases (four_line_coefficients _ _ _ _ _ _).mp h with ⟨_,hd,he,hf⟩
  rw [hd,he,hf]
  unfold Q2
  ring

theorem all_radial_four_line (a b : ℝ) : FourLine a b 0 0 a b :=
  (four_line_coefficients _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩

theorem radial_dot (a b p q x y : ℝ) :
    p*Q2 a b 0 x y+q*Q2 0 a b x y=(p*x+q*y)*(a*x+b*y) := by
  unfold Q2
  ring

theorem four_line_kernel_retention (a b c d e f p q x y : ℝ)
    (h : FourLine a b c d e f) (hp : p*x+q*y=0) :
    p*Q2 a b c x y+q*Q2 d e f x y=0 := by
  rw [four_line_radial_first _ _ _ _ _ _ _ _ h,
      four_line_radial_second _ _ _ _ _ _ _ _ h]
  calc
    p*(x*(a*x+b*y))+q*(y*(a*x+b*y))=(p*x+q*y)*(a*x+b*y) := by ring
    _=0 := by rw [hp,zero_mul]

theorem q2_factor_coefficients (p q u v x y : ℝ) :
    Q2 (p*u) (p*v+q*u) (q*v) x y=(p*x+q*y)*(u*x+v*y) := by
  unfold Q2
  ring

theorem q2_kernel_factor_iff (p q a b c : ℝ) (hn : p≠0 ∨ q≠0) :
    Q2 a b c (-q) p=0 ↔ ∃ u v, a=p*u ∧ b=p*v+q*u ∧ c=q*v := by
  constructor
  · intro h
    by_cases hp : p=0
    · subst p
      have hq : q≠0 := hn.resolve_left (by simp)
      have hz : a*q^2=0 := by
        calc a*q^2=Q2 a b c (-q) 0 := by unfold Q2; ring
          _=0 := h
      have ha : a=0 := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 2 hq)
      refine ⟨b/q,c/q,by simp [ha],?_,?_⟩
      · field_simp [hq]
        ring
      · field_simp [hq]
    · let u := a/p
      let v := (b-q*u)/p
      have ha : a=p*u := by dsimp [u]; field_simp [hp]
      have hb : b=p*v+q*u := by dsimp [v]; field_simp [hp]; ring
      have hc0 : (c-q*v)*p^2=0 := by
        calc (c-q*v)*p^2=Q2 (p*u) (p*v+q*u) c (-q) p := by unfold Q2; ring
          _=Q2 a b c (-q) p := by rw [←ha,←hb]
          _=0 := h
      have hc : c=q*v := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right (pow_ne_zero 2 hp))
      exact ⟨u,v,ha,hb,hc⟩
  · rintro ⟨u,v,rfl,rfl,rfl⟩
    rw [q2_factor_coefficients]
    ring

theorem four_line_exact_difference (p q a b c : ℝ) (hn : p≠0 ∨ q≠0) :
    Q2 a b c (-q) p=0 ↔
    ∃ u v, ∀ x y, Q2 a b c x y=
      p*Q2 u v 0 x y+q*Q2 0 u v x y := by
  constructor
  · intro h
    rcases (q2_kernel_factor_iff p q a b c hn).mp h with ⟨u,v,ha,hb,hc⟩
    refine ⟨u,v,fun x y => ?_⟩
    rw [ha,hb,hc,q2_factor_coefficients,radial_dot]
  · rintro ⟨u,v,h⟩
    rw [h,radial_dot]
    ring

end Planar

section Psd
def Psd2 (a b c : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2

theorem psd2_first_nonneg {a b c : ℝ} (h : Psd2 a b c) : 0 ≤ a := by
  simpa using h 1 0

theorem psd2_second_nonneg {a b c : ℝ} (h : Psd2 a b c) : 0 ≤ c := by
  simpa using h 0 1

theorem psd2_zero_offdiag {a b c : ℝ} (h : Psd2 a b c) (ha : a=0) : b=0 := by
  by_contra hb
  let x := -(c+1)/(2*b)
  have h1 := h x 1
  have he : a*x^2+2*b*x*1+c*1^2=(-1:ℝ) := by
    rw [ha]
    dsimp [x]
    field_simp [hb]
    ring
  rw [he] at h1
  norm_num at h1

theorem psd2_det_nonneg {a b c : ℝ} (h : Psd2 a b c) : b^2≤a*c := by
  have ha := psd2_first_nonneg h
  rcases lt_or_eq_of_le ha with hp | hz
  · have he : 0 ≤ a*(a*c-b^2) := by
      convert h (-b) a using 1
      ring
    by_contra hh
    exact (not_lt_of_ge he) (mul_neg_of_pos_of_neg hp (sub_neg.mpr (lt_of_not_ge hh)))
  · have hb := psd2_zero_offdiag h hz.symm
    simp [hb,←hz]

theorem psd2_suff {a b c : ℝ} (ha : 0≤a) (hc : 0≤c) (hd : b^2≤a*c) :
    Psd2 a b c := by
  intro x y
  rcases lt_or_eq_of_le ha with hp | hz
  · have he : 0 ≤ a*(a*x^2+2*b*x*y+c*y^2) := by
      calc
        0 ≤ (a*x+b*y)^2+(a*c-b^2)*y^2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))
        _ = a*(a*x^2+2*b*x*y+c*y^2) := by ring
    by_contra hneg
    exact (not_lt_of_ge he) (mul_neg_of_pos_of_neg hp (lt_of_not_ge hneg))
  · have hb2 : b^2=0 := by
      rw [←hz,zero_mul] at hd
      exact le_antisymm hd (sq_nonneg _)
    have hb : b=0 := by
      have e : b*b=0 := by simpa [pow_two] using hb2
      exact (mul_eq_zero.mp e).elim id id
    simpa [←hz,hb] using mul_nonneg hc (sq_nonneg y)

theorem psd2_iff (a b c : ℝ) : Psd2 a b c ↔ 0≤a ∧ 0≤c ∧ b^2≤a*c :=
  ⟨fun h => ⟨psd2_first_nonneg h,psd2_second_nonneg h,psd2_det_nonneg h⟩,
   fun h => psd2_suff h.1 h.2.1 h.2.2⟩

def Projected (a b : ℝ) : Prop := ∃ c, Psd2 a b c

theorem projected_positive (a b : ℝ) (ha : 0<a) : Projected a b := by
  refine ⟨b^2/a,psd2_suff ha.le (div_nonneg (sq_nonneg _) ha.le) ?_⟩
  have e : a*(b^2/a)=b^2 := by field_simp [ha.ne']
  exact e.ge

theorem projected_zero : Projected 0 0 := ⟨0,by intro x y; norm_num⟩

theorem projected_iff (a b : ℝ) :
    Projected a b ↔ 0<a ∨ (a=0 ∧ b=0) := by
  constructor
  · rintro ⟨c,h⟩
    rcases lt_or_eq_of_le (psd2_first_nonneg h) with hp | hz
    · exact Or.inl hp
    · exact Or.inr ⟨hz.symm,psd2_zero_offdiag h hz.symm⟩
  · rintro (ha | ⟨rfl,rfl⟩)
    · exact projected_positive a b ha
    · exact projected_zero

theorem projected_pointed (a b : ℝ) (h : Projected a b) (hn : Projected (-a) (-b)) :
    a=0 ∧ b=0 := by
  have ha : 0 ≤ a := psd2_first_nonneg (Classical.choose_spec h)
  have hna : 0 ≤ -a := psd2_first_nonneg (Classical.choose_spec hn)
  have hz : a=0 := by linarith
  exact ⟨hz,psd2_zero_offdiag (Classical.choose_spec h) hz⟩

theorem projected_missing_boundary : ¬ Projected 0 1 := by
  simp [projected_iff]

theorem projected_approach (a : ℝ) (ha : 0<a) : Projected a 1 :=
  projected_positive a 1 ha

theorem projected_dual_iff (u v : ℝ) :
    (∀ a b, Projected a b → 0≤u*a+v*b) ↔ 0≤u ∧ v=0 := by
  constructor
  · intro h
    have hu : 0≤u := by simpa using h 1 0 (projected_positive 1 0 (by norm_num))
    refine ⟨hu,?_⟩
    by_contra hv
    let b := -(u+1)/v
    have he := h 1 b (projected_positive 1 b (by norm_num))
    have e : u*1+v*b=(-1:ℝ) := by dsimp [b]; field_simp [hv]; ring
    rw [e] at he
    norm_num at he
  · rintro ⟨hu,rfl⟩ a b h
    simpa using mul_nonneg hu (psd2_first_nonneg (Classical.choose_spec h))

theorem projected_missing_dual_invisible (u v : ℝ)
    (h : ∀ a b, Projected a b → 0≤u*a+v*b) : 0≤u*0+v*1 := by
  have e := (projected_dual_iff u v).mp h
  simp [e.2]

end Psd

section NativeSubspace
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {I : Type*}
def Preserves (S : I → Submodule ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) : Prop :=
  ∀ i x y, x ∈ S i → y ∈ S i → B x y ∈ S i

def VanishesOn (p : V →ₗ[ℝ] ℝ) (T : Submodule ℝ V) : Prop :=
  ∀ x ∈ T, p x=0

def FormVanishesOn (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : Submodule ℝ V) : Prop :=
  ∀ x y, x ∈ T → y ∈ T → H x y=0

noncomputable def rankOneLift (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun x := (H x).smulRight w
  map_add' := by
    intro x y
    ext z
    simp [LinearMap.smulRight_apply,add_smul]
  map_smul' := by
    intro c x
    ext z
    simp [LinearMap.smulRight_apply,mul_smul]

theorem lift_eval (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w x y : V) :
    rankOneLift H w x y = H x y • w := rfl

theorem lift_symmetric (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sym : ∀ x y, H x y=H y x) (w x y : V) :
    rankOneLift H w x y=rankOneLift H w y x := by
  rw [lift_eval,lift_eval,sym x y]

theorem lift_contraction (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (p : V →ₗ[ℝ] ℝ) (w : V) (hp : p w=1) (x y : V) :
    p (rankOneLift H w x y)=H x y := by
  rw [lift_eval,map_smul,hp]
  simp

theorem contraction_vanishes (S : I → Submodule ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (hB : Preserves S B)
    (p : V →ₗ[ℝ] ℝ) (i : I) (hp : VanishesOn p (S i))
    {x y : V} (hx : x ∈ S i) (hy : y ∈ S i) :
    p (B x y)=0 := hp _ (hB i x y hx hy)

theorem lift_preserves (S : I → Submodule ℝ V) (T : Submodule ℝ V)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hH : FormVanishesOn H T) (w : V)
    (hflag : ∀ i, S i ≤ T ∨ w ∈ S i) : Preserves S (rankOneLift H w) := by
  intro i x y hx hy
  rw [lift_eval]
  rcases hflag i with hs | hw
  · rw [hH x y (hs hx) (hs hy),zero_smul]
    exact (S i).zero_mem
  · exact (S i).smul_mem _ hw

theorem flag_contraction_exact (S : I → Submodule ℝ V) (p : V →ₗ[ℝ] ℝ)
    (i : I) (hp : VanishesOn p (S i))
    (w : V) (hw : p w=1) (hflag : ∀ j, S j ≤ S i ∨ w ∈ S j)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sym : ∀ x y, H x y=H y x) :
    (∃ B : V →ₗ[ℝ] V →ₗ[ℝ] V, Preserves S B ∧
      (∀ x y, B x y=B y x) ∧ (∀ x y, p (B x y)=H x y)) ↔
      FormVanishesOn H (S i) := by
  constructor
  · rintro ⟨B,hB,_,h⟩ x y hx hy
    rw [←h]
    exact contraction_vanishes S B hB p i hp hx hy
  · intro h
    exact ⟨rankOneLift H w,lift_preserves S (S i) H h w hflag,
      lift_symmetric H sym w,lift_contraction H p w hw⟩

theorem noncritical_all_forms (p : V →ₗ[ℝ] ℝ)
    (w : V) (hw : p w=1) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sym : ∀ x y, H x y=H y x) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] V, (∀ x y, B x y=B y x) ∧
      (∀ x y, p (B x y)=H x y) :=
  ⟨rankOneLift H w,lift_symmetric H sym w,lift_contraction H p w hw⟩

theorem critical_contraction_zero (p : V →ₗ[ℝ] ℝ) (hp : p=0)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (x y : V) : p (B x y)=0 := by
  rw [hp]
  rfl

end NativeSubspace

section JetLaw
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

structure MapJet (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] where
  t : V →ₗ[ℝ] W
  b : V → V → W

structure ScalarJet (V : Type*) [AddCommGroup V] [Module ℝ V] where
  p : V →ₗ[ℝ] ℝ
  h : V → V → ℝ

def mapJetComp (g : MapJet W U) (f : MapJet V W) : MapJet V U :=
  ⟨g.t.comp f.t,fun x y => g.t (f.b x y)+g.b (f.t x) (f.t y)⟩

def pullJet (f : MapJet V W) (s : ScalarJet W) : ScalarJet V :=
  ⟨s.p.comp f.t,fun x y => s.h (f.t x) (f.t y)+s.p (f.b x y)⟩

theorem pull_comp_gradient (g : MapJet W U) (f : MapJet V W) (s : ScalarJet U)
    (x : V) : (pullJet (mapJetComp g f) s).p x=(pullJet f (pullJet g s)).p x := rfl

theorem pull_comp_hessian (g : MapJet W U) (f : MapJet V W) (s : ScalarJet U)
    (x y : V) : (pullJet (mapJetComp g f) s).h x y=(pullJet f (pullJet g s)).h x y := by
  simp [pullJet,mapJetComp,map_add]
  ring

theorem fixed_lower_hessian_delta (f : MapJet V W) (x y : V)
    (p : W →ₗ[ℝ] ℝ) (h k : W → W → ℝ) :
    (pullJet f ⟨p,k⟩).h x y-(pullJet f ⟨p,h⟩).h x y =
      k (f.t x) (f.t y)-h (f.t x) (f.t y) := by
  simp [pullJet]

theorem hessian_noise_delta (f : MapJet V W) (x y : V)
    (p q : W →ₗ[ℝ] ℝ) (h : W → W → ℝ) :
    (pullJet f ⟨q,h⟩).h x y-(pullJet f ⟨p,h⟩).h x y =
      (q-p) (f.b x y) := by
  simp [pullJet]

theorem pullback_reflects_psd_if_surj (t : V →ₗ[ℝ] W) (hs : Function.Surjective t)
    (h : W → W → ℝ) : (∀ x : V, 0≤h (t x) (t x)) ↔ ∀ y : W, 0≤h y y := by
  constructor
  · intro he y
    rcases hs y with ⟨x,rfl⟩
    exact he x
  · intro he x
    exact he _

end JetLaw

end InvariantSecondJet
