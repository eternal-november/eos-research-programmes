import Mathlib
set_option autoImplicit false

namespace RelativeGauge

section MonoidGauge
variable {G M : Type*} [Group G] [Monoid M] (u : G →* M)

def HasSeams (A : Set M) : Prop :=
  (∀ g, u g ∈ A) ∧ ∀ ⦃x y : M⦄, x ∈ A → y ∈ A → x*y ∈ A

def Gauge (a b a' b' : M) : Prop :=
  ∃ g : G, a' = a * u g ∧ b' = u g⁻¹ * b

theorem unit_cancel (g : G) : u g * u g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

theorem inv_unit_cancel (g : G) : u g⁻¹ * u g = 1 := by
  rw [← map_mul,inv_mul_cancel,map_one]

theorem gauge_preserves_product {a b a' b' : M} (h : Gauge u a b a' b') :
    a*b = a'*b' := by
  obtain ⟨g,rfl,rfl⟩ := h
  rw [mul_assoc a,← mul_assoc (u g),unit_cancel u,one_mul]

theorem gauge_refl (a b : M) : Gauge u a b a b := by
  refine ⟨1, ?_, ?_⟩ <;> simp

theorem gauge_symm {a b a' b' : M} (h : Gauge u a b a' b') :
    Gauge u a' b' a b := by
  obtain ⟨g,rfl,rfl⟩ := h
  refine ⟨g⁻¹,?_,?_⟩
  · rw [mul_assoc,unit_cancel u,mul_one]
  · rw [inv_inv,← mul_assoc,unit_cancel u,one_mul]

theorem gauge_trans {a b a' b' a'' b'' : M}
    (h : Gauge u a b a' b') (j : Gauge u a' b' a'' b'') :
    Gauge u a b a'' b'' := by
  obtain ⟨g,rfl,rfl⟩ := h
  obtain ⟨k,rfl,rfl⟩ := j
  exact ⟨g*k,by rw [map_mul,mul_assoc],by rw [mul_inv_rev,map_mul,mul_assoc]⟩

theorem hasSeams_one {A : Set M} (h : HasSeams u A) : 1 ∈ A := by
  simpa using h.1 1

theorem hasSeams_inter {A B : Set M} (h : HasSeams u A) (k : HasSeams u B) :
    HasSeams u (A ∩ B) := by
  refine ⟨fun g => ⟨h.1 g,k.1 g⟩,?_⟩
  intro x y hx hy
  exact ⟨h.2 hx.1 hy.1,k.2 hx.2 hy.2⟩

theorem gauge_membership {A B : Set M} (ha : HasSeams u A) (hb : HasSeams u B)
    {a b a' b' : M} (hx : a ∈ A) (hy : b ∈ B) (h : Gauge u a b a' b') :
    a' ∈ A ∧ b' ∈ B := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact ⟨ha.2 hx (ha.1 g),hb.2 (hb.1 _) hy⟩

def GaugeExact (A B : Set M) : Prop :=
  (∀ z : M, ∃ a ∈ A, ∃ b ∈ B, a*b = z) ∧
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a*b = a'*b' → Gauge u a b a' b'

theorem exact_inter_is_seam {A B : Set M} (hA : HasSeams u A) (hB : HasSeams u B)
    (h : GaugeExact u A B) : A ∩ B = Set.range u := by
  ext a
  constructor
  · intro ha
    obtain ⟨g,_,h'⟩ := h.2 a ha.1 1 (hasSeams_one u hB) 1 (hasSeams_one u hA) a ha.2 (by simp)
    exact ⟨g⁻¹,by simpa using h'.symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨hA.1 g,hB.1 g⟩

theorem seam_product_factors {A B : Set M} (hA : HasSeams u A) (hB : HasSeams u B)
    (h : GaugeExact u A B) {a b : M} (ha : a ∈ A) (hb : b ∈ B) (g : G)
    (e : a*b = u g) : a ∈ Set.range u ∧ b ∈ Set.range u := by
  obtain ⟨k,hk,hk'⟩ := h.2 (u g) (hA.1 g) 1 (hasSeams_one u hB) a ha b hb (by simpa using e.symm)
  exact ⟨⟨g*k,by rw [map_mul,← hk]⟩,⟨k⁻¹,by simpa using hk'.symm⟩⟩

def PairStable (C A B : Set M) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a*b ∈ C → a ∈ C ∧ b ∈ C

def QuadGauge (a b c d p q r s : M) : Prop :=
  ∃ g h k : G, p = a * u g ∧ q = u g⁻¹ * b * u h ∧
    r = u h⁻¹ * c * u k ∧ s = u k⁻¹ * d

def QuadExact (A B C D : Set M) : Prop :=
  (∀ x : M, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, (a*b)*(c*d) = x) ∧
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
  ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C, ∀ s ∈ D,
    (a*b)*(c*d) = (p*q)*(r*s) → QuadGauge u a b c d p q r s

theorem relative_lex_suff {A B P Q : Set M}
    (ha : HasSeams u A) (hb : HasSeams u B) (hp : HasSeams u P) (hq : HasSeams u Q)
    (h : GaugeExact u A B) (g : GaugeExact u P Q)
    (hsa : PairStable A P Q) (hsb : PairStable B P Q) :
    QuadExact u (A ∩ P) (A ∩ Q) (B ∩ P) (B ∩ Q) := by
  constructor
  · intro x
    obtain ⟨y,hy,z,hz,e⟩ := h.1 x
    obtain ⟨a,hap,b,hbq,e1⟩ := g.1 y
    obtain ⟨c,hcp,d,hdq,e2⟩ := g.1 z
    have i := hsa a hap b hbq (e1.symm ▸ hy)
    have j := hsb c hcp d hdq (e2.symm ▸ hz)
    exact ⟨a,⟨i.1,hap⟩,b,⟨i.2,hbq⟩,c,⟨j.1,hcp⟩,d,⟨j.2,hdq⟩,by rw [e1,e2,e]⟩
  · intro a ha' b hb' c hc' d hd' p hp' q hq' r hr' s hs' e
    obtain ⟨v,ev1,ev2⟩ := h.2 (a*b) (ha.2 ha'.1 hb'.1) (c*d) (hb.2 hc'.1 hd'.1)
      (p*q) (ha.2 hp'.1 hq'.1) (r*s) (hb.2 hr'.1 hs'.1) e
    obtain ⟨x,ex1,ex2⟩ := g.2 a ha'.2 (b*u v) (hq.2 hb'.2 (hq.1 v))
      p hp'.2 q hq'.2 (by rw [ev1,mul_assoc])
    obtain ⟨y,ey1,ey2⟩ := g.2 (u v⁻¹*c) (hp.2 (hp.1 _) hc'.2) d hd'.2
      r hr'.2 s hs'.2 (by rw [ev2,mul_assoc])
    exact ⟨x,v,y,ex1,by simpa [mul_assoc] using ex2,ey1,ey2⟩

theorem stable_inter {C D A B : Set M} (h : PairStable C A B) (g : PairStable D A B) :
    PairStable (C ∩ D) A B := by
  intro a ha b hb e
  exact ⟨⟨(h a ha b hb e.1).1,(g a ha b hb e.2).1⟩,
    ⟨(h a ha b hb e.1).2,(g a ha b hb e.2).2⟩⟩

theorem relative_lex_necessary {A B P Q : Set M}
    (ha : HasSeams u A) (hb : HasSeams u B) (hp : HasSeams u P) (hq : HasSeams u Q)
    (h : GaugeExact u A B) (g : GaugeExact u P Q)
    (e : QuadExact u (A ∩ P) (A ∩ Q) (B ∩ P) (B ∩ Q)) :
    PairStable A P Q ∧ PairStable B P Q := by
  constructor
  · intro a hpa b hqb hx
    obtain ⟨w,hw,x,hx',y,hy,z,hz,eq⟩ := e.1 (a*b)
    obtain ⟨v,ev,_⟩ := h.2 (a*b) hx 1 (hasSeams_one u hb)
      (w*x) (ha.2 hw.1 hx'.1) (y*z) (hb.2 hy.1 hz.1) (by simpa using eq.symm)
    have eq' : w*(x*u v⁻¹) = a*b := by
      rw [← mul_assoc,ev,mul_assoc (a*b),unit_cancel u,mul_one]
    obtain ⟨k,ek,ek'⟩ := g.2 w hw.2 (x*u v⁻¹) (hq.2 hx'.2 (hq.1 _)) a hpa b hqb eq'
    exact ⟨ek ▸ ha.2 hw.1 (ha.1 k),ek' ▸ ha.2 (ha.1 _) (ha.2 hx'.1 (ha.1 _))⟩
  · intro a hpa b hqb hx
    obtain ⟨w,hw,x,hx',y,hy,z,hz,eq⟩ := e.1 (a*b)
    obtain ⟨v,_,ev⟩ := h.2 1 (hasSeams_one u ha) (a*b) hx
      (w*x) (ha.2 hw.1 hx'.1) (y*z) (hb.2 hy.1 hz.1) (by simpa using eq.symm)
    have eq' : (u v*y)*z = a*b := by
      rw [mul_assoc,ev,← mul_assoc,unit_cancel u,one_mul]
    obtain ⟨k,ek,ek'⟩ := g.2 (u v*y) (hp.2 (hp.1 v) hy.2) z hz.2 a hpa b hqb eq'
    exact ⟨ek ▸ hb.2 (hb.2 (hb.1 v) hy.1) (hb.1 k),ek' ▸ hb.2 (hb.1 _) hz.1⟩

theorem relative_lex_iff {A B P Q : Set M}
    (ha : HasSeams u A) (hb : HasSeams u B) (hp : HasSeams u P) (hq : HasSeams u Q)
    (h : GaugeExact u A B) (g : GaugeExact u P Q) :
    QuadExact u (A ∩ P) (A ∩ Q) (B ∩ P) (B ∩ Q) ↔
      PairStable A P Q ∧ PairStable B P Q := by
  exact ⟨relative_lex_necessary u ha hb hp hq h g,
    fun h' => relative_lex_suff u ha hb hp hq h g h'.1 h'.2⟩

def PairFix (a b : M) (v : G) : Prop :=
  a*u v = a ∧ u v⁻¹*b = b

def QuadFix (a b c d : M) (x v y : G) : Prop :=
  a*u x = a ∧ u x⁻¹*b*u v = b ∧ u v⁻¹*c*u y = c ∧ u y⁻¹*d = d

theorem boundary_of_quad_fix {a b c d : M} {x v y : G}
    (h : QuadFix u a b c d x v y) : PairFix u (a*b) (c*d) v := by
  constructor
  · calc
      (a*b)*u v = (a*u x)*(u x⁻¹*b*u v) := by
        simp only [mul_assoc,← mul_assoc (u x),unit_cancel u,one_mul]
      _ = a*b := by rw [h.1,h.2.1]
  · calc
      u v⁻¹*(c*d) = (u v⁻¹*c*u y)*(u y⁻¹*d) := by
        simp only [mul_assoc,← mul_assoc (u y),unit_cancel u,one_mul]
      _ = c*d := by rw [h.2.2.1,h.2.2.2]

theorem kernel_of_boundary {a b c d : M} {x y : G} :
    QuadFix u a b c d x 1 y ↔ PairFix u a b x ∧ PairFix u c d y := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by simpa using h2⟩,⟨by simpa using h3,h4⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨h1,by simpa using h2,by simpa using h3,h4⟩

theorem every_boundary_fix_lifts {P Q : Set M} (hp : HasSeams u P) (hq : HasSeams u Q)
    (g : GaugeExact u P Q) {a b c d : M} (ha : a ∈ P) (hb : b ∈ Q)
    (hc : c ∈ P) (hd : d ∈ Q) {v : G} (h : PairFix u (a*b) (c*d) v) :
    ∃ x y : G, QuadFix u a b c d x v y := by
  obtain ⟨x,hx,hx'⟩ := g.2 a ha (b*u v) (hq.2 hb (hq.1 v)) a ha b hb
    (by rw [← mul_assoc,h.1])
  obtain ⟨y,hy,hy'⟩ := g.2 (u v⁻¹*c) (hp.2 (hp.1 _) hc) d hd c hc d hd
    (by rw [mul_assoc,h.2])
  exact ⟨x,y,hx.symm,by rw [mul_assoc,← hx'],hy.symm,hy'.symm⟩

end MonoidGauge
section MarkedActions
variable {G X Y : Type*} [Group G] [MulAction G X]

def MarkSafe (m : X → Y) : Subgroup G where
  carrier := {g | ∀ x, m (g • x) = m x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul,ha,hb]
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ • x)
    simpa [← mul_smul] using h.symm

theorem safe_mem_iff (m : X → Y) (g : G) :
    g ∈ MarkSafe m ↔ ∀ x, m (g • x) = m x := Iff.rfl

theorem greatest_safe (m : X → Y) (H : Subgroup G)
    (h : ∀ g ∈ H, ∀ x, m (g • x) = m x) : H ≤ MarkSafe m := by
  intro g hg
  exact h g hg

def SubOrbit (H : Subgroup G) (x y : X) : Prop :=
    ∃ h ∈ H, h • x = y

theorem restricted_orbit_double_coset (H : Subgroup G) (x : X) (g k : G) :
    SubOrbit H (g • x) (k • x) ↔
      ∃ h ∈ H, ∃ s : G, s • x = x ∧ k = h*g*s := by
  constructor
  · rintro ⟨h,hh,he⟩
    refine ⟨h,hh,(h*g)⁻¹*k,?_,?_⟩
    · calc
        ((h*g)⁻¹*k) • x = (h*g)⁻¹ • (k • x) := mul_smul _ _ _
        _ = (h*g)⁻¹ • ((h*g) • x) := by rw [←he,mul_smul]
        _ = x := inv_smul_smul _ _
    · group
  · rintro ⟨h,hh,s,hs,rfl⟩
    exact ⟨h,hh,by rw [mul_smul,hs,mul_smul]⟩

theorem fixed_at_conjugate (x : X) (g h : G) :
    h • (g • x) = g • x ↔ (g⁻¹*h*g) • x = x := by
  constructor
  · intro he
    rw [mul_assoc,mul_smul,mul_smul,he,inv_smul_smul]
  · intro he
    have h' := congrArg (fun y : X => g • y) he
    simpa only [← mul_smul,mul_assoc,← mul_assoc g g⁻¹, mul_inv_cancel,one_mul] using h'

theorem restricted_orbit_transitive (H : Subgroup G) (x : X) :
    (∀ g : G, ∃ h ∈ H, h • x = g • x) ↔
      ∀ g : G, ∃ h ∈ H, ∃ s : G, s • x = x ∧ g = h*s := by
  constructor
  · intro hh k
    have h := (restricted_orbit_double_coset H x 1 k).1 (by simpa only [SubOrbit,one_smul] using hh k)
    simpa using h
  · intro hh k
    obtain ⟨h,hh,s,hs,eq⟩ := hh k
    exact ⟨h,hh,by rw [eq,mul_smul,hs]⟩

end MarkedActions

theorem zmod_four_nonsplit (a : ZMod 4) (h : a.val % 2 = 1) :
    a + a ≠ 0 := by
  revert a
  decide

section ValueGrade
variable {G A B W : Type*} [Group G] [Monoid A] [Monoid B] [Monoid W]
variable (a : G →* A) (b : G →* B) (p : A →* W) (q : B →* W)

theorem marks_accumulate_iff :
    (∀ x y g, p (x*a g) * q (b g⁻¹*y) = p x*q y) ↔
      ∀ g, p (a g) = q (b g) := by
  constructor
  · intro h g
    have eqn := h 1 (b g) g
    have e : b g⁻¹*b g = 1 := by rw [←map_mul,inv_mul_cancel,map_one]
    simpa [e] using eqn
  · intro h x y g
    simp only [map_mul]
    have e : b g*b g⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
    rw [h g,mul_assoc _ (q (b g)),←mul_assoc (q (b g)),
      ←map_mul,←map_mul,e,one_mul]

end ValueGrade

section RelationTransport
variable {X Y : Type*} (r : X → X → Prop) (s : Y → Y → Prop) (F : X → Y)

theorem invariant_orbit_if_equivalence
    (ht : ∀ a b, r a b → s (F a) (F b))
    (hr : ∀ a b, s (F a) (F b) → r a b)
    (ess : ∀ y : Y, ∃ x : X, s (F x) y)
    (symm : ∀ a b, s a b → s b a)
    (trans : ∀ a b c, s a b → s b c → s a c) :
    ((Nonempty X) ∧ ∀ a b, r a b) ↔ ((Nonempty Y) ∧ ∀ a b, s a b) := by
  constructor
  · rintro ⟨⟨x⟩,hx⟩
    refine ⟨⟨F x⟩,?_⟩
    intro a b
    obtain ⟨p,hp⟩ := ess a
    obtain ⟨q,hq⟩ := ess b
    exact trans _ _ _ (symm _ _ hp) (trans _ _ _ (ht _ _ (hx p q)) hq)
  · rintro ⟨⟨y⟩,hy⟩
    obtain ⟨x,_⟩ := ess y
    exact ⟨⟨x⟩,fun a b => hr _ _ (hy (F a) (F b))⟩

end RelationTransport

end RelativeGauge
