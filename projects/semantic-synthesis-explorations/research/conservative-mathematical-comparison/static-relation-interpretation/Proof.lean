import Mathlib
open CategoryTheory
namespace RelationInterpretation
universe u v w
section Relations
variable {A : Type u} {B : Type v}
def Difun (r : A → B → Prop) : Prop :=
  ∀ ⦃a a' b b'⦄, r a b → r a' b → r a' b' → r a b'
def LeftTotal (r : A → B → Prop) : Prop := ∀ a, ∃ b, r a b
def RightTotal (r : A → B → Prop) : Prop := ∀ b, ∃ a, r a b
def LK (r : A → B → Prop) (a a' : A) : Prop := ∃ b, r a b ∧ r a' b
def RK (r : A → B → Prop) (b b' : B) : Prop := ∃ a, r a b ∧ r a b'

theorem lk_refl (r : A → B → Prop) (h : LeftTotal r) : Reflexive (LK r) := by
  intro a
  obtain ⟨b,hb⟩ := h a
  exact ⟨b,hb,hb⟩

theorem lk_symm (r : A → B → Prop) : Symmetric (LK r) := by
  rintro a a' ⟨b,h,h'⟩
  exact ⟨b,h',h⟩

theorem lk_trans (r : A → B → Prop) (h : Difun r) : Transitive (LK r) := by
  rintro a a' a'' ⟨b,h1,h2⟩ ⟨b',h3,h4⟩
  exact ⟨b',h h1 h2 h3,h4⟩

theorem rk_refl (r : A → B → Prop) (h : RightTotal r) : Reflexive (RK r) := by
  intro b
  obtain ⟨a,ha⟩ := h b
  exact ⟨a,ha,ha⟩

theorem rk_symm (r : A → B → Prop) : Symmetric (RK r) := by
  rintro b b' ⟨a,h,h'⟩
  exact ⟨a,h',h⟩

theorem rk_trans (r : A → B → Prop) (h : Difun r) : Transitive (RK r) := by
  rintro b b' b'' ⟨a,h1,h2⟩ ⟨a',h3,h4⟩
  exact ⟨a,h1,h h2 h3 h4⟩

theorem lk_keeps_relation (r : A → B → Prop) (hd : Difun r)
    {a a' : A} {b : B} (h : LK r a a') : r a b ↔ r a' b := by
  obtain ⟨z,ha,ha'⟩ := h
  exact ⟨fun hb => hd ha' ha hb,fun hb => hd ha ha' hb⟩

theorem rk_keeps_relation (r : A → B → Prop) (hd : Difun r)
    {a : A} {b b' : B} (h : RK r b b') : r a b ↔ r a b' := by
  obtain ⟨z,hb,hb'⟩ := h
  exact ⟨fun hb0 => hd hb0 hb hb',fun hb0 => hd hb0 hb' hb⟩

theorem left_neighbour_eq (r : A → B → Prop) (hd : Difun r) (ht : LeftTotal r)
    (a a' : A) : LK r a a' ↔ ∀ b, r a b ↔ r a' b := by
  constructor
  · intro h b
    exact lk_keeps_relation r hd h
  · intro h
    obtain ⟨b,hb⟩ := ht a
    exact ⟨b,hb,(h b).mp hb⟩

def ls (r : A → B → Prop) (hl : LeftTotal r) (hd : Difun r) : Setoid A :=
  ⟨LK r,lk_refl r hl,fun {_ _} h => lk_symm r h,fun {_ _ _} h h' => lk_trans r hd h h'⟩
def rs (r : A → B → Prop) (hr : RightTotal r) (hd : Difun r) : Setoid B :=
  ⟨RK r,rk_refl r hr,fun {_ _} h => rk_symm r h,fun {_ _ _} h h' => rk_trans r hd h h'⟩

noncomputable def qforward (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) :
    Quotient (ls r hl hd) → Quotient (rs r hr hd) :=
  Quotient.lift (fun a => Quotient.mk _ (Classical.choose (hl a))) (by
    intro a a' h
    apply Quotient.sound
    refine ⟨a,Classical.choose_spec (hl a),?_⟩
    exact (lk_keeps_relation r hd h).mpr (Classical.choose_spec (hl a')))

noncomputable def qback (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) :
    Quotient (rs r hr hd) → Quotient (ls r hl hd) :=
  Quotient.lift (fun b => Quotient.mk _ (Classical.choose (hr b))) (by
    intro b b' h
    apply Quotient.sound
    refine ⟨b,Classical.choose_spec (hr b),?_⟩
    exact (rk_keeps_relation r hd h).mpr (Classical.choose_spec (hr b')))

theorem qforward_related (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) (a : A) (b : B) (h : r a b) :
    qforward r hl hr hd (Quotient.mk _ a) = Quotient.mk _ b := by
  change Quotient.mk (rs r hr hd) (Classical.choose (hl a)) = Quotient.mk _ b
  exact Quotient.sound ⟨a,Classical.choose_spec (hl a),h⟩

theorem qback_related (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) (a : A) (b : B) (h : r a b) :
    qback r hl hr hd (Quotient.mk _ b) = Quotient.mk _ a := by
  change Quotient.mk (ls r hl hd) (Classical.choose (hr b)) = Quotient.mk _ a
  exact Quotient.sound ⟨b,Classical.choose_spec (hr b),h⟩

theorem qforward_inverse (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) :
    Function.LeftInverse (qback r hl hr hd) (qforward r hl hr hd) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    obtain ⟨b,hb⟩ := hl a
    rw [qforward_related r hl hr hd a b hb,qback_related r hl hr hd a b hb]

theorem qback_inverse (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) :
    Function.RightInverse (qback r hl hr hd) (qforward r hl hr hd) := by
  intro b
  induction b using Quotient.inductionOn with
  | _ b =>
    obtain ⟨a,ha⟩ := hr b
    rw [qback_related r hl hr hd a b ha,qforward_related r hl hr hd a b ha]

noncomputable def qEquiv (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) :
    Quotient (ls r hl hd) ≃ Quotient (rs r hr hd) :=
  ⟨qforward r hl hr hd,qback r hl hr hd,
    qforward_inverse r hl hr hd,qback_inverse r hl hr hd⟩

theorem exact_quotient_relation (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r) (a : A) (b : B) :
    r a b ↔ qforward r hl hr hd (Quotient.mk _ a) = Quotient.mk _ b := by
  constructor
  · exact qforward_related r hl hr hd a b
  · intro h
    change Quotient.mk (rs r hr hd) (Classical.choose (hl a)) = Quotient.mk _ b at h
    have hk : RK r (Classical.choose (hl a)) b := Quotient.exact h
    exact (rk_keeps_relation r hd hk).mp (Classical.choose_spec (hl a))

theorem quotient_map_unique (r : A → B → Prop) (hl : LeftTotal r)
    (hr : RightTotal r) (hd : Difun r)
    (f : Quotient (ls r hl hd) → Quotient (rs r hr hd))
    (hf : ∀ a b, r a b → f (Quotient.mk _ a) = Quotient.mk _ b) :
    f = qforward r hl hr hd := by
  funext x
  induction x using Quotient.inductionOn with
  | _ a =>
    obtain ⟨b,hb⟩ := hl a
    rw [hf a b hb,qforward_related r hl hr hd a b hb]

theorem graph_difun {C : Type w} (f : A → C) (g : B → C) :
    Difun (fun a b => f a = g b) := by
  intro a a' b b' h1 h2 h3
  exact h1.trans (h2.symm.trans h3)

theorem graph_left_total {C : Type w} (f : A → C) (g : B → C)
    (hg : Function.Surjective g) : LeftTotal (fun a b => f a = g b) := by
  intro a
  obtain ⟨b,hb⟩ := hg (f a)
  exact ⟨b,hb.symm⟩

theorem graph_right_total {C : Type w} (f : A → C) (g : B → C)
    (hf : Function.Surjective f) : RightTotal (fun a b => f a = g b) := by
  intro b
  exact hf (g b)

theorem graph_lk {C : Type w} (f : A → C) (g : B → C)
    (hg : Function.Surjective g) (a a' : A) :
    LK (fun a b => f a = g b) a a' ↔ f a = f a' := by
  constructor
  · rintro ⟨b,h,h'⟩
    exact h.trans h'.symm
  · intro hh
    obtain ⟨b,hb⟩ := hg (f a)
    exact ⟨b,hb.symm,hh.symm.trans hb.symm⟩

theorem graph_rk {C : Type w} (f : A → C) (g : B → C)
    (hf : Function.Surjective f) (b b' : B) :
    RK (fun a b => f a = g b) b b' ↔ g b = g b' := by
  constructor
  · rintro ⟨a,h,h'⟩
    exact h.symm.trans h'
  · intro hh
    obtain ⟨a,ha⟩ := hf (g b)
    exact ⟨a,ha,ha.trans hh⟩

end Relations
section Closure
variable {A : Type u} {B : Type v} {M : Type w}
variable (L : M → A → A) (R : M → B → B)
def Closed (p : A → B → Prop) : Prop :=
  Difun p ∧ ∀ m a b, p a b → p (L m a) (R m b)
def Sub (p q : A → B → Prop) : Prop := ∀ a b,p a b → q a b
def close (p : A → B → Prop) : A → B → Prop :=
  fun a b => ∀ q, Closed L R q → Sub p q → q a b

theorem close_contains (p : A → B → Prop) : Sub p (close L R p) :=
  fun a b h q _ hpq => hpq a b h

theorem close_closed (p : A → B → Prop) : Closed L R (close L R p) := by
  constructor
  · intro a a' b b' h1 h2 h3 q hq hpq
    exact hq.1 (h1 q hq hpq) (h2 q hq hpq) (h3 q hq hpq)
  · intro m a b h q hq hpq
    exact hq.2 m a b (h q hq hpq)

theorem close_least {p q : A → B → Prop} (hq : Closed L R q) (hpq : Sub p q) :
    Sub (close L R p) q :=
  fun a b h => h q hq hpq

theorem close_mono {p q : A → B → Prop} (hpq : Sub p q) :
    Sub (close L R p) (close L R q) :=
  close_least L R (close_closed L R q)
    (fun a b h => close_contains L R q a b (hpq a b h))

theorem close_idem (p : A → B → Prop) : close L R (close L R p) = close L R p := by
  funext a b
  apply propext
  exact ⟨close_least L R (close_closed L R p) (fun _ _ h => h) a b,
    close_contains L R (close L R p) a b⟩

def inter (Q : M → A → B → Prop) : A → B → Prop := fun a b => ∀ m,Q m a b
theorem inter_difun (Q : M → A → B → Prop) (h : ∀ m,Difun (Q m)) :
    Difun (inter Q) := by
  intro a a' b b' h1 h2 h3 m
  exact h m (h1 m) (h2 m) (h3 m)

theorem inter_least (Q : M → A → B → Prop) :
    ∀ p, (∀ m, Sub p (Q m)) ↔ Sub p (inter Q) := by
  intro p
  exact ⟨fun h a b hab m => h m a b hab, fun h m a b hab => h a b hab m⟩
end Closure

section Tail
inductive X | star | num (n : ℕ)
open X
def sh : X → X
  | X.star => X.star
  | X.num n => X.num (n+1)
def tail (k : ℕ) : X → ℕ → Prop
  | X.star, n => k ≤ n
  | X.num i, n => i = n ∨ (k ≤ i ∧ k ≤ n)
def Admissible (p : X → ℕ → Prop) : Prop :=
  Difun p ∧ LeftTotal p ∧ RightTotal p ∧
    (∀ n,p (num n) n) ∧ (∀ x n,p x n → p (sh x) (n+1))

theorem tail_difun (k : ℕ) : Difun (tail k) := by
  intro a a' b b' h1 h2 h3
  cases a <;> cases a' <;> simp [tail] at * <;> omega

theorem tail_admissible (k : ℕ) : Admissible (tail k) := by
  refine ⟨tail_difun k,?_,?_,?_,?_⟩
  · intro x
    cases x with
    | star => exact ⟨k,le_rfl⟩
    | num n => exact ⟨n,Or.inl rfl⟩
  · intro n
    exact ⟨num n,Or.inl rfl⟩
  · intro n
    exact Or.inl rfl
  · intro x n h
    cases x <;> simp [tail,sh] at * <;> omega

theorem tail_sub (p : X → ℕ → Prop) (hp : Admissible p) (k : ℕ)
    (hk : p star k) : Sub (tail k) p := by
  have hs : ∀ d : ℕ,p star (k+d) := by
    intro d
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      simpa [sh, Nat.add_assoc] using hp.2.2.2.2 star (k+d) ih
  have hstar : ∀ n : ℕ,k≤n → p star n := by
    intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hs d
  intro x n hn
  cases x with
  | star => exact hstar n hn
  | num i =>
    rcases hn with h|⟨hi,hn⟩
    · subst n
      exact hp.2.2.2.1 i
    · exact hp.1 (hp.2.2.2.1 i) (hstar i hi) (hstar n hn)

theorem every_admissible_has_strict_refinement (p : X → ℕ → Prop) (hp : Admissible p) :
    ∃ q, Admissible q ∧ Sub q p ∧ ¬ Sub p q := by
  obtain ⟨k,hk⟩ := hp.2.1 star
  have hk' : p star (k+1) := hp.2.2.2.2 star k hk
  refine ⟨tail (k+1),tail_admissible _,tail_sub p hp (k+1) hk',?_⟩
  intro h
  have hh := h star k hk
  change k+1≤k at hh
  omega
end Tail

section Composition
variable {A : Type u}
def comp (p q : A → A → Prop) (a c : A) : Prop := ∃ b,p a b ∧ q b c
def EqRel (p : A → A → Prop) : Prop := Reflexive p ∧ Symmetric p ∧ Transitive p

theorem refl_difun_symm {p : A → A → Prop} (hr : Reflexive p) (hd : Difun p) :
    Symmetric p := by
  intro a b h
  exact hd (hr b) h (hr a)

theorem refl_difun_trans {p : A → A → Prop} (hr : Reflexive p) (hd : Difun p) :
    Transitive p := by
  intro a b c h h'
  exact hd h (hr b) h'

theorem eqrel_difun {p : A → A → Prop} (h : EqRel p) : Difun p := by
  intro a a' b b' h1 h2 h3
  exact h.2.2 (h.2.2 h1 (h.2.1 h2)) h3

theorem comp_refl {p q : A → A → Prop} (hp : Reflexive p) (hq : Reflexive q) :
    Reflexive (comp p q) := by
  intro a
  exact ⟨a,hp a,hq a⟩

theorem comp_reverse {p q : A → A → Prop} (hp : Symmetric p) (hq : Symmetric q)
    (a c : A) : comp p q a c ↔ comp q p c a := by
  constructor
  · rintro ⟨b,h1,h2⟩
    exact ⟨b,hq h2,hp h1⟩
  · rintro ⟨b,h1,h2⟩
    exact ⟨b,hp h2,hq h1⟩

theorem commuting_comp_eqrel {p q : A → A → Prop} (hp : EqRel p) (hq : EqRel q)
    (h : ∀ a b,comp p q a b ↔ comp q p a b) : EqRel (comp p q) := by
  refine ⟨comp_refl hp.1 hq.1,?_,?_⟩
  · intro a b hab
    exact (h b a).mpr ((comp_reverse hp.2.1 hq.2.1 a b).mp hab)
  · rintro a b c ⟨x,hax,hxb⟩ ⟨y,hby,hyc⟩
    obtain ⟨z,hxz,hzy⟩ := (h x y).mpr ⟨b,hxb,hby⟩
    exact ⟨z,hp.2.2 hax hxz,hq.2.2 hzy hyc⟩

theorem comp_difun_iff_commute {p q : A → A → Prop} (hp : EqRel p) (hq : EqRel q) :
    Difun (comp p q) ↔ ∀ a b,comp p q a b ↔ comp q p a b := by
  constructor
  · intro hd a b
    have hs := refl_difun_symm (comp_refl hp.1 hq.1) hd
    exact ⟨fun h => (comp_reverse hp.2.1 hq.2.1 b a).mp (hs h),
      fun h => hs ((comp_reverse hp.2.1 hq.2.1 b a).mpr h)⟩
  · intro hh
    exact eqrel_difun (commuting_comp_eqrel hp hq hh)

theorem comp_contains_left {p q : A → A → Prop} (hq : Reflexive q) :
    Sub p (comp p q) := fun a b h => ⟨b,h,hq b⟩

theorem comp_contains_right {p q : A → A → Prop} (hp : Reflexive p) :
    Sub q (comp p q) := fun a b h => ⟨a,hp a,h⟩

theorem comp_least_equiv {p q t : A → A → Prop} (ht : Transitive t)
    (hp : Sub p t) (hq : Sub q t) : Sub (comp p q) t := by
  rintro a c ⟨b,h1,h2⟩
  exact ht (hp a b h1) (hq b c h2)

theorem retained_both_iff {p q : A → A → Prop}
    (hp : EqRel p) (hq : EqRel q) :
    (Sub (comp p q) p ∧ Sub (comp p q) q) ↔ p=q := by
  constructor
  · intro h
    funext a b
    exact propext ⟨fun hab => h.2 a b (comp_contains_left hq.1 a b hab),
      fun hab => h.1 a b (comp_contains_right hp.1 a b hab)⟩
  · intro h
    subst q
    exact ⟨comp_least_equiv hp.2.2 (fun _ _ h => h) (fun _ _ h => h),
      comp_least_equiv hp.2.2 (fun _ _ h => h) (fun _ _ h => h)⟩

end Composition

section Native
variable {C : Type u} [Category C] {D : Type v} [Category D]
variable (F : C ⥤ D) {x y z : C}
theorem faithful_lift_unique [F.Faithful] {a b : x ⟶ y} (h : F.map a = F.map b) : a=b :=
  F.map_injective h

theorem full_faithful_lift [F.Full] [F.Faithful] (g : F.obj x ⟶ F.obj y) :
    ∃! f : x ⟶ y,F.map f=g := by
  refine ⟨F.preimage g,F.map_preimage g,?_⟩
  intro f hf
  exact F.map_injective (hf.trans (F.map_preimage g).symm)

theorem faithful_composition_check [F.Faithful] (a : x ⟶ y) (b : y ⟶ z)
    (c : x ⟶ z) (h : F.map a ≫ F.map b = F.map c) : a ≫ b = c := by
  apply F.map_injective
  simpa using h

theorem faithful_naturality_check [F.Faithful] {x' y' : C}
    (a : x ⟶ y) (a' : x' ⟶ y') (u : x ⟶ x') (v : y ⟶ y')
    (h : F.map a ≫ F.map v = F.map u ≫ F.map a') : a ≫ v = u ≫ a' := by
  apply F.map_injective
  simpa using h

end Native

section Linear
variable {G : Type u} [AddCommGroup G]
theorem two_lifts_difference (c bf bg bgf df dg dgf : G)
    (hb : bgf = c+bg+bf) (hd : dgf=c+dg+df) :
    dgf-bgf = (dg-bg)+(df-bf) := by
  rw [hb,hd]
  abel

theorem cocycle_change (c bf bg bgf : G) (h : bgf=c+bg+bf) :
    bf+bg-bgf = -c := by rw [h]; abel

theorem gauge_central (c bf bg bgf ux uy uz : G)
    (h : bgf=c+bg+bf) :
    bgf+uz-ux = c+(bg+uz-uy)+(bf+uy-ux) := by
  rw [h]
  abel

theorem gauge_fixed_iff (b ux uy : G) : b+uy-ux=b ↔ ux=uy := by
  constructor
  · intro h
    have : -ux+uy=0 := by
      calc
        -ux+uy = (b+uy-ux)-b := by abel
        _ = 0 := by rw [h]; simp
    exact neg_add_eq_zero.mp this
  · intro h
    rw [h]
    abel
end Linear
end RelationInterpretation
