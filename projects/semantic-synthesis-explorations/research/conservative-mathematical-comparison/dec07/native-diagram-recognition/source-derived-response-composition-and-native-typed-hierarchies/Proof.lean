import Mathlib
set_option autoImplicit false

namespace ResponseComposition

section Profiles
variable {A B C Z : Type*}
def RespEq (f : A → B → Z) (a a' : A) : Prop := ∀ b, f a b = f a' b

theorem resp_eq_refl (f : A → B → Z) (a : A) : RespEq f a a := fun _ => rfl
theorem resp_eq_symm (f : A → B → Z) {a a' : A} (h : RespEq f a a') :
    RespEq f a' a := fun b => (h b).symm
theorem resp_eq_trans (f : A → B → Z) {a b c : A}
    (h1 : RespEq f a b) (h2 : RespEq f b c) : RespEq f a c :=
  fun z => (h1 z).trans (h2 z)

def profileSetoid (f : A → B → Z) : Setoid A where
  r := RespEq f
  iseqv := ⟨resp_eq_refl f,fun h => resp_eq_symm f h,fun h1 h2 => resp_eq_trans f h1 h2⟩

def profile (f : A → B → Z) : Quotient (profileSetoid f) → B → Z :=
  Quotient.lift f (by intro a b h; funext c; exact h c)

theorem profile_eval (f : A → B → Z) (a : A) (b : B) :
    profile f (Quotient.mk (profileSetoid f) a) b = f a b := rfl

theorem profile_injective (f : A → B → Z) : Function.Injective (profile f) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b eq
  apply Quotient.sound
  intro c
  exact congrFun eq c

theorem profile_kernel (f : A → B → Z) (a b : A) :
    Quotient.mk (profileSetoid f) a = Quotient.mk (profileSetoid f) b ↔ RespEq f a b :=
  ⟨fun h => @Quotient.exact A (profileSetoid f) a b h,
   fun h => @Quotient.sound A (profileSetoid f) a b h⟩

variable [Preorder Z]
def RespLe (f : A → B → Z) (a a' : A) : Prop := ∀ b, f a b ≤ f a' b

theorem resp_le_refl (f : A → B → Z) (a : A) : RespLe f a a := fun _ => le_rfl
theorem resp_le_trans (f : A → B → Z) {a b c : A}
    (h1 : RespLe f a b) (h2 : RespLe f b c) : RespLe f a c :=
  fun z => (h1 z).trans (h2 z)

theorem summary_reflects_context (f : A → B → Z) {Y : Type*} [Preorder Y]
    (g : A → Y) (H : Y → B → Z) (exactly : ∀ a b, H (g a) b = f a b)
    (mono : ∀ b, Monotone (fun y => H y b)) {a a' : A} (h : g a ≤ g a') :
    RespLe f a a' := by
  intro b
  rw [←exactly a b,←exactly a' b]
  exact mono b h

theorem chain_summary_requires_total (f : A → B → Z) {Y : Type*} [LinearOrder Y]
    (g : A → Y) (H : Y → B → Z) (exactly : ∀ a b, H (g a) b = f a b)
    (mono : ∀ b, Monotone (fun y => H y b)) (a a' : A) :
    RespLe f a a' ∨ RespLe f a' a := by
  rcases le_total (g a) (g a') with h | h
  · exact Or.inl (summary_reflects_context f g H exactly mono h)
  · exact Or.inr (summary_reflects_context f g H exactly mono h)

theorem profile_crossing_obstructs (f : A → B → Z) {a a' : A} {b b' : B}
    (h1 : ¬ f a b ≤ f a' b) (h2 : ¬ f a' b' ≤ f a b') :
    ¬ (RespLe f a a' ∨ RespLe f a' a) := by
  rintro (h | h)
  · exact h1 (h b)
  · exact h2 (h b')

end Profiles

section Assembly
variable {A B C Z : Type*}
variable (f : A → B → C → Z)
def leftView : A → (B × C) → Z := fun a bc => f a bc.1 bc.2
def rightView : B → (A × C) → Z := fun b ac => f ac.1 b ac.2
def jointView : (A × B) → C → Z := fun ab c => f ab.1 ab.2 c

theorem pair_eq_compose {a a' : A} {b b' : B}
    (hA : RespEq (leftView f) a a') (hB : RespEq (rightView f) b b') :
    RespEq (jointView f) (a,b) (a',b') := by
  intro c
  exact (hA (b,c)).trans (hB (a',c))

def composeProfiles :
    Quotient (profileSetoid (leftView f)) →
      Quotient (profileSetoid (rightView f)) →
      Quotient (profileSetoid (jointView f)) :=
  fun qa qb => Quotient.liftOn₂ qa qb
    (fun a b => Quotient.mk _ (a,b))
    (fun _ _ _ _ ea eb => Quotient.sound (pair_eq_compose f ea eb))

theorem compose_eval (a : A) (b : B) :
    composeProfiles f (Quotient.mk _ a) (Quotient.mk _ b) = Quotient.mk _ (a,b) := rfl

theorem compose_surjective :
    Function.Surjective (fun ab : Quotient (profileSetoid (leftView f)) ×
      Quotient (profileSetoid (rightView f)) => composeProfiles f ab.1 ab.2) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨a,b⟩
  exact ⟨(Quotient.mk _ a,Quotient.mk _ b),rfl⟩

variable [Preorder Z]
theorem pair_le_compose {a a' : A} {b b' : B}
    (hA : RespLe (leftView f) a a') (hB : RespLe (rightView f) b b') :
    RespLe (jointView f) (a,b) (a',b') := by
  intro c
  exact (hA (b,c)).trans (hB (a',c))

omit [Preorder Z] in
theorem pair_exact_grade (a a' : A) (b b' : B)
    (ha : RespEq (leftView f) a a') (hb : RespEq (rightView f) b b') :
    (profile (jointView f) (composeProfiles f (Quotient.mk _ a) (Quotient.mk _ b))) =
    (profile (jointView f) (composeProfiles f (Quotient.mk _ a') (Quotient.mk _ b'))) := by
  exact congrArg _ (Quotient.sound (pair_eq_compose f ha hb))

end Assembly

section Witnesses
variable {A B U V Q : Type*}
def Fiber (p : A → U) (u : U) := {a // p a = u}

def combined (p : A → U) (q : B → V) (m : U × V → Q) (ab : A × B) : Q :=
  m (p ab.1,q ab.2)

def witnessSplit (p : A → U) (q : B → V) (m : U × V → Q) (z : Q) :
    Fiber (combined p q m) z ≃
      (Σ w : Fiber m z, Fiber p w.1.1 × Fiber q w.1.2) where
  toFun x := ⟨⟨(p x.1.1,q x.1.2),x.2⟩,⟨⟨x.1.1,rfl⟩,⟨x.1.2,rfl⟩⟩⟩
  invFun x := ⟨(x.2.1.1,x.2.2.1),by
    change m (p x.2.1.1,q x.2.2.1)=z
    rw [x.2.1.2,x.2.2.2]
    exact x.1.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by
    rcases x with ⟨⟨⟨u,v⟩,hz⟩,⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩
    dsimp at ha hb
    subst u; subst v
    rfl

theorem split_retains_records (p : A → U) (q : B → V) (m : U × V → Q)
    (z : Q) (x : Fiber (combined p q m) z) :
    ((witnessSplit p q m z x).2.1.1,(witnessSplit p q m z x).2.2.1)=x.1 := rfl

end Witnesses

section Numeric
variable {A B C : Type*} (f : A → B → ℝ)
def GapBound (a a' : A) (d : ℝ) : Prop := 0 ≤ d ∧ ∀ b, f a b ≤ f a' b + d

theorem gap_zero_iff (a a' : A) : GapBound f a a' 0 ↔ RespLe f a a' := by
  simp [GapBound,RespLe]

theorem gap_triangle {a b c : A} {d e : ℝ}
    (h : GapBound f a b d) (g : GapBound f b c e) : GapBound f a c (d+e) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  intro x
  linarith [h.2 x,g.2 x]

theorem gap_pair_compose (f' : A → B → C → ℝ) {a a' : A} {b b' : B} {d e : ℝ}
    (h : GapBound (leftView f') a a' d) (g : GapBound (rightView f') b b' e) :
    GapBound (jointView f') (a,b) (a',b') (d+e) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  intro c
  have h1 := h.2 (b,c)
  have h2 := g.2 (a',c)
  change f' a b c ≤ f' a' b' c + (d+e)
  change f' a b c ≤ f' a' b c + d at h1
  change f' a' b c ≤ f' a' b' c + e at h2
  linarith

theorem scalar_grade_weighted (f : A → Fin 2 → ℝ) (w : ℝ) (hw : 0<w) (h1 : w<1)
    {a b : A} (h : RespLe f a b) (hstrict : ∃ i, f a i < f b i) :
    w*f a 0+(1-w)*f a 1 < w*f b 0+(1-w)*f b 1 := by
  obtain ⟨i,hi⟩ := hstrict
  have hw' : 0<1-w := by linarith
  fin_cases i
  · change f a 0 < f b 0 at hi
    have h0 := mul_lt_mul_of_pos_left hi hw
    have h2 := mul_le_mul_of_nonneg_left (h 1) hw'.le
    linarith
  · change f a 1 < f b 1 at hi
    have h0 := mul_le_mul_of_nonneg_left (h 0) hw.le
    have h2 := mul_lt_mul_of_pos_left hi hw'
    linarith

end Numeric

section Direction
def plusGap (x y : ℝ) : ℝ := max 0 (x-y)
theorem plusGap_nonneg (x y : ℝ) : 0 ≤ plusGap x y := le_max_left _ _
theorem plusGap_diag (x : ℝ) : plusGap x x=0 := by simp [plusGap]
theorem plusGap_zero_iff (x y : ℝ) : plusGap x y=0 ↔ x≤y := by
  unfold plusGap
  constructor
  · intro h
    have hh := le_max_right (0:ℝ) (x-y)
    rw [h] at hh
    linarith
  · intro h
    exact max_eq_left (by linarith)
theorem plusGap_triangle (x y z : ℝ) : plusGap x z ≤ plusGap x y + plusGap y z := by
  unfold plusGap
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · have h1 := le_max_right (0:ℝ) (x-y)
    have h2 := le_max_right (0:ℝ) (y-z)
    linarith
theorem plusGap_le_abs (x y : ℝ) : plusGap x y ≤ |x-y| := by
  exact max_le (abs_nonneg _) (le_abs_self _)

def prodGap (x y : ℝ × ℝ) : ℝ := max (plusGap x.1 y.1) (plusGap x.2 y.2)
theorem prodGap_nonneg (x y : ℝ × ℝ) : 0 ≤ prodGap x y :=
  (plusGap_nonneg _ _).trans (le_max_left _ _)
theorem prodGap_diag (x : ℝ × ℝ) : prodGap x x = 0 := by simp [prodGap,plusGap_diag]
theorem prodGap_triangle (x y z : ℝ × ℝ) :
    prodGap x z ≤ prodGap x y + prodGap y z := by
  apply max_le
  · exact (plusGap_triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (plusGap_triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
theorem prodGap_zero_iff (x y : ℝ × ℝ) :
    prodGap x y=0 ↔ x.1≤y.1 ∧ x.2≤y.2 := by
  constructor
  · intro h
    have h1 : plusGap x.1 y.1 ≤ 0 := by
      calc plusGap x.1 y.1 ≤ prodGap x y := le_max_left _ _
           _ = 0 := h
    have h2 : plusGap x.2 y.2 ≤ 0 := by
      calc plusGap x.2 y.2 ≤ prodGap x y := le_max_right _ _
           _ = 0 := h
    exact ⟨(plusGap_zero_iff _ _).mp (le_antisymm h1 (plusGap_nonneg _ _)),
      (plusGap_zero_iff _ _).mp (le_antisymm h2 (plusGap_nonneg _ _))⟩
  · rintro ⟨h1,h2⟩
    simp [prodGap,(plusGap_zero_iff _ _).mpr h1,(plusGap_zero_iff _ _).mpr h2]

theorem mono_lip_iff (G : ℝ × ℝ → ℝ) (L : ℝ) (hL : 0≤L) :
    (∀ x y, G x ≤ G y + L*prodGap x y) ↔
    ((∀ x y : ℝ × ℝ, x.1≤y.1 → x.2≤y.2 → G x≤G y) ∧
      (∀ x y : ℝ × ℝ, |G x-G y|≤L*max |x.1-y.1| |x.2-y.2|)) := by
  constructor
  · intro h
    constructor
    · intro x y h1 h2
      have hh := h x y
      rw [(prodGap_zero_iff x y).mpr ⟨h1,h2⟩,mul_zero,add_zero] at hh
      exact hh
    · intro x y
      have ge : prodGap x y ≤ max |x.1-y.1| |x.2-y.2| :=
        max_le_max (plusGap_le_abs _ _) (plusGap_le_abs _ _)
      have ge' : prodGap y x ≤ max |x.1-y.1| |x.2-y.2| := by
        have hh : prodGap y x ≤ max |y.1-x.1| |y.2-x.2| :=
          max_le_max (plusGap_le_abs _ _) (plusGap_le_abs _ _)
        rwa [abs_sub_comm y.1 x.1,abs_sub_comm y.2 x.2] at hh
      apply abs_le.mpr
      constructor <;> linarith [h x y,h y x,mul_le_mul_of_nonneg_left ge hL,
        mul_le_mul_of_nonneg_left ge' hL]
  · rintro ⟨hMono,hLip⟩ x y
    let z : ℝ × ℝ := (max x.1 y.1,max x.2 y.2)
    have hx := hMono x z (le_max_left _ _) (le_max_left _ _)
    have h := (abs_le.mp (hLip z y)).2
    have p1 : |z.1-y.1|=plusGap x.1 y.1 := by
      change |max x.1 y.1-y.1|=max 0 (x.1-y.1)
      rcases le_total x.1 y.1 with he|he
      · rw [max_eq_right he,sub_self,abs_zero,max_eq_left (by linarith)]
      · rw [max_eq_left he,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    have p2 : |z.2-y.2|=plusGap x.2 y.2 := by
      change |max x.2 y.2-y.2|=max 0 (x.2-y.2)
      rcases le_total x.2 y.2 with he|he
      · rw [max_eq_right he,sub_self,abs_zero,max_eq_left (by linarith)]
      · rw [max_eq_left he,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    rw [p1,p2] at h
    change G x ≤ G y + L*max (plusGap x.1 y.1) (plusGap x.2 y.2)
    linarith

end Direction

section Envelope
variable {X Y : Type*} (d : Y → Y → ℝ) (g : X → Y) (f : X → ℝ) (L : ℝ)
def UpTerms (y : Y) : Set ℝ := {z | ∃ x, z=f x + L*d y (g x)}
def LoTerms (y : Y) : Set ℝ := {z | ∃ x, z=f x - L*d (g x) y}
noncomputable def Upper (y : Y) : ℝ := sInf (UpTerms d g f L y)
noncomputable def Lower (y : Y) : ℝ := sSup (LoTerms d g f L y)
def DirLip (A : Y → ℝ) : Prop := ∀ y z, A y ≤ A z + L*d y z
def PairTest : Prop := ∀ x x', f x ≤ f x' + L*d (g x) (g x')

theorem up_nonempty [Nonempty X] (y : Y) : (UpTerms d g f L y).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨_,x,rfl⟩
theorem lo_nonempty [Nonempty X] (y : Y) : (LoTerms d g f L y).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨_,x,rfl⟩

theorem up_bdd (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x) (y : Y) : BddBelow (UpTerms d g f L y) := by
  refine ⟨a,?_⟩
  rintro z ⟨x,rfl⟩
  linarith [ha x,mul_nonneg hL (hn y (g x))]
theorem lo_bdd (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (b : ℝ) (hb : ∀ x, f x≤b) (y : Y) : BddAbove (LoTerms d g f L y) := by
  refine ⟨b,?_⟩
  rintro z ⟨x,rfl⟩
  linarith [hb x,mul_nonneg hL (hn (g x) y)]

theorem upper_term (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x) (y : Y) (x : X) :
    Upper d g f L y ≤ f x + L*d y (g x) :=
  csInf_le (up_bdd d g f L hL hn a ha y) ⟨x,rfl⟩

theorem lower_term (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (b : ℝ) (hb : ∀ x, f x≤b) (y : Y) (x : X) :
    f x - L*d (g x) y ≤ Lower d g f L y :=
  le_csSup (lo_bdd d g f L hL hn b hb y) ⟨x,rfl⟩

theorem upper_directed [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    DirLip d L (Upper d g f L) := by
  intro y z
  suffices hh : Upper d g f L y - L*d y z ≤ Upper d g f L z by linarith
  apply le_csInf (up_nonempty d g f L z)
  rintro q ⟨x,rfl⟩
  linarith [upper_term d g f L hL hn a ha y x,mul_le_mul_of_nonneg_left (tri y z (g x)) hL]

theorem lower_directed [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (b : ℝ) (hb : ∀ x, f x≤b)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    DirLip d L (Lower d g f L) := by
  intro y z
  apply csSup_le (lo_nonempty d g f L y)
  rintro q ⟨x,rfl⟩
  linarith [lower_term d g f L hL hn b hb z x,mul_le_mul_of_nonneg_left (tri (g x) y z) hL]

theorem pair_necessary (A : Y → ℝ) (hA : DirLip d L A) (eq : ∀ x, A (g x)=f x) :
    PairTest d g f L := by
  intro x x'
  simpa [eq] using hA (g x) (g x')

theorem upper_exact [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x)
    (diag : ∀ y, d y y=0) (h : PairTest d g f L) (x : X) :
    Upper d g f L (g x)=f x := by
  apply le_antisymm
  · simpa [diag] using upper_term d g f L hL hn a ha (g x) x
  · exact le_csInf (up_nonempty d g f L _) (by rintro z ⟨x',rfl⟩; exact h x x')

theorem lower_exact [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (b : ℝ) (hb : ∀ x, f x≤b)
    (diag : ∀ y, d y y=0) (h : PairTest d g f L) (x : X) :
    Lower d g f L (g x)=f x := by
  apply le_antisymm
  · apply csSup_le (lo_nonempty d g f L _)
    rintro z ⟨x',rfl⟩
    linarith [h x' x]
  · simpa [diag] using lower_term d g f L hL hn b hb (g x) x

theorem pair_sufficient [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x)
    (diag : ∀ y, d y y=0) (tri : ∀ x y z, d x z≤d x y+d y z) (h : PairTest d g f L) :
    ∃ A : Y → ℝ, DirLip d L A ∧ ∀ x, A (g x)=f x :=
  ⟨Upper d g f L,upper_directed d g f L hL hn a ha tri,upper_exact d g f L hL hn a ha diag h⟩

theorem all_pair_iff [Nonempty X] (hL : 0≤L) (hn : ∀ y z, 0≤d y z) (a : ℝ) (ha : ∀ x, a≤f x)
    (diag : ∀ y, d y y=0) (tri : ∀ x y z, d x z≤d x y+d y z) :
    (∃ A : Y → ℝ, DirLip d L A ∧ ∀ x, A (g x)=f x) ↔ PairTest d g f L :=
  ⟨fun ⟨A,h,e⟩ => pair_necessary d g f L A h e,
    pair_sufficient d g f L hL hn a ha diag tri⟩

theorem upper_greatest [Nonempty X] (A : Y → ℝ) (hA : DirLip d L A)
    (eq : ∀ x, A (g x)=f x) (y : Y) :
    A y ≤ Upper d g f L y := by
  apply le_csInf (up_nonempty d g f L y)
  rintro z ⟨x,rfl⟩
  simpa [eq] using hA y (g x)

theorem lower_least [Nonempty X] (A : Y → ℝ) (hA : DirLip d L A)
    (eq : ∀ x, A (g x)=f x) (y : Y) :
    Lower d g f L y ≤ A y := by
  apply csSup_le (lo_nonempty d g f L y)
  rintro z ⟨x,rfl⟩
  linarith [hA (g x) y,eq x]

theorem gate_mono_from_zero (A : Y → ℝ) (hA : DirLip d L A)
    {x y : Y} (h : d x y=0) : A x≤A y := by
  simpa [h] using hA x y

end Envelope

section RealCoding
theorem antichain_coding (a b : ℝ)
    (h : a≤b ∧ -a≤-b) : a=b := by linarith [h.1,h.2]

theorem scalar_concave_cross (l m r : ℝ) (hl : m < l) (hr : m < r) :
    ¬ ((l+r)/2 ≤ m) := by linarith
theorem scalar_convex_cross (l m r : ℝ) (hl : l < m) (hr : r < m) :
    ¬ (m ≤ (l+r)/2) := by linarith

end RealCoding

section NativeOrdered
variable {A B C Z U V W : Type*}
  [Preorder Z] [Preorder U] [Preorder V] [PartialOrder W]
def OrderExact (f : A → B → Z) (g : A → U) : Prop :=
  ∀ a a', g a ≤ g a' ↔ RespLe f a a'

theorem exact_parent_comparison (f : A → B → C → Z) (g : A → U)
    (h : B → V) (k : A×B → W) (hg : OrderExact (leftView f) g)
    (hh : OrderExact (rightView f) h) (hk : OrderExact (jointView f) k)
    {a a' : A} {b b' : B} (ha : g a ≤ g a') (hb : h b ≤ h b') :
    k (a,b) ≤ k (a',b') :=
  (hk _ _).mpr (pair_le_compose f ((hg _ _).mp ha) ((hh _ _).mp hb))

theorem exact_realized_gate (g : A → U) (h : B → V) (k : A×B → W)
    (compat : ∀ a a' b b', g a ≤ g a' → h b ≤ h b' → k (a,b) ≤ k (a',b')) :
    ∃ M : Set.range g × Set.range h → W, Monotone M ∧
      ∀ a b, M (⟨g a,⟨a,rfl⟩⟩,⟨h b,⟨b,rfl⟩⟩) = k (a,b) := by
  classical
  let ag : Set.range g → A := fun u => Classical.choose u.property
  let bh : Set.range h → B := fun v => Classical.choose v.property
  have ga (u : Set.range g) : g (ag u) = u.val := Classical.choose_spec u.property
  have hb (v : Set.range h) : h (bh v) = v.val := Classical.choose_spec v.property
  let M : Set.range g × Set.range h → W := fun uv => k (ag uv.1,bh uv.2)
  refine ⟨M,?_ ,?_⟩
  · intro uv uv' he
    apply compat
    · rw [ga,ga]
      exact he.1
    · rw [hb,hb]
      exact he.2
  · intro a b
    let u : Set.range g := ⟨g a,⟨a,rfl⟩⟩
    let v : Set.range h := ⟨h b,⟨b,rfl⟩⟩
    have e1 : g (ag u)=g a := ga u
    have e2 : h (bh v)=h b := hb v
    exact le_antisymm (compat _ _ _ _ e1.le e2.le) (compat _ _ _ _ e1.ge e2.ge)

end NativeOrdered

section HierarchicalGap
theorem positive_gap_scale (x y d L : ℝ) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : x ≤ y + L*d) : plusGap x y ≤ L*d := by
  apply max_le (mul_nonneg hL hd)
  linarith

theorem hierarchy_bound (x y : ℝ × ℝ) (a b : ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (L1 L2 L3 : ℝ) (hl1 : 0≤L1) (hl2 : 0≤L2) (hl3 : 0≤L3)
    (ha : ∀ u v, a u ≤ a v + L1*plusGap u v)
    (hb : ∀ u v, b u ≤ b v + L2*plusGap u v)
    (hG : ∀ u v, G u ≤ G v + L3*prodGap u v) :
    G (a x.1,b x.2) ≤ G (a y.1,b y.2) + (L3*max L1 L2)*prodGap x y := by
  have h' : prodGap (a x.1,b x.2) (a y.1,b y.2) ≤ max L1 L2 * prodGap x y := by
    apply max_le
    · have e := positive_gap_scale _ _ _ _ (plusGap_nonneg _ _) hl1 (ha x.1 y.1)
      exact e.trans (mul_le_mul (le_max_left _ _) (le_max_left (plusGap x.1 y.1) _) (plusGap_nonneg _ _) (hl1.trans (le_max_left _ _)))
    · have e := positive_gap_scale _ _ _ _ (plusGap_nonneg _ _) hl2 (hb x.2 y.2)
      exact e.trans (mul_le_mul (le_max_right _ _) (le_max_right _ (plusGap x.2 y.2)) (plusGap_nonneg _ _) (hl2.trans (le_max_right _ _)))
  have e := mul_le_mul_of_nonneg_left h' hl3
  have e2 := hG (a x.1,b x.2) (a y.1,b y.2)
  rw [←mul_assoc] at e
  linarith

theorem two_coordinate_pair_witness (a b d L : ℝ) (hL : 0 ≤ L) :
    d ≤ L * max 0 (max a b) ↔ d ≤ 0 ∨ d ≤ L*a ∨ d ≤ L*b := by
  constructor
  · intro h
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab] at h
      rcases le_total b 0 with hb | hb
      · rw [max_eq_left hb,mul_zero] at h
        exact Or.inl h
      · rw [max_eq_right hb] at h
        exact Or.inr (Or.inr h)
    · rw [max_eq_left hab] at h
      rcases le_total a 0 with ha | ha
      · rw [max_eq_left ha,mul_zero] at h
        exact Or.inl h
      · rw [max_eq_right ha] at h
        exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact h.trans (mul_nonneg hL (le_max_left _ _))
    · exact h.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right 0 _)) hL)
    · exact h.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right 0 _)) hL)

end HierarchicalGap

section ForcedExample
def crossedCost (a b c : ℝ) : ℝ := max ((a-b)^2) (1-c^2)
def aView (a : ℝ) (bc : ℝ × ℝ) := crossedCost a bc.1 bc.2
def bView (b : ℝ) (ac : ℝ × ℝ) := crossedCost ac.1 b ac.2
def acView (ac : ℝ × ℝ) (b : ℝ) := crossedCost ac.1 b ac.2
def bcView (bc : ℝ × ℝ) (a : ℝ) := crossedCost a bc.1 bc.2
theorem a_not_total : ¬ (RespLe aView 0 1 ∨ RespLe aView 1 0) := by
  apply profile_crossing_obstructs aView (b := (1,1)) (b' := (0,1)) <;> norm_num [aView,crossedCost]
theorem b_not_total : ¬ (RespLe bView 0 1 ∨ RespLe bView 1 0) := by
  apply profile_crossing_obstructs bView (b := (1,1)) (b' := (0,1)) <;> norm_num [bView,crossedCost]
theorem ac_not_total : ¬ (RespLe acView (0,1) (1,1) ∨ RespLe acView (1,1) (0,1)) := by
  apply profile_crossing_obstructs acView (b := 1) (b' := 0) <;> norm_num [acView,crossedCost]
theorem bc_not_total : ¬ (RespLe bcView (0,1) (1,1) ∨ RespLe bcView (1,1) (0,1)) := by
  apply profile_crossing_obstructs bcView (b := 1) (b' := 0) <;> norm_num [bcView,crossedCost]
theorem grouped_ab_order (ab ab' : ℝ × ℝ) :
    RespLe (fun x c => crossedCost x.1 x.2 c) ab ab' ↔ (ab.1-ab.2)^2 ≤ (ab'.1-ab'.2)^2 := by
  constructor
  · intro h
    have e := h 1
    simp [crossedCost,max_eq_left (sq_nonneg (ab.1-ab.2)),max_eq_left (sq_nonneg (ab'.1-ab'.2))] at e
    simpa [max_eq_left (sq_nonneg (ab.1-ab.2)),max_eq_left (sq_nonneg (ab'.1-ab'.2))] using e
  · intro h c
    exact max_le_max h le_rfl
theorem grouped_c_order (c c' : ℝ) :
    RespLe (fun x (ab : ℝ×ℝ) => crossedCost ab.1 ab.2 x) c c' ↔
      max 0 (1-c^2) ≤ max 0 (1-c'^2) := by
  constructor
  · intro h
    simpa [crossedCost] using h (0,0)
  · intro h ab
    have h0 : 0 ≤ (ab.1-ab.2)^2 := sq_nonneg _
    calc
      crossedCost ab.1 ab.2 c = max ((ab.1-ab.2)^2) (max 0 (1-c^2)) := by
        unfold crossedCost; rw [←max_assoc,max_eq_left h0]
      _ ≤ max ((ab.1-ab.2)^2) (max 0 (1-c'^2)) := max_le_max le_rfl h
      _ = crossedCost ab.1 ab.2 c' := by
        unfold crossedCost; rw [←max_assoc,max_eq_left h0]

end ForcedExample

section Seams
variable {A J B C Z : Type*}
variable (f : A → J → B → C → Z)
def seamLeft : (A × J) → (B × C) → Z := fun aj bc => f aj.1 aj.2 bc.1 bc.2
def seamRight : (J × B) → (A × C) → Z := fun jb ac => f ac.1 jb.1 jb.2 ac.2
def seamWhole : (A × J × B) → C → Z := fun ajb c => f ajb.1 ajb.2.1 ajb.2.2 c

theorem same_seam_eq_repair (a a' : A) (j : J) (b b' : B)
    (hl : RespEq (seamLeft f) (a,j) (a',j))
    (hr : RespEq (seamRight f) (j,b) (j,b')) :
    RespEq (seamWhole f) (a,j,b) (a',j,b') := by
  intro c
  exact (hl (b,c)).trans (hr (a',c))

variable [Preorder Z]
theorem same_seam_order_repair (a a' : A) (j : J) (b b' : B)
    (hl : RespLe (seamLeft f) (a,j) (a',j))
    (hr : RespLe (seamRight f) (j,b) (j,b')) :
    RespLe (seamWhole f) (a,j,b) (a',j,b') := by
  intro c
  exact (hl (b,c)).trans (hr (a',c))

end Seams

section Parity
def parity (a j b : Bool) (_ : Unit) : Bool := xor (xor a j) b
theorem parity_overlap_same_left :
    RespEq (seamLeft parity) (false,false) (true,true) := by
  rintro ⟨b,c⟩
  cases b <;> rfl
theorem parity_overlap_same_right :
    RespEq (seamRight parity) (false,false) (true,true) := by
  rintro ⟨a,c⟩
  cases a <;> rfl
theorem parity_overlap_diff_whole :
    ¬ RespEq (seamWhole parity) (false,false,false) (true,true,true) := by
  intro h
  have e := h ()
  change false = true at e
  contradiction

end Parity

section Conflict
variable {I S T Q : Type*} (real : I → S → Prop) (p : I → S → Q)
def Conflict (s t : S) : Prop := ∃ i, real i s ∧ real i t ∧ p i s ≠ p i t
def Separates (θ : S → T) : Prop := ∀ s t, Conflict real p s t → θ s ≠ θ t

theorem conflict_irrefl (s : S) : ¬ Conflict real p s s := by
  rintro ⟨i,_,_,h⟩
  exact h rfl
theorem conflict_symm {s t : S} (h : Conflict real p s t) : Conflict real p t s := by
  obtain ⟨i,hs,ht,h⟩ := h
  exact ⟨i,ht,hs,h.symm⟩

theorem seam_separation_necessary (θ : S→T) (H : I → T → Q)
    (h : ∀ i s, real i s → H i (θ s)=p i s) : Separates real p θ := by
  intro s t hc eq
  obtain ⟨i,hs,ht,neq⟩ := hc
  apply neq
  rw [←h i s hs,←h i t ht,eq]

theorem seam_separation_sufficient [Nonempty Q] (θ : S→T) (sep : Separates real p θ) :
    ∃ H : I→T→Q, ∀ i s, real i s → H i (θ s)=p i s := by
  classical
  let H : I→T→Q := fun i t => if e : ∃ s, real i s ∧ θ s=t then p i (Classical.choose e)
    else Classical.choice inferInstance
  refine ⟨H,?_⟩
  intro i s hs
  have ne : ∃ x, real i x ∧ θ x=θ s := ⟨s,hs,rfl⟩
  unfold H
  rw [dif_pos ne]
  by_contra bad
  have witness := Classical.choose_spec ne
  exact (sep _ _ ⟨i,witness.1,hs,bad⟩) witness.2

theorem seam_decoder_iff [Nonempty Q] (θ : S→T) :
    (∃ H : I→T→Q, ∀ i s, real i s → H i (θ s)=p i s) ↔ Separates real p θ :=
  ⟨fun ⟨H,h⟩ => seam_separation_necessary real p θ H h,seam_separation_sufficient real p θ⟩

end Conflict
end ResponseComposition
