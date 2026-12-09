import Mathlib

namespace QuantitativeBridge

section Closure
variable {A : Type*} [CompleteLattice A]

structure Hull (A : Type*) [CompleteLattice A] where
  close : A → A
  mono : Monotone close
  extensive : ∀ x, x ≤ close x
  idem : ∀ x, close (close x) = close x

def Model (h : Hull A) (L U x : A) : Prop :=
  h.close x = x ∧ L ≤ x ∧ x ≤ U

theorem close_le_model (h : Hull A) {L U x : A}
    (hx : Model h L U x) : h.close L ≤ x := by
  calc
    h.close L ≤ h.close x := h.mono hx.2.1
    _ = x := hx.1

theorem least_model (h : Hull A) {L U : A} (ok : h.close L ≤ U) :
    Model h L U (h.close L) := ⟨h.idem L, h.extensive L, ok⟩

theorem feasible_iff (h : Hull A) (L U : A) :
    (∃ x, Model h L U x) ↔ h.close L ≤ U := by
  constructor
  · rintro ⟨x,hx⟩
    exact (close_le_model h hx).trans hx.2.2
  · exact fun hx => ⟨_,least_model h hx⟩

theorem threshold_iff (h : Hull A) (L U t : A) :
    (∃ x, Model h L U x ∧ t ≤ x) ↔ h.close (L ⊔ t) ≤ U := by
  constructor
  · rintro ⟨x,hx,ht⟩
    exact (h.mono (sup_le hx.2.1 ht)).trans (hx.1.le.trans hx.2.2)
  · intro ht
    refine ⟨h.close (L ⊔ t), ⟨h.idem _, le_sup_left.trans (h.extensive _), ht⟩, ?_⟩
    exact le_sup_right.trans (h.extensive _)

theorem common_meet (h : Hull A) (L U x y : A)
    (hx : Model h L U x) (hy : Model h L U y) :
    Model h L U (x ⊓ y) := by
  refine ⟨le_antisymm (le_inf ?_ ?_) (h.extensive _), le_inf hx.2.1 hy.2.1,
    inf_le_left.trans hx.2.2⟩
  · exact (h.mono inf_le_left).trans hx.1.le
  · exact (h.mono inf_le_right).trans hy.1.le

theorem common_inf (h : Hull A) (L U : A) (S : Set A)
    (hn : S.Nonempty) (hs : ∀ x ∈ S, Model h L U x) :
    Model h L U (sInf S) := by
  refine ⟨le_antisymm ?_ (h.extensive _), le_sInf (fun x hx => (hs x hx).2.1), ?_⟩
  · apply le_sInf
    intro x hx
    exact (h.mono (sInf_le hx)).trans (hs x hx).1.le
  · obtain ⟨x,hx⟩ := hn
    exact (sInf_le hx).trans (hs x hx).2.2

def Envelope (h : Hull A) (L U : A) : A := sSup {x | Model h L U x}

theorem model_le_envelope (h : Hull A) {L U x : A} (hx : Model h L U x) :
    x ≤ Envelope h L U := le_sSup hx

theorem envelope_le_cap (h : Hull A) (L U : A) :
    Envelope h L U ≤ U := sSup_le (fun _ hx => hx.2.2)

theorem greatest_iff (h : Hull A) (L U : A) (ok : h.close L ≤ U) :
    (∃ x, Model h L U x ∧ ∀ y, Model h L U y → y ≤ x)
      ↔ h.close (Envelope h L U) = Envelope h L U := by
  constructor
  · rintro ⟨x,hx,hgreat⟩
    have he : Envelope h L U = x := le_antisymm (sSup_le (fun y hy => hgreat y hy))
      (model_le_envelope h hx)
    rw [he, hx.1]
  · intro hf
    refine ⟨_, ⟨hf, (h.extensive L).trans (model_le_envelope h (least_model h ok)),
      envelope_le_cap h L U⟩, ?_⟩
    intro y hy
    exact model_le_envelope h hy

theorem unique_iff (h : Hull A) (L U : A) (ok : h.close L ≤ U) :
    (∀ x, Model h L U x → x = h.close L) ↔ Envelope h L U = h.close L := by
  constructor
  · intro hu
    refine le_antisymm (sSup_le ?_) (model_le_envelope h (least_model h ok))
    intro x hx
    exact (hu x hx).le
  · intro he x hx
    exact le_antisymm ((model_le_envelope h hx).trans he.le) (close_le_model h hx)

theorem tightened_cap_same (h : Hull A) (L U x : A) :
    Model h L U x ↔ Model h L (Envelope h L U) x := by
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.1,model_le_envelope h hx⟩
  · intro hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans (envelope_le_cap h L U)⟩

theorem strengthen_lower (h : Hull A) {L L' U x : A} (hl : L ≤ L')
    (hx : Model h L' U x) : Model h L U x := ⟨hx.1,hl.trans hx.2.1,hx.2.2⟩

theorem tighten_upper (h : Hull A) {L U U' x : A} (hu : U' ≤ U)
    (hx : Model h L U' x) : Model h L U x := ⟨hx.1,hx.2.1,hx.2.2.trans hu⟩

end Closure

section Grades
variable {G X : Type*} [CompleteLattice G]

structure IntegralLaw (G : Type*) [CompleteLattice G] where
  mul : G → G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_left : ∀ a, mul ⊤ a = a
  one_right : ∀ a, mul a ⊤ = a
  mono : ∀ {a b c d}, a ≤ b → c ≤ d → mul a c ≤ mul b d
  left_sup : ∀ a b c, mul (a ⊔ b) c = mul a c ⊔ mul b c
  right_sup : ∀ a b c, mul a (b ⊔ c) = mul a b ⊔ mul a c
  left_sSup : ∀ (S : Set G) c, mul (sSup S) c = sSup ((fun x => mul x c) '' S)
  right_sSup : ∀ a (S : Set G), mul a (sSup S) = sSup (mul a '' S)

variable (q : IntegralLaw G)

def Closed (H : X → X → G) : Prop :=
  (∀ x, H x x = ⊤) ∧ ∀ x y z, q.mul (H x y) (H y z) ≤ H x z

theorem mul_le_left (a b : G) : q.mul a b ≤ a := by
  simpa only [q.one_right] using (q.mono (le_refl a) (le_top : b ≤ ⊤))

theorem mul_le_right (a b : G) : q.mul a b ≤ b := by
  simpa only [q.one_left] using (q.mono (le_top : a ≤ ⊤) (le_refl b))

def Bolster (C : X → X → G) (a b : X) (t : G) (x y : X) : G :=
  C x y ⊔ q.mul (q.mul (C x a) t) (C b y)

theorem bolster_base (C : X → X → G) (a b : X) (t : G) :
    C ≤ Bolster q C a b t := fun _ _ => le_sup_left

theorem bolster_mono (C : X → X → G) (a b : X) :
    Monotone (Bolster q C a b) := by
  intro t u h x y
  exact sup_le_sup_left (q.mono (q.mono le_rfl h) le_rfl) _

theorem bolster_mark (C : X → X → G) (hc : Closed q C) (a b : X) (t : G) :
    Bolster q C a b t a b = C a b ⊔ t := by
  simp [Bolster, hc.1 a, hc.1 b, q.one_left, q.one_right]

theorem bolster_closed (C : X → X → G) (hc : Closed q C) (a b : X) (t : G) :
    Closed q (Bolster q C a b t) := by
  constructor
  · intro x
    simp [Bolster,hc.1 x]
  · intro x y z
    simp only [Bolster, q.left_sup, q.right_sup]
    apply sup_le
    · apply sup_le
      · exact (hc.2 x y z).trans le_sup_left
      · refine le_trans ?_ le_sup_right
        rw [← q.assoc, ← q.assoc]
        exact q.mono (q.mono (hc.2 x y a) le_rfl) le_rfl
    · apply sup_le
      · refine le_trans ?_ le_sup_right
        rw [q.assoc]
        exact q.mono le_rfl (hc.2 b y z)
      · refine le_trans ?_ le_sup_right
        have hx : q.mul (q.mul (C x a) t) (C b y) ≤ q.mul (C x a) t :=
          mul_le_left q _ _
        have hy : q.mul (q.mul (C y a) t) (C b z) ≤ C b z :=
          mul_le_right q _ _
        exact q.mono hx hy

theorem bolster_least (C H : X → X → G) (hh : Closed q H) (hCH : C ≤ H)
    (a b : X) (t : G) (ht : t ≤ H a b) :
    Bolster q C a b t ≤ H := by
  intro x y
  apply sup_le (hCH x y)
  calc
    _ ≤ q.mul (q.mul (H x a) (H a b)) (H b y) :=
      q.mono (q.mono (hCH x a) ht) (hCH b y)
    _ ≤ q.mul (H x b) (H b y) := q.mono (hh.2 x a b) le_rfl
    _ ≤ H x y := hh.2 x b y

theorem bolster_idle (C : X → X → G) (hc : Closed q C) (a b : X) (t : G)
    (ht : t ≤ C a b) : Bolster q C a b t = C :=
  le_antisymm (bolster_least q C C hc le_rfl a b t ht) (bolster_base q C a b t)

def Candidate (C U H : X → X → G) : Prop := Closed q H ∧ C ≤ H ∧ H ≤ U

theorem threshold_characterization (C U : X → X → G) (hc : Closed q C) (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ t ≤ H a b) ↔ Bolster q C a b t ≤ U := by
  constructor
  · rintro ⟨H,⟨hh,hCH,hHU⟩,ht⟩
    exact (bolster_least q C H hh hCH a b t ht).trans hHU
  · intro h
    refine ⟨_, ⟨bolster_closed q C hc a b t,bolster_base q C a b t,h⟩,?_⟩
    rw [bolster_mark q C hc a b t]
    exact le_sup_right

theorem exact_characterization (C U : X → X → G) (hc : Closed q C) (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ H a b = t) ↔
      C a b ≤ t ∧ Bolster q C a b t ≤ U := by
  constructor
  · rintro ⟨H,hh,ht⟩
    exact ⟨ht ▸ hh.2.1 a b,
      (threshold_characterization q C U hc a b t).mp ⟨H,hh,ht.ge⟩⟩
  · rintro ⟨hct,h⟩
    refine ⟨_,⟨bolster_closed q C hc a b t,bolster_base q C a b t,h⟩,?_⟩
    rw [bolster_mark q C hc a b t, sup_eq_right.mpr hct]

theorem marginal_order_convex (C U : X → X → G) (hc : Closed q C) (a b : X)
    {s t : G} (hst : s ≤ t) (hcs : C a b ≤ s)
    (ht : ∃ H, Candidate q C U H ∧ H a b = t) :
    ∃ H, Candidate q C U H ∧ H a b = s := by
  apply (exact_characterization q C U hc a b s).2
  exact ⟨hcs, (bolster_mono q C a b hst).trans
    ((exact_characterization q C U hc a b t).1 ht).2⟩

def Cap (C U : X → X → G) (a b : X) : G :=
  sSup {t | Bolster q C a b t ≤ U}

theorem cap_upper (C U : X → X → G) (a b : X) (t : G)
    (ht : Bolster q C a b t ≤ U) : t ≤ Cap q C U a b := le_sSup ht

theorem base_le_cap (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U) (a b : X) :
    C a b ≤ Cap q C U a b := by
  apply cap_upper q
  rwa [bolster_idle q C hc a b (C a b) le_rfl]

theorem cap_le_upper (C U : X → X → G) (hc : Closed q C) (a b : X) :
    Cap q C U a b ≤ U a b := by
  apply sSup_le
  intro t ht
  have h := ht a b
  rw [bolster_mark q C hc a b t] at h
  exact le_sup_right.trans h

theorem capacity_attains (C U : X → X → G) (hCU : C ≤ U)
    (a b : X) : Bolster q C a b (Cap q C U a b) ≤ U := by
  intro x y
  unfold Bolster Cap
  apply sup_le (hCU x y)
  rw [q.right_sSup, q.left_sSup]
  apply sSup_le
  rintro z ⟨v,⟨t,ht,rfl⟩,rfl⟩
  exact le_sup_right.trans (ht x y)

theorem exact_interval (C U : X → X → G) (hc : Closed q C) (a b : X)
    (hm : Bolster q C a b (Cap q C U a b) ≤ U) (t : G) :
    (∃ H, Candidate q C U H ∧ H a b = t) ↔ C a b ≤ t ∧ t ≤ Cap q C U a b := by
  rw [exact_characterization q C U hc a b t]
  exact and_congr_right (fun _ => ⟨cap_upper q C U a b t,
    fun ht => (bolster_mono q C a b ht).trans hm⟩)

theorem candidate_le_cap (C U H : X → X → G) (hc : Closed q C)
    (hh : Candidate q C U H) : H ≤ Cap q C U := by
  intro a b
  exact cap_upper q C U a b (H a b)
    ((threshold_characterization q C U hc a b (H a b)).1 ⟨H,hh,le_rfl⟩)

theorem greatest_candidate (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U)
    (hp : Closed q (Cap q C U)) :
    Candidate q C U (Cap q C U) ∧ ∀ H, Candidate q C U H → H ≤ Cap q C U := by
  refine ⟨⟨hp,fun a b => base_le_cap q C U hc hCU a b,fun a b => cap_le_upper q C U hc a b⟩,?_⟩
  exact fun H => candidate_le_cap q C U H hc

theorem greatest_candidate_only_if (C U : X → X → G) (hc : Closed q C)
    (hm : ∀ a b, Bolster q C a b (Cap q C U a b) ≤ U)
    (H : X → X → G) (hh : Candidate q C U H)
    (hg : ∀ H', Candidate q C U H' → H' ≤ H) :
    H = Cap q C U := by
  apply le_antisymm (candidate_le_cap q C U H hc hh)
  intro a b
  have h := hg (Bolster q C a b (Cap q C U a b))
    ⟨bolster_closed q C hc a b _, bolster_base q C a b _, hm a b⟩ a b
  rw [bolster_mark q C hc a b] at h
  exact le_sup_right.trans h

def Protect (D : X → X → Prop) (H : X → X → G) : Prop :=
  ∀ x y, D x y → ¬ (H x y = ⊤ ∧ H y x = ⊤)

theorem protect_down {D : X → X → Prop} {H K : X → X → G} (hh : Protect D H)
    (hk : K ≤ H) : Protect D K := by
  intro x y hd h
  apply hh x y hd
  exact ⟨top_unique (h.1 ▸ hk x y),top_unique (h.2 ▸ hk y x)⟩

theorem protected_exact (C U : X → X → G) (hc : Closed q C) (D : X → X → Prop)
    (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ Protect D H ∧ H a b = t) ↔
    C a b ≤ t ∧ Bolster q C a b t ≤ U ∧ Protect D (Bolster q C a b t) := by
  constructor
  · rintro ⟨H,hh,hp,ht⟩
    have hle := bolster_least q C H hh.1 hh.2.1 a b t ht.ge
    exact ⟨ht ▸ hh.2.1 a b,hle.trans hh.2.2,protect_down hp hle⟩
  · rintro ⟨hct,hU,hp⟩
    refine ⟨_,⟨bolster_closed q C hc a b t,bolster_base q C a b t,hU⟩,hp,?_⟩
    rw [bolster_mark q C hc a b t,sup_eq_right.mpr hct]

theorem principal_capacity_iff (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U)
    (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ t ≤ H a b) ↔ t ≤ Cap q C U a b := by
  rw [threshold_characterization q C U hc a b t]
  exact ⟨cap_upper q C U a b t,fun ht => (bolster_mono q C a b ht).trans
    (capacity_attains q C U hCU a b)⟩

theorem exact_interval_unconditional (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U)
    (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ H a b = t) ↔ C a b ≤ t ∧ t ≤ Cap q C U a b :=
  exact_interval q C U hc a b (capacity_attains q C U hCU a b) t

theorem all_upper_attain_iff (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U) :
    (∃ H, Candidate q C U H ∧ ∀ a b, H a b = Cap q C U a b) ↔ Closed q (Cap q C U) := by
  constructor
  · rintro ⟨H,hH,h⟩
    have he : H = Cap q C U := funext (fun a => funext (h a))
    exact he ▸ hH.1
  · intro hp
    exact ⟨_,(greatest_candidate q C U hc hCU hp).1,fun _ _ => rfl⟩

theorem unique_candidate_iff (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U) :
    (∀ H, Candidate q C U H → H = C) ↔ Cap q C U = C := by
  constructor
  · intro hh
    apply le_antisymm _ (fun a b => base_le_cap q C U hc hCU a b)
    intro a b
    have h := hh (Bolster q C a b (Cap q C U a b))
      ⟨bolster_closed q C hc a b _,bolster_base q C a b _,capacity_attains q C U hCU a b⟩
    have e := congrFun (congrFun h a) b
    rw [bolster_mark q C hc a b] at e
    exact le_sup_right.trans e.le
  · intro hp H hh
    exact le_antisymm ((candidate_le_cap q C U H hc hh).trans hp.le) hh.2.1

def TopPrime (G : Type*) [CompleteLattice G] : Prop :=
  ∀ S : Set G, S.Nonempty → sSup S = ⊤ → ⊤ ∈ S

theorem top_prime_join {G : Type*} [CompleteLattice G] (hp : TopPrime G) (a b : G)
    (h : a ⊔ b = ⊤) : a = ⊤ ∨ b = ⊤ := by
  have hm := hp ({a,b} : Set G) ⟨a,by simp⟩ (by simpa using h)
  simpa [eq_comm] using hm

theorem bolster_top_without_new (C : X → X → G) (a b : X) (t : G)
    (hp : TopPrime G) (ht : t ≠ ⊤) (x y : X)
    (hh : Bolster q C a b t x y = ⊤) : C x y = ⊤ := by
  rcases top_prime_join hp _ _ hh with h | h
  · exact h
  · exfalso
    have hh' : q.mul (q.mul (C x a) t) (C b y) ≤ t :=
      (mul_le_left q _ _).trans (mul_le_right q _ _)
    exact ht (top_unique (h ▸ hh'))

theorem protected_non_top (C : X → X → G) (a b : X) (t : G)
    (hp : TopPrime G) (ht : t ≠ ⊤) (D : X → X → Prop) (hC : Protect D C) :
    Protect D (Bolster q C a b t) := by
  intro x y hd hh
  exact hC x y hd ⟨bolster_top_without_new q C a b t hp ht x y hh.1,
    bolster_top_without_new q C a b t hp ht y x hh.2⟩

theorem protected_sup (C : X → X → G) (a b : X)
    (hp : TopPrime G) (D : X → X → Prop) (hC : Protect D C)
    (S : Set G) (hn : S.Nonempty) (hS : ∀ t ∈ S, Protect D (Bolster q C a b t)) :
    Protect D (Bolster q C a b (sSup S)) := by
  by_cases h : sSup S = ⊤
  · rw [h]
    exact hS ⊤ (hp S hn h)
  · exact protected_non_top q C a b _ hp h D hC

def ProtectedCap (C U : X → X → G) (D : X → X → Prop) (a b : X) : G :=
  sSup {t | Bolster q C a b t ≤ U ∧ Protect D (Bolster q C a b t)}

theorem protected_cap_attains (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U)
    (D : X → X → Prop) (hC : Protect D C) (hp : TopPrime G) (a b : X) :
    Bolster q C a b (ProtectedCap q C U D a b) ≤ U ∧
      Protect D (Bolster q C a b (ProtectedCap q C U D a b)) := by
  constructor
  · have h : ProtectedCap q C U D a b ≤ Cap q C U a b := by
      apply sSup_le
      exact fun t ht => cap_upper q C U a b t ht.1
    exact (bolster_mono q C a b h).trans (capacity_attains q C U hCU a b)
  · unfold ProtectedCap
    apply protected_sup q C a b hp D hC
    · refine ⟨C a b,?_⟩
      change Bolster q C a b (C a b) ≤ U ∧ Protect D (Bolster q C a b (C a b))
      rw [bolster_idle q C hc a b (C a b) le_rfl]
      exact ⟨hCU,hC⟩
    · exact fun _ ht => ht.2

theorem protected_interval (C U : X → X → G) (hc : Closed q C) (hCU : C ≤ U)
    (D : X → X → Prop) (hC : Protect D C) (hp : TopPrime G) (a b : X) (t : G) :
    (∃ H, Candidate q C U H ∧ Protect D H ∧ H a b = t) ↔
      C a b ≤ t ∧ t ≤ ProtectedCap q C U D a b := by
  rw [protected_exact q C U hc D a b t]
  constructor
  · rintro ⟨ht,hU,hP⟩
    exact ⟨ht,le_sSup ⟨hU,hP⟩⟩
  · rintro ⟨ht,hp'⟩
    have h := protected_cap_attains q C U hc hCU D hC hp a b
    exact ⟨ht,(bolster_mono q C a b hp').trans h.1,
      protect_down h.2 (bolster_mono q C a b hp')⟩

end Grades

section Sandwich
variable {G : Type*} [CompleteLattice G]
variable (m : G → G → G)
variable (mm : ∀ {a b c d : G}, a ≤ b → c ≤ d → m a c ≤ m b d)
include mm

def Stable (c t : G) : Prop := m (m t c) t ≤ t

def Sat (c t : G) : G := sInf {v | t ≤ v ∧ Stable m c v}

omit mm in
theorem sat_extensive (c t : G) : t ≤ Sat m c t :=
  le_sInf (fun _ hv => hv.1)

omit mm in
theorem sat_least (c t v : G) (ht : t ≤ v) (hv : Stable m c v) :
    Sat m c t ≤ v := sInf_le ⟨ht,hv⟩

theorem sat_stable (c t : G) : Stable m c (Sat m c t) := by
  unfold Stable
  apply le_sInf
  intro v hv
  have hs : Sat m c t ≤ v := sat_least m c t v hv.1 hv.2
  exact (mm (mm hs le_rfl) hs).trans hv.2

theorem sat_fixed_iff (c t : G) : Sat m c t = t ↔ Stable m c t := by
  constructor
  · intro h
    rw [← h]
    exact sat_stable m mm c t
  · intro h
    exact le_antisymm (sat_least m c t t le_rfl h) (sat_extensive m c t)

theorem sat_mono (c : G) : Monotone (Sat m c) := by
  intro t v h
  exact sat_least m c t _ (h.trans (sat_extensive m c v)) (sat_stable m mm c v)

theorem sat_idem (c t : G) : Sat m c (Sat m c t) = Sat m c t :=
  (sat_fixed_iff m mm c _).2 (sat_stable m mm c t)

def satHull (c : G) : Hull G :=
  ⟨Sat m c,sat_mono m mm c,sat_extensive m c,sat_idem m mm c⟩

omit mm in
theorem stable_join_iff (c p q : G)
    (hmL : ∀ a b d, m (a ⊔ b) d = m a d ⊔ m b d)
    (hmR : ∀ a b d, m a (b ⊔ d) = m a b ⊔ m a d)
    (hp : Stable m c p) (hq : Stable m c q) :
    Stable m c (p ⊔ q) ↔ m (m p c) q ≤ p ⊔ q ∧ m (m q c) p ≤ p ⊔ q := by
  unfold Stable
  rw [hmL,hmL,hmR,hmR]
  constructor
  · intro h
    exact ⟨le_sup_right.trans (le_sup_left.trans h),
      le_sup_left.trans (le_sup_right.trans h)⟩
  · rintro ⟨hpq,hqp⟩
    exact sup_le (sup_le (hp.trans le_sup_left) hpq) (sup_le hqp (hq.trans le_sup_right))

theorem stable_directed_sup (c : G) (S : Set G)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, x ≤ z ∧ y ≤ z)
    (hs : ∀ x ∈ S, Stable m c x)
    (hl : ∀ (T : Set G) a, m (sSup T) a = sSup ((fun x => m x a) '' T))
    (hr : ∀ a (T : Set G), m a (sSup T) = sSup (m a '' T)) :
    Stable m c (sSup S) := by
  unfold Stable
  rw [hl,hr]
  apply sSup_le
  rintro _ ⟨y,hy,rfl⟩
  rw [hl]
  apply sSup_le
  rintro _ ⟨v,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨z,hz,hxz,hyz⟩ := hd x hx y hy
  exact (mm (mm hxz le_rfl) hyz).trans ((hs z hz).trans (le_sSup hz))

theorem sat_join_preserves_iff (c : G) :
    (∀ p q, Sat m c (p ⊔ q) = Sat m c p ⊔ Sat m c q) ↔
      (∀ p q, Stable m c p → Stable m c q → Stable m c (p ⊔ q)) := by
  constructor
  · intro hf p q hp hq
    apply (sat_fixed_iff m mm c _).1
    rw [hf, (sat_fixed_iff m mm c p).2 hp,(sat_fixed_iff m mm c q).2 hq]
  · intro hf p q
    apply le_antisymm
    · exact sat_least m c _ _ (sup_le_sup (sat_extensive m c p) (sat_extensive m c q))
        (hf _ _ (sat_stable m mm c p) (sat_stable m mm c q))
    · exact sup_le (sat_mono m mm c le_sup_left) (sat_mono m mm c le_sup_right)

theorem sat_sup_preserves_iff (c : G) :
    (∀ S : Set G, Sat m c (sSup S) = sSup (Sat m c '' S)) ↔
      (∀ S : Set G, (∀ v ∈ S, Stable m c v) → Stable m c (sSup S)) := by
  constructor
  · intro h S hS
    have he : Sat m c '' S = S := by
      ext v
      constructor
      · rintro ⟨x,hx,rfl⟩
        rwa [(sat_fixed_iff m mm c x).2 (hS x hx)]
      · intro hv
        exact ⟨v,hv,(sat_fixed_iff m mm c v).2 (hS v hv)⟩
    apply (sat_fixed_iff m mm c _).1
    rw [h,he]
  · intro h S
    apply le_antisymm
    · apply sat_least m c
      · apply sSup_le
        intro v hv
        exact (sat_extensive m c v).trans (le_sSup ⟨v,hv,rfl⟩)
      · apply h
        rintro _ ⟨v,_,rfl⟩
        exact sat_stable m mm c v
    · apply sSup_le
      rintro _ ⟨v,hv,rfl⟩
      exact sat_mono m mm c (le_sSup hv)

theorem all_caps_principal_iff (c : G) :
    (∀ r : G, ∀ S : Set G, (∀ t ∈ S, Sat m c t ≤ r) → Sat m c (sSup S) ≤ r)
      ↔ (∀ S : Set G, Sat m c (sSup S) = sSup (Sat m c '' S)) := by
  constructor
  · intro hp S
    apply le_antisymm
    · apply hp _ S
      intro t ht
      exact le_sSup ⟨t,ht,rfl⟩
    · apply sSup_le
      rintro _ ⟨t,ht,rfl⟩
      exact sat_mono m mm c (le_sSup ht)
  · intro hp r S h
    rw [hp]
    apply sSup_le
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht

end Sandwich

section SharpMark
variable {G : Type*} [CompleteLattice G]
variable (q : IntegralLaw G)

def TwoGrade (t : G) : Bool → Bool → G
  | false, true => t
  | _, _ => ⊤

theorem twoGrade_closed (t : G) : Closed q (TwoGrade t) := by
  constructor
  · intro x
    cases x <;> rfl
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [TwoGrade,q.one_left,q.one_right]

def TwoProtect (x y : Bool) : Prop := x ≠ y

theorem twoGrade_protected_iff (t : G) : Protect TwoProtect (TwoGrade t) ↔ t ≠ ⊤ := by
  constructor
  · intro h ht
    exact h false true (by decide : false ≠ true) ⟨ht,rfl⟩
  · intro ht x y hd
    cases x <;> cases y <;> simp [TwoProtect,TwoGrade] at *
    · exact ht
    · exact ht

theorem twoGrade_monotone : Monotone (TwoGrade : G → Bool → Bool → G) := by
  intro t u ht x y
  cases x <;> cases y <;> simp [TwoGrade,ht]

theorem twoGrade_sSup (S : Set G) (hn : S.Nonempty) :
    TwoGrade (sSup S) = fun x y => ⨆ t : S, TwoGrade (t : G) x y := by
  obtain ⟨t,ht⟩ := hn
  funext x y
  cases x <;> cases y <;> simp only [TwoGrade]
  · exact le_antisymm (le_iSup_of_le ⟨t,ht⟩ le_rfl) le_top
  · exact le_antisymm (sSup_le (fun u hu => le_iSup_of_le ⟨u,hu⟩ le_rfl))
      (iSup_le (fun u => le_sSup u.property))
  · exact le_antisymm (le_iSup_of_le ⟨t,ht⟩ le_rfl) le_top
  · exact le_antisymm (le_iSup_of_le ⟨t,ht⟩ le_rfl) le_top

theorem universal_protected_marginal_requires_prime
    (h : ∀ (C U : Bool → Bool → G), Closed q C → C ≤ U → Protect TwoProtect C →
      ∃ H, Candidate q C U H ∧ Protect TwoProtect H ∧
        ∀ K, Candidate q C U K → Protect TwoProtect K → K false true ≤ H false true) :
    TopPrime G := by
  intro S hn hs
  by_contra hnot
  have hne : ∀ t ∈ S, t ≠ ⊤ := by
    intro t ht htop
    exact hnot (htop ▸ ht)
  obtain ⟨t,ht⟩ := hn
  have hbot : (⊥ : G) ≠ ⊤ := fun he => hne t ht (top_unique (he ▸ (bot_le : (⊥ : G) ≤ t)))
  obtain ⟨H,hH,hp,hmax⟩ := h (TwoGrade (⊥ : G)) ⊤ (twoGrade_closed q _)
    le_top ((twoGrade_protected_iff _).2 hbot)
  have htop : (⊤ : G) ≤ H false true := by
    rw [← hs]
    exact sSup_le (fun s hs' => hmax (TwoGrade s)
      ⟨twoGrade_closed q s,twoGrade_monotone bot_le,le_top⟩
      ((twoGrade_protected_iff s).2 (hne s hs')))
  have hr : H true false = ⊤ := top_unique (hH.2.1 true false)
  exact hp false true (by decide : false ≠ true) ⟨top_unique htop,hr⟩

theorem universal_protected_marginal_iff :
    (∀ (C U : Bool → Bool → G), Closed q C → C ≤ U → Protect TwoProtect C →
      ∃ H, Candidate q C U H ∧ Protect TwoProtect H ∧
        ∀ K, Candidate q C U K → Protect TwoProtect K → K false true ≤ H false true)
      ↔ TopPrime G := by
  constructor
  · exact universal_protected_marginal_requires_prime q
  · intro hp C U hc hCU hC
    let t := ProtectedCap q C U TwoProtect false true
    have h := protected_cap_attains q C U hc hCU TwoProtect hC hp false true
    refine ⟨Bolster q C false true t,
      ⟨bolster_closed q C hc _ _ _,bolster_base q C _ _ _,h.1⟩,h.2,?_⟩
    intro K hk hkp
    have hExact := (protected_interval q C U hc hCU TwoProtect hC hp false true (K false true)).1
      ⟨K,hk,hkp,rfl⟩
    rw [bolster_mark q C hc]
    exact hExact.2.trans le_sup_right

end SharpMark

section PathSharp
def Chain (S : Set Nat) (x y : Nat) : Prop :=
  x ≤ y ∧ ∀ k, x ≤ k → k < y → k ∈ S

theorem chain_refl (S : Set Nat) (x : Nat) : Chain S x x := by
  refine ⟨le_rfl,?_⟩
  intro k h h'
  omega

theorem chain_trans (S : Set Nat) {x y z : Nat} (hxy : Chain S x y) (hyz : Chain S y z) :
    Chain S x z := by
  refine ⟨hxy.1.trans hyz.1,?_⟩
  intro k hx hz
  by_cases hy : k < y
  · exact hxy.2 k hx hy
  · exact hyz.2 k (by omega) hz

theorem chain_step (S : Set Nat) (k : Nat) : Chain S k (k+1) ↔ k ∈ S := by
  constructor
  · intro h
    exact h.2 k le_rfl (by omega)
  · intro hk
    refine ⟨by omega,?_⟩
    intro j hj hj'
    have e : j = k := by omega
    exact e ▸ hk

theorem chain_cap (S : Set Nat) (n : Nat) :
    ¬ Chain S 0 n ↔ ∃ k, k < n ∧ k ∉ S := by
  classical
  simp [Chain]

theorem forced_chain (R : Nat → Nat → Prop) (hr : R 0 0)
    (htrans : ∀ x y z, R x y → R y z → R x z) (n : Nat)
    (hall : ∀ k < n, R k (k+1)) : R 0 n := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    exact htrans 0 n (n+1) (ih (fun k hk => hall k (by omega))) (hall n (by omega))

theorem full_mark_set_impossible (n : Nat) :
    ¬ ∃ R : Nat → Nat → Prop, (∀ x, R x x) ∧
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ k < n, R k (k+1)) ∧ ¬ R 0 n := by
  rintro ⟨R,hr,ht,hs,hnot⟩
  exact hnot (forced_chain R (hr 0) ht n hs)

theorem proper_marks_feasible (n : Nat) (S : Set Nat) (h : ∃ k, k < n ∧ k ∉ S) :
    ∃ R : Nat → Nat → Prop, (∀ x, R x x) ∧
      (∀ x y z, R x y → R y z → R x z) ∧
      (∀ k, R k (k+1) ↔ k ∈ S) ∧ ¬ R 0 n := by
  refine ⟨Chain S,chain_refl S,fun _ _ _ => chain_trans S,chain_step S,(chain_cap S n).2 h⟩

end PathSharp

section Readout
variable {A B I : Type*} [CompleteLattice A] [CompleteLattice B]
variable (h : Hull A)

def ReadoutBounds (r : I → A → B) (l u : I → B) (x : A) : Prop :=
  ∀ i, l i ≤ r i x ∧ r i x ≤ u i

theorem normalized_bounds (r : I → A → B) (left right : I → B → A)
    (l u : I → B) (x : A)
    (hl : ∀ i b a, left i b ≤ a ↔ b ≤ r i a)
    (hu : ∀ i a b, r i a ≤ b ↔ a ≤ right i b) :
    ReadoutBounds r l u x ↔ (⨆ i, left i (l i)) ≤ x ∧ x ≤ ⨅ i, right i (u i) := by
  constructor
  · intro hx
    exact ⟨iSup_le (fun i => (hl i _ _).2 (hx i).1),le_iInf (fun i => (hu i _ _).1 (hx i).2)⟩
  · rintro ⟨hx,hy⟩ i
    exact ⟨(hl i _ _).1 ((le_iSup (fun j => left j (l j)) i).trans hx),
      (hu i _ _).2 (hy.trans (iInf_le (fun j => right j (u j)) i))⟩

theorem normalized_native_feasible (r : I → A → B) (left right : I → B → A)
    (l u : I → B)
    (hl : ∀ i b a, left i b ≤ a ↔ b ≤ r i a)
    (hu : ∀ i a b, r i a ≤ b ↔ a ≤ right i b) :
    (∃ x, h.close x = x ∧ ReadoutBounds r l u x) ↔
      h.close (⨆ i, left i (l i)) ≤ ⨅ i, right i (u i) := by
  rw [← feasible_iff]
  constructor
  · rintro ⟨x,hx,hr⟩
    exact ⟨x,hx,(normalized_bounds r left right l u x hl hu).1 hr⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨x,hx,(normalized_bounds r left right l u x hl hu).2 hb⟩

theorem least_readout (L U : A) (ok : h.close L ≤ U)
    (r : A → B) (hm : Monotone r) :
    r (h.close L) = sInf {b | ∃ x, Model h L U x ∧ r x = b} := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨x,hx,rfl⟩
    exact hm (close_le_model h hx)
  · exact sInf_le ⟨_,least_model h ok,rfl⟩

variable {G : Type*} [CompleteLattice G]
variable (read : A → G) (hm : Monotone read)
include hm

theorem exact_between_extrema (L U : A) (ok : h.close L ≤ U)
    (hg : h.close (Envelope h L U) = Envelope h L U) :
    (∀ x, Model h L U x → read x = read (h.close L)) ↔
      read (Envelope h L U) = read (h.close L) := by
  constructor
  · intro hh
    obtain ⟨x,hx,hmax⟩ := (greatest_iff h L U ok).2 hg
    have he : Envelope h L U = x := le_antisymm (sSup_le (fun y hy => hmax y hy))
      (model_le_envelope h hx)
    rw [he,hh x hx]
  · intro hh x hx
    exact le_antisymm ((hm (model_le_envelope h hx)).trans hh.le)
      (hm (close_le_model h hx))

end Readout

end QuantitativeBridge
