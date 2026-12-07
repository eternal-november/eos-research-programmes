import Mathlib
set_option autoImplicit false
namespace NativeGradeComposition

section Grade
variable {P Q R S : Type*} [Preorder P] [Preorder Q] [Preorder R] [Preorder S]
def Up (A : Set P) : Set P := {q | ∃ p ∈ A, p ≤ q}

theorem up_extensive (A : Set P) : A ⊆ Up A := by
  intro a ha
  exact ⟨a,ha,le_rfl⟩

theorem up_mono {A B : Set P} (h : A ⊆ B) : Up A ⊆ Up B := by
  rintro x ⟨p,hp,hle⟩
  exact ⟨p,h hp,hle⟩

theorem up_idem (A : Set P) : Up (Up A) = Up A := by
  ext q
  constructor
  · rintro ⟨p,⟨a,ha,hap⟩,hpq⟩
    exact ⟨a,ha,hap.trans hpq⟩
  · intro h
    exact up_extensive _ h

theorem up_singleton (p : P) : Up ({p} : Set P) = {q | p ≤ q} := by
  ext q
  simp [Up]

theorem up_union (A B : Set P) : Up (A ∪ B) = Up A ∪ Up B := by
  ext q
  constructor
  · rintro ⟨p,hp,hpq⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨p,hp,hpq⟩
    · exact Or.inr ⟨p,hp,hpq⟩
  · rintro (⟨p,hp,hpq⟩ | ⟨p,hp,hpq⟩)
    · exact ⟨p,Or.inl hp,hpq⟩
    · exact ⟨p,Or.inr hp,hpq⟩

theorem up_product (A : Set P) (B : Set Q) :
    Up (A ×ˢ B) = Up A ×ˢ Up B := by
  ext x
  constructor
  · rintro ⟨p,hp,hpx⟩
    exact ⟨⟨p.1,hp.1,hpx.1⟩,⟨p.2,hp.2,hpx.2⟩⟩
  · rintro ⟨⟨p,hp,hpx⟩,⟨q,hq,hqx⟩⟩
    exact ⟨(p,q),⟨hp,hq⟩,⟨hpx,hqx⟩⟩

theorem up_contextual_boolean (A B : Set P) :
    Up A = Up B ↔ ∀ p, (∃ a ∈ A, a ≤ p) ↔ (∃ b ∈ B, b ≤ p) := by
  constructor
  · intro h p
    change (p ∈ Up A) ↔ (p ∈ Up B)
    rw [h]
  · intro h
    ext p
    exact h p

theorem up_image (f : P → Q) (hf : Monotone f) (A : Set P) :
    Up (f '' Up A) = Up (f '' A) := by
  ext q
  constructor
  · rintro ⟨_,⟨p,⟨a,ha,hap⟩,rfl⟩,hpq⟩
    exact ⟨f a,⟨a,ha,rfl⟩,(hf hap).trans hpq⟩
  · intro h
    exact up_mono (Set.image_mono (up_extensive A)) h

def Image (K : P → Q → Prop) (A : Set P) : Set Q :=
  {q | ∃ p ∈ A, K p q}
def AntitoneInput (K : P → Q → Prop) : Prop :=
  ∀ ⦃p p' q⦄, p ≤ p' → K p' q → K p q
def MonotoneOutput (K : P → Q → Prop) : Prop :=
  ∀ ⦃p q q'⦄, q ≤ q' → K p q → K p q'

omit [Preorder P] [Preorder Q] in
theorem image_singleton (K : P → Q → Prop) (p : P) (q : Q) :
    q ∈ Image K {p} ↔ K p q := by simp [Image]
omit [Preorder P] [Preorder Q] in
theorem image_mono (K : P → Q → Prop) {A B : Set P} (h : A ⊆ B) :
    Image K A ⊆ Image K B := by
  rintro q ⟨p,hp,hq⟩
  exact ⟨p,h hp,hq⟩

omit [Preorder Q] in
theorem image_up_iff (K : P → Q → Prop) :
    (∀ A : Set P, Image K (Up A) = Image K A) ↔ AntitoneInput K := by
  constructor
  · intro h p p' q hle hk
    have hq : q ∈ Image K (Up ({p} : Set P)) := ⟨p',⟨p,by simp,hle⟩,hk⟩
    rw [h {p}] at hq
    exact (image_singleton K p q).mp hq
  · intro h A
    ext q
    constructor
    · rintro ⟨p',⟨p,hp,hpp'⟩,hq⟩
      exact ⟨p,hp,h hpp' hq⟩
    · intro hq
      exact image_mono K (up_extensive A) hq

omit [Preorder P] in
theorem image_output_closed (K : P → Q → Prop) (hk : MonotoneOutput K)
    (A : Set P) : Up (Image K A) = Image K A := by
  ext q
  constructor
  · rintro ⟨r,⟨p,hp,hpr⟩,hrq⟩
    exact ⟨p,hp,hk hrq hpr⟩
  · intro hq
    exact up_extensive _ hq

def Majorant (K : P → Q → Prop) (p : P) (q : Q) : Prop :=
  ∃ p', p ≤ p' ∧ K p' q
def Minorant (K : P → Q → Prop) (p : P) (q : Q) : Prop :=
  ∀ p', p' ≤ p → K p' q
omit [Preorder Q] in
theorem majorant_contains (K : P → Q → Prop) {p : P} {q : Q} :
    K p q → Majorant K p q := fun h => ⟨p,le_rfl,h⟩
omit [Preorder Q] in
theorem majorant_antitone (K : P → Q → Prop) : AntitoneInput (Majorant K) := by
  intro p p' q h
  rintro ⟨u,hu,hk⟩
  exact ⟨u,h.trans hu,hk⟩
omit [Preorder Q] in
theorem majorant_least (K L : P → Q → Prop) (hL : AntitoneInput L)
    (hkl : ∀ p q, K p q → L p q) (p : P) (q : Q) :
    Majorant K p q → L p q := by
  rintro ⟨r,hr,hk⟩
  exact hL hr (hkl r q hk)
omit [Preorder Q] in
theorem minorant_contained (K : P → Q → Prop) {p : P} {q : Q} :
    Minorant K p q → K p q := fun h => h p le_rfl
omit [Preorder Q] in
theorem minorant_antitone (K : P → Q → Prop) : AntitoneInput (Minorant K) := by
  intro p p' q h hk u hu
  exact hk u (hu.trans h)
omit [Preorder Q] in
theorem minorant_greatest (K L : P → Q → Prop) (hL : AntitoneInput L)
    (hlk : ∀ p q, L p q → K p q) (p : P) (q : Q) :
    L p q → Minorant K p q := by
  intro hp r hr
  exact hlk r q (hL hr hp)
theorem majorant_output (K : P → Q → Prop) (hk : MonotoneOutput K) :
    MonotoneOutput (Majorant K) := by
  intro p q q' h
  rintro ⟨r,hr,hk'⟩
  exact ⟨r,hr,hk h hk'⟩
theorem minorant_output (K : P → Q → Prop) (hk : MonotoneOutput K) :
    MonotoneOutput (Minorant K) := by
  intro p q q' h hp r hr
  exact hk h (hp r hr)
omit [Preorder Q] in
theorem majorant_exact_iff (K : P → Q → Prop) :
    (∀ p q, Majorant K p q ↔ K p q) ↔ AntitoneInput K := by
  constructor
  · intro h p p' q hpp' hk
    exact (h p q).mp ⟨p',hpp',hk⟩
  · intro h p q
    exact ⟨fun ⟨r,hr,hk⟩ => h hr hk,majorant_contains K⟩
omit [Preorder Q] in
theorem minorant_exact_iff (K : P → Q → Prop) :
    (∀ p q, Minorant K p q ↔ K p q) ↔ AntitoneInput K := by
  constructor
  · intro h p p' q hp hk
    exact (h p' q).mpr hk p hp
  · intro h p q
    exact ⟨minorant_contained K,fun hk r hr => h hr hk⟩

def Comp (K : P → Q → Prop) (L : Q → R → Prop) (p : P) (r : R) : Prop :=
  ∃ q, K p q ∧ L q r
omit [Preorder P] [Preorder Q] [Preorder R] [Preorder S] in
theorem comp_assoc (K : P → Q → Prop) (L : Q → R → Prop) (M : R → S → Prop)
    (p : P) (s : S) : Comp (Comp K L) M p s ↔ Comp K (Comp L M) p s := by
  constructor
  · rintro ⟨r,⟨q,hk,hl⟩,hm⟩
    exact ⟨q,hk,⟨r,hl,hm⟩⟩
  · rintro ⟨q,hk,⟨r,hl,hm⟩⟩
    exact ⟨r,⟨q,hk,hl⟩,hm⟩
omit [Preorder Q] [Preorder R] in
theorem comp_anti (K : P → Q → Prop) (L : Q → R → Prop)
    (hk : AntitoneInput K) : AntitoneInput (Comp K L) := by
  intro p p' r hp
  rintro ⟨q,hk',hl⟩
  exact ⟨q,hk hp hk',hl⟩
omit [Preorder P] [Preorder Q] in
theorem comp_mono (K : P → Q → Prop) (L : Q → R → Prop)
    (hl : MonotoneOutput L) : MonotoneOutput (Comp K L) := by
  intro p r r' hr
  rintro ⟨q,hk,hl'⟩
  exact ⟨q,hk,hl hr hl'⟩
omit [Preorder Q] in
theorem comp_left_unit (K : P → Q → Prop) (hk : AntitoneInput K) (p : P) (q : Q) :
    Comp (fun a b : P => a ≤ b) K p q ↔ K p q := by
  constructor
  · rintro ⟨r,hr,hkr⟩
    exact hk hr hkr
  · intro h
    exact ⟨p,le_rfl,h⟩
omit [Preorder P] in
theorem comp_right_unit (K : P → Q → Prop) (hk : MonotoneOutput K) (p : P) (q : Q) :
    Comp K (fun a b : Q => a ≤ b) p q ↔ K p q := by
  constructor
  · rintro ⟨r,hkr,hr⟩
    exact hk hr hkr
  · intro h
    exact ⟨q,h,le_rfl⟩
omit [Preorder P] [Preorder Q] [Preorder R] in
theorem image_comp (K : P → Q → Prop) (L : Q → R → Prop) (A : Set P) :
    Image (Comp K L) A = Image L (Image K A) := by
  ext r
  constructor
  · rintro ⟨p,hp,⟨q,hk,hl⟩⟩
    exact ⟨q,⟨p,hp,hk⟩,hl⟩
  · rintro ⟨q,⟨p,hp,hk⟩,hl⟩
    exact ⟨p,hp,⟨q,hk,hl⟩⟩
omit [Preorder P] [Preorder Q] in
theorem image_union (K : P → Q → Prop) (A B : Set P) :
    Image K (A ∪ B) = Image K A ∪ Image K B := by
  ext q
  constructor
  · rintro ⟨p,(hp | hp),hq⟩
    · exact Or.inl ⟨p,hp,hq⟩
    · exact Or.inr ⟨p,hp,hq⟩
  · rintro (⟨p,hp,hq⟩ | ⟨p,hp,hq⟩)
    · exact ⟨p,Or.inl hp,hq⟩
    · exact ⟨p,Or.inr hp,hq⟩
end Grade


section RawGrade
variable {W P Q : Type*} [Preorder P] [Preorder Q]
def RawResponse (D : W → Q → Prop) (A : Set W) : Set Q :=
  {q | ∃ w ∈ A, D w q}
def GradeLeast (g : W → P) (D : W → Q → Prop) (p : P) (q : Q) : Prop :=
  ∃ w, p ≤ g w ∧ D w q
def GradeGreatest (g : W → P) (D : W → Q → Prop) (p : P) (q : Q) : Prop :=
  ∀ w, g w ≤ p → D w q

omit [Preorder Q] in
theorem raw_response_singleton (D : W → Q → Prop) (w : W) (q : Q) :
    q ∈ RawResponse D {w} ↔ D w q := by
  simp [RawResponse]

omit [Preorder Q] in
theorem raw_grade_factor_iff (g : W → P) (D : W → Q → Prop) :
    (∃ K : P → Q → Prop, ∀ A,
      RawResponse D A = Image K (Up (g '' A))) ↔
    (∀ w v q, g w ≤ g v → D v q → D w q) := by
  constructor
  · rintro ⟨K,hK⟩ w v q hle hv
    have hinc : Up (g '' ({v} : Set W)) ⊆ Up (g '' ({w} : Set W)) := by
      rintro p ⟨_,⟨x,hx,rfl⟩,hxp⟩
      have hxv : x = v := by simpa using hx
      subst x
      exact ⟨g w,⟨w,by simp,rfl⟩,hle.trans hxp⟩
    have hq : q ∈ RawResponse D {v} := (raw_response_singleton D v q).mpr hv
    rw [hK {v}] at hq
    have hqw := image_mono K hinc hq
    rw [←hK {w}] at hqw
    exact (raw_response_singleton D w q).mp hqw
  · intro h
    refine ⟨GradeLeast g D,?_⟩
    intro A
    ext q
    constructor
    · rintro ⟨w,hw,hq⟩
      exact ⟨g w,⟨g w,⟨w,hw,rfl⟩,le_rfl⟩,⟨w,le_rfl,hq⟩⟩
    · rintro ⟨p,⟨_,⟨w,hw,rfl⟩,hwp⟩,⟨v,hpv,hv⟩⟩
      exact ⟨w,hw,h w v q (hwp.trans hpv) hv⟩

omit [Preorder Q] in
theorem grade_least_antitone (g : W → P) (D : W → Q → Prop) :
    AntitoneInput (GradeLeast g D) := by
  intro p p' q h
  rintro ⟨w,hw,hq⟩
  exact ⟨w,h.trans hw,hq⟩

omit [Preorder Q] in
theorem grade_greatest_antitone (g : W → P) (D : W → Q → Prop) :
    AntitoneInput (GradeGreatest g D) := by
  intro p p' q h hg w hw
  exact hg w (hw.trans h)

omit [Preorder Q] in
theorem grade_least_realized (g : W → P) (D : W → Q → Prop)
    (h : ∀ w v q, g w ≤ g v → D v q → D w q) (w : W) (q : Q) :
    GradeLeast g D (g w) q ↔ D w q := by
  constructor
  · rintro ⟨v,hv,hq⟩
    exact h w v q hv hq
  · intro hd
    exact ⟨w,le_rfl,hd⟩

omit [Preorder Q] in
theorem grade_greatest_realized (g : W → P) (D : W → Q → Prop)
    (h : ∀ w v q, g w ≤ g v → D v q → D w q) (w : W) (q : Q) :
    GradeGreatest g D (g w) q ↔ D w q := by
  exact ⟨fun hg => hg w le_rfl,fun hd v hv => h v w q hv hd⟩

omit [Preorder Q] in
theorem grade_extension_bounds (g : W → P) (D : W → Q → Prop)
    (K : P → Q → Prop) (hk : AntitoneInput K)
    (he : ∀ w q, K (g w) q ↔ D w q) (p : P) (q : Q) :
    (GradeLeast g D p q → K p q) ∧ (K p q → GradeGreatest g D p q) := by
  constructor
  · rintro ⟨w,hpw,hw⟩
    exact hk hpw ((he w q).mpr hw)
  · intro hp w hw
    exact (he w q).mp (hk hw hp)
end RawGrade

section Witness
variable {P Q : Type*} [Preorder P] [Preorder Q]
variable {W : Type*}
def Attainable (g : W → P) (T : Set W) : Set P := g '' T
def CofinalBelow (g : W → P) (T U : Set W) : Prop :=
  ∀ w ∈ U, ∃ v ∈ T, g v ≤ g w

theorem cofinal_grade_eq (g : W → P) {T U : Set W} (hsub : T ⊆ U) :
    Up (Attainable g T) = Up (Attainable g U) ↔ CofinalBelow g T U := by
  constructor
  · intro h w hw
    have hgw : g w ∈ Up (Attainable g U) := ⟨g w,⟨w,hw,rfl⟩,le_rfl⟩
    rw [←h] at hgw
    obtain ⟨_,⟨v,hv,rfl⟩,hvw⟩ := hgw
    exact ⟨v,hv,hvw⟩
  · intro h
    ext r
    constructor
    · intro hr
      exact up_mono (Set.image_mono hsub) hr
    · rintro ⟨_,⟨w,hw,rfl⟩,hwr⟩
      obtain ⟨v,hv,hvw⟩ := h w hw
      exact ⟨g v,⟨v,hv,rfl⟩,hvw.trans hwr⟩

def MinGrade (g : W → P) (T : Set W) (w : W) : Prop :=
  w ∈ T ∧ ∀ v ∈ T, g v ≤ g w → g w ≤ g v

theorem cofinal_minimal_preserved (g : W → P) {T U : Set W}
    (hsub : T ⊆ U) (hc : CofinalBelow g T U) {w : W} (hw : w ∈ T) :
    MinGrade g T w ↔ MinGrade g U w := by
  constructor
  · intro hm
    refine ⟨hsub hw,?_⟩
    intro v hv h
    obtain ⟨u,hu,hvu⟩ := hc v hv
    exact (hm.2 u hu (hvu.trans h)).trans hvu
  · intro hm
    exact ⟨hw,fun v hv h => hm.2 v (hsub hv) h⟩

theorem cofinal_minimal_has_tie (g : W → P) {T U : Set W}
    (hsub : T ⊆ U) (hc : CofinalBelow g T U) {w : W} (hw : MinGrade g U w) :
    ∃ v ∈ T, g v ≤ g w ∧ g w ≤ g v := by
  obtain ⟨v,hv,hvw⟩ := hc w hw.1
  exact ⟨v,hv,hvw,hw.2 v (hsub hv) hvw⟩

theorem strict_improvement_excludes_minimal (g : W → P) {T : Set W}
    {v w : W} (hv : v ∈ T) (hle : g v ≤ g w) (hne : ¬ g w ≤ g v) :
    ¬ MinGrade g T w := by
  intro h
  exact hne (h.2 v hv hle)

theorem monotone_cofinal (g : W → P) (f : P → Q) (hf : Monotone f)
    {T U : Set W} (hc : CofinalBelow g T U) :
    CofinalBelow (f ∘ g) T U := by
  intro w hw
  obtain ⟨v,hv,hvw⟩ := hc w hw
  exact ⟨v,hv,hf hvw⟩

theorem constant_all_minimal (T : Set W) (q : Q) (w : W) :
    MinGrade (fun _ : W => q) T w ↔ w ∈ T := by
  exact ⟨fun h => h.1,fun hw => ⟨hw,fun _ _ _ => le_rfl⟩⟩


theorem min_no_strict (g : W → P) (T : Set W) (w : W) :
    MinGrade g T w ↔ w ∈ T ∧ ¬ ∃ v ∈ T, g v ≤ g w ∧ ¬ g w ≤ g v := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rintro ⟨v,hv,hvw,hn⟩
    exact hn (h.2 v hv hvw)
  · rintro ⟨hw,h⟩
    refine ⟨hw,?_⟩
    intro v hv hle
    by_contra hn
    exact h ⟨v,hv,hle,hn⟩

theorem min_pair_iff (g : W → P) (u v : W) :
    MinGrade g ({u,v} : Set W) v ↔ ¬(g u ≤ g v ∧ ¬g v ≤ g u) := by
  rw [min_no_strict]
  constructor
  · rintro ⟨_,h⟩ hbad
    exact h ⟨u,by simp,hbad⟩
  · intro h
    refine ⟨by simp,?_⟩
    rintro ⟨w,hw,hh,hn⟩
    have hs : w = u ∨ w = v := by simpa using hw
    rcases hs with rfl | rfl
    · exact h ⟨hh,hn⟩
    · exact hn le_rfl

theorem change_grade_all_min_iff (g : W → P) (f : P → Q) :
    (∀ T w, MinGrade g T w ↔ MinGrade (f ∘ g) T w) ↔
    (∀ u v, (g u ≤ g v ∧ ¬ g v ≤ g u) ↔
       (f (g u) ≤ f (g v) ∧ ¬ f (g v) ≤ f (g u))) := by
  classical
  constructor
  · intro h u v
    have hh := h ({u,v} : Set W) v
    rw [min_pair_iff,min_pair_iff] at hh
    exact not_iff_not.mp hh
  · intro h T w
    rw [min_no_strict,min_no_strict]
    constructor
    · rintro ⟨hw,hh⟩
      refine ⟨hw,?_⟩
      rintro ⟨v,hv,hvw,hn⟩
      exact hh ⟨v,hv,(h v w).mpr ⟨hvw,hn⟩⟩
    · rintro ⟨hw,hh⟩
      refine ⟨hw,?_⟩
      rintro ⟨v,hv,hvw,hn⟩
      exact hh ⟨v,hv,(h v w).mp ⟨hvw,hn⟩⟩

-- A dependent family can only be thinned when a genuine grade-improving lift exists.
variable {A : Type*} [Preorder A] {B : A → Type*}
variable (g : (a : A) → B a → Q)
def LiftBelow (g : (a : A) → B a → Q) : Prop :=
  ∀ a a' : A, a ≤ a' → ∀ v : B a', ∃ u : B a, g a u ≤ g a' v

def DepGrade (g : (a : A) → B a → Q) (w : Sigma B) : A × Q :=
  (w.1,g w.1 w.2)
def DepSubset (C : Set A) (D : (a : A) → Set (B a)) : Set (Sigma B) :=
  {w | w.1 ∈ C ∧ w.2 ∈ D w.1}
theorem dependent_cofinal (hLift : LiftBelow g) {C : Set A}
    (hC : ∀ a : A, ∃ c ∈ C, c ≤ a) (D : (a : A) → Set (B a))
    (hD : ∀ a ∈ C, ∀ u : B a, ∃ v ∈ D a, g a v ≤ g a u) :
    CofinalBelow (DepGrade g) (DepSubset C D) Set.univ := by
  intro w _
  obtain ⟨c,hc,hcw⟩ := hC w.1
  obtain ⟨u,hu⟩ := hLift c w.1 hcw w.2
  obtain ⟨v,hv,hvu⟩ := hD c hc u
  exact ⟨⟨c,v⟩,⟨hc,hv⟩,⟨hcw,hvu.trans hu⟩⟩

theorem dependent_full_pruning_iff (a b : A) (hab : a ≤ b) :
    (∀ x : B b, ∃ y : B a, DepGrade g ⟨a,y⟩ ≤ DepGrade g ⟨b,x⟩) ↔
    (∀ x : B b, ∃ y : B a, g a y ≤ g b x) := by
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h x
    exact ⟨y,hy.2⟩
  · intro h x
    obtain ⟨y,hy⟩ := h x
    exact ⟨y,⟨hab,hy⟩⟩

end Witness

section FreeComparison
-- Set-level generator normal form for ordered comparison: the original tags remain.
variable {A B C : Type*} [Preorder A] [Preorder B] [Preorder C]
variable (K : A → B → Type*) (L : B → C → Type*)

def RawJoin (a : A) (c : C) := Σ b : B, K a b × L b c
def ComparedJoin (a : A) (c : C) :=
  Σ b : B, Σ b' : B, PLift (b ≤ b') × K a b × L b' c

def rawIntoCompared (a : A) (c : C) : RawJoin K L a c → ComparedJoin K L a c
  | ⟨b,x,y⟩ => ⟨b,b,⟨le_rfl⟩,x,y⟩

omit [Preorder A] [Preorder C] in
theorem raw_into_compared_injective (a : A) (c : C) :
    Function.Injective (rawIntoCompared K L a c) := by
  rintro ⟨b,x,y⟩ ⟨b',x',y'⟩ h
  cases h
  rfl

omit [Preorder A] [Preorder C] in
theorem compared_with_equal_seam_in_image (a : A) (c : C)
    (w : ComparedJoin K L a c) (h : w.1 = w.2.1) :
    w ∈ Set.range (rawIntoCompared K L a c) := by
  rcases w with ⟨b,b',e,x,y⟩
  change b = b' at h
  subst b'
  exact ⟨⟨b,x,y⟩,rfl⟩

omit [Preorder A] [Preorder C] in
theorem compared_in_image_has_equal_seam (a : A) (c : C)
    (w : ComparedJoin K L a c) (h : w ∈ Set.range (rawIntoCompared K L a c)) :
    w.1 = w.2.1 := by
  obtain ⟨v,rfl⟩ := h
  rcases v with ⟨b,x,y⟩
  rfl

omit [Preorder A] [Preorder C] in
theorem compared_surj_iff (a : A) (c : C) :
    Function.Surjective (rawIntoCompared K L a c) ↔
    ∀ b b' : B, b ≤ b' → Nonempty (K a b) → Nonempty (L b' c) → b = b' := by
  constructor
  · intro h b b' hle hk hl
    rcases hk with ⟨x⟩
    rcases hl with ⟨y⟩
    exact compared_in_image_has_equal_seam K L a c ⟨b,b',⟨hle⟩,x,y⟩
      (h ⟨b,b',⟨hle⟩,x,y⟩)
  · intro h w
    rcases w with ⟨b,b',e,x,y⟩
    exact compared_with_equal_seam_in_image K L a c _ (h b b' e.down ⟨x⟩ ⟨y⟩)
end FreeComparison

section ScalarJets
-- Algebra of scalar 2-jets at a fixed direction, independent of any analytic method.
structure Jet where
  value : ℝ
  first : ℝ
  second : ℝ

def jetComp (g f : Jet) : Jet :=
  ⟨g.value, g.first*f.first, g.second*f.first^2 + g.first*f.second⟩

theorem jet_first_comp (g f : Jet) :
    (jetComp g f).first = g.first*f.first := rfl
theorem jet_second_comp (g f : Jet) :
    (jetComp g f).second = g.second*f.first^2 + g.first*f.second := rfl
theorem jet_comp_assoc_first (h g f : Jet) :
    (jetComp h (jetComp g f)).first = (jetComp (jetComp h g) f).first := by
  simp [jetComp,mul_assoc]
theorem jet_comp_assoc_second (h g f : Jet) :
    (jetComp h (jetComp g f)).second = (jetComp (jetComp h g) f).second := by
  simp [jetComp]
  ring
theorem jet_comp_assoc (h g f : Jet) :
    jetComp h (jetComp g f) = jetComp (jetComp h g) f := by
  rcases h with ⟨h0,h1,h2⟩
  rcases g with ⟨g0,g1,g2⟩
  rcases f with ⟨f0,f1,f2⟩
  simp [jetComp]
  constructor
  · ring
  · ring

def directionalSecond (a b c p h : ℝ) : ℝ := a*h + b*p + c*p^2

theorem universal_curvature_necessity_first (a b c : ℝ)
    (H : ∀ p h : ℝ, 0 ≤ h → 0 ≤ directionalSecond a b c p h) : 0 ≤ a := by
  simpa [directionalSecond] using H 0 1 (by norm_num)
theorem universal_curvature_necessity_quad (a b c : ℝ)
    (H : ∀ p h : ℝ, 0 ≤ h → 0 ≤ directionalSecond a b c p h) : 0 ≤ c := by
  have h1 := H 1 0 le_rfl
  have h2 := H (-1) 0 le_rfl
  simp [directionalSecond] at h1 h2
  linarith
theorem universal_curvature_linear_vanish (a b c : ℝ)
    (H : ∀ p h : ℝ, 0 ≤ h → 0 ≤ directionalSecond a b c p h) : b = 0 := by
  have hc := universal_curvature_necessity_quad a b c H
  by_contra hb
  have hc1 : c+1 > 0 := by linarith
  let p : ℝ := -b/(2*(c+1))
  have h := H p 0 le_rfl
  have hp : 2*(c+1)*p = -b := by
    dsimp [p]
    field_simp
  have hp0 : p ≠ 0 := by
    intro hn
    rw [hn] at hp
    simp at hp
    exact hb hp
  have hp2 : p^2 > 0 := sq_pos_of_ne_zero hp0
  unfold directionalSecond at h
  have hpMul : (2*(c+1)*p)*p = (-b)*p := congrArg (fun t => t*p) hp
  nlinarith
theorem universal_curvature_iff (a b c : ℝ) :
    (∀ p h : ℝ, 0 ≤ h → 0 ≤ directionalSecond a b c p h) ↔
      0 ≤ a ∧ b = 0 ∧ 0 ≤ c := by
  constructor
  · intro H
    exact ⟨universal_curvature_necessity_first a b c H,
      universal_curvature_linear_vanish a b c H,universal_curvature_necessity_quad a b c H⟩
  · rintro ⟨ha,rfl,hc⟩ p h hh
    unfold directionalSecond
    have h1 := mul_nonneg ha hh
    have h2 := mul_nonneg hc (sq_nonneg p)
    linarith

theorem second_without_first_iff (a b c : ℝ) :
    (∀ p h : ℝ, directionalSecond a b c p h = directionalSecond a b c 0 h) ↔
      b = 0 ∧ c = 0 := by
  constructor
  · intro H
    have h1 := H 1 0
    have h2 := H (-1) 0
    norm_num [directionalSecond] at h1 h2
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩ p h
    simp [directionalSecond]
end ScalarJets
end NativeGradeComposition
