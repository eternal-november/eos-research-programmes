import Mathlib
namespace QuotientOverlapAudit
section Overlap
variable {X Y Q R O : Type*} (q : X → Q) (r : Y → R) (a : X → O) (b : Y → O)
def imageFibre (s : Q) : Set O := {o | ∃ x, q x = s ∧ a x = o}
def Back (N : Q → R → Prop) : Prop :=
  ∀ x t, N (q x) t → ∃ y, r y = t ∧ a x = b y

theorem back_iff_image_incl (N : Q → R → Prop) :
    Back q r a b N ↔ ∀ s t, N s t → imageFibre q a s ⊆ imageFibre r b t := by
  constructor
  · intro hb s t hn o ho
    obtain ⟨x,hq,ha⟩ := ho
    obtain ⟨y,hr,hb'⟩ := hb x t (by rwa [hq])
    exact ⟨y,hr,hb'.symm.trans ha⟩
  · intro h x t hn
    have ho : a x ∈ imageFibre q a (q x) := ⟨x,rfl,rfl⟩
    obtain ⟨y,hy,he⟩ := h (q x) t hn ho
    exact ⟨y,hy,he.symm⟩

theorem both_backs_iff_image_eq (N : Q → R → Prop) :
    (Back q r a b N ∧ Back r q b a (fun t s => N s t)) ↔
       ∀ s t, N s t → imageFibre q a s = imageFibre r b t := by
  rw [back_iff_image_incl,back_iff_image_incl]
  constructor
  · intro h s t hn
    exact Set.Subset.antisymm (h.1 s t hn) (h.2 t s hn)
  · intro h
    constructor
    · intro s t hn
      rw [h s t hn]
    · intro t s hn
      rw [h s t hn]
end Overlap

section Orbit
variable {G X Q O : Type*} [Group G] [MulAction G X] [MulAction G O]
variable (q : X → Q) (a : X → O)
def orbit (o : O) : Set O := {x | ∃ g : G, g • o = x}
theorem fibre_image_is_orbit (x0 : X) (hq : ∀ (g : G) x, q (g • x) = q x)
    (ha : ∀ (g : G) x, a (g • x) = g • a x)
    (ht : ∀ x, q x = q x0 → ∃ g : G, g • x0 = x) :
    imageFibre q a (q x0) = orbit (G:=G) (a x0) := by
  ext o
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨g,rfl⟩ := ht x hx
    exact ⟨g,(ha g x0).symm.trans he⟩
  · rintro ⟨g,hg⟩
    exact ⟨g • x0,hq g x0,(ha g x0).trans hg⟩
end Orbit

section GaugeCycle
def edge (d : ℝ) : Set (ℝ × ℝ) := {p | p.2-p.1=d}
theorem edge_left_surjective (d x : ℝ) : ∃ y, (x,y) ∈ edge d := by
  refine ⟨x+d,?_⟩
  change x+d-x=d
  ring
theorem edge_right_surjective (d y : ℝ) : ∃ x, (x,y) ∈ edge d := by
  refine ⟨y-d,?_⟩
  change y-(y-d)=d
  ring

theorem root_gauge_lifts_triangle (d e f u0 : ℝ) :
    (∃ u1 u2, (u0,u1) ∈ edge d ∧ (u1,u2) ∈ edge e ∧ (u2,u0) ∈ edge f)
    ↔ d+e+f=0 := by
  constructor
  · rintro ⟨u1,u2,h1,h2,h3⟩
    change u1-u0=d at h1
    change u2-u1=e at h2
    change u0-u2=f at h3
    linarith
  · intro h
    refine ⟨u0+d,u0+d+e,?_⟩
    change (u0+d-u0=d) ∧ (u0+d+e-(u0+d)=e) ∧ (u0-(u0+d+e)=f)
    constructor
    · ring
    · constructor
      · ring
      · linarith

theorem cycle_inconsistent_despite_local (d e f u0 : ℝ) (h : d+e+f ≠ 0) :
    ¬ ∃ u1 u2, (u0,u1) ∈ edge d ∧ (u1,u2) ∈ edge e ∧ (u2,u0) ∈ edge f :=
  fun hh => h ((root_gauge_lifts_triangle d e f u0).mp hh)

end GaugeCycle

section GradeLanguage
variable {M N : Type*} [Monoid M] [Monoid N]
def ContextLe (L : M → Prop) (x y : M) : Prop :=
  ∀ a b, L (a*x*b) → L (a*y*b)
def ContextEq (L : M → Prop) (x y : M) : Prop :=
  ContextLe L x y ∧ ContextLe L y x

theorem context_pullback_iff (q : M →* N) (hq : Function.Surjective q) (L : N → Prop)
    (x y : M) :
    ContextLe (L ∘ q) x y ↔ ContextLe L (q x) (q y) := by
  constructor
  · intro h a b hp
    obtain ⟨a',rfl⟩ := hq a
    obtain ⟨b',rfl⟩ := hq b
    have he : (L ∘ q) (a'*x*b') := by
      simpa using hp
    have hy := h a' b' he
    simpa using hy
  · intro h a b hp
    have he : L (q a*q x*q b) := by simpa using hp
    have hy := h (q a) (q b) he
    simpa using hy

theorem contextual_equiv_pullback (q : M →* N) (hq : Function.Surjective q) (L : N → Prop)
    (x y : M) : ContextEq (L ∘ q) x y ↔ ContextEq L (q x) (q y) := by
  unfold ContextEq
  simp only [context_pullback_iff q hq]

theorem equivalent_words_same_acceptance (L : M → Prop) (x y : M)
    (h : ContextEq L x y) : L x ↔ L y := by
  constructor
  · intro hx
    have he := h.1 1 1 (by simpa using hx)
    simpa using he
  · intro hy
    have he := h.2 1 1 (by simpa using hy)
    simpa using he

theorem language_descends_iff (q : M →* N) (L : M → Prop) :
    (∃ V : N → Prop, ∀ x, L x ↔ V (q x)) ↔
      ∀ x y, q x=q y → (L x ↔ L y) := by
  constructor
  · rintro ⟨V,h⟩ x y he
    rw [h,h,he]
  · intro h
    refine ⟨fun a => ∃ x, q x=a ∧ L x,?_⟩
    intro x
    constructor
    · intro hx; exact ⟨x,rfl,hx⟩
    · rintro ⟨y,he,hy⟩
      exact (h y x he).mp hy

theorem saturation_context_equiv (q : M →* N) (hq : Function.Surjective q) (L : M → Prop) :
    (∀ x y, q x=q y → (L x ↔ L y)) ↔
       (∀ x y, q x=q y → ContextEq L x y) := by
  constructor
  · intro h x y he
    obtain ⟨V,hV⟩ := (language_descends_iff q L).mpr h
    have hf : L = V ∘ q := funext (fun z => propext (hV z))
    rw [hf,contextual_equiv_pullback q hq V,he]
    exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  · intro h x y he
    exact equivalent_words_same_acceptance L x y (h x y he)
end GradeLanguage
end QuotientOverlapAudit
