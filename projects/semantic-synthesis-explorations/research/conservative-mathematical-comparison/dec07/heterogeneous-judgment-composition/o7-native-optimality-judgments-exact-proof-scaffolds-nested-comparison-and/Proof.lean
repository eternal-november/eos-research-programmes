import Mathlib

namespace OptimalityJudgments

section Core
variable {C : Type*} {P : C → C → Type*} {F : C → Type*}
variable (act : ∀ (a b : C), P a b → F a → F b)
variable (comp : ∀ (a b c : C), P b c → P a b → P a c)
variable (Q : ∀ (a b : C), P a b → P a b → Prop)

def Safe (a : C) (x : F a) : Prop :=
  ∀ (b : C) (f g : P a b), Q a b f g → act a b f x = act a b g x

theorem safe_equal {a b : C} {x : F a} (h : Safe act Q a x)
    (f g : P a b) (hfg : Q a b f g) : act a b f x = act a b g x :=
  h b f g hfg

theorem safe_stable (hcomp : ∀ (a b c : C) (g : P b c) (f : P a b) (x : F a),
    act a c (comp a b c g f) x = act b c g (act a b f x))
    (hQ : ∀ (a b c : C) (f g : P b c) (h : P a b),
      Q b c f g → Q a c (comp a b c f h) (comp a b c g h))
    {a b : C} (h : P a b) {x : F a} (hx : Safe act Q a x) :
    Safe act Q b (act a b h x) := by
  intro c f g hfg
  rw [← hcomp, ← hcomp]
  exact hx c _ _ (hQ a b c f g h hfg)

theorem safe_largest (M : ∀ a, Set (F a))
    (hM : ∀ a b (f g : P a b) (x : F a), x ∈ M a → Q a b f g → act a b f x = act a b g x)
    (a : C) : M a ⊆ {x | Safe act Q a x} := by
  intro x hx b f g hfg
  exact hM a b f g x hx hfg

def Global (x : ∀ a, F a) : Prop := ∀ (a b : C) (f : P a b), act a b f (x a) = x b

theorem global_safe {x : ∀ a, F a} (h : Global act x) (a : C) :
    Safe act Q a (x a) := by
  intro b f g _
  rw [h a b f, h a b g]

theorem entire_safe_iff : (∀ a (x : F a), Safe act Q a x) ↔
    ∀ a b (f g : P a b), Q a b f g → ∀ x : F a, act a b f x = act a b g x := by
  constructor
  · intro h a b f g hfg x
    exact h a x b f g hfg
  · intro h a x b f g hfg
    exact h a b f g hfg x

end Core

section Connectivity
variable {C : Type*} [Preorder C]

def Connected (D : Set C) : Prop :=
  D.Nonempty ∧
  ∀ f : C → Bool, (∀ a b, a ∈ D → b ∈ D → a ≤ b → f a = f b) →
    ∀ a b, a ∈ D → b ∈ D → f a = f b

theorem connected_nonempty {D : Set C} (h : Connected D) : D.Nonempty := h.1

theorem connected_pair {D : Set C} (h : Connected D) {Y : Type*} (f : C → Y)
    (hf : ∀ a b, a ∈ D → b ∈ D → a ≤ b → f a = f b)
    {a b : C} (ha : a ∈ D) (hb : b ∈ D) : f a = f b := by
  classical
  let g : C → Bool := fun x => decide (f x = f a)
  have hg : ∀ x y, x ∈ D → y ∈ D → x ≤ y → g x = g y := by
    intro x y hx hy hxy
    dsimp [g]
    rw [hf x y hx hy hxy]
  have he := h.2 g hg a b ha hb
  have : f b = f a := by simpa [g] using he.symm
  exact this.symm

theorem connected_of_top {D : Set C} {c : C} (hc : c ∈ D)
    (h : ∀ x ∈ D, x ≤ c) : Connected D := by
  refine ⟨⟨c,hc⟩, ?_⟩
  intro f hf a b ha hb
  exact (hf a c ha hc (h a ha)).trans (hf b c hb hc (h b hb)).symm

theorem connected_of_bottom {D : Set C} {c : C} (hc : c ∈ D)
    (h : ∀ x ∈ D, c ≤ x) : Connected D := by
  refine ⟨⟨c,hc⟩, ?_⟩
  intro f hf a b ha hb
  exact (hf c a hc ha (h a ha)).symm.trans (hf c b hc hb (h b hb))

theorem connected_empty : ¬ Connected (∅ : Set C) := by
  intro h
  simpa using h.1

theorem connected_singleton (c : C) : Connected ({c} : Set C) := by
  apply connected_of_top (Set.mem_singleton c)
  intro x hx
  have hxc : x = c := Set.mem_singleton_iff.mp hx
  exact hxc.le

def Lower (D : Set C) (c : C) : Set C := {x | x ∈ D ∧ x ≤ c}
def Below (c : C) : Set C := {x | x < c}
def Exact (D : Set C) : Prop := ∀ c, Connected (Lower D c)
def Essential (c : C) : Prop := ¬ Connected (Below c)

theorem lower_mem {D : Set C} {c x : C} :
    x ∈ Lower D c ↔ x ∈ D ∧ x ≤ c := Iff.rfl

theorem at_member {D : Set C} {c : C} (h : c ∈ D) : Connected (Lower D c) := by
  exact connected_of_top ⟨h,le_rfl⟩ (fun _ hx => hx.2)

theorem exact_covers {D : Set C} (h : Exact D) (c : C) :
    ∃ d ∈ D, d ≤ c := by
  obtain ⟨d,hd⟩ := (h c).1
  exact ⟨d,hd.1,hd.2⟩

theorem full_exact : Exact (Set.univ : Set C) := fun _ => at_member (Set.mem_univ _)

end Connectivity

section Scaffold
variable {C : Type*} [PartialOrder C]

theorem lower_below {D : Set C} {c : C} (h : c ∉ D) :
    Lower D c ⊆ Below c := by
  intro x hx
  exact lt_of_le_of_ne hx.2 (fun he => h (he ▸ hx.1))

theorem lower_restrict {D : Set C} {c y : C} (h : y ≤ c) :
    Lower D y ⊆ Lower D c := fun _ hx => ⟨hx.1, hx.2.trans h⟩

theorem lower_connectivity_transfer {D : Set C} {c : C} (hc : c ∉ D)
    (h : ∀ x < c, Connected (Lower D x)) :
    Connected (Lower D c) ↔ Connected (Below c) := by
  classical
  have hs := lower_below hc
  let pick : ∀ x, x < c → C := fun x hx => Classical.choose ((h x hx).1)
  have hp : ∀ x (hx : x < c), pick x hx ∈ Lower D x :=
    fun x hx => Classical.choose_spec ((h x hx).1)
  constructor
  · intro hL
    refine ⟨?_, ?_⟩
    · obtain ⟨x,hx⟩ := hL.1
      exact ⟨x,hs hx⟩
    · intro f hf a b ha hb
      have hpa := hp a ha
      have hpb := hp b hb
      have hA : pick a ha ∈ Lower D c := lower_restrict ha.le hpa
      have hB : pick b hb ∈ Lower D c := lower_restrict hb.le hpb
      have hloc : ∀ x y, x ∈ Lower D c → y ∈ Lower D c → x ≤ y → f x = f y :=
        fun x y hx hy hxy => hf x y (hs hx) (hs hy) hxy
      exact (hf _ _ (hs hA) ha hpa.2).symm.trans
        ((hL.2 f hloc _ _ hA hB).trans (hf _ _ (hs hB) hb hpb.2))
  · intro hB
    refine ⟨?_, ?_⟩
    · obtain ⟨x,hx⟩ := hB.1
      exact ⟨pick x hx,lower_restrict hx.le (hp x hx)⟩
    · intro f hf a b ha hb
      let g : C → Bool := fun x => if hx : x < c then f (pick x hx) else false
      have hG : ∀ x y, x ∈ Below c → y ∈ Below c → x ≤ y → g x = g y := by
        intro x y hx hy hxy
        change x < c at hx
        change y < c at hy
        simp only [g,dif_pos hx,dif_pos hy]
        have hxp : pick x hx ∈ Lower D y := lower_restrict hxy (hp x hx)
        have hyp := hp y hy
        exact (h y hy).2 f (fun z w hz hw hzw =>
          hf z w (lower_restrict hy.le hz) (lower_restrict hy.le hw) hzw) _ _ hxp hyp
      have ha' : a < c := hs ha
      have hb' : b < c := hs hb
      have hab := hB.2 g hG a b ha' hb'
      simp only [g,dif_pos ha',dif_pos hb'] at hab
      have hpa := hp a ha'
      have hpb := hp b hb'
      exact (hf _ _ (lower_restrict ha'.le hpa) ha hpa.2).symm.trans
        (hab.trans (hf _ _ (lower_restrict hb'.le hpb) hb hpb.2))

theorem essential_required {D : Set C} (hD : Exact D) {c : C}
    (hc : Essential c) : c ∈ D := by
  by_contra h
  exact hc ((lower_connectivity_transfer h (fun x _ => hD x)).mp (hD c))

theorem essential_sufficient (wf : WellFounded ((· < ·) : C → C → Prop))
    {D : Set C} (hD : ∀ c, Essential c → c ∈ D) : Exact D := by
  intro c
  induction c using wf.induction with
  | h c ih =>
    by_cases hc : c ∈ D
    · exact at_member hc
    · have hb : Connected (Below c) := by
        by_contra hn
        exact hc (hD c hn)
      exact (lower_connectivity_transfer hc ih).mpr hb

theorem exact_iff_essential (wf : WellFounded ((· < ·) : C → C → Prop))
    (D : Set C) : Exact D ↔ ∀ c, Essential c → c ∈ D := by
  exact ⟨fun h _ => essential_required h, essential_sufficient wf⟩

theorem scaffold_exact (wf : WellFounded ((· < ·) : C → C → Prop)) :
    Exact {c : C | Essential c} := essential_sufficient wf (fun _ h => h)

theorem scaffold_least {D : Set C} (h : Exact D) :
    {c : C | Essential c} ⊆ D := fun _ hc => essential_required h hc

theorem relative_scaffold_exact
    (wf : WellFounded ((· < ·) : C → C → Prop)) (R : Set C) :
    Exact (R ∪ {c : C | Essential c}) :=
  essential_sufficient wf (fun _ hc => Or.inr hc)

theorem relative_scaffold_least {R D : Set C} (hR : R ⊆ D) (hD : Exact D) :
    R ∪ {c : C | Essential c} ⊆ D := by
  intro x hx
  exact hx.elim (hR ·) (essential_required hD ·)

theorem minimal_essential (c : C) (hm : ∀ x : C, ¬ x < c) : Essential c := by
  intro h
  obtain ⟨x,hx⟩ := h.1
  exact hm x hx

theorem lower_bottom_inessential {c b : C} (hb : b < c)
    (h : ∀ x < c, b ≤ x) : ¬ Essential c := by
  classical
  exact not_not_intro (connected_of_bottom hb h)

theorem chain_no_least_exact : ¬ ∃ D : Set ℤ, Exact D ∧ ∀ E : Set ℤ, Exact E → D ⊆ E := by
  rintro ⟨D,hD,hmin⟩
  have ht (j : ℤ) : Exact {k : ℤ | k ≤ j} := by
    intro c
    apply connected_of_top (c := min c j)
    · change (min c j ≤ j) ∧ (min c j ≤ c)
      exact ⟨min_le_right _ _,min_le_left _ _⟩
    · intro x hx
      exact le_min hx.2 hx.1
  obtain ⟨d,hd,_⟩ := exact_covers hD (0:ℤ)
  have h := hmin _ (ht (d-1)) hd
  change d ≤ d-1 at h
  omega

end Scaffold

section Sections
variable {C : Type*} [Preorder C]

structure Diagram (C : Type*) [Preorder C] where
  F : C → Type*
  map : ∀ {a b : C}, a ≤ b → F a → F b
  idmap : ∀ a (x : F a), map (le_refl a) x = x
  composition : ∀ {a b c : C} (h : a ≤ b) (k : b ≤ c) (x : F a),
    map (h.trans k) x = map k (map h x)

variable (J : Diagram C)
def Section (s : ∀ x, J.F x) : Prop :=
  ∀ x y (h : x ≤ y), J.map h (s x) = s y

def LocalSection (D : Set C) (s : ∀ x : D, J.F x.1) : Prop :=
  ∀ (x y : D) (h : x.1 ≤ y.1), J.map h (s x) = s y

def Covers (D : Set C) : Prop := ∀ c : C, ∃ d ∈ D, d ≤ c
def Agree (D : Set C) (s : ∀ x : D, J.F x.1) : Prop :=
  ∀ c (x y : D) (hx : x.1 ≤ c) (hy : y.1 ≤ c), J.map hx (s x) = J.map hy (s y)
def Extends (D : Set C) (s : ∀ x : D, J.F x.1) (g : ∀ x, J.F x) : Prop :=
  Section J g ∧ ∀ d : D, g d.1 = s d

theorem restriction_local {D : Set C} {g : ∀ x, J.F x} (h : Section J g) :
    LocalSection J D (fun x => g x.1) := fun x y hxy => h x y hxy

theorem extension_agrees {D : Set C} {s : ∀ x : D, J.F x.1}
    {g : ∀ x, J.F x} (h : Extends J D s g) : Agree J D s := by
  intro c x y hx hy
  rw [← h.2 x, ← h.2 y, h.1 x c hx, h.1 y c hy]

theorem extension_unique {D : Set C} (hc : Covers D) {s : ∀ x : D, J.F x.1}
    {g g' : ∀ x, J.F x} (h : Extends J D s g) (h' : Extends J D s g') : g = g' := by
  funext c
  obtain ⟨d,hd,hdc⟩ := hc c
  have h0 := h.1 d c hdc
  have h1 := h'.1 d c hdc
  rw [h.2 ⟨d,hd⟩] at h0
  rw [h'.2 ⟨d,hd⟩] at h1
  exact h0.symm.trans h1

theorem agreement_extension {D : Set C} (hc : Covers D) {s : ∀ x : D, J.F x.1}
    (h : Agree J D s) : ∃ g, Extends J D s g := by
  classical
  let d : C → D := fun c => ⟨Classical.choose (hc c), (Classical.choose_spec (hc c)).1⟩
  have hd : ∀ c, (d c).1 ≤ c := fun c => (Classical.choose_spec (hc c)).2
  let g : ∀ x, J.F x := fun c => J.map (hd c) (s (d c))
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    dsimp [g]
    rw [← J.composition]
    exact h y (d x) (d y) ((hd x).trans hxy) (hd y)
  · intro x
    dsimp [g]
    exact (h x.1 (d x.1) x (hd x.1) le_rfl).trans (J.idmap _ _)

theorem covered_exact_iff {D : Set C} (hc : Covers D) (s : ∀ x : D, J.F x.1) :
    (∃ g, Extends J D s g) ↔ Agree J D s := by
  constructor
  · rintro ⟨g,hg⟩
    exact extension_agrees J hg
  · exact agreement_extension J hc

theorem connected_implies_agreement {D : Set C} (he : Exact D) {s : ∀ x : D, J.F x.1}
    (hs : LocalSection J D s) : Agree J D s := by
  classical
  intro c x y hx hy
  let f : C → J.F c := fun a =>
    if ha : a ∈ Lower D c then J.map ha.2 (s ⟨a,ha.1⟩)
    else J.map hx (s x)
  have hf : ∀ a b, a ∈ Lower D c → b ∈ Lower D c → a ≤ b → f a = f b := by
    intro a b ha hb hab
    simp only [f,dif_pos ha,dif_pos hb]
    rw [← hs ⟨a,ha.1⟩ ⟨b,hb.1⟩ hab, ← J.composition]
  have h := connected_pair (he c) f hf (a := x.1) (b := y.1) ⟨x.2,hx⟩ ⟨y.2,hy⟩
  simpa only [f,dif_pos (show x.1 ∈ Lower D c from ⟨x.2,hx⟩),
    dif_pos (show y.1 ∈ Lower D c from ⟨y.2,hy⟩)] using h

theorem exact_unique_extension {D : Set C} (he : Exact D) {s : ∀ x : D, J.F x.1}
    (hs : LocalSection J D s) : ∃! g, Extends J D s g := by
  obtain ⟨g,hg⟩ := agreement_extension J (exact_covers he) (connected_implies_agreement J he hs)
  exact ⟨g,hg, fun g' hg' => extension_unique J (exact_covers he) hg' hg⟩

theorem all_truth_if_covered {D : Set C} (hc : Covers D) {P : C → Prop}
    (hup : ∀ x y, x ≤ y → P x → P y) (h : ∀ x ∈ D, P x) : ∀ c, P c := by
  intro c
  obtain ⟨d,hd,hdc⟩ := hc c
  exact hup d c hdc (h d hd)

theorem coverage_necessary {D : Set C}
    (h : ∀ P : C → Prop, (∀ x y, x ≤ y → P x → P y) → (∀ x ∈ D, P x) → ∀ c, P c) :
    Covers D := by
  apply h (fun c => ∃ d ∈ D, d ≤ c)
  · rintro x y hxy ⟨d,hd,hdx⟩
    exact ⟨d,hd,hdx.trans hxy⟩
  · intro x hx
    exact ⟨x,hx,le_rfl⟩

theorem boolean_criterion {D : Set C} : Covers D ↔
    ∀ P : C → Prop, (∀ x y, x ≤ y → P x → P y) → (∀ x ∈ D, P x) → ∀ c, P c :=
  ⟨fun h _ hp => all_truth_if_covered h hp, coverage_necessary⟩

end Sections

section Weights
variable {A : Type*} {W : A → Type*}

theorem weight_projection_surj_iff : Function.Surjective (Sigma.fst : Sigma W → A) ↔
    ∀ a, Nonempty (W a) := by
  constructor
  · intro h a
    obtain ⟨⟨b,x⟩,hb⟩ := h a
    cases hb
    exact ⟨x⟩
  · intro h a
    obtain ⟨x⟩ := h a
    exact ⟨⟨a,x⟩,rfl⟩

theorem weight_projection_inj_iff : Function.Injective (Sigma.fst : Sigma W → A) ↔
    ∀ a, Subsingleton (W a) := by
  constructor
  · intro h a
    refine ⟨?_⟩
    intro x y
    have e : (⟨a,x⟩ : Sigma W) = ⟨a,y⟩ := h rfl
    exact eq_of_heq ((Sigma.mk.inj_iff.mp e).2)
  · intro h u v huv
    rcases u with ⟨a,x⟩
    rcases v with ⟨b,y⟩
    change a = b at huv
    subst b
    congr 1
    exact (h a).allEq x y

theorem weight_projection_bij_iff : Function.Bijective (Sigma.fst : Sigma W → A) ↔
    (∀ a, Nonempty (W a)) ∧ (∀ a, Subsingleton (W a)) := by
  rw [Function.Bijective, weight_projection_inj_iff, weight_projection_surj_iff, and_comm]

theorem weight_truth_iff : Nonempty (Sigma W) ↔ ∃ a, Nonempty (W a) := by
  constructor
  · rintro ⟨⟨a,x⟩⟩
    exact ⟨a,⟨x⟩⟩
  · rintro ⟨a,⟨x⟩⟩
    exact ⟨⟨a,x⟩⟩

theorem truth_not_arrowwise : Nonempty (Σ a : Bool, if a then Unit else Empty) ∧
    ¬ (∀ a : Bool, Nonempty (if a then Unit else Empty)) := by
  constructor
  · exact ⟨⟨true,()⟩⟩
  · intro h
    obtain ⟨x⟩ := h false
    exact Empty.elim x

theorem left_inverse_blocks_noninjectivity {A B : Type*} (u : A → B)
    (h : ¬ Function.Injective u) : ¬ ∃ s : B → A, s ∘ u = id := by
  rintro ⟨s,hs⟩
  apply h
  intro a a' ha
  have h1 := congrFun hs a
  have h2 := congrFun hs a'
  dsimp at h1 h2
  rw [ha] at h1
  exact h1.symm.trans h2

theorem nonunique_if_retract {A B : Type*} (u : A → B) (s : B → A)
    (hs : ∀ a, s (u a) = a) (hn : ¬ Function.Surjective u) :
    (u ∘ s ≠ id) ∧ (u ∘ s) ∘ u = id ∘ u := by
  constructor
  · intro h
    apply hn
    intro b
    exact ⟨s b, congrFun h b⟩
  · funext a
    simpa [Function.comp_def] using congrArg u (hs a)

end Weights

section Bridge
variable {C B : Type*} [Preorder C]
variable (J : Diagram C) (p : C → B)

def Vertical (g : ∀ c, J.F c) : Prop :=
  ∀ a b (h : a ≤ b), p a = p b → J.map h (g a) = g b
def Cross (g : ∀ c, J.F c) : Prop :=
  ∀ a b (h : a ≤ b), p a ≠ p b → J.map h (g a) = g b

theorem bridge_exact (g : ∀ c, J.F c) :
    Section J g ↔ Vertical J p g ∧ Cross J p g := by
  constructor
  · intro h
    exact ⟨fun a b hab _ => h a b hab, fun a b hab _ => h a b hab⟩
  · rintro ⟨hv,hc⟩ a b hab
    by_cases h : p a = p b
    · exact hv a b hab h
    · exact hc a b hab h

theorem bridge_vertical_necessary (g : ∀ c, J.F c) (h : Section J g) :
    Vertical J p g := ((bridge_exact J p g).mp h).1

theorem bridge_cross_necessary (g : ∀ c, J.F c) (h : Section J g) :
    Cross J p g := ((bridge_exact J p g).mp h).2

theorem bridge_unique (g g' : ∀ c, J.F c)
    (h : ∀ b c, p c = b → g c = g' c) : g = g' := by
  funext c
  exact h (p c) c rfl

end Bridge

section Infima
variable {Q : Type*} [CompleteLattice Q]

theorem inf_partition {B : Type*} {A : B → Type*} (q : ∀ b, A b → Q) :
    (⨅ t : Sigma A, q t.1 t.2) = ⨅ b, ⨅ a, q b a := by
  apply le_antisymm
  · apply le_iInf
    intro b
    apply le_iInf
    intro a
    exact iInf_le (fun t : Sigma A => q t.1 t.2) ⟨b,a⟩
  · apply le_iInf
    intro t
    exact (iInf_le _ t.1).trans (iInf_le _ t.2)

theorem nested_value_le_local {B : Type*} {A : B → Type*} (q : ∀ b, A b → Q) (b : B) :
    (⨅ t : Sigma A, q t.1 t.2) ≤ ⨅ a, q b a := by
  rw [inf_partition]
  exact iInf_le _ b

theorem local_value_le_actual {B : Type*} {A : B → Type*} (q : ∀ b, A b → Q)
    (b : B) (a : A b) : (⨅ x, q b x) ≤ q b a := iInf_le _ a

theorem nested_attainment_iff {B : Type*} {A : B → Type*} (q : ∀ b, A b → Q)
    (b : B) (a : A b) :
    q b a = (⨅ t : Sigma A, q t.1 t.2) ↔
    q b a = (⨅ x, q b x) ∧ (⨅ x, q b x) = (⨅ t : Sigma A, q t.1 t.2) := by
  constructor
  · intro h
    have h1 := nested_value_le_local q b
    have h2 := local_value_le_actual q b a
    have he : (⨅ x, q b x) = (⨅ t : Sigma A, q t.1 t.2) :=
      le_antisymm (h ▸ h2) h1
    exact ⟨h.trans he.symm,he⟩
  · rintro ⟨h,h'⟩
    exact h.trans h'

theorem nested_exists_iff {B : Type*} {A : B → Type*} (q : ∀ b, A b → Q) :
    (∃ t : Sigma A, q t.1 t.2 = (⨅ u : Sigma A, q u.1 u.2)) ↔
    ∃ b, (⨅ x, q b x) = (⨅ u : Sigma A,q u.1 u.2) ∧
      ∃ a, q b a = (⨅ x,q b x) := by
  constructor
  · rintro ⟨⟨b,a⟩,h⟩
    have he := (nested_attainment_iff q b a).mp h
    exact ⟨b,he.2,a,he.1⟩
  · rintro ⟨b,h,a,ha⟩
    exact ⟨⟨b,a⟩,ha.trans h⟩

theorem inf_prod {A B : Type*} (q : A → B → Q) :
    (⨅ t : A × B, q t.1 t.2) = ⨅ a, ⨅ b, q a b := by
  apply le_antisymm
  · apply le_iInf
    intro a
    apply le_iInf
    intro b
    exact iInf_le _ (a,b)
  · apply le_iInf
    intro t
    exact (iInf_le _ t.1).trans (iInf_le _ t.2)

theorem singleton_inf {P : Type*} [CompleteLattice P] (x : P) :
    (⨅ a : ({x} : Set P), (a : P)) = x := by
  apply le_antisymm
  · exact iInf_le (fun a : ({x} : Set P) => (a : P)) ⟨x,rfl⟩
  · apply le_iInf
    intro a
    exact (Set.mem_singleton_iff.mp a.2).ge

theorem singleton_map_inf {P : Type*} (f : P → Q) (x : P) :
    (⨅ a : ({x} : Set P), f (a : P)) = f x := by
  apply le_antisymm
  · exact iInf_le (fun a : ({x} : Set P) => f (a : P)) ⟨x,rfl⟩
  · apply le_iInf
    intro a
    rw [Set.mem_singleton_iff.mp a.2]

end Infima

section Fusion
variable {P R Q : Type*} [CompleteLattice P] [CompleteLattice R] [CompleteLattice Q]
variable (G : P → R → Q)

def PreserveLeft : Prop := ∀ S : Set P, S.Nonempty → ∀ y,
  G (⨅ x : S, (x : P)) y = ⨅ x : S, G (x : P) y

def PreserveRight : Prop := ∀ T : Set R, T.Nonempty → ∀ x,
  G x (⨅ y : T, (y : R)) = ⨅ y : T, G x (y : R)

def FuseAll : Prop := ∀ (S : Set P) (T : Set R), S.Nonempty → T.Nonempty →
  G (⨅ x : S,(x : P)) (⨅ y : T,(y : R)) =
    ⨅ t : S × T, G (t.1 : P) (t.2 : R)

theorem preserve_fuse (hL : PreserveLeft G) (hR : PreserveRight G) :
    FuseAll G := by
  intro S T hS hT
  rw [hL S hS, inf_prod (fun (x : S) (y : T) => G (x : P) (y : R))]
  congr 1
  funext x
  exact hR T hT x.1

theorem fuse_left (h : FuseAll G) : PreserveLeft G := by
  intro S hS y
  have hh := h S {y} hS (Set.singleton_nonempty y)
  rw [singleton_inf,inf_prod (fun (x : S) (z : ({y} : Set R)) => G (x : P) (z : R))] at hh
  simp only [singleton_map_inf] at hh
  exact hh

theorem fuse_right (h : FuseAll G) : PreserveRight G := by
  intro T hT x
  have hh := h {x} T (Set.singleton_nonempty x) hT
  rw [singleton_inf,inf_prod (fun (z : ({x} : Set P)) (y : T) => G (z : P) (y : R))] at hh
  rw [singleton_map_inf (fun z : P => ⨅ y : T, G z (y : R)) x] at hh
  exact hh

theorem fuse_iff_separate : FuseAll G ↔ PreserveLeft G ∧ PreserveRight G :=
  ⟨fun h => ⟨fuse_left G h,fuse_right G h⟩,fun h => preserve_fuse G h.1 h.2⟩

theorem attained_product_inf (mono : Monotone (fun t : P × R => G t.1 t.2))
    (S : Set P) (T : Set R) {m : P} {n : R}
    (hm : m ∈ S) (hn : n ∈ T) (hM : ∀ x ∈ S, m ≤ x) (hN : ∀ y ∈ T, n ≤ y) :
    (⨅ t : S × T,G (t.1 : P) (t.2 : R)) = G m n := by
  apply le_antisymm
  · exact iInf_le (fun t : S × T => G (t.1 : P) (t.2 : R)) (⟨m,hm⟩,⟨n,hn⟩)
  · apply le_iInf
    intro t
    exact mono (a := (m,n)) (b := ((t.1 : P),(t.2 : R))) ⟨hM _ t.1.2,hN _ t.2.2⟩

def ReflectLower : Prop := ∀ (m v : P × R), m ≤ v → G m.1 m.2 = G v.1 v.2 → m = v

omit [CompleteLattice Q] in
theorem reflect_lower_all_witnesses (h : ReflectLower G) {m v : P × R}
    (hord : m ≤ v) : G v.1 v.2 = G m.1 m.2 ↔ v = m := by
  constructor
  · intro he
    exact (h m v hord he.symm).symm
  · rintro rfl
    rfl

theorem constant_fusion_collision :
    ¬ ReflectLower (fun (_ : Bool) (_ : Bool) => false) := by
  intro h
  have he := h (false,false) (true,false) (by decide) rfl
  have hf := congrArg Prod.fst he
  contradiction

end Fusion

section OuterRecords
variable {T U : Type*} (q : T → U)

theorem outer_constant_factors (P : T → Prop)
    (hc : ∀ x y, q x = q y → (P x ↔ P y)) :
    ∃ V : U → Prop, ∀ x, P x ↔ V (q x) := by
  refine ⟨fun u => ∃ x, q x = u ∧ P x, ?_⟩
  intro x
  constructor
  · intro h
    exact ⟨x,rfl,h⟩
  · rintro ⟨y,hy,hy'⟩
    exact (hc y x hy).mp hy'

theorem outer_factor_constant (P : T → Prop)
    (hf : ∃ V : U → Prop, ∀ x, P x ↔ V (q x)) :
    ∀ x y, q x = q y → (P x ↔ P y) := by
  rintro x y he
  obtain ⟨V,hV⟩ := hf
  rw [hV x,hV y,he]

theorem outer_factor_iff_constant (P : T → Prop) :
    (∃ V : U → Prop, ∀ x, P x ↔ V (q x)) ↔
    ∀ x y, q x = q y → (P x ↔ P y) :=
  ⟨outer_factor_constant q P,outer_constant_factors q P⟩

theorem outer_universal_iff_inj :
    (∀ P : T → Prop, ∃ V : U → Prop, ∀ x, P x ↔ V (q x)) ↔ Function.Injective q := by
  constructor
  · intro h x y hxy
    have hc := outer_factor_constant q (fun z => z=x) (h _)
    exact ((hc x y hxy).mp rfl).symm
  · intro h P
    apply outer_constant_factors q P
    intro x y hxy
    rw [h hxy]

theorem exists_forall_same_if_constant (P : T → Prop) (u : U)
    (hc : ∀ x y, q x = u → q y = u → (P x ↔ P y))
    (hn : ∃ x, q x = u) :
    (∃ x, q x = u ∧ P x) ↔ ∀ x, q x = u → P x := by
  constructor
  · rintro ⟨y,hy,hpy⟩ x hx
    exact (hc y x hy hx).mp hpy
  · intro h
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,h x hx⟩

theorem same_truth_implies_constant (P : T → Prop) (u : U)
    (h : (∃ x, q x = u ∧ P x) ↔ ∀ x, q x = u → P x) :
    ∀ x y, q x = u → q y = u → (P x ↔ P y) := by
  intro x y hx hy
  constructor
  · intro hp
    exact (h.mp ⟨x,hx,hp⟩) y hy
  · intro hp
    exact (h.mp ⟨y,hy,hp⟩) x hx

theorem separate_feasibility_not_joint :
    (∃ a : Bool,a = true) ∧ (∃ a : Bool,a = false) ∧
    ¬ ∃ a : Bool,a = true ∧ a = false := by
  exact ⟨⟨true,rfl⟩,⟨false,rfl⟩,by rintro ⟨a,rfl,h⟩; contradiction⟩

theorem tied_inner_outer_difference :
    ∃ a b : Bool, a ≠ b ∧ (fun _ : Bool => (0:ℕ)) a = (fun _ : Bool => (0:ℕ)) b ∧
      (fun x : Bool => if x then (0:ℕ) else 1) a ≠ (fun x : Bool => if x then (0:ℕ) else 1) b := by
  exact ⟨true,false,by decide,rfl,by decide⟩

end OuterRecords
end OptimalityJudgments
