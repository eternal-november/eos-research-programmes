import Mathlib

namespace StaticGameComparisons

open Set
open scoped BigOperators

variable {A B C : Type*}

def AttMax (D : Set A) (g : A → ℝ) (m : ℝ) : Prop :=
  (∀ y  ∈  D, g y  ≤  m) ∧ ∃ y  ∈  D, g y = m

def Wins (D : Set A) (g : A → ℝ) (y : A) : Prop :=
  y  ∈  D ∧ ∀ z  ∈  D, g z  ≤  g y

def Fibre (D : Set A) (b : A → B) (s : B) : Set A :=
  {y | y  ∈  D ∧ b y = s}

def Profile (D : Set A) (b : A → B) (g : A → ℝ) (h : B → Option ℝ) : Prop :=
  ∀ s, match h s with
  | none => (∀ y, y  ∉  Fibre D b s)
  | some m => AttMax (Fibre D b s) g m

def Response (a : ℝ) (v : Option ℝ) (t : ℝ) : ℝ :=
  match v with
  | none => a
  | some m => max a (m+t)

def SafeAlt (v : Option ℝ) (t : ℝ) : Prop :=
  match v with
  | none => True
  | some m => m+t  ≤  0

def AltWins (a : ℝ) (v : Option ℝ) (t : ℝ) : Prop :=
  match v with
  | none => False
  | some m => a  ≤  m+t

def Normalize (a : ℝ) (v : Option ℝ) : Option ℝ :=
  v.map (fun m => m-a)

def JointNE {I : Type*} (live : Prop) (h : I → B → Option ℝ)
    (i : I) (b : B) (t : ℝ) : Prop :=
  live ∧ SafeAlt (h i b) t

theorem attMax_unique {D : Set A} {g : A → ℝ} {m n : ℝ}
    (hm : AttMax D g m) (hn : AttMax D g n) : m = n := by
  obtain ⟨x,hx,he⟩ := hm.2
  obtain ⟨y,hy,hf⟩ := hn.2
  exact le_antisymm (he ▸ hn.1 x hx) (hf ▸ hm.1 y hy)

theorem attMax_nonempty {D : Set A} {g : A → ℝ} {m : ℝ}
    (h : AttMax D g m) : D.Nonempty := by
  obtain ⟨x,hx,_⟩ := h.2
  exact ⟨x,hx⟩

theorem wins_iff_attained_max {D : Set A} {g : A → ℝ} {m : ℝ}
    (h : AttMax D g m) (y : A) : Wins D g y  ↔  y  ∈  D ∧ g y = m := by
  constructor
  · rintro ⟨hy,hw⟩
    obtain ⟨x,hx,he⟩ := h.2
    exact ⟨hy, le_antisymm (h.1 y hy) (he ▸ hw x hx)⟩
  · rintro ⟨hy,he⟩
    exact ⟨hy,fun z hz => he ▸ h.1 z hz⟩

theorem attMax_shift {D : Set A} {g : A → ℝ} {m : ℝ}
    (h : AttMax D g m) (s : ℝ) :
    AttMax D (fun y => g y+s) (m+s) := by
  constructor
  · intro y hy
    linarith [h.1 y hy]
  · obtain ⟨y,hy,he⟩ := h.2
    exact ⟨y,hy,by simp [he]⟩

theorem wins_shift (D : Set A) (g : A → ℝ) (s : ℝ) (y : A) :
    Wins D (fun z => g z+s) y  ↔  Wins D g y := by
  simp only [Wins,add_le_add_iff_right]

theorem max_status_quo {D : Set A} {g : A → ℝ} {m : ℝ}
    (h : AttMax D g m) {x : A} (hx : x  ∈  D) (h0 : g x=0) :
    0  ≤  m := by
  simpa [h0] using h.1 x hx

theorem ne_iff_zero_max {D : Set A} {g : A → ℝ} {m : ℝ}
    (h : AttMax D g m) {x : A} (hx : x  ∈  D) (h0 : g x=0) :
    Wins D g x  ↔  m=0 := by
  rw [wins_iff_attained_max h]
  simp [hx,h0,eq_comm]

theorem fibre_current {D : Set A} {b : A → B} {x : A} (hx : x  ∈  D) :
    x  ∈  Fibre D b (b x) := ⟨hx,rfl⟩

theorem profile_current_nonnegative {D : Set A} {b : A → B} {g : A → ℝ}
    {h : B → Option ℝ} (hp : Profile D b g h)
    {x : A} (hx : x  ∈  D) (hz : g x=0) :
    ∃ m, h (b x)=some m ∧ 0 ≤ m := by
  specialize hp (b x)
  cases e : h (b x) with
  | none =>
    rw [e] at hp
    exact False.elim (hp x (fibre_current (b:=b) hx))
  | some m =>
    rw [e] at hp
    exact ⟨m,rfl,max_status_quo hp (fibre_current (b:=b) hx) hz⟩

theorem profile_unique {D : Set A} {b : A → B} {g : A → ℝ}
    {h k : B → Option ℝ} (hp : Profile D b g h) (hk : Profile D b g k) :
    h=k := by
  funext s
  specialize hp s
  specialize hk s
  cases e : h s <;> cases f : k s
  · rfl
  · rw [e] at hp
    rw [f] at hk
    obtain ⟨y,hy⟩ := attMax_nonempty hk
    exact False.elim (hp y hy)
  · rw [e] at hp
    rw [f] at hk
    obtain ⟨y,hy⟩ := attMax_nonempty hp
    exact False.elim (hk y hy)
  · rw [e] at hp
    rw [f] at hk
    exact congrArg some (attMax_unique hp hk)

theorem attMax_prod {D : Set A} {E : Set B} {g : A → ℝ} {k : B → ℝ}
    {m n : ℝ} (hm : AttMax D g m) (hn : AttMax E k n) :
    AttMax (D ×ˢ E) (fun z => g z.1+k z.2) (m+n) := by
  constructor
  · intro z hz
    exact add_le_add (hm.1 _ hz.1) (hn.1 _ hz.2)
  · obtain ⟨x,hx,he⟩ := hm.2
    obtain ⟨y,hy,hf⟩ := hn.2
    exact ⟨(x,y),⟨hx,hy⟩,by simp [he,hf]⟩

theorem wins_prod_iff {D : Set A} {E : Set B} {g : A → ℝ} {k : B → ℝ}
    {m n : ℝ} (hm : AttMax D g m) (hn : AttMax E k n) (z : A×B) :
    Wins (D ×ˢ E) (fun p => g p.1+k p.2) z  ↔  Wins D g z.1 ∧ Wins E k z.2 := by
  rw [wins_iff_attained_max (attMax_prod hm hn),
      wins_iff_attained_max hm,wins_iff_attained_max hn]
  constructor
  · rintro ⟨⟨hd,he⟩,h⟩
    have h1 := hm.1 _ hd
    have h2 := hn.1 _ he
    exact ⟨⟨hd,by linarith⟩,⟨he,by linarith⟩⟩
  · rintro ⟨⟨hd,hg⟩,⟨he,hk⟩⟩
    exact ⟨⟨hd,he⟩,by simp [hg,hk]⟩

theorem fibre_pullback (D : Set A) (E : Set B) (p : A → C) (q : B → C) (s : C) :
    {z : A×B | z.1 ∈ D ∧ z.2 ∈ E ∧ p z.1=s ∧ q z.2=s}
       = Fibre D p s ×ˢ Fibre E q s := by
  ext z
  simp only [mem_setOf_eq,mem_prod,Fibre]
  tauto

theorem empty_fibre_prod_left {D : Set A} {E : Set B} (h : ∀ x, x  ∉  D) :
    ∀ z, z  ∉  D ×ˢ E := by
  intro z hz
  exact h z.1 hz.1

theorem empty_fibre_prod_right {D : Set A} {E : Set B} (h : ∀ x, x  ∉  E) :
    ∀ z, z  ∉  D ×ˢ E := by
  intro z hz
  exact h z.2 hz.2

theorem attMax_union {D E : Set A} {g : A → ℝ} {m n : ℝ}
    (hm : AttMax D g m) (hn : AttMax E g n) :
    AttMax (D  ∪  E) g (max m n) := by
  constructor
  · intro z hz
    rcases hz with hz|hz
    · exact (hm.1 z hz).trans (le_max_left _ _)
    · exact (hn.1 z hz).trans (le_max_right _ _)
  · rcases le_total m n with h|h
    · obtain ⟨y,hy,he⟩ := hn.2
      exact ⟨y,Or.inr hy,by simp [max_eq_right h,he]⟩
    · obtain ⟨y,hy,he⟩ := hm.2
      exact ⟨y,Or.inl hy,by simp [max_eq_left h,he]⟩

theorem joined_win_of_branch {D E : Set A} {g : A → ℝ} {m n : ℝ}
    (hm : AttMax D g m) (hn : AttMax E g n) {x : A}
    (hx : Wins D g x) (h : n ≤ m) :
    Wins (D ∪ E) g x := by
  rw [wins_iff_attained_max hm] at hx
  rw [wins_iff_attained_max (attMax_union hm hn)]
  exact ⟨Or.inl hx.1,by simpa [max_eq_left h] using hx.2⟩

theorem joined_win_branch_necessary {D E : Set A} {g : A → ℝ} {m n : ℝ}
    (hm : AttMax D g m) (hn : AttMax E g n) {x : A}
    (hx : Wins (D ∪ E) g x) (hd : x ∈ D) :
    Wins D g x ∧ n ≤ m := by
  rw [wins_iff_attained_max (attMax_union hm hn)] at hx
  have h := hm.1 x hd
  have hmn : max m n=m := le_antisymm (hx.2 ▸ h) (le_max_left _ _)
  exact ⟨(wins_iff_attained_max hm x).mpr ⟨hd,hx.2.trans hmn⟩,
    (le_max_right m n).trans_eq hmn⟩

theorem response_some_exposes (a m t : ℝ) (h : a ≤ m+t) :
    Response a (some m) t=m+t := max_eq_right h

theorem response_test_injective (a : ℝ) (v w : Option ℝ) :
    (∀ t, Response a v t=Response a w t)  ↔  v=w := by
  constructor
  · intro h
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some b =>
        have h0 := h (a-b+1)
        simp only [Response] at h0
        have hb : a ≤ b+(a-b+1) := by linarith
        rw [max_eq_right hb] at h0
        linarith
    | some b =>
      cases w with
      | none =>
        have h0 := h (a-b+1)
        simp only [Response] at h0
        have hb : a ≤ b+(a-b+1) := by linarith
        rw [max_eq_right hb] at h0
        linarith
      | some c =>
        let t := max (a-b) (a-c)
        have hb : a ≤ b+t := by dsimp [t]; linarith [le_max_left (a-b) (a-c)]
        have hc : a ≤ c+t := by dsimp [t]; linarith [le_max_right (a-b) (a-c)]
        have he := h t
        simp only [Response,max_eq_right hb,max_eq_right hc] at he
        exact congrArg some (by linarith)
  · rintro rfl t
    rfl

theorem safeAlt_test_injective (v w : Option ℝ) :
    (∀ t, SafeAlt v t  ↔  SafeAlt w t)  ↔  v=w := by
  constructor
  · intro h
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some b =>
        have h0 := (h (1-b)).mp (by trivial)
        change b+(1-b) ≤ 0 at h0
        linarith
    | some b =>
      cases w with
      | none =>
        have h0 := (h (1-b)).mpr (by trivial)
        change b+(1-b) ≤ 0 at h0
        linarith
      | some c =>
        have h1 := (h (-b)).mp (show b+(-b) ≤ 0 by linarith)
        have h2 := (h (-c)).mpr (show c+(-c) ≤ 0 by linarith)
        change c+(-b) ≤ 0 at h1
        change b+(-c) ≤ 0 at h2
        exact congrArg some (by linarith)
  · rintro rfl t
    rfl

theorem altWins_normalized (a : ℝ) (v : Option ℝ) (t : ℝ) :
    AltWins a v t  ↔  AltWins 0 (Normalize a v) t := by
  cases v with
  | none => rfl
  | some b => change (a ≤ b+t)  ↔  (0 ≤ b-a+t); constructor <;> intro h <;> linarith

theorem altWins_test_injective (v w : Option ℝ) :
    (∀ t, AltWins 0 v t  ↔  AltWins 0 w t)  ↔  v=w := by
  constructor
  · intro h
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some b =>
        exact False.elim ((h (-b)).mpr (show 0 ≤ b+(-b) by linarith))
    | some b =>
      cases w with
      | none =>
        exact False.elim ((h (-b)).mp (show 0 ≤ b+(-b) by linarith))
      | some c =>
        have h1 := (h (-b)).mp (show 0 ≤ b+(-b) by linarith)
        have h2 := (h (-c)).mpr (show 0 ≤ c+(-c) by linarith)
        change 0 ≤ c+(-b) at h1
        change 0 ≤ b+(-c) at h2
        exact congrArg some (by linarith)
  · rintro rfl t
    rfl

theorem normalized_response_test (a b : ℝ) (v w : Option ℝ) :
    (∀ t, AltWins a v t  ↔  AltWins b w t)  ↔  Normalize a v=Normalize b w := by
  simp only [altWins_normalized a v, altWins_normalized b w]
  exact altWins_test_injective _ _

theorem mark_threshold_recovers_gain (g h : ℝ) :
    (∀ t : ℝ, g+t ≤ 0  ↔  h+t ≤ 0)  ↔  g=h := by
  constructor
  · intro he
    have h1 := (he (-g)).mp (by linarith)
    have h2 := (he (-h)).mpr (by linarith)
    linarith
  · rintro rfl t
    rfl

theorem live_jointNE_test {I : Type*} (h k : I → B → Option ℝ)
    (l m : Prop) (hl : l) (hm : m) :
    (∀ i b t, JointNE l h i b t  ↔  JointNE m k i b t)  ↔  h=k := by
  constructor
  · intro he
    funext i b
    apply (safeAlt_test_injective _ _).mp
    intro t
    simpa [JointNE,hl,hm] using he i b t
  · rintro rfl i b t
    simp [JointNE,hl,hm]

theorem dead_jointNE_test {I : Type*} (h k : I → B → Option ℝ)
    (l m : Prop) (hl : ¬l) (hm : ¬m) :
    ∀ i b t, JointNE l h i b t  ↔  JointNE m k i b t := by
  intro i b t
  simp [JointNE,hl,hm]

theorem dead_stays_dead {D : Set A} {E : Set B} {g : A → ℝ} {k : B → ℝ}
    {x : A} {z : B} (hx : x ∈ D) (hz : z ∈ E) (h0 : k z=0) (hp : 0<g x) :
    ∃ p  ∈  D ×ˢ E, 0<g p.1+k p.2 := by
  exact ⟨(x,z),⟨hx,hz⟩,by simpa [h0] using hp⟩

theorem gain_gauge_iff (u v : A → ℝ) (x y : A) :
    u y-u x = v y-v x  ↔  u y-v y = u x-v x := by
  constructor <;> intro h <;> linarith

theorem gauge_path {R : A→A→Prop} {u v : A→ℝ}
    (h : ∀ x y, R x y → u y-u x=v y-v x)
    {x y : A} (p : Relation.ReflTransGen R x y) :
    u y-v y=u x-v x := by
  induction p with
  | refl => rfl
  | tail _ hr ih => exact ((gain_gauge_iff u v _ _).mp (h _ _ hr)).trans ih

theorem gain_additive (u v : A → ℝ) (x y : A) :
    (u y+v y)-(u x+v x)=(u y-u x)+(v y-v x) := by ring

theorem positive_scale_not_additive_safe :
    (1:ℝ)>0 ∧ (2:ℝ)>0 ∧ 1-(3/2:ℝ)<0 ∧ 2-(3/2:ℝ)>0 := by norm_num

theorem fractional_cover_identity {I J : Type*} [Fintype I] [Fintype J]
    (inc : I→J→ℝ) (w : J→ℝ) (a : I→ℝ)
    (hc : ∀ j, ∑ i, a i*inc i j=1) :
    (∑ i, a i*(∑ j, inc i j*w j))=∑ j, w j := by
  calc
    _ = ∑ i, ∑ j, a i*(inc i j*w j) := by simp only [Finset.mul_sum]
    _ = ∑ j, ∑ i, a i*(inc i j*w j) := Finset.sum_comm
    _ = ∑ j, (∑ i, a i*inc i j)*w j := by simp only [Finset.sum_mul,mul_assoc]
    _ = ∑ j, w j := by simp [hc]

theorem fractional_cover_nonpositive {I J : Type*} [Fintype I] [Fintype J]
    (inc : I→J→ℝ) (w : J→ℝ) (a : I→ℝ)
    (hc : ∀ j, ∑ i, a i*inc i j=1)
    (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, ∑ j, inc i j*w j ≤ 0) :
    ∑ j, w j ≤ 0 := by
  rw [← fractional_cover_identity inc w a hc]
  exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha i) (hw i))

theorem singleton_changes_safe {J : Type*} [Fintype J] (w : J→ℝ)
    (hw : ∀ j, w j ≤ 0) : ∑ j, w j ≤ 0 :=
  Finset.sum_nonpos (fun j _ => hw j)

theorem pair_cover_three (a b c : ℝ) (h₁ : a+b ≤ 0) (h₂ : a+c ≤ 0)
    (h₃ : b+c ≤ 0) : a+b+c ≤ 0 := by linarith

theorem pair_cover_value_gap : max (2:ℝ) (max 2 2)<3 := by norm_num

theorem missing_singleton_obstruction :
    ∃ a b : ℝ, a+b ≤ 0 ∧ 0<a := ⟨1,-1,by norm_num,by norm_num⟩

noncomputable def MatchScore {J X : Type*} [Fintype J] (y z : J→X) : ℝ := by
  classical
  exact ∑ j, if z j=y j then 1 else 0

theorem matchScore_self {J X : Type*} [Fintype J] (y : J→X) :
    MatchScore y y=(Fintype.card J:ℝ) := by
  classical
  simp [MatchScore]

theorem matchScore_strict {J X : Type*} [Fintype J] {y z : J→X}
    (h : y ≠ z) : MatchScore y z<MatchScore y y := by
  classical
  rw [matchScore_self]
  have hsum : MatchScore y z < ∑ _j : J, (1:ℝ) := by
    unfold MatchScore
    obtain ⟨j,hj⟩ : ∃ j, z j ≠ y j := by
      by_contra! hn
      exact h (funext fun j => (hn j).symm)
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,Finset.mem_univ j,?_⟩
    · split <;> norm_num
    · simp [hj]
  simpa using hsum

theorem absent_tuple_exposed {J X : Type*} [Fintype J]
    (D : Set (J→X)) {y : J→X} (h : y ∉ D) :
    ∀ z ∈ D, MatchScore y z<MatchScore y y := by
  intro z hz
  exact matchScore_strict (fun e => h (e ▸ hz))

theorem anchored_matchScore_exposed {J X : Type*} [Fintype J]
    (D : Set (J→X)) {y : J→X} (h : y ∉ D) (x : J→X) :
    ∀ z ∈ D, MatchScore y z-MatchScore y x<MatchScore y y-MatchScore y x := by
  intro z hz
  linarith [absent_tuple_exposed D h z hz]

end StaticGameComparisons
