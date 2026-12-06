import Mathlib
namespace WeightedRecognition
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {C X W A B G : Type*} [Fintype B]

structure Native (C X A B : Type*) where
  scope : A → Finset C
  holds : A → X → Prop
  costScope : B → Finset C
  cost : B → X → ℚ

variable (T : Native C X A B) (row : W → X)
variable (reports : C → X → Nat)

def Agree (S : Finset C) (x z : X) := ∀ c ∈ S, reports c x = reports c z

def Dia (S : Finset C) (x : X) :=
  ∀ a, T.scope a ⊆ S → (∀ w, T.holds a (row w)) → T.holds a x

def Price (S : Finset C) (g : X → ℚ) : Prop :=
  ∃ (d : ℚ) (p : B → ℚ),
    (∀ b, 0 ≤ p b) ∧ (∀ b, p b ≠ 0 → T.costScope b ⊆ S) ∧
    ∀ x, g x = d + ∑ b, p b * T.cost b x

omit [Fintype B] in
theorem dia_mono {S U : Finset C} (h : S ⊆ U) {x : X} (hx : Dia T row U x) :
    Dia T row S x := fun a ha hr => hx a (ha.trans h) hr

theorem price_mono {S U : Finset C} (h : S ⊆ U) {g : X → ℚ} (hg : Price T S g) :
    Price T U g := by
  obtain ⟨d,p,hn,hs,hv⟩ := hg
  exact ⟨d,p,hn,fun b hb => (hs b hb).trans h,hv⟩

theorem price_average (S : Finset C) {g h : X → ℚ} (hg : Price T S g) (hh : Price T S h) :
    Price T S (fun x => (g x+h x)/2) := by
  obtain ⟨d,p,hpn,hps,hpv⟩ := hg
  obtain ⟨e,q,hqn,hqs,hqv⟩ := hh
  refine ⟨(d+e)/2,fun b => (p b+q b)/2,?_,?_,?_⟩
  · intro b
    exact div_nonneg (add_nonneg (hpn b) (hqn b)) (by norm_num)
  · intro b hb
    by_cases hp : p b = 0
    · by_cases hq : q b = 0
      · simp [hp,hq] at hb
      · exact hqs b hq
    · exact hps b hp
  · intro x
    dsimp only
    rw [hpv,hqv]
    calc
      _ = (d+e)/2 + (∑ b, (p b*T.cost b x + q b*T.cost b x))/2 := by
        rw [Finset.sum_add_distrib]; ring
      _ = _ := by
        rw [Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring

variable (K : Finset C) (f : G → W → ℚ)

def Alt (S : Finset C) (w : W) (x : X) :=
  Dia T row S x ∧ Agree reports K x (row w)

def Weak (S : Finset C) (j : G) (g : X → ℚ) :=
  Price T S g ∧ (∀ w, g (row w) = f j w) ∧
  ∀ w x, Alt T row reports K S w x → f j w ≤ g x

def Pot (S : Finset C) (j : G) (w : W) (x : X) : Prop :=
  ∃ g, Weak T row reports K f S j g ∧ f j w < g x

omit [Fintype B] in
theorem alt_mono {S U : Finset C} (h : S ⊆ U) {w : W} {x : X}
    (ha : Alt T row reports K U w x) : Alt T row reports K S w x :=
  ⟨dia_mono T row h ha.1,ha.2⟩

theorem weak_mono {S U : Finset C} (h : S ⊆ U) {j : G} {g : X → ℚ}
    (hg : Weak T row reports K f S j g) : Weak T row reports K f U j g :=
  ⟨price_mono T h hg.1,hg.2.1,fun w x hx => hg.2.2 w x (alt_mono T row reports K h hx)⟩

theorem pot_mono {S U : Finset C} (h : S ⊆ U) {j : G} {w : W} {x : X}
    (hp : Pot T row reports K f S j w x) : Pot T row reports K f U j w x := by
  obtain ⟨g,hg,hs⟩ := hp
  exact ⟨g,weak_mono T row reports K f h hg,hs⟩

theorem weak_average (S : Finset C) (j : G) {g h : X → ℚ}
    (hg : Weak T row reports K f S j g) (hh : Weak T row reports K f S j h) :
    Weak T row reports K f S j (fun x => (g x + h x)/2) := by
  refine ⟨price_average T S hg.1 hh.1,?_,?_⟩
  · intro w
    dsimp only
    rw [hg.2.1,hh.2.1]; ring
  · intro w x hx
    have h1 := hg.2.2 w x hx
    have h2 := hh.2.2 w x hx
    linarith

theorem simultaneous_strict (S : Finset C) (j : G) (b : Finset (W × X))
    (existsWeak : ∃ g, Weak T row reports K f S j g)
    (qual : ∀ wx ∈ b, Alt T row reports K S wx.1 wx.2 ∧ Pot T row reports K f S j wx.1 wx.2) :
    ∃ g, Weak T row reports K f S j g ∧ ∀ wx ∈ b, f j wx.1 < g wx.2 := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := existsWeak
    exact ⟨g,hg,by simp⟩
  | @insert wx b hw ih =>
    obtain ⟨g,hg,hstrict⟩ := ih (fun a ha => qual a (Finset.mem_insert_of_mem ha))
    have ht := qual wx (Finset.mem_insert_self _ _)
    obtain ⟨q,hq,hqs⟩ := ht.2
    refine ⟨fun x => (g x+q x)/2,weak_average T row reports K f S j hg hq,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with he|ha
    · subst a
      have hb := hg.2.2 wx.1 wx.2 ht.1
      dsimp only
      linarith
    · have hb := hstrict a ha
      have hc := hq.2.2 a.1 a.2 (qual a (Finset.mem_insert_of_mem ha)).1
      dsimp only
      linarith

theorem realize_all [Fintype W] [Fintype X] (S : Finset C) (j : G)
    (ex : ∃ g, Weak T row reports K f S j g) :
    ∃ g, Weak T row reports K f S j g ∧
      ∀ w x, Alt T row reports K S w x → Pot T row reports K f S j w x → f j w < g x := by
  classical
  let b : Finset (W × X) := Finset.univ.filter
    (fun wx => Alt T row reports K S wx.1 wx.2 ∧ Pot T row reports K f S j wx.1 wx.2)
  obtain ⟨g,hg,hs⟩ := simultaneous_strict T row reports K f S j b ex
    (fun wx h => (Finset.mem_filter.mp h).2)
  exact ⟨g,hg,fun w x ha hp => hs (w,x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hp⟩)⟩

variable (supports : Set (Finset G))

def Force (S : Finset C) (c : C) : Prop :=
  ∀ w x, Alt T row reports K S w x → reports c x ≠ reports c (row w) →
    ∀ J ∈ supports, ∃ j ∈ J, Pot T row reports K f S j w x

def Stable (S : Finset C) := ∀ c ∈ S, Force T row reports K f supports S c

def Covered (S : Finset C) : Prop :=
  ∀ x, Dia T row S x → ∃ w, Agree reports K x (row w)

def WeakExists (S : Finset C) := ∀ j, ∃ g, Weak T row reports K f S j g

def Exact (S : Finset C) : Prop :=
  Covered T row reports K S ∧ ∃ g : G → X → ℚ,
    (∀ j, Weak T row reports K f S j (g j)) ∧
    ∀ w x, Alt T row reports K S w x → ¬Agree reports S x (row w) →
      ∀ J ∈ supports, ∃ j ∈ J, f j w < g j x

theorem force_mono {S U : Finset C} (h : S ⊆ U) {c : C}
    (hs : Force T row reports K f supports S c) :
    Force T row reports K f supports U c := by
  intro w x ha hd J hJ
  obtain ⟨j,hj,hp⟩ := hs w x (alt_mono T row reports K h ha) hd J hJ
  exact ⟨j,hj,pot_mono T row reports K f h hp⟩

theorem key_force {S : Finset C} {c : C} (hc : c ∈ K) :
    Force T row reports K f supports S c := by
  intro w x ha hd J hJ
  exact False.elim (hd (ha.2 c hc))

theorem key_stable : Stable T row reports K f supports K :=
  fun _ hc => key_force T row reports K f supports hc

omit [Fintype B] in
theorem covered_mono {S U : Finset C} (h : S ⊆ U) (hc : Covered T row reports K S) :
    Covered T row reports K U :=
  fun x hx => hc x (dia_mono T row h hx)

theorem weak_exists_mono {S U : Finset C} (h : S ⊆ U) (hw : WeakExists T row reports K f S) :
    WeakExists T row reports K f U := by
  intro j
  obtain ⟨g,hg⟩ := hw j
  exact ⟨g,weak_mono T row reports K f h hg⟩

theorem exact_to_stable (S : Finset C) (he : Exact T row reports K f supports S) :
    Stable T row reports K f supports S := by
  obtain ⟨_,g,hg,hs⟩ := he
  intro c hc w x ha hd J hJ
  have hn : ¬Agree reports S x (row w) := fun e => hd (e c hc)
  obtain ⟨j,hj,hp⟩ := hs w x ha hn J hJ
  exact ⟨j,hj,⟨g j,hg j,hp⟩⟩

theorem exact_to_weak (S : Finset C) (he : Exact T row reports K f supports S) :
    WeakExists T row reports K f S := by
  obtain ⟨_,g,hg,_⟩ := he
  exact fun j => ⟨g j,hg j⟩

theorem stable_to_exact [Fintype W] [Fintype X] (S : Finset C)
    (hc : Covered T row reports K S) (hw : WeakExists T row reports K f S)
    (hs : Stable T row reports K f supports S) :
    Exact T row reports K f supports S := by
  let g := fun j => (realize_all T row reports K f S j (hw j)).choose
  have hspec j := (realize_all T row reports K f S j (hw j)).choose_spec
  refine ⟨hc,g,fun j => (hspec j).1,?_⟩
  intro w x ha hd J hJ
  unfold Agree at hd
  push_neg at hd
  obtain ⟨c,hc,hn⟩ := hd
  obtain ⟨j,hj,hp⟩ := hs c hc w x ha hn J hJ
  exact ⟨j,hj,(hspec j).2 w x ha hp⟩

theorem exact_iff [Fintype W] [Fintype X] (S : Finset C) :
    Exact T row reports K f supports S ↔ Covered T row reports K S ∧
      WeakExists T row reports K f S ∧ Stable T row reports K f supports S :=
  ⟨fun h => ⟨h.1,exact_to_weak T row reports K f supports S h,
    exact_to_stable T row reports K f supports S h⟩,
    fun h => stable_to_exact T row reports K f supports S h.1 h.2.1 h.2.2⟩

def prune (S : Finset C) := S.filter (Force T row reports K f supports S)

theorem prune_subset (S : Finset C) : prune T row reports K f supports S ⊆ S :=
  Finset.filter_subset _ _

theorem prune_mono {S U : Finset C} (h : S ⊆ U) :
    prune T row reports K f supports S ⊆ prune T row reports K f supports U := by
  intro c hc
  obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨h hs,force_mono T row reports K f supports h hf⟩

theorem stable_survives {S U : Finset C} (hs : Stable T row reports K f supports S) (h : S ⊆ U) :
    S ⊆ prune T row reports K f supports U := by
  intro c hc
  exact Finset.mem_filter.mpr ⟨h hc,force_mono T row reports K f supports h (hs c hc)⟩

def greatest (U : Finset C) :=
  U.filter (fun c => ∃ S : Finset C, S ⊆ U ∧ Stable T row reports K f supports S ∧ c ∈ S)

theorem stable_subset_greatest {U S : Finset C} (hs : Stable T row reports K f supports S)
    (h : S ⊆ U) : S ⊆ greatest T row reports K f supports U :=
  fun _ hc => Finset.mem_filter.mpr ⟨h hc,⟨S,h,hs,hc⟩⟩

theorem greatest_stable (U : Finset C) :
    Stable T row reports K f supports (greatest T row reports K f supports U) := by
  intro c hc
  obtain ⟨_,S,h,hs,hc⟩ := Finset.mem_filter.mp hc
  exact force_mono T row reports K f supports (stable_subset_greatest T row reports K f supports hs h) (hs c hc)

theorem greatest_subset (U : Finset C) : greatest T row reports K f supports U ⊆ U :=
  Finset.filter_subset _ _

theorem greatest_keeps_key {U : Finset C} (h : K ⊆ U) :
    K ⊆ greatest T row reports K f supports U :=
  stable_subset_greatest T row reports K f supports (key_stable T row reports K f supports) h

theorem greatest_recognition [Fintype W] [Fintype X] (U : Finset C) (hk : K ⊆ U) :
    (∃ S, K ⊆ S ∧ S ⊆ U ∧ Exact T row reports K f supports S) ↔
      Covered T row reports K (greatest T row reports K f supports U) ∧
      WeakExists T row reports K f (greatest T row reports K f supports U) := by
  constructor
  · rintro ⟨S,_,hs,he⟩
    have hi := stable_subset_greatest T row reports K f supports
      (exact_to_stable T row reports K f supports S he) hs
    exact ⟨covered_mono T row reports K hi he.1,
      weak_exists_mono T row reports K f hi (exact_to_weak T row reports K f supports S he)⟩
  · intro h
    exact ⟨_,greatest_keeps_key T row reports K f supports hk,greatest_subset T row reports K f supports U,
      stable_to_exact T row reports K f supports _ h.1 h.2 (greatest_stable T row reports K f supports U)⟩

theorem rejection_column {S U : Finset C} (hs : Stable T row reports K f supports S) (hi : S ⊆ U)
    {c : C} {w : W} {x : X} (ha : Alt T row reports K U w x) (hd : reports c x ≠ reports c (row w))
    {J : Finset G} (hj : J ∈ supports)
    (hn : ∀ j ∈ J, ¬Pot T row reports K f U j w x) : c ∉ S := by
  intro hc
  obtain ⟨j,hj',hp⟩ := force_mono T row reports K f supports hi (hs c hc) w x ha hd J hj
  exact hn j hj' hp

theorem fixed_prune_iff (S : Finset C) :
    prune T row reports K f supports S = S ↔ Stable T row reports K f supports S := by
  constructor
  · intro h c hc
    exact (Finset.mem_filter.mp (show c ∈ prune T row reports K f supports S from h.symm ▸ hc)).2
  · intro h
    exact Finset.Subset.antisymm (prune_subset T row reports K f supports S)
      (fun c hc => Finset.mem_filter.mpr ⟨hc,h c hc⟩)

theorem descent (U : Finset C) :
    ∃ n : ℕ, n ≤ U.card ∧ (prune T row reports K f supports)^[n] U =
      greatest T row reports K f supports U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : prune T row reports K f supports U = U
    · refine ⟨0,by omega,?_⟩
      simp only [Function.iterate_zero,id_eq]
      exact Finset.Subset.antisymm
        (stable_subset_greatest T row reports K f supports ((fixed_prune_iff T row reports K f supports U).1 h) subset_rfl)
        (greatest_subset T row reports K f supports U)
    · have hp : prune T row reports K f supports U ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨prune_subset T row reports K f supports U,h⟩
      obtain ⟨n,hn,he⟩ := ih _ hp
      have hsame : greatest T row reports K f supports (prune T row reports K f supports U) =
          greatest T row reports K f supports U := by
        apply Finset.Subset.antisymm
        · exact stable_subset_greatest T row reports K f supports (greatest_stable T row reports K f supports _)
            ((greatest_subset T row reports K f supports _).trans (prune_subset T row reports K f supports U))
        · exact stable_subset_greatest T row reports K f supports (greatest_stable T row reports K f supports _)
            (stable_survives T row reports K f supports (greatest_stable T row reports K f supports U)
            (greatest_subset T row reports K f supports U))
      refine ⟨n+1,?_,?_⟩
      · have hc := Finset.card_lt_card hp
        omega
      · rw [Function.iterate_succ_apply,he,hsame]

end

section Grades
open Classical
attribute [local instance] Classical.propDecidable
variable {I : Type*} [Fintype I]

theorem nonnegative_scalar_gap (a b wt : I → ℚ)
    (hbound : ∀ i, a i ≤ b i) (hn : ∀ i, 0 ≤ wt i) :
    (∑ i, wt i*a i) ≤ ∑ i, wt i*b i :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hn i))

theorem strict_scalar_gap (a b wt : I → ℚ)
    (hbound : ∀ i, a i ≤ b i) (hn : ∀ i, 0 ≤ wt i) :
    (∑ i, wt i*a i) < (∑ i, wt i*b i) ↔ ∃ j, 0 < wt j ∧ a j < b j := by
  constructor
  · intro h
    by_contra he
    push_neg at he
    apply (not_lt_of_ge ?_) h
    apply Finset.sum_le_sum
    intro i _
    by_cases hwt : 0 < wt i
    · exact mul_le_mul_of_nonneg_left (he i hwt) (hn i)
    · have hz : wt i = 0 := le_antisymm (not_lt.mp hwt) (hn i)
      simp [hz]
  · rintro ⟨j,hj,hlt⟩
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hn i))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hj⟩

theorem avg_min_iff (m a b : ℚ) (ha : m ≤ a) (hb : m ≤ b) :
    (a+b)/2 = m ↔ a=m ∧ b=m := by
  constructor
  · intro h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    ring

variable {W J Label : Type*}
variable (minimizer : J → W → Prop) (overlap : W → Label) (mixed : W → W → Prop)

def Cooptimal (u v : W) : Prop :=
  u≠v ∧ overlap u=overlap v ∧ mixed u v ∧ ∃ j, minimizer j u ∧ minimizer j v

def ExactPairs (mark : W → Label) : Prop :=
  ∀ j u v, minimizer j u → minimizer j v → overlap u=overlap v →
    mixed u v → mark u=mark v → u=v

theorem labeling_iff (mark : W → Label) :
    ExactPairs minimizer overlap mixed mark ↔
    ∀ u v, Cooptimal minimizer overlap mixed u v → mark u≠mark v := by
  constructor
  · intro h u v hco he
    obtain ⟨hne,hov,hm,j,hu,hv⟩ := hco
    exact hne (h j u v hu hv hov hm he)
  · intro h j u v hu hv hov hm he
    by_contra hne
    exact h u v ⟨hne,hov,hm,j,hu,hv⟩ he

end Grades
end WeightedRecognition
