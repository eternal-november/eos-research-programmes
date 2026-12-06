import Mathlib
open CategoryTheory
namespace EffectiveLaw
universe u v w
structure PS (C : Type u) [Category.{v} C] where
  obj : C → Type w
  act : {x y : C} → (x ⟶ y) → obj y → obj x
  identity : ∀ (x : C) (p : obj x), act (𝟙 x) p = p
  compose : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (p : obj z),
    act (f ≫ g) p = act f (act g p)
variable {C : Type u} [Category.{v} C]
variable (P : PS C)
def Lift {x y : C} (p : P.obj x) (q : P.obj y) (f : y ⟶ x) : Prop :=
  P.act f p = q
def Terminal {x : C} (p : P.obj x) : Prop :=
  ∀ (y : C) (q : P.obj y), ∃! f : y ⟶ x, Lift P p q f
def WeakTerminal {x : C} (p : P.obj x) : Prop :=
  ∀ (y : C) (q : P.obj y), ∃ f : y ⟶ x, Lift P p q f
def CollisionFree {x : C} (p : P.obj x) : Prop :=
  ∀ (y : C) (f g : y ⟶ x), P.act f p = P.act g p → f = g
def Universal {x : C} (p : P.obj x) : Prop :=
  ∀ y : C, Function.Bijective (fun f : y ⟶ x => P.act f p)
theorem terminal_iff_coverage_collision {x : C} (p : P.obj x) :
    Terminal P p ↔ WeakTerminal P p ∧ CollisionFree P p := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro y q
      obtain ⟨f,hf,_⟩ := h y q
      exact ⟨f,hf⟩
    · intro y f g he
      obtain ⟨k,_,hk⟩ := h y (P.act f p)
      exact (hk f rfl).trans (hk g he.symm).symm
  · rintro ⟨hw,hc⟩ y q
    obtain ⟨f,hf⟩ := hw y q
    refine ⟨f,hf,?_⟩
    intro g hg
    exact hc y g f (hg.trans hf.symm)
theorem terminal_iff_universal {x : C} (p : P.obj x) :
    Terminal P p ↔ Universal P p := by
  rw [terminal_iff_coverage_collision]
  constructor
  · rintro ⟨hw,hc⟩ y
    exact ⟨hc y,hw y⟩
  · intro h
    exact ⟨fun y => (h y).2,fun y => (h y).1⟩
def IdemRecord {x : C} (p : P.obj x) (e : x ⟶ x) : Prop :=
  P.act e p = p ∧
  ∀ (y : C) (f g : y ⟶ x), P.act f p = P.act g p → f ≫ e = g ≫ e
theorem idempotent_from_record {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : IdemRecord P p e) : e ≫ e = e := by
  have he := h.2 x e (𝟙 x) (h.1.trans (P.identity x p).symm)
  simpa using he
theorem fixed_lift_from_record {x y : C} {p : P.obj x} {q : P.obj y}
    {e : x ⟶ x} (h : IdemRecord P p e) (f : y ⟶ x)
    (hf : Lift P p q f) : Lift P p q (f ≫ e) ∧ (f ≫ e) ≫ e = f ≫ e := by
  constructor
  · unfold Lift at *
    rw [P.compose,h.1,hf]
  · rw [Category.assoc,idempotent_from_record P h]
def SplitUniversal {x : C} (p : P.obj x) (e : x ⟶ x) : Prop :=
  ∀ y : C, Function.Bijective
    (fun f : {f : y ⟶ x // f ≫ e = f} => P.act f.val p)
theorem split_universal_of_weak_terminal {x : C} {p : P.obj x} {e : x ⟶ x}
    (hw : WeakTerminal P p) (he : IdemRecord P p e) :
    SplitUniversal P p e := by
  intro y
  constructor
  · intro f g h
    apply Subtype.ext
    calc
      f.val = f.val ≫ e := f.property.symm
      _ = g.val ≫ e := he.2 y f.val g.val h
      _ = g.val := g.property
  · intro q
    obtain ⟨f,hf⟩ := hw y q
    exact ⟨⟨f ≫ e,(fixed_lift_from_record P he f hf).2⟩,
      (fixed_lift_from_record P he f hf).1⟩
theorem weak_terminal_of_split_universal {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : SplitUniversal P p e) : WeakTerminal P p := by
  intro y q
  obtain ⟨f,hf⟩ := (h y).2 q
  exact ⟨f.val,hf⟩
theorem idem_record_of_split_universal {x : C} {p : P.obj x} {e : x ⟶ x}
    (h : SplitUniversal P p e) (hi : e ≫ e = e) (hp : P.act e p = p) :
    IdemRecord P p e := by
  refine ⟨hp,?_⟩
  intro y f g hfg
  let f' : {f : y ⟶ x // f ≫ e = f} := ⟨f ≫ e,by rw [Category.assoc,hi]⟩
  let g' : {f : y ⟶ x // f ≫ e = f} := ⟨g ≫ e,by rw [Category.assoc,hi]⟩
  have hfg' : P.act f'.val p = P.act g'.val p := by
    change P.act (f ≫ e) p = P.act (g ≫ e) p
    rw [P.compose,P.compose,hp,hfg]
  exact congrArg Subtype.val ((h y).1 hfg')
theorem terminal_yields_idem_record {x : C} {p : P.obj x}
    (h : Terminal P p) : IdemRecord P p (𝟙 x) := by
  refine ⟨P.identity x p,?_⟩
  intro y f g he
  have hh := (terminal_iff_coverage_collision P p).1 h
  rw [Category.comp_id,Category.comp_id,hh.2 y f g he]

section Chain
variable (W : Nat → Prop)
def Step (m n : Nat) : Prop := ∀ k : Nat, n ≤ k → k < m → W k
theorem step_refl (m : Nat) : Step W m m := by
  intro k hk hn
  omega
theorem step_forward {m n : Nat} (h : m ≤ n) : Step W m n := by
  intro k hk hn
  omega
theorem step_trans {a b c : Nat} (h : Step W a b) (g : Step W b c) :
    Step W a c := by
  intro k hkc hka
  by_cases hb : b ≤ k
  · exact h k hb hka
  · exact g k hkc (by omega)
theorem step_total (m n : Nat) : Step W m n ∨ Step W n m := by
  rcases le_total m n with h|h
  · exact Or.inl (step_forward W h)
  · exact Or.inr (step_forward W h)
def TopAt (n : Nat) : Prop := ∀ m : Nat, Step W m n
def CofinalTail (n : Nat) : Prop := ∀ k : Nat, n ≤ k → W k
theorem top_at_iff_tail (n : Nat) : TopAt W n ↔ CofinalTail W n := by
  constructor
  · intro h k hk
    exact h (k+1) k hk (by omega)
  · intro h m k hk _
    exact h k hk
theorem top_mono {m n : Nat} (h : TopAt W m) (hmn : m ≤ n) : TopAt W n := by
  intro k
  exact step_trans W (h k) (step_forward W hmn)
theorem principal_iff_cofinite :
    (∃ n, TopAt W n) ↔ ∃ n, CofinalTail W n := by
  exact exists_congr (top_at_iff_tail W)
theorem nonprincipal_iff_unbounded_gaps :
    (¬ ∃ n, TopAt W n) ↔ ∀ n, ∃ k, n ≤ k ∧ ¬ W k := by
  rw [principal_iff_cofinite]
  unfold CofinalTail
  push_neg
  rfl
def BoundedCofinal (N : Nat) : Prop := ∀ m, ∃ n, n ≤ N ∧ Step W m n
theorem bounded_cofinal_iff_top (N : Nat) : BoundedCofinal W N ↔ TopAt W N := by
  constructor
  · intro h m
    obtain ⟨n,hn,hstep⟩ := h m
    exact step_trans W hstep (step_forward W hn)
  · intro h m
    exact ⟨N,le_rfl,h m⟩
def ListCofinal (L : List Nat) : Prop := ∀ m, ∃ n ∈ L, Step W m n
theorem list_bound (L : List Nat) : ∃ N : Nat, ∀ n ∈ L, n ≤ N := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨max a N,?_⟩
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl|hn
    · exact le_max_left _ _
    · exact (hN n hn).trans (le_max_right _ _)
theorem finite_cofinal_iff_top :
    (∃ L : List Nat, ListCofinal W L) ↔ ∃ n, TopAt W n := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨N,hN⟩ := list_bound L
    refine ⟨N,(bounded_cofinal_iff_top W N).1 ?_⟩
    intro m
    obtain ⟨n,hn,hs⟩ := hL m
    exact ⟨n,hN n hn,hs⟩
  · rintro ⟨n,hn⟩
    exact ⟨[n],fun m => ⟨n,by simp,hn m⟩⟩
theorem common_upper (m n : Nat) : ∃ p, Step W m p ∧ Step W n p := by
  exact ⟨max m n,step_forward W (le_max_left _ _),step_forward W (le_max_right _ _)⟩
theorem cutoff_excludes_gap {n k : Nat} (h : TopAt W n) (hg : ¬ W k) : k < n := by
  by_contra hn
  exact hg ((top_at_iff_tail W n).1 h k (by omega))
theorem top_if_all_gaps_bounded {n : Nat} (h : ∀ k, ¬ W k → k < n) : TopAt W n := by
  apply (top_at_iff_tail W n).2
  intro k hk
  by_contra hw
  have hh := h k hw
  omega
end Chain

section Block
variable {I : Type u} (W : I → Nat → Prop)
def BlockStep (a b : I × Nat) : Prop := a.1 = b.1 ∧ Step (W a.1) a.2 b.2
def SameBlock (a b : I × Nat) : Prop := a.1 = b.1
theorem block_arrow_same {a b : I × Nat} (h : BlockStep W a b) : SameBlock a b := h.1
theorem same_block_common_upper {a b : I × Nat} (h : SameBlock a b) :
    ∃ c, BlockStep W a c ∧ BlockStep W b c := by
  exact ⟨(a.1,max a.2 b.2),⟨rfl,step_forward _ (le_max_left _ _)⟩,
    ⟨h.symm,step_forward _ (le_max_right _ _)⟩⟩
def BlockTop (a : I × Nat) : Prop :=
  ∀ b : I × Nat, SameBlock a b → BlockStep W b a
theorem block_top_iff (i : I) (n : Nat) :
    BlockTop W (i,n) ↔ TopAt (W i) n := by
  constructor
  · intro h m
    exact (h (i,m) rfl).2
  · intro h b hb
    rcases b with ⟨j,m⟩
    change i = j at hb
    subst j
    exact ⟨rfl,h m⟩
theorem familial_iff_all_cofinite :
    (∀ i : I, ∃ n, BlockTop W (i,n)) ↔ ∀ i : I, ∃ n, CofinalTail (W i) n := by
  constructor <;> intro h i
  · obtain ⟨n,hn⟩ := h i
    exact ⟨n,(top_at_iff_tail _ _).1 ((block_top_iff W i n).1 hn)⟩
  · obtain ⟨n,hn⟩ := h i
    exact ⟨n,(block_top_iff W i n).2 ((top_at_iff_tail _ _).2 hn)⟩
theorem block_components_exact {a b : I × Nat} :
    Relation.EqvGen (BlockStep W) a b ↔ SameBlock a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact h.1
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  · intro h
    obtain ⟨c,hac,hbc⟩ := same_block_common_upper W h
    exact Relation.EqvGen.trans _ _ _ (.rel _ _ hac) (.symm _ _ (.rel _ _ hbc))
end Block

section Marker
variable (m : Nat → Nat)
def StableGap (k : Nat) : Prop := ∃ N, ∀ s, N ≤ s → m s = k
theorem stable_gap_unique {k l : Nat} (hk : StableGap m k) (hl : StableGap m l) : k = l := by
  obtain ⟨N,hN⟩ := hk
  obtain ⟨M,hM⟩ := hl
  exact (hN (max N M) (le_max_left _ _)).symm.trans (hM (max N M) (le_max_right _ _))
theorem stable_gap_iff_eventual_constant :
    (∃ k, StableGap m k) ↔ ∃ N, ∀ s, N ≤ s → m s = m N := by
  constructor
  · rintro ⟨k,N,hN⟩
    exact ⟨N,fun s hs => (hN s hs).trans (hN N le_rfl).symm⟩
  · rintro ⟨N,hN⟩
    exact ⟨m N,N,hN⟩
theorem stable_gap_tail_exists : ∃ n, TopAt (fun k => ¬ StableGap m k) n := by
  by_cases h : ∃ k, StableGap m k
  · obtain ⟨k,hk⟩ := h
    refine ⟨k+1,(top_at_iff_tail _ _).2 ?_⟩
    intro l hl hg
    have he := stable_gap_unique m hg hk
    omega
  · refine ⟨0,(top_at_iff_tail _ _).2 ?_⟩
    intro l _ hg
    exact h ⟨l,hg⟩
theorem stable_gap_bounded_by_any_top {n k : Nat}
    (ht : TopAt (fun k => ¬ StableGap m k) n) (hk : StableGap m k) : k < n := by
  exact cutoff_excludes_gap _ ht (by simpa using hk)
theorem eventual_constancy_detected_below_any_top {n : Nat}
    (ht : TopAt (fun k => ¬ StableGap m k) n) :
    (∃ k, StableGap m k) ↔ ∃ k < n, StableGap m k := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,stable_gap_bounded_by_any_top m ht hk,hk⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩
end Marker

section FiniteSupport
variable (W : Nat → Prop)
def Admissible (S : Finset (Nat × Bool)) : Prop :=
  ∀ k, (k,false) ∈ S → (k,true) ∈ S → W k
theorem singleton_admissible (a : Nat × Bool) : Admissible W {a} := by
  intro k h0 h1
  simp only [Finset.mem_singleton] at h0 h1
  have hh := congrArg Prod.snd (h0.trans h1.symm)
  simp at hh
theorem admissible_downward {S T : Finset (Nat × Bool)} (h : S ⊆ T)
    (hT : Admissible W T) : Admissible W S := by
  intro k h0 h1
  exact hT k (h h0) (h h1)
theorem admissible_union_if_all (h : ∀ k,W k) (S T : Finset (Nat × Bool)) :
    Admissible W (S ∪ T) := by
  intro k _ _
  exact h k
def DirectedAdmissible : Prop :=
  ∀ S T : Finset (Nat × Bool), Admissible W S → Admissible W T →
    ∃ U, Admissible W U ∧ S ⊆ U ∧ T ⊆ U
theorem directed_admissible_iff_all : DirectedAdmissible W ↔ ∀ k,W k := by
  constructor
  · intro h k
    obtain ⟨U,hU,h0,h1⟩ := h {(k,false)} {(k,true)}
      (singleton_admissible W _) (singleton_admissible W _)
    exact hU k (h0 (by simp)) (h1 (by simp))
  · intro h S T _ _
    exact ⟨S ∪ T,admissible_union_if_all W h S T,
      Finset.subset_union_left,Finset.subset_union_right⟩
theorem missing_bit_pair_obstruction {k : Nat} (hk : ¬ W k) :
    ¬ ∃ U : Finset (Nat × Bool), Admissible W U ∧ (k,false) ∈ U ∧ (k,true) ∈ U := by
  rintro ⟨U,hU,h0,h1⟩
  exact hk (hU k h0 h1)
theorem finite_union_generated (F : List (Finset (Nat × Bool))) (h : ∀ k,W k) :
    ∃ U : Finset (Nat × Bool), Admissible W U ∧ ∀ S ∈ F, S ⊆ U := by
  induction F with
  | nil =>
    exact ⟨∅,fun k _ _ => h k,by simp⟩
  | cons S F ih =>
    obtain ⟨U,hU,hF⟩ := ih
    refine ⟨S∪U,admissible_union_if_all W h S U,?_⟩
    intro T hT
    simp only [List.mem_cons] at hT
    rcases hT with rfl|hT
    · exact Finset.subset_union_left
    · exact (hF T hT).trans Finset.subset_union_right
end FiniteSupport

section Selection
variable {A : Type u} (R : A → A → Prop)
def Connected (a b : A) : Prop := Relation.EqvGen R a b
def WeakLocal (a : A) : Prop := ∀ b, Connected R b a → R b a
def StableSelector (s : A → A) : Prop :=
  (∀ a, Connected R a (s a)) ∧
  (∀ a, WeakLocal R (s a)) ∧
  (∀ a b, Connected R a b → s a = s b)
theorem stable_selector_kernel {s : A → A} (hs : StableSelector R s) (a b : A) :
    s a = s b ↔ Connected R a b := by
  constructor
  · intro h
    have hb := hs.1 b
    rw [← h] at hb
    exact Relation.EqvGen.trans _ _ _ (hs.1 a) (.symm _ _ hb)
  · exact hs.2.2 a b
theorem stable_selector_idempotent {s : A → A} (hs : StableSelector R s) (a : A) :
    s (s a) = s a := by
  exact (hs.2.2 a (s a) (hs.1 a)).symm
theorem stable_selector_covers {s : A → A} (hs : StableSelector R s) (a : A) :
    R a (s a) := by
  exact hs.2.1 a a (hs.1 a)
theorem finite_generators_cover_components {L : List A}
    (h : ∀ a, ∃ b ∈ L, R a b) :
    ∀ a, ∃ b ∈ L, Connected R a b := by
  intro a
  obtain ⟨b,hb,hr⟩ := h a
  exact ⟨b,hb,.rel _ _ hr⟩
theorem component_constant_on_generators {L : List A} {f : A → Nat}
    (hL : ∀ a, ∃ b ∈ L, R a b) (h : ∀ a b, R a b → f a = f b) :
    ∀ a, f a ∈ L.map f := by
  intro a
  obtain ⟨b,hb,hr⟩ := hL a
  exact List.mem_map.mpr ⟨b,hb,(h a b hr).symm⟩
end Selection

section Diamond
def DLE (a b : Bool × Bool) : Prop := (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
def DRecord (h : Prop) (a : Bool × Bool) : Prop :=
  a ≠ (true,true) ∨ h
theorem diamond_downward {h : Prop} {a b : Bool × Bool} (hab : DLE a b)
    (hb : DRecord h b) : DRecord h a := by
  rcases hb with hb|hh
  · left
    intro ha
    subst a
    exact hb (Prod.ext (hab.1 rfl) (hab.2 rfl))
  · exact Or.inr hh
theorem diamond_bottom_connected {h : Prop} (a : Bool × Bool) :
    DRecord h (false,false) ∧ DLE (false,false) a := by
  simp [DRecord,DLE]
theorem diamond_principal_iff_present (h : Prop) :
    (∃ a, DRecord h a ∧ ∀ b, DRecord h b → DLE b a) ↔ h := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h1 := he (true,false) (Or.inl (by decide))
    have h2 := he (false,true) (Or.inl (by decide))
    have hh : a = (true,true) := Prod.ext (h1.1 rfl) (h2.2 rfl)
    subst a
    simpa [DRecord] using ha
  · intro hh
    refine ⟨(true,true),Or.inr hh,?_⟩
    intro b _
    exact ⟨fun _ => rfl,fun _ => rfl⟩
end Diamond

section UnionMonoid
theorem union_pair_equalizer (A B : Finset Nat) :
    ∃ E : Finset Nat, A ∪ E = B ∪ E := by
  exact ⟨A ∪ B,by ext n; simp only [Finset.mem_union]; tauto⟩
theorem union_no_global_equalizer :
    ¬ ∃ E : Finset Nat, ∀ A B : Finset Nat, A ∪ E = B ∪ E := by
  rintro ⟨E,hE⟩
  let n := E.sup id + 1
  have hn : n ∉ E := by
    intro hn'
    have hh : n ≤ E.sup id := Finset.le_sup (f := id) hn'
    dsimp [n] at hh
    omega
  have he := hE {n} ∅
  have hm : n ∈ ({n} : Finset Nat) ∪ E := by simp
  rw [he] at hm
  exact hn (by simpa using hm)
end UnionMonoid
end EffectiveLaw
