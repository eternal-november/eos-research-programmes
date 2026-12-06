import Mathlib

namespace CutLocality
open Classical
noncomputable section
universe u v w
variable {I : Type u}

-- The two sides have independent native witness spaces over the same original boundary.
def BaseMin (m : I → ℚ) (i : I) := ∀ j, m i ≤ m j
def Low {X : Type v} (v : X → ℚ) (x : X) := ∀ y, v x ≤ v y

section Assembly
variable {L : I → Type v} {R : I → Type w}
variable (l : ∀ i, L i → ℚ) (r : ∀ i, R i → ℚ)
variable (a b : I → ℚ)
def Total (z : (i : I) × L i × R i) : ℚ := l z.1 z.2.1 + r z.1 z.2.2

theorem full_min_iff
    (hl : ∀ i x, a i ≤ l i x) (hr : ∀ i y, b i ≤ r i y)
    (al : ∀ i, ∃ x, l i x = a i) (ar : ∀ i, ∃ y, r i y = b i)
    (z : (i : I) × L i × R i) :
    Low (Total l r) z ↔ l z.1 z.2.1 = a z.1 ∧ r z.1 z.2.2 = b z.1 ∧
      BaseMin (fun i => a i + b i) z.1 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := al z.1
    obtain ⟨y,hy⟩ := ar z.1
    have h0 := h ⟨z.1,x,y⟩
    change l z.1 z.2.1 + r z.1 z.2.2 ≤ l z.1 x + r z.1 y at h0
    rw [hx,hy] at h0
    have h1 := hl z.1 z.2.1
    have h2 := hr z.1 z.2.2
    refine ⟨by linarith, by linarith, ?_⟩
    intro j
    obtain ⟨xx,hxx⟩ := al j
    obtain ⟨yy,hyy⟩ := ar j
    have hj := h ⟨j,xx,yy⟩
    change l z.1 z.2.1 + r z.1 z.2.2 ≤ l j xx + r j yy at hj
    rw [hxx,hyy] at hj
    dsimp
    linarith
  · rintro ⟨hx,hy,hmin⟩ y
    change l z.1 z.2.1 + r z.1 z.2.2 ≤ l y.1 y.2.1 + r y.1 y.2.2
    rw [hx,hy]
    exact (hmin y.1).trans (add_le_add (hl _ _) (hr _ _))
end Assembly

-- A boundary grade with all admissible prices, including comparisons on a two-element menu.
def Beats (r : I → ℚ) (i j : I) (p : ℚ) := r i ≤ r j + p

theorem price_probe_ext (r s : I → ℚ) :
    (∀ i j p, Beats r i j p ↔ Beats s i j p) ↔
    (∀ i j, r i - r j = s i - s j) := by
  constructor
  · intro h i j
    have h1 := (h i j (r i-r j)).mp (by unfold Beats; linarith)
    have h2 := (h i j (s i-s j)).mpr (by unfold Beats; linarith)
    unfold Beats at h1 h2
    linarith
  · intro h i j p
    unfold Beats
    have := h i j
    constructor <;> intro <;> linarith

theorem difference_to_shift (r s : I → ℚ) (o : I)
    (h : ∀ i j, r i - r j = s i - s j) :
    ∀ i, s i = r i + (s o-r o) := by
  intro i; have := h i o; linarith

theorem fixed_edit_winner (r c δ : I → ℚ) (a : I) :
    BaseMin (fun i => r i + (c i + δ i)) a ↔
    ∀ j, δ a - δ j ≤ (r j+c j) - (r a+c a) := by
  unfold BaseMin
  constructor <;> intro h j <;> have := h j <;> dsimp at * <;> linarith

-- Profiles consistent with the upper bounds of a directed archive.
def Fits (d : I → I → ℚ) (r : I → ℚ) := ∀ i j, r j - r i ≤ d i j
structure Closed (d : I → I → ℚ) : Prop where
  diag : ∀ i, d i i = 0
  tri : ∀ i j k, d i k ≤ d i j + d j k

theorem representer (d : I → I → ℚ) (h : Closed d) (o : I) :
    Fits d (d o) := by
  intro i j; have := h.tri o i j; linarith

theorem exact_bound (d : I → I → ℚ) (h : Closed d) (i j : I) (k : ℚ) :
    (∀ r, Fits d r → r j-r i ≤ k) ↔ d i j ≤ k := by
  constructor
  · intro H
    have h0 := H (d i) (representer d h i)
    rwa [h.diag i, sub_zero] at h0
  · intro H r hr; exact (hr i j).trans H

theorem exact_strict (d : I → I → ℚ) (h : Closed d) (i j : I) (k : ℚ) :
    (∀ r, Fits d r → r j-r i < k) ↔ d i j < k := by
  constructor
  · intro H
    have h0 := H (d i) (representer d h i)
    rwa [h.diag i, sub_zero] at h0
  · intro H r hr; exact lt_of_le_of_lt (hr i j) H

theorem robust_winner (d : I → I → ℚ) (h : Closed d) (c : I → ℚ) (a : I) :
    (∀ r, Fits d r → BaseMin (fun i => r i+c i) a) ↔
    ∀ j, d j a ≤ c j-c a := by
  constructor
  · intro H j
    apply (exact_bound d h j a _).mp
    intro r hr
    have H0 := H r hr j
    dsimp at H0
    linarith
  · intro H r hr j
    have := hr j a
    have := H j
    dsimp; linarith

-- Exact preservation of all optimal boundary identities, not just one selection.
def SameFace (c : I → ℚ) (a : I) (S : Set I) :=
  (∀ j ∈ S, c j = c a) ∧ ∀ j ∉ S, c a < c j

theorem face_to_argmin (c : I → ℚ) (a : I) (S : Set I) (ha : a ∈ S) :
    SameFace c a S ↔ ∀ j, BaseMin c j ↔ j ∈ S := by
  constructor
  · rintro ⟨hin,hout⟩ j
    constructor
    · intro h; by_contra hn; exact (not_lt_of_ge (h a)) (hout j hn)
    · intro hj k; rw [hin j hj]
      by_cases hk : k ∈ S
      · rw [hin k hk]
      · exact (hout k hk).le
  · intro h
    have h0 := (h a).mpr ha
    refine ⟨fun j hj => le_antisymm ((h j).mpr hj a) (h0 j),?_⟩
    intro j hj
    refine lt_of_le_of_ne (h0 j) ?_
    intro eq
    apply hj; apply (h j).mp; intro k; rw [← eq]; exact h0 k

theorem robust_face (d : I → I → ℚ) (h : Closed d) (c : I → ℚ) (a : I) (S : Set I) :
    (∀ r, Fits d r → SameFace (fun i => r i+c i) a S) ↔
    (∀ j ∈ S, d j a ≤ c j-c a ∧ d a j ≤ c a-c j) ∧
       ∀ j ∉ S, d j a < c j-c a := by
  constructor
  · intro H
    constructor
    · intro j hj
      constructor
      · apply (exact_bound d h j a _).mp
        intro r hr
        have := (H r hr).1 j hj
        dsimp at this; linarith
      · apply (exact_bound d h a j _).mp
        intro r hr
        have := (H r hr).1 j hj
        dsimp at this; linarith
    · intro j hj
      apply (exact_strict d h j a _).mp
      intro r hr
      have := (H r hr).2 j hj
      dsimp at this; linarith
  · rintro ⟨hin,hout⟩ r hr
    constructor
    · intro j hj
      have h1 := hr j a; have h2 := hr a j
      obtain ⟨u,v⟩ := hin j hj
      dsimp; linarith
    · intro j hj
      have h1 := hr j a; have h2 := hout j hj
      dsimp; linarith

-- Grade-specific minimality for the archive itself, and realization via native repairs.
theorem archive_separated (d e : I → I → ℚ) (hd : Closed d) (he : Closed e)
    (reports : ∀ i j k, (∀ r, Fits d r → r j - r i ≤ k) ↔
                         (∀ r, Fits e r → r j - r i ≤ k)) : d = e := by
  funext i j
  apply le_antisymm
  · apply (exact_bound d hd i j _).mp
    apply (reports i j _).mpr
    exact (exact_bound e he i j _).mpr le_rfl
  · apply (exact_bound e he i j _).mp
    apply (reports i j _).mp
    exact (exact_bound d hd i j _).mpr le_rfl

theorem repairs_give_bound {X Y : Type*} (f : X → Y) (cx : X → ℚ) (cy : Y → ℚ)
    (mx my w : ℚ) (hx : ∃ x, cx x = mx) (hy : ∀ y, my ≤ cy y)
    (hf : ∀ x, cy (f x) ≤ cx x + w) : my - mx ≤ w := by
  obtain ⟨x,hx⟩ := hx
  have h1 := hy (f x); have h2 := hf x
  rw [hx] at h2; linarith

-- An actual path checker: every raw chain transports a sound bound.
inductive Chain (e : I → I → ℚ → Prop) : I → I → ℚ → Prop where
  | nil (i : I) : Chain e i i 0
  | snoc {i j k u v} : Chain e i j u → e j k v → Chain e i k (u+v)

theorem chain_sound {e : I → I → ℚ → Prop} {r : I → ℚ}
    (hr : ∀ i j w, e i j w → r j-r i ≤ w) {i j u} (c : Chain e i j u) :
    r j-r i ≤ u := by
  induction c with
  | nil => simp
  | snoc old en ih => have h := hr _ _ _ en; linarith

theorem raw_fits_iff {e : I → I → ℚ → Prop} (d : I → I → ℚ)
    (att : ∀ i j, Chain e i j (d i j))
    (edge : ∀ i j w, e i j w → d i j ≤ w) (r : I → ℚ) :
    (∀ i j w, e i j w → r j-r i ≤ w) ↔ Fits d r := by
  constructor
  · intro H i j; exact chain_sound H (att i j)
  · intro H i j w hw; exact (H i j).trans (edge i j w hw)

-- A cached leaf proof is a literal object whose checker requires all of its named facts.
def ValidUnder {F : Type*} (A : F → Prop) (deps : Set F) := ∀ f ∈ deps, A f

theorem fixed_proof_reuse_iff {F : Type*} (A B : F → Prop) (deps : Set F)
    (old : ValidUnder A deps) :
    ValidUnder B deps ↔ ∀ f ∈ deps, ¬ (A f ∧ ¬ B f) := by
  classical
  constructor
  · intro hb f hf h; exact h.2 (hb f hf)
  · intro h f hf; by_contra hn; exact h f hf ⟨old f hf,hn⟩

theorem unchanged_side {F : Type*} (A B : F → Prop) (deps : Set F)
    (old : ValidUnder A deps) (same : ∀ f ∈ deps, A f ↔ B f) :
    ValidUnder B deps := fun f hf => (same f hf).mp (old f hf)


section ReadBounds
open scoped BigOperators
variable {I X : Type*} [Fintype I] [DecidableEq I]
def sg (v : Bool) : ℚ := if v then -1 else 1
def chr (bits : X → I → Bool) (s : Finset I) (x : X) : ℚ :=
  ∏ i ∈ s, sg (bits x i)
abbrev Allowed (k : ℕ) := {s : Finset I // s.card ≤ k}
def Lev (bits : X → I → Bool) (k : ℕ) : Submodule ℚ (X → ℚ) :=
  Submodule.span ℚ (Set.range (fun s : Allowed (I:=I) k => chr bits s.1))

theorem mem_lev (bits : X → I → Bool) (s : Finset I) (k : ℕ) (hs : s.card ≤ k) :
    chr bits s ∈ Lev bits k :=
  Submodule.subset_span ⟨⟨s,hs⟩,rfl⟩

theorem level_mono (bits : X → I → Bool) {k l : ℕ} (h : k ≤ l) :
    Lev bits k ≤ Lev bits l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact mem_lev _ _ _ (s.2.trans h)

def flipS (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s
theorem flip_bound (i : I) (s : Finset I) : (flipS i s).card ≤ s.card+1 := by
  unfold flipS; split
  · have := Finset.card_le_card (Finset.erase_subset i s); omega
  · apply Finset.card_insert_le

theorem sg_square (v : Bool) : sg v * sg v = 1 := by cases v <;> norm_num [sg]
theorem chr_toggle (bits : X → I → Bool) (i : I) (s : Finset I) (x : X) :
    sg (bits x i) * chr bits s x = chr bits (flipS i s) x := by
  by_cases h : i ∈ s
  · simp only [flipS,if_pos h,chr]
    rw [← Finset.prod_erase_mul s _ h]
    calc
      _ = (∏ j ∈ s.erase i, sg (bits x j)) * (sg (bits x i) * sg (bits x i)) := by ring
      _ = _ := by rw [sg_square,mul_one]
  · simp [flipS,h,chr,Finset.prod_insert]

theorem shift_level (bits : X → I → Bool) (k : ℕ) (i : I) (f : X → ℚ)
    (hf : f ∈ Lev bits k) :
    (fun x => sg (bits x i) * f x) ∈ Lev bits (k+1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s,rfl⟩ := hg
    have hw : (fun x => sg (bits x i) * chr bits s.1 x) = chr bits (flipS i s.1) := by
      funext x; exact chr_toggle bits i s.1 x
    rw [hw]
    exact mem_lev _ _ _ ((flip_bound i s.1).trans (Nat.add_le_add_right s.2 1))
  | zero =>
    change (fun x => sg (bits x i) * 0) ∈ _
    simp only [mul_zero]; exact (Lev bits (k+1)).zero_mem
  | add a b _ _ ha hb =>
    simpa [mul_add] using (Lev bits (k+1)).add_mem ha hb
  | smul a b _ hb =>
    simpa [mul_left_comm] using (Lev bits (k+1)).smul_mem a hb

inductive QTree (I : Type*) where
  | leaf (value : ℚ)
  | ask (i : I) (no yes : QTree I)
def QTree.depth : QTree I → ℕ
  | .leaf _ => 0
  | .ask _ p q => max p.depth q.depth + 1
def QTree.run (bits : I → Bool) : QTree I → ℚ
  | .leaf a => a
  | .ask i p q => if bits i then q.run bits else p.run bits

theorem tree_degree (bits : X → I → Bool) (tr : QTree I) :
    (fun x => tr.run (bits x)) ∈ Lev bits tr.depth := by
  induction tr with
  | leaf v =>
    have h1 := mem_lev bits (∅ : Finset I) 0 (by simp)
    have he : (fun _ : X => v) = v • chr bits (∅ : Finset I) := by
      funext x; simp [chr]
    rw [show (fun x => (QTree.leaf v).run (bits x)) = (fun _ => v) by rfl,he]
    exact (Lev bits 0).smul_mem v h1
  | ask i p q hp hq =>
    let k := max p.depth q.depth
    have hp' : (fun x => p.run (bits x)) ∈ Lev bits k :=
      level_mono bits (Nat.le_max_left _ _) hp
    have hq' : (fun x => q.run (bits x)) ∈ Lev bits k :=
      level_mono bits (Nat.le_max_right _ _) hq
    have h1 := level_mono bits (Nat.le_succ k) ((Lev bits k).add_mem hp' hq')
    have h2 := shift_level bits k i _ ((Lev bits k).sub_mem hp' hq')
    have h3 := (Lev bits (k+1)).smul_mem (1/2:ℚ) ((Lev bits (k+1)).add_mem h1 h2)
    apply (show (fun x => (QTree.ask i p q).run (bits x)) =
        (1/2:ℚ) • (((fun x => p.run (bits x)) + (fun x => q.run (bits x))) +
          (fun x => sg (bits x i) * (((fun x => p.run (bits x)) - (fun x => q.run (bits x))) x))) from ?_) ▸ h3
    funext x; cases h : bits x i <;> simp [QTree.run,h,sg] <;> ring

theorem product_kernel (bits : X → I → Bool) (x y : X) :
    (∑ s : Finset I, chr bits s x * chr bits s y) =
    ∏ i : I, (1 + sg (bits x i) * sg (bits y i)) := by
  rw [Finset.prod_one_add]
  simp [chr,Finset.prod_mul_distrib]

theorem kernel_delta (bits : X → I → Bool) (inj : Function.Injective bits) (x y : X) :
    (∑ s : Finset I, chr bits s x * chr bits s y) =
    if x = y then (2:ℚ)^(Fintype.card I) else 0 := by
  rw [product_kernel]
  by_cases h : x=y
  · subst y; norm_num [sg_square]
  · rw [if_neg h]
    have ne : ¬ ∀ i, bits x i = bits y i := fun all => h (inj (funext all))
    obtain ⟨i,hi⟩ := not_forall.mp ne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : bits x i <;> cases hy : bits y i <;> simp_all [sg]

theorem all_chr_span [Fintype X] [DecidableEq X]
    (bits : X → I → Bool) (inj : Function.Injective bits) (U : Submodule ℚ (X → ℚ))
    (hU : ∀ s, chr bits s ∈ U) : U = ⊤ := by
  have delta (y : X) : (Pi.single y (1:ℚ) : X → ℚ) ∈ U := by
    have hs : (∑ s : Finset I, (chr bits s y) • chr bits s) ∈ U :=
      U.sum_mem (fun i _ => U.smul_mem _ (hU i))
    have he : (∑ s : Finset I, (chr bits s y) • chr bits s) =
          ((2:ℚ) ^ Fintype.card I) • (Pi.single y (1:ℚ) : X → ℚ) := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      rw [kernel_delta bits inj y x]
      by_cases e:x=y <;> simp_all [eq_comm]
    rw [he] at hs
    simpa [smul_smul] using U.smul_mem (((2:ℚ)^Fintype.card I)⁻¹) hs
  apply top_unique
  intro f _
  have hf : (∑ y : X, (f y) • (Pi.single y (1:ℚ) : X → ℚ)) ∈ U :=
    U.sum_mem (fun y _ => U.smul_mem _ (delta y))
  convert hf using 1
  ext x
  simp [Finset.sum_apply,Pi.single_apply]

theorem cell_size_bound [Fintype X] [DecidableEq X] (bits : X → I → Bool)
    (inj : Function.Injective bits) (k : ℕ)
    (tree : Finset I → QTree I) (depth : ∀ s, (tree s).depth ≤ k)
    (hit : ∀ s x, (tree s).run (bits x) = chr bits s x) :
    Fintype.card X ≤ Fintype.card (Allowed (I:=I) k) := by
  classical
  have hU : ∀ s, chr bits s ∈ Lev bits k := by
    intro s
    have h := level_mono bits (depth s) (tree_degree bits (tree s))
    simpa only [hit] using h
  have hh := all_chr_span bits inj (Lev bits k) hU
  let g := fun s : Allowed (I:=I) k => chr bits s.1
  have hle := finrank_span_le_card (R:=ℚ) (Set.range g)
  change Module.finrank ℚ (Lev bits k) ≤ _ at hle
  rw [hh] at hle
  simpa [Module.finrank_pi,Set.toFinset_range] using
    (hle.trans (show (Set.range g).toFinset.card ≤ Fintype.card (Allowed (I:=I) k) from by
      rw [Set.toFinset_range]; exact (Finset.card_image_le.trans (by simp))))

theorem volume_formula (k : ℕ) :
    Fintype.card (Allowed (I:=I) k) =
    ∑ j ∈ Finset.range (k+1), (Fintype.card I).choose j := by
  classical
  rw [Fintype.card_subtype]
  let a : Finset (Finset I) := Finset.univ.filter (fun s => s.card ≤ k)
  change a.card = _
  have hr := Finset.sum_fiberwise_of_maps_to (s:=a) (t:=Finset.range (k+1))
    (g:=Finset.card) (fun s hs => (Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr ((Finset.mem_filter.mp hs).2)))) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hr
  have hn : (∑ x ∈ Finset.range (k+1), (a.filter (fun i => i.card=x)).card) = a.card := by exact_mod_cast hr
  rw [← hn]
  apply Finset.sum_congr rfl
  intro j hj
  have eq : (a.filter (fun s => s.card = j)) = Finset.powersetCard j Finset.univ := by
    ext s
    simp only [a,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,
               Finset.subset_univ]
    have hle := Finset.mem_range.mp hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega,h⟩
  rw [eq,Finset.card_powersetCard,Finset.card_univ]

theorem arbitrary_cache_lower {C : Type*} [Fintype C] (cache : (I → Bool) → C)
    (k : ℕ) (tree : C → Finset I → QTree I)
    (depth : ∀ c s, (tree c s).depth ≤ k)
    (exactly : ∀ x s, (tree (cache x) s).run x = chr id s x) :
    2 ^ Fintype.card I ≤ Fintype.card C *
    ∑ j ∈ Finset.range (k+1), (Fintype.card I).choose j := by
  classical
  let S := fun c : C => {x : I → Bool // cache x = c}
  have hcard (c : C) : Fintype.card (S c) ≤ Fintype.card (Allowed (I:=I) k) := by
    apply cell_size_bound (fun x : S c => x.1) Subtype.val_injective k (tree c) (depth c)
    intro s x; have hx := exactly x.1 s; rw [x.2] at hx; exact hx
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hcard c)
  have h2 := Fintype.card_congr (Equiv.sigmaFiberEquiv cache)
  rw [Fintype.card_sigma] at h2
  have h3 : (∑ c : C, Fintype.card (S c)) = 2 ^ Fintype.card I := by
    simpa [S,Fintype.card_fun] using h2
  rw [h3] at h1
  simpa [volume_formula] using h1

def QTree.reads (x : I → Bool) : QTree I → Finset I
  | .leaf _ => ∅
  | .ask i p q => insert i (if x i then q.reads x else p.reads x)

theorem trace_size (x : I → Bool) (tr : QTree I) : (tr.reads x).card ≤ tr.depth := by
  induction tr with
  | leaf => simp [QTree.reads,QTree.depth]
  | ask i p q hp hq =>
    cases hi : x i <;> simp only [QTree.reads,hi,Bool.false_eq_true,if_false,
      if_true,QTree.depth] <;> apply (Finset.card_insert_le _ _).trans <;> omega

theorem trace_determines (x y : I → Bool) (tr : QTree I)
    (same : ∀ i ∈ tr.reads x, x i = y i) : tr.run x = tr.run y := by
  induction tr with
  | leaf => rfl
  | ask i p q hp hq =>
    have s0 := same i (by simp [QTree.reads])
    cases e : x i
    · have e' : y i = false := s0.symm.trans e
      simp [QTree.run,e,e']
      apply hp; intro j hj; apply same; simp [QTree.reads,e,hj]
    · have e' : y i = true := s0.symm.trans e
      simp [QTree.run,e,e']
      apply hq; intro j hj; apply same; simp [QTree.reads,e,hj]

-- A query-dependent optimum, not just the feasibility of a fixed instance.
-- The two costs below are twice the manuscript's undoubled prices.
def distance (s t : Finset I) : ℕ := (s \ t).card + (t \ s).card
theorem distance_zero (s t : Finset I) : distance s t = 0 ↔ s=t := by
  simp only [distance,Nat.add_eq_zero,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => by subst t; simp⟩

def penalty (x : I → Bool) (r : Finset I) : ℕ :=
  if chr id r x = -1 then 2 else 0
def score (x : I → Bool) (q r : Finset I) : ℕ := distance q r + penalty x r

theorem score_zero (x : I → Bool) (q r : Finset I) :
    score x q r = 0 ↔ q=r ∧ chr id r x ≠ -1 := by
  by_cases h : chr id r x = -1 <;> simp [score,penalty,h,distance_zero]

theorem even_zero (x : I → Bool) (q : Finset I) :
    (∃ r, score x q r=0) ↔ chr id q x ≠ -1 := by
  constructor
  · rintro ⟨r,hr⟩; obtain ⟨rfl,h⟩ := (score_zero _ _ _).mp hr; exact h
  · intro h; exact ⟨q,(score_zero _ _ _).mpr ⟨rfl,h⟩⟩

theorem negative_has_bit (x : I → Bool) (q : Finset I) (h : chr id q x = -1) :
    ∃ i ∈ q, x i = true := by
  classical
  by_contra! H
  have hn : ∀ i ∈ q, sg (x i) = 1 := by
    intro i hi; have hn := H i hi; cases hv : x i <;> simp_all [sg]
  have he : chr id q x = 1 := Finset.prod_eq_one hn
  linarith

theorem distance_erase (q : Finset I) (i : I) (hi : i ∈ q) :
    distance q (q.erase i)=1 := by
  have ha : q \ q.erase i = {i} := by ext j; by_cases h:j=i <;> simp_all
  have hb : q.erase i \ q = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset i q)
  simp [distance,ha,hb]

theorem odd_exact (x : I → Bool) (q : Finset I) (h : chr id q x = -1) :
    (∀ r, 1 ≤ score x q r) ∧ (∃ r, score x q r = 1) := by
  constructor
  · intro r
    by_contra! H
    have he : score x q r = 0 := by omega
    exact ((even_zero x q).mp ⟨r,he⟩) h
  · obtain ⟨i,hi,ht⟩ := negative_has_bit x q h
    refine ⟨q.erase i,?_⟩
    have hm := chr_toggle id i q x
    rw [show flipS i q = q.erase i by simp [flipS,hi],h] at hm
    norm_num [score,distance_erase q i hi,penalty,←hm,sg,ht]

def QTree.mapLeaves (f : ℚ → ℚ) : QTree I → QTree I
  | .leaf a => .leaf (f a)
  | .ask i p q => .ask i (p.mapLeaves f) (q.mapLeaves f)

theorem mapped_depth (f : ℚ → ℚ) (tr : QTree I) : (tr.mapLeaves f).depth = tr.depth := by
  induction tr <;> simp_all [QTree.mapLeaves,QTree.depth]

theorem mapped_run (f : ℚ → ℚ) (tr : QTree I) (x : I → Bool) :
    (tr.mapLeaves f).run x = f (tr.run x) := by
  induction tr with
  | leaf => rfl
  | ask i p q hp hq => cases e : x i <;> simp [QTree.mapLeaves,QTree.run,e,hp,hq]

theorem character_sign (bits : X → I → Bool) (q : Finset I) (x : X) :
    chr bits q x = 1 ∨ chr bits q x = -1 := by
  classical
  induction q using Finset.induction_on with
  | empty => simp [chr]
  | insert i q hi ih =>
    rw [show chr bits (insert i q) x = sg (bits x i) * chr bits q x by simp [chr,hi]]
    cases e : bits x i <;> rcases ih with hm|hm <;> simp [sg,hm]

def best (x : I → Bool) (q : Finset I) : ℕ := if chr id q x = -1 then 1 else 0

def AttainsBest (x : I → Bool) (q : Finset I) : Prop :=
  (∀ r, best x q ≤ score x q r) ∧ ∃ r, score x q r = best x q

theorem genuine_optimum {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Bool) (q : Finset J) : AttainsBest x q := by
  unfold AttainsBest
  by_cases h : chr id q x = -1
  · simpa [best,h] using odd_exact x q h
  · simpa [best,h] using (even_zero x q).mpr h

theorem optimizer_cache_lower {C : Type*} [Fintype C] (cache : (I → Bool) → C)
    (k : ℕ) (tree : C → Finset I → QTree I)
    (depth : ∀ c s, (tree c s).depth ≤ k)
    (exactly : ∀ x s, (tree (cache x) s).run x = (best x s : ℚ)) :
    2 ^ Fintype.card I ≤ Fintype.card C *
    ∑ j ∈ Finset.range (k+1), (Fintype.card I).choose j := by
  let recode := fun z : ℚ => 1-2*z
  apply arbitrary_cache_lower cache k (fun c s => (tree c s).mapLeaves recode)
  · intro c s; rw [mapped_depth]; exact depth c s
  · intro x s
    rw [mapped_run,exactly]
    rcases character_sign id s x with h|h <;> norm_num [best,recode,h]


theorem distance_flip (q : Finset I) (i : I) : distance q (flipS i q)=1 := by
  by_cases h : i ∈ q
  · simpa [flipS,h] using distance_erase q i h
  · have ha : q \ insert i q = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)
    have hb : insert i q \ q = {i} := by ext j; by_cases he:j=i <;> simp_all
    simp [distance,flipS,h,ha,hb]

theorem opt_flip_reads_bit (x : I → Bool) (q : Finset I) (i : I)
    (hq : chr id q x = -1) :
    score x q (flipS i q) = best x q ↔ x i = true := by
  have hp := chr_toggle id i q x
  cases he : x i <;> norm_num [score,best,hq,penalty,distance_flip,←hp,sg,he]

theorem full_optima_separate (x y : I → Bool) (q : Finset I)
    (hx : chr id q x = -1) (hy : chr id q y = -1)
    (obs : ∀ r, score x q r = best x q ↔ score y q r = best y q) : x=y := by
  funext i
  have h := (opt_flip_reads_bit x q i hx).symm.trans
     ((obs (flipS i q)).trans (opt_flip_reads_bit y q i hy))
  cases he : x i <;> cases he' : y i <;> simp_all

theorem common_single_repair (x : I → Bool) (i : I) (h : x i = true) :
    score x {i} ∅ = best x {i} := by
  have hn : chr id {i} x = -1 := by simp [chr,sg,h]
  simpa [flipS] using (opt_flip_reads_bit x {i} i hn).mpr h


def QTree.answers : QTree I → Finset ℚ
  | .leaf v => {v}
  | .ask _ p q => p.answers ∪ q.answers

theorem run_in_answers (x : I → Bool) (tr : QTree I) : tr.run x ∈ tr.answers := by
  induction tr with
  | leaf => simp [QTree.run,QTree.answers]
  | ask i p q hp hq => cases e:x i <;> simp [QTree.run,QTree.answers,e,hp,hq]

theorem answer_capacity (tr : QTree I) : tr.answers.card ≤ 2 ^ tr.depth := by
  induction tr with
  | leaf => simp [QTree.answers,QTree.depth]
  | ask i p q hp hq =>
    have h1 : 2 ^ p.depth ≤ (2:ℕ) ^ max p.depth q.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_max_left _ _)
    have h2 : 2 ^ q.depth ≤ (2:ℕ) ^ max p.depth q.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right _ _)
    simp only [QTree.answers,QTree.depth,pow_succ]
    have := Finset.card_union_le p.answers q.answers
    omega

theorem full_output_capacity [Fintype X] {C : Type*} [Fintype C]
    (bits : X → I → Bool) (inj : Function.Injective bits) (q : Finset I)
    (odd : ∀ x, chr id q (bits x) = -1)
    (cache : X → C) (tree : C → QTree I) (decode : C → ℚ → Finset I → Prop)
    (t : ℕ) (depth : ∀ c, (tree c).depth ≤ t)
    (correct : ∀ x r, decode (cache x) ((tree (cache x)).run (bits x)) r ↔
      score (bits x) q r = best (bits x) q) :
    Fintype.card X ≤ Fintype.card C * 2^t := by
  classical
  let enc (x : X) : (c : C) × {v // v ∈ (tree c).answers} :=
    ⟨cache x, (tree (cache x)).run (bits x),run_in_answers (bits x) _⟩
  have he : Function.Injective enc := by
    intro x y eq
    have hc : cache x = cache y := congrArg Sigma.fst eq
    have hv : (tree (cache x)).run (bits x) = (tree (cache y)).run (bits y) :=
      congrArg (fun v : (c : C) × {v // v ∈ (tree c).answers} => v.2.1) eq
    apply inj
    apply full_optima_separate _ _ q (odd x) (odd y)
    intro r
    rw [← correct x r, ← correct y r,hv,hc]
  have h1 := Fintype.card_le_of_injective enc he
  rw [Fintype.card_sigma] at h1
  have h2 : ∀ c, Fintype.card {v // v ∈ (tree c).answers} ≤ 2^t := by
    intro c
    change Fintype.card ↥(tree c).answers ≤ 2^t
    rw [Fintype.card_coe]
    exact (answer_capacity (tree c)).trans (Nat.pow_le_pow_right (by norm_num) (depth c))
  exact h1.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun c _ => h2 c))

end ReadBounds


section MarkedLinear
variable {I : Type*}
inductive Row (I : Type*) where
  | localBound | base | named (i : I)
def rhs (m : ℚ) (x : I → Bool) : Row I → ℚ
  | .localBound => m
  | .base => 0
  | .named i => if x i then -1 else 0
def pass (m : ℚ) (x : I → Bool) (t : ℚ) := ∀ i, rhs m x i ≤ t
def unitProof (m : ℚ) (x : I → Bool) (t : ℚ) (i : Row I) :=
  pass m x t ∧ rhs m x i = t

theorem line_region (m : ℚ) (x : I → Bool) (t : ℚ) :
    pass m x t ↔ max m 0 ≤ t := by
  constructor
  · intro h; exact max_le (h .localBound) (h .base)
  · intro h r
    have hm := (le_max_left m 0).trans h
    have hz := (le_max_right m 0).trans h
    cases r with
    | localBound => exact hm
    | base => exact hz
    | named i => cases e:x i <;> simp [rhs,e] <;> linarith

theorem old_only (x : I → Bool) (r : Row I) :
    unitProof 1 x 1 r ↔ r = .localBound := by
  have hf : pass 1 x 1 := (line_region _ _ _).mpr (by norm_num)
  cases r with
  | localBound => simp [unitProof,hf,rhs]
  | base => norm_num [unitProof,hf,rhs]; intro e; cases e
  | named i => cases e:x i <;> norm_num [unitProof,hf,rhs,e] <;> intro hh <;> cases hh

theorem new_base (x : I → Bool) : unitProof (-2) x 0 .base := by
  exact ⟨(line_region _ _ _).mpr (by norm_num),rfl⟩

theorem new_named (x : I → Bool) (i : I) :
    unitProof (-2) x 0 (.named i) ↔ x i = false := by
  have hf : pass (-2) x 0 := (line_region _ _ _).mpr (by norm_num)
  cases e:x i <;> norm_num [unitProof,hf,rhs,e]

theorem proofset_separates (x y : I → Bool)
    (he : ∀ r, unitProof (-2) x 0 r ↔ unitProof (-2) y 0 r) : x=y := by
  funext i
  have h := (new_named x i).symm.trans ((he (.named i)).trans (new_named y i))
  cases e:x i <;> cases e':y i <;> simp_all
end MarkedLinear

end
end CutLocality
