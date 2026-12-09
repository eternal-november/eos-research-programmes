import Mathlib
set_option maxHeartbeats 0

namespace IntegratedRecognition

section Grades
variable {A L : Type*} [CompleteLattice L]
variable (w : A → L)
def Agg (S : Set A) : L := ⨆ a : S, w a.val
def Cap (h : L) : Set A := {a | w a ≤ h}

theorem member_le_agg {S : Set A} {a : A} (ha : a ∈ S) : w a ≤ Agg w S :=
  le_iSup_of_le ⟨a,ha⟩ le_rfl

theorem agg_le_iff (S : Set A) (h : L) : Agg w S ≤ h ↔ S ⊆ Cap w h := by
  constructor
  · intro hS a ha
    exact (member_le_agg w ha).trans hS
  · intro hS
    apply iSup_le
    intro a
    exact hS a.property

theorem agg_mono : Monotone (Agg w) := by
  intro S T hST
  apply (agg_le_iff w S _).mpr
  intro a ha
  exact member_le_agg w (hST ha)

theorem cap_mono : Monotone (Cap w) := by
  intro a b hab f hf
  exact hf.trans hab

theorem cap_agg_contains (S : Set A) : S ⊆ Cap w (Agg w S) :=
  (agg_le_iff w S _).mp le_rfl

theorem agg_cap_le (h : L) : Agg w (Cap w h) ≤ h :=
  (agg_le_iff w _ _).mpr Set.Subset.rfl

def Material (h : L) : L := Agg w (Cap w h)

theorem material_mono : Monotone (Material w) :=
  (agg_mono w).comp (cap_mono w)

theorem material_reductive (h : L) : Material w h ≤ h := agg_cap_le w h

theorem material_fixes_agg (S : Set A) : Material w (Agg w S) = Agg w S := by
  apply le_antisymm (material_reductive w _)
  exact agg_mono w (cap_agg_contains w S)

theorem material_idem (h : L) : Material w (Material w h) = Material w h :=
  material_fixes_agg w (Cap w h)

theorem cap_material_same (h : L) : Cap w (Material w h) = Cap w h := by
  apply Set.Subset.antisymm
  · exact cap_mono w (material_reductive w h)
  · exact cap_agg_contains w (Cap w h)

theorem material_greatest {S : Set A} {h : L} (hs : Agg w S ≤ h) :
    Agg w S ≤ Material w h :=
  agg_mono w ((agg_le_iff w _ _).mp hs)

theorem material_exact_iff (h : L) : (∃ S : Set A, Agg w S = h) ↔ Material w h = h := by
  constructor
  · rintro ⟨S,rfl⟩
    exact material_fixes_agg w S
  · intro hEq
    exact ⟨Cap w h,hEq⟩

structure Closer (B : Type*) [PartialOrder B] where
  cl : B → B
  mono : Monotone cl
  le_cl : ∀ x, x ≤ cl x
  idem : ∀ x, cl (cl x) = cl x

def Closed {B : Type*} [PartialOrder B] (c : Closer B) (x : B) : Prop := c.cl x = x

theorem least_closed {B : Type*} [PartialOrder B] (c : Closer B) {x y : B}
    (hy : Closed c y) (hxy : x ≤ y) : c.cl x ≤ y := by
  simpa [Closed] using ((c.mono hxy).trans_eq hy)

variable (O : Closer (Set A)) (Q : Closer L)

theorem closed_agg_derivation
    (hA : ∀ S, Closed O S → Closed Q (Agg w S))
    (hB : ∀ h, Closed Q h → Closed O (Cap w h)) (S : Set A) :
    Agg w (O.cl S) = Q.cl (Agg w S) := by
  apply le_antisymm
  · have qc : Closed Q (Q.cl (Agg w S)) := Q.idem _
    have capc := hB _ qc
    have hs : S ⊆ Cap w (Q.cl (Agg w S)) :=
      (cap_agg_contains w S).trans (cap_mono w (Q.le_cl _))
    exact (agg_le_iff w _ _).mpr (least_closed O capc hs)
  · exact least_closed Q (hA _ (O.idem S)) (agg_mono w (O.le_cl S))

theorem cap_closed_iff_agg_invariant
    (hA : ∀ S : Set A, Closed Q (Agg w S))
    (hB : ∀ h, Closed Q h → Closed O (Cap w h)) :
    ∀ S, Agg w (O.cl S) = Agg w S := by
  intro S
  rw [closed_agg_derivation w O Q (fun s _ => hA s) hB,hA S]

theorem cap_closed_from_agg_invariant
    (h : ∀ S, Agg w (O.cl S) = Agg w S) (a : L) : Closed O (Cap w a) := by
  apply Set.Subset.antisymm
  · apply (agg_le_iff w _ _).mp
    rw [h]
    exact agg_cap_le w a
  · exact O.le_cl _

theorem compatible_closure_iff (hA : ∀ S : Set A, Closed Q (Agg w S)) :
    (∀ h, Closed Q h → Closed O (Cap w h)) ↔ ∀ S, Agg w (O.cl S) = Agg w S := by
  constructor
  · exact cap_closed_iff_agg_invariant w O Q hA
  · intro h a _
    exact cap_closed_from_agg_invariant w O h a

theorem material_preserves_closed
    (hA : ∀ S, Closed O S → Closed Q (Agg w S))
    (hB : ∀ h, Closed Q h → Closed O (Cap w h)) {h : L} (hc : Closed Q h) :
    Closed Q (Material w h) :=
  hA _ (hB _ hc)

theorem material_law_witness_iff (hB : ∀ h, Closed Q h → Closed O (Cap w h))
    {h : L} (hc : Closed Q h) :
    (∃ S : Set A, Closed O S ∧ Agg w S = h) ↔ Material w h = h := by
  constructor
  · rintro ⟨S,_,hs⟩
    exact (material_exact_iff w h).mp ⟨S,hs⟩
  · intro he
    exact ⟨Cap w h,hB h hc,he⟩

theorem fixed_grade_greatest {K : Set A} {h : L} (hK : Agg w K = h) :
    K ⊆ Cap w h := by
  rw [←hK]
  exact cap_agg_contains w K

theorem materialized_required
    {P : Set A} {h : L} (hp : Agg w P ≤ h) (he : Material w h = h) :
    P ⊆ Cap w h ∧ Agg w (Cap w h) = h :=
  ⟨(agg_le_iff w _ _).mp hp,he⟩

theorem greatest_bound_grade (P : Set A) (l u : L)
    (hP : Agg w P ≤ u) :
    (∃ S : Set A, P ⊆ S ∧ l ≤ Agg w S ∧ Agg w S ≤ u) ↔
    l ≤ Material w u := by
  constructor
  · rintro ⟨S,_,hl,hu⟩
    exact hl.trans (material_greatest w hu)
  · intro hl
    exact ⟨Cap w u,(agg_le_iff w _ _).mp hP,hl,material_reductive w u⟩

theorem greatest_cap_witness (P : Set A) (l u : L)
    (hP : Agg w P ≤ u) (hl : l ≤ Material w u) :
    (P ⊆ Cap w u ∧ l ≤ Agg w (Cap w u) ∧ Agg w (Cap w u) ≤ u) ∧
      ∀ S : Set A, Agg w S ≤ u → S ⊆ Cap w u :=
  ⟨⟨(agg_le_iff w _ _).mp hP,hl,material_reductive w u⟩,
    fun S h => (agg_le_iff w S _).mp h⟩

end Grades

section Covers
variable {A L : Type*} [CompleteLattice L] (w : A → L)
def BadWeight (h : L) : Set A := {a | ¬ w a ≤ h}
def GradeCover (l : L) (F : Set A) : Prop := l ≤ Agg w F

theorem cover_transport {l : L} {F K : Set A} (hF : GradeCover w l F) (hFK : F ⊆ K) :
    l ≤ Agg w K := hF.trans (agg_mono w hFK)

theorem lower_grade_iff_cover (l : L) (K : Set A) :
    l ≤ Agg w K ↔ ∃ F : Set A, F ⊆ K ∧ GradeCover w l F := by
  constructor
  · intro h
    exact ⟨K,Set.Subset.rfl,h⟩
  · rintro ⟨F,hF,hl⟩
    exact cover_transport w hl hF

theorem cap_iff_avoid_bad (u : L) (K : Set A) :
    Agg w K ≤ u ↔ Disjoint K (BadWeight w u) := by
  rw [agg_le_iff]
  constructor
  · intro h
    exact Set.disjoint_left.mpr (fun a ha hb => hb (h ha))
  · intro h a ha
    by_contra hn
    exact (Set.disjoint_left.mp h ha) hn

theorem cover_and_cap {l u : L} {F K : Set A} (hf : GradeCover w l F)
    (hFK : F ⊆ K) (hbad : Disjoint K (BadWeight w u)) :
    l ≤ Agg w K ∧ Agg w K ≤ u :=
  ⟨cover_transport w hf hFK,(cap_iff_avoid_bad w u K).mpr hbad⟩

theorem exact_grade_from_pins {h : L} {F K : Set A} (hf : GradeCover w h F)
    (hFK : F ⊆ K) (hbad : Disjoint K (BadWeight w h)) :
    Agg w K = h := by
  obtain ⟨hl,hu⟩ := cover_and_cap w hf hFK hbad
  exact le_antisymm hu hl

theorem protected_two_caps (e a b : L) :
    ¬(e ≤ a ∧ e ≤ b) ↔
    (∃ q, a ≤ q ∧ ¬ e ≤ q) ∨ (∃ q, b ≤ q ∧ ¬ e ≤ q) := by
  classical
  constructor
  · intro h
    by_cases ha : e ≤ a
    · exact Or.inr ⟨b,le_rfl,fun hb => h ⟨ha,hb⟩⟩
    · exact Or.inl ⟨a,le_rfl,ha⟩
  · rintro (⟨q,hq,hn⟩ | ⟨q,hq,hn⟩) ⟨ha,hb⟩
    · exact hn (ha.trans hq)
    · exact hn (hb.trans hq)

theorem finite_cover_menu (l : L) (K : Set A)
    (M : Set (Set A)) (hSound : ∀ F ∈ M, GradeCover w l F)
    (hComplete : l ≤ Agg w K → ∃ F ∈ M, F ⊆ K) :
    l ≤ Agg w K ↔ ∃ F ∈ M, F ⊆ K := by
  constructor
  · exact hComplete
  · rintro ⟨F,hF,hFK⟩
    exact cover_transport w (hSound F hF) hFK

theorem escape_all_required_impossible :
    ¬ ∃ S : Set ℕ, S.Nonempty ∧ ∀ n, n ∉ S := by
  rintro ⟨S,⟨n,hn⟩,h⟩
  exact h n hn

theorem escape_finite_exclusions (F : Finset ℕ) :
    ∃ S : Set ℕ, S.Nonempty ∧ ∀ n ∈ F, n ∉ S := by
  let k := F.sup id + 1
  refine ⟨{k},⟨k,Set.mem_singleton k⟩,?_⟩
  intro n hn hns
  have he : n = k := Set.mem_singleton_iff.mp hns
  have hle : n ≤ F.sup id := Finset.le_sup (f := id) hn
  omega

end Covers
section AffineAssociativity
variable {A B C U V W : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable (gL : A →+ U) (fR : B →+ U) (hL : U →+ W) (gfR : C →+ W)
variable (hgL : A →+ W) (fR' : V →+ W) (hL' : B →+ V) (gR : C →+ V)
variable (c_gf : U) (c_hg : V) (c_h_gf c_hg_f : W)

def LeftComposite (a : A) (b : B) (d : C) : W :=
  c_h_gf + hL (c_gf + gL a + fR b) + gfR d

def RightComposite (a : A) (b : B) (d : C) : W :=
  c_hg_f + hgL a + fR' (c_hg + hL' b + gR d)

theorem associative_necessity
    (h : ∀ a b d, LeftComposite gL fR hL gfR c_gf c_h_gf a b d =
      RightComposite hgL fR' hL' gR c_hg c_hg_f a b d) :
    c_h_gf + hL c_gf = c_hg_f + fR' c_hg := by
  simpa [LeftComposite,RightComposite] using h 0 0 0

theorem associative_sufficiency
    (hh₁ : ∀ a, hL (gL a) = hgL a)
    (hh₂ : ∀ b, hL (fR b) = fR' (hL' b))
    (hh₃ : ∀ d, gfR d = fR' (gR d))
    (hc : c_h_gf + hL c_gf = c_hg_f + fR' c_hg)
    (a : A) (b : B) (d : C) :
    LeftComposite gL fR hL gfR c_gf c_h_gf a b d =
      RightComposite hgL fR' hL' gR c_hg c_hg_f a b d := by
  unfold LeftComposite RightComposite
  simp only [map_add,hh₁,hh₂,hh₃]
  calc
    _ = (c_h_gf + hL c_gf) + hgL a + (fR' (hL' b) + fR' (gR d)) := by abel
    _ = (c_hg_f + fR' c_hg) + hgL a + (fR' (hL' b) + fR' (gR d)) := by rw [hc]
    _ = _ := by abel

theorem associative_iff_cocycle
    (hh₁ : ∀ a, hL (gL a) = hgL a)
    (hh₂ : ∀ b, hL (fR b) = fR' (hL' b))
    (hh₃ : ∀ d, gfR d = fR' (gR d)) :
    (∀ a b d, LeftComposite gL fR hL gfR c_gf c_h_gf a b d =
      RightComposite hgL fR' hL' gR c_hg c_hg_f a b d) ↔
    c_h_gf + hL c_gf = c_hg_f + fR' c_hg := by
  constructor
  · exact associative_necessity gL fR hL gfR hgL fR' hL' gR c_gf c_hg c_h_gf c_hg_f
  · exact associative_sufficiency gL fR hL gfR hgL fR' hL' gR c_gf c_hg c_h_gf c_hg_f hh₁ hh₂ hh₃

end AffineAssociativity

section ShiftGrades
variable {A B D Q : Type*} [AddCommGroup D] [PartialOrder Q]
variable (mu : A → B → D) (wF : A → Q) (wG : B → Q) (wC : D → Q)
variable (mul : Q → Q → Q)

def AllowedShift : Set D :=
  {c | ∀ a b, mul (wF a) (wG b) ≤ wC (c + mu a b)}

theorem shift_iff_pair_grade (c : D) :
    c ∈ AllowedShift mu wF wG wC mul ↔
    ∀ a b, mul (wF a) (wG b) ≤ wC (c + mu a b) := Iff.rfl

theorem rejected_shift (c : D) (a : A) (b : B)
    (h : ¬ mul (wF a) (wG b) ≤ wC (c + mu a b)) :
    c ∉ AllowedShift mu wF wG wC mul := fun hc => h (hc a b)

theorem permitted_shift_no_bad_pair (c : D)
    (h : c ∈ AllowedShift mu wF wG wC mul) (a : A) (b : B) :
    mul (wF a) (wG b) ≤ wC (c + mu a b) := h a b

end ShiftGrades

section Factorization
variable {A B D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]
variable (mu : A × B →+ D) (delta : E →+ A × B)
variable (c d : D)

def Solution (x : A × B) : Prop := mu x = d - c

theorem solution_iff_range : (∃ x, Solution mu c d x) ↔ d-c ∈ Set.range mu := Iff.rfl

theorem all_solutions_iff_surjective :
    (∀ d, ∃ x, Solution mu c d x) ↔ Function.Surjective mu := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (y+c)
    exact ⟨x,by simpa [Solution] using hx⟩
  · intro h y
    exact h (y-c)

theorem translation_is_solution (hzero : ∀ e, mu (delta e) = 0)
    {x : A × B} (hx : Solution mu c d x) (e : E) :
    Solution mu c d (x + delta e) := by
  change mu x = d-c at hx
  simp [Solution, map_add, hzero e, hx]

theorem solution_difference_kernel {x y : A × B}
    (hx : Solution mu c d x) (hy : Solution mu c d y) :
    mu (y-x) = 0 := by
  change mu x = d-c at hx
  change mu y = d-c at hy
  simp [map_sub,hx,hy]

theorem kernel_translates_solution {x z : A × B}
    (hx : Solution mu c d x) (hz : mu z = 0) :
    Solution mu c d (x+z) := by
  change mu x = d-c at hx
  simp [Solution,map_add,hx,hz]

def Slide (x y : A × B) : Prop := ∃ e, y=x+delta e

theorem slide_iff_difference_range (x y : A × B) :
    Slide delta x y ↔ y-x ∈ Set.range delta := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    rw [he]
    abel
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    rw [he]
    abel

theorem slide_reflexive (x : A × B) : Slide delta x x :=
  ⟨0,by simp⟩

theorem slide_symmetric {x y : A × B} (h : Slide delta x y) : Slide delta y x := by
  obtain ⟨e,he⟩ := h
  refine ⟨-e,?_⟩
  rw [he,map_neg]
  abel

theorem slide_transitive {x y z : A × B} (h : Slide delta x y) (k : Slide delta y z) :
    Slide delta x z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨e+f,?_⟩
  rw [hf,he,map_add]
  abel

theorem slide_stabilizer (x : A × B) (e : E) :
    x+delta e=x ↔ delta e=0 := by
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_zero x).symm)
  · intro h
    simp [h]

theorem exact_middle_iff_all_orbits (_hzero : ∀ e, mu (delta e) = 0) :
    (∀ z : A × B, mu z = 0 → z ∈ Set.range delta) ↔
    ∀ d x y, Solution mu c d x → Solution mu c d y → Slide delta x y := by
  constructor
  · intro he d x y hx hy
    exact (slide_iff_difference_range delta x y).mpr
      (he _ (solution_difference_kernel mu c d hx hy))
  · intro h z hz
    have h0 : Solution mu c c 0 := by simp [Solution]
    have hz' : Solution mu c c z := by simp [Solution,hz]
    obtain ⟨e,he⟩ := h c 0 z h0 hz'
    exact ⟨e,by simpa using he.symm⟩

theorem image_in_kernel (hzero : ∀ e, mu (delta e) = 0)
    (x : A × B) (hx : x ∈ Set.range delta) : mu x = 0 := by
  obtain ⟨e,rfl⟩ := hx
  exact hzero e

theorem all_fibers_connected_iff (hzero : ∀ e, mu (delta e) = 0) :
    (∀ d, (∃ x, Solution mu c d x) ∧
      ∀ x y, Solution mu c d x → Solution mu c d y → Slide delta x y) ↔
    Function.Surjective mu ∧ (∀ z, mu z = 0 ↔ z ∈ Set.range delta) := by
  constructor
  · intro h
    refine ⟨(all_solutions_iff_surjective mu c).mp (fun d => (h d).1),?_⟩
    intro z
    exact ⟨(exact_middle_iff_all_orbits mu delta c hzero).mpr
       (fun d => (h d).2) z, image_in_kernel mu delta hzero z⟩
  · rintro ⟨hm,he⟩ d
    exact ⟨(all_solutions_iff_surjective mu c).mpr hm d,
      (exact_middle_iff_all_orbits mu delta c hzero).mp (fun z => (he z).mp) d⟩

theorem free_translation_iff_injective :
    (∀ x : A × B, ∀ e : E, x+delta e=x → e=0) ↔ Function.Injective delta := by
  constructor
  · intro h a b hab
    have hz : delta (a-b) = 0 := by simp [map_sub,hab]
    have hh := h 0 (a-b) (by simp [hz])
    exact sub_eq_zero.mp hh
  · intro h x e he
    have hh := (slide_stabilizer delta x e).mp he
    exact h (by simpa using hh)

end Factorization

section WeightedFactor
variable {A B D Q : Type*} [CompleteLattice Q]
variable (comp : A × B → D) (w : A × B → Q) (v : D → Q)

def FiberGrade (d : D) : Q := ⨆ p : {p : A × B // comp p = d}, w p.val

theorem fiber_grade_at_pair (p : A × B) : w p ≤ FiberGrade comp w (comp p) :=
  le_iSup_of_le ⟨p,rfl⟩ le_rfl

theorem fiber_grade_le_actual (h : ∀ p, w p ≤ v (comp p)) (d : D) :
    FiberGrade comp w d ≤ v d := by
  apply iSup_le
  intro p
  simpa [p.property] using h p.val

theorem strict_grade_fiber_exact (h : ∀ p, w p = v (comp p))
    (d : D) (hs : ∃ p, comp p = d) :
    FiberGrade comp w d = v d := by
  apply le_antisymm (fiber_grade_le_actual comp w v (fun p => (h p).le) d)
  obtain ⟨p,hp⟩ := hs
  rw [←hp,←h p]
  exact fiber_grade_at_pair comp w p

theorem aggregate_partitions_by_fiber :
    (⨆ p : A × B, w p) = ⨆ d : D, FiberGrade comp w d := by
  apply le_antisymm
  · apply iSup_le
    intro p
    exact (fiber_grade_at_pair comp w p).trans (le_iSup _ (comp p))
  · apply iSup_le
    intro d
    apply iSup_le
    intro p
    exact le_iSup _ p.val

theorem aggregate_exact_of_fibers (h : ∀ d, FiberGrade comp w d = v d) :
    (⨆ p : A × B, w p) = ⨆ d : D, v d := by
  rw [aggregate_partitions_by_fiber comp w]
  simp only [h]

theorem aggregate_lax (h : ∀ p, w p ≤ v (comp p)) :
    (⨆ p : A × B, w p) ≤ ⨆ d : D, v d := by
  apply iSup_le
  intro p
  exact (h p).trans (le_iSup _ (comp p))

theorem empty_fiber_bottom (d : D) (h : ∀ p, comp p ≠ d) :
    FiberGrade comp w d = ⊥ := by
  apply le_bot_iff.mp
  apply iSup_le
  intro p
  exact False.elim (h p.val p.property)

def BoolComposite (p : Bool × Bool) : Bool := xor p.1 p.2

def BoolGrade (p : Bool × Bool) : Prop := p.1 = false ∧ p.2 = false

theorem xor_composite_surj : Function.Surjective BoolComposite := by
  intro d
  refine ⟨(false,d),?_⟩
  cases d <;> rfl

theorem aggregate_true :
    (⨆ p : Bool × Bool, BoolGrade p) = (⨆ _d : Bool, True) := by
  apply propext
  constructor
  · intro _
    exact le_iSup (fun _ : Bool => True) false trivial
  · intro _
    exact le_iSup BoolGrade (false,false) ⟨rfl,rfl⟩

theorem original_nonzero_grade_lost :
    FiberGrade BoolComposite BoolGrade true = False := by
  apply propext
  constructor
  · intro h
    have he : ∀ p : {p : Bool × Bool // BoolComposite p = true}, ¬ BoolGrade p.val := by
      rintro ⟨⟨a,b⟩,hp⟩ ⟨ha,hb⟩
      simp only at ha hb
      subst a
      subst b
      contradiction
    exact (show FiberGrade BoolComposite BoolGrade true ≤ False from iSup_le he) h
  · exact False.elim

end WeightedFactor

section RelativeZigzag
variable {X Y : Type*} (R : X → X → Prop) (T : Y → Y → Prop) (p : X → Y)

inductive Walk {Z : Type*} (S : Z → Z → Prop) : Z → Z → Prop
  | refl (x) : Walk S x x
  | step {x y} : S x y → Walk S x y
  | symm {x y} : Walk S x y → Walk S y x
  | trans {x y z} : Walk S x y → Walk S y z → Walk S x z

theorem project_walk (h : ∀ a b, R a b → T (p a) (p b))
    {a b : X} (hw : Walk R a b) : Walk T (p a) (p b) := by
  induction hw with
  | refl => exact Walk.refl _
  | step hr => exact Walk.step (h _ _ hr)
  | symm _ ih => exact Walk.symm ih
  | trans _ _ ih₁ ih₂ => exact Walk.trans ih₁ ih₂

theorem lift_walk
    (hf : ∀ a y, T (p a) y → ∃ b, p b=y ∧ Walk R a b)
    (hb : ∀ a y, T y (p a) → ∃ b, p b=y ∧ Walk R a b)
    {s t : Y} (hw : Walk T s t) :
    (∀ a, p a=s → ∃ b, p b=t ∧ Walk R a b) ∧
    (∀ b, p b=t → ∃ a, p a=s ∧ Walk R b a) := by
  induction hw with
  | refl x => exact ⟨fun a ha => ⟨a,ha,Walk.refl a⟩,fun a ha => ⟨a,ha,Walk.refl a⟩⟩
  | @step x y h =>
    constructor
    · intro a ha
      exact hf a y (by rwa [ha])
    · intro a ha
      exact hb a x (by rwa [ha])
  | symm _ ih => exact ⟨ih.2,ih.1⟩
  | trans _ _ ih₁ ih₂ =>
    constructor
    · intro a ha
      obtain ⟨b,hb',hab⟩ := ih₁.1 a ha
      obtain ⟨c,hc,hbc⟩ := ih₂.1 b hb'
      exact ⟨c,hc,Walk.trans hab hbc⟩
    · intro c hc
      obtain ⟨b,hb',hcb⟩ := ih₂.2 c hc
      obtain ⟨a,ha,hba⟩ := ih₁.2 b hb'
      exact ⟨a,ha,Walk.trans hcb hba⟩

theorem source_connected_of_base
    (hf : ∀ a y, T (p a) y → ∃ b, p b=y ∧ Walk R a b)
    (hb : ∀ a y, T y (p a) → ∃ b, p b=y ∧ Walk R a b)
    (hFib : ∀ a b, p a=p b → Walk R a b)
    (hBase : ∀ s t, Walk T s t) (a b : X) : Walk R a b := by
  obtain ⟨c,hc,hac⟩ := (lift_walk R T p hf hb (hBase (p a) (p b))).1 a rfl
  exact Walk.trans hac (hFib c b hc)

theorem base_connected_of_source (hs : Function.Surjective p)
    (hp : ∀ a b, R a b → T (p a) (p b))
    (hr : ∀ a b, Walk R a b) (s t : Y) : Walk T s t := by
  obtain ⟨a,rfl⟩ := hs s
  obtain ⟨b,rfl⟩ := hs t
  exact project_walk R T p hp (hr a b)

end RelativeZigzag

section RelativeClosures
variable {A L : Type*} [CompleteLattice L] (w : A → L)
variable (C O : Closer (Set A)) (Q : Closer L)

theorem relative_closure_compatibility
    (hA : ∀ S, Closed C S → Closed Q (Agg w S))
    (hB : ∀ h, Closed Q h → Closed C (Cap w h)) :
    (∀ h, Closed Q h → Closed O (Cap w h)) ↔
    ∀ S, Closed C S → Agg w (O.cl S) = Agg w S := by
  constructor
  · intro hc S hs
    apply le_antisymm
    · apply (agg_le_iff w _ _).mpr
      exact least_closed O (hc _ (hA S hs)) (cap_agg_contains w S)
    · exact agg_mono w (O.le_cl S)
  · intro hc h hh
    apply Set.Subset.antisymm
    · apply (agg_le_iff w _ _).mp
      rw [hc _ (hB h hh)]
      exact agg_cap_le w h
    · exact O.le_cl _

theorem joint_lower_upper_with_closed_cap
    (hB : ∀ h, Closed Q h → Closed O (Cap w h))
    (P : Set A) (l u : L) (hu : Closed Q u) (hP : Agg w P ≤ u) :
    (∃ S : Set A, Closed O S ∧ P ⊆ S ∧ l ≤ Agg w S ∧ Agg w S ≤ u) ↔
    l ≤ Material w u := by
  constructor
  · rintro ⟨S,_,_,hl,hus⟩
    exact hl.trans (material_greatest w hus)
  · intro hl
    exact ⟨Cap w u,hB _ hu,(agg_le_iff w _ _).mp hP,hl,material_reductive w u⟩

theorem joint_exact_fixed_grade
    (hB : ∀ h, Closed Q h → Closed O (Cap w h))
    (P : Set A) (h : L) (hc : Closed Q h) :
    (∃ S : Set A, Closed O S ∧ P ⊆ S ∧ Agg w S = h) ↔
    Agg w P ≤ h ∧ Material w h = h := by
  constructor
  · rintro ⟨S,_,hPS,he⟩
    refine ⟨?_,(material_exact_iff w h).mp ⟨S,he⟩⟩
    rw [←he]
    exact agg_mono w hPS
  · rintro ⟨hP,he⟩
    exact ⟨Cap w h,hB h hc,(agg_le_iff w _ _).mp hP,he⟩

end RelativeClosures

section LiteralShifts
variable {D : Type*} [AddCommGroup D]

theorem singleton_weight_forces_shift (c a b : D)
    (h : ({a+b} : Set D) ⊆ {c+a+b}) : c=0 := by
  have hh : a+b ∈ ({c+a+b} : Set D) := h (Set.mem_singleton _)
  have he := Set.mem_singleton_iff.mp hh
  exact add_right_cancel (show c+(a+b)=0+(a+b) by simpa [add_assoc] using he.symm)

theorem fixed_grade_affine_translation (c c' a b x y z : D)
    (h : c'=c+x+y-z) :
    c' + (a-x) + (b-y) = c+a+b-z := by
  rw [h]
  abel

theorem fixed_mark_forbids_translation (a x : D) (h : a-x=a) : x=0 := by
  have hneg : -x = 0 := add_left_cancel (show a + (-x) = a + 0 by simpa [sub_eq_add_neg] using h)
  exact neg_eq_zero.mp hneg

end LiteralShifts
end IntegratedRecognition
