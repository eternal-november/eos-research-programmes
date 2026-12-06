import Mathlib
set_option linter.unusedSectionVars false

namespace CommonTypedRefinement
open Set
universe u v w z z'
variable {W : Type u} {I : Type v} {J : Type w}
variable {A : I → Type z} {B : J → Type z}
variable [DecidableEq I] [DecidableEq J]

/-- An actual block replacement induced by a typed bijection of original records. -/
def mix {I : Type*} {A : I → Type*} [DecidableEq I] (a : W ≃ (∀ i,A i))
    (i : I) (x y : W) : W := a.symm (Function.update (a x) i (a y i))

theorem mix_here {I : Type*} {A : I → Type*} [DecidableEq I]
    (a : W ≃ (∀ i,A i)) (i : I) (x y : W) :
    a (mix a i x y) i = a y i := by
  simp [mix]

theorem mix_else {I : Type*} {A : I → Type*} [DecidableEq I]
    (a : W ≃ (∀ i,A i)) (i j : I) (h : j ≠ i) (x y : W) :
    a (mix a i x y) j = a x j := by
  simp [mix, Function.update_of_ne h]

theorem mix_same {I : Type*} {A : I → Type*} [DecidableEq I]
    (a : W ≃ (∀ i,A i)) (i : I) (x y : W) (h : a x i = a y i) :
    mix a i x y = x := by
  apply a.injective
  funext j
  by_cases hj : j = i
  · subst j
    rw [mix_here,h]
  · exact mix_else a i j hj x y

theorem mix_repeat {I : Type*} {A : I → Type*} [DecidableEq I]
    (a : W ≃ (∀ i,A i)) (i : I) (x y z : W) :
    mix a i x (mix a i y z) = mix a i x z := by
  apply a.injective
  funext j
  by_cases hj : j = i
  · subst j
    simp only [mix_here]
  · simp only [mix_else a i j hj]

def Interchange (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j)) : Prop :=
  ∀ i j x y z t, mix a i (mix b j x y) (mix b j z t) =
                   mix b j (mix a i x z) (mix a i y t)

/-- Interchange forces each second replacement to be local in every first block. -/
theorem second_mix_row_local (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (i : I) (j : J) (x x' y y' : W)
    (hx : a x i = a x' i) (hy : a y i = a y' i) :
    a (mix b j x y) i = a (mix b j x' y') i := by
  have hI := h i j x y x' y'
  rw [mix_same a i x x' hx,mix_same a i y y' hy] at hI
  have hP := congrArg (fun w => a w i) hI
  change a (mix a i (mix b j x y) (mix b j x' y')) i = a (mix b j x y) i at hP
  rw [mix_here] at hP
  exact hP.symm

theorem interchange_symm (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) : Interchange b a := by
  intro j i x y z t
  exact (h i j x z y t).symm

/-- A subfamily retains coordinatewise records once independently witnessed exchanges hold. -/
theorem finite_mix_assemble [Finite I] (a : W ≃ (∀ i,A i))
    (S : Set W) (hs : S.Nonempty)
    (hclosed : ∀ i x y, x ∈ S → y ∈ S → mix a i x y ∈ S)
    (target : ∀ i,A i) (hcoord : ∀ i, ∃ w∈S, a w i = target i) :
    ∃ w∈S, a w = target := by
  classical
  letI := Fintype.ofFinite I
  have hm : ∀ F : Finset I, ∃ w∈S, ∀ i∈F, a w i = target i := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
        obtain ⟨w,hw⟩ := hs
        exact ⟨w,hw,by simp⟩
    | @insert i F hi ih =>
        obtain ⟨w,hw,hF⟩ := ih
        obtain ⟨v,hv,hi'⟩ := hcoord i
        refine ⟨mix a i w v,hclosed i w v hw hv,fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (mix_here a _ w v).trans hi'
        · have hne : j ≠ i := fun he => hi (he ▸ hj)
          exact (mix_else a i j hne w v).trans (hF j hj)
  obtain ⟨w,hw,hF⟩ := hm Finset.univ
  exact ⟨w,hw,funext fun i => hF i (Finset.mem_univ i)⟩

/-- Actual one-column slice through an original reference; no type name identifies records. -/
def Single (b : W ≃ (∀ j,B j)) (o : W) (j : J) : Set W :=
  Set.range (mix b j o)

def Cell (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j)) (o : W) (i : I) (j : J) :=
  {u : A i // ∃ w : W, a (mix b j o w) i = u}

def gridMap (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j)) (o w : W) :
    ∀ i j, Cell a b o i j :=
  fun i j => ⟨a (mix b j o w) i,⟨w,rfl⟩⟩

theorem single_closed (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o : W) (i : I) (j : J)
    {x y : W} (hx : x ∈ Single b o j) (hy : y ∈ Single b o j) :
    mix a i x y ∈ Single b o j := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have hI := h i j o u o v
  rw [mix_same a i o o rfl] at hI
  exact ⟨mix a i u v,hI.symm⟩

theorem grid_injective (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j)) (o : W) :
    Function.Injective (gridMap a b o) := by
  intro x y he
  apply b.injective
  funext j
  have hA : a (mix b j o x) = a (mix b j o y) := by
    funext i
    exact congrArg Subtype.val (congrFun (congrFun he i) j)
  have hW := a.injective hA
  have hB := congrArg (fun w => b w j) hW
  simpa only [mix_here] using hB

theorem grid_surjective [Finite I] (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o : W) :
    Function.Surjective (gridMap a b o) := by
  classical
  intro target
  have hj : ∀ j, ∃ w ∈ Single b o j, a w = fun i => (target i j).1 := by
    intro j
    apply finite_mix_assemble a (Single b o j)
    · exact ⟨mix b j o o,⟨o,rfl⟩⟩
    · intro i x y hx hy
      exact single_closed a b h o i j hx hy
    · intro i
      obtain ⟨w,hw⟩ := (target i j).2
      exact ⟨mix b j o w,⟨w,rfl⟩,hw⟩
  choose w hw hw' using hj
  let q : W := b.symm (fun j => b (w j) j)
  have hs : ∀ j, mix b j o q = w j := by
    intro j
    apply b.injective
    funext k
    by_cases hk : k=j
    · subst k
      rw [mix_here]
      simp [q]
    · rw [mix_else b j k hk]
      obtain ⟨v,hv⟩ := hw j
      rw [← hv, mix_else b j k hk]
  refine ⟨q,?_⟩
  funext i j
  apply Subtype.ext
  change a (mix b j o q) i = (target i j).1
  rw [hs j,hw' j]

noncomputable def gridEquiv [Finite I] (a : W ≃ (∀ i,A i))
    (b : W ≃ (∀ j,B j)) (h : Interchange a b) (o : W) :
    W ≃ (∀ i j, Cell a b o i j) :=
  Equiv.ofBijective (gridMap a b o) ⟨grid_injective a b o,grid_surjective a b h o⟩

theorem grid_row_forward (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o x y : W) (i : I) (he : a x i = a y i) :
    ∀ j, gridMap a b o x i j = gridMap a b o y i j := by
  intro j
  apply Subtype.ext
  exact second_mix_row_local a b h i j o o x y rfl he

theorem grid_row_iff (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o x y : W) (i : I) :
    (∀ j, gridMap a b o x i j = gridMap a b o y i j) ↔ a x i = a y i := by
  classical
  refine ⟨?_,grid_row_forward a b h o x y i⟩
  intro hr
  let z := mix a i x y
  have hg : gridMap a b o z = gridMap a b o x := by
    funext k j
    by_cases hk : k=i
    · subst k
      exact (grid_row_forward a b h o z y i (mix_here a i x y) j).trans (hr j).symm
    · exact grid_row_forward a b h o z x k (mix_else a i k hk x y) j
  have hz := grid_injective a b o hg
  exact (congrArg (fun w => a w i) hz).symm.trans (mix_here a i x y)

theorem grid_col_iff (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (o x y : W) (j : J) :
    (∀ i, gridMap a b o x i j = gridMap a b o y i j) ↔ b x j = b y j := by
  constructor
  · intro he
    have hA : a (mix b j o x) = a (mix b j o y) := funext fun i => congrArg Subtype.val (he i)
    have hW := a.injective hA
    simpa only [mix_here] using congrArg (fun w => b w j) hW
  · intro he i
    apply Subtype.ext
    apply congrArg (fun w => a w i)
    apply b.injective
    funext k
    by_cases hk : k=j
    · subst k
      simpa only [mix_here] using he
    · simp only [mix_else b j k hk]

theorem cell_anchor_forward (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o o' x y : W) (i : I) (j : J)
    (he : a (mix b j o x) i = a (mix b j o y) i) :
    a (mix b j o' x) i = a (mix b j o' y) i := by
  have hp := second_mix_row_local a b h i j o' o' (mix b j o x) (mix b j o y) rfl he
  rwa [mix_repeat,mix_repeat] at hp

theorem cell_anchor_iff (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o o' x y : W) (i : I) (j : J) :
    gridMap a b o x i j = gridMap a b o y i j ↔
      gridMap a b o' x i j = gridMap a b o' y i j := by
  constructor <;> intro he <;> apply Subtype.ext
  · exact cell_anchor_forward a b h o o' x y i j (congrArg Subtype.val he)
  · exact cell_anchor_forward a b h o' o x y i j (congrArg Subtype.val he)

section Necessity
variable {C : I → J → Type*}
variable (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
variable (g : W ≃ (∀ i j,C i j))
variable (hrow : ∀ i x y, a x i = a y i ↔ ∀ j, g x i j = g y i j)
variable (hcol : ∀ j x y, b x j = b y j ↔ ∀ i, g x i j = g y i j)

include hrow in
theorem g_row_here (i : I) (k : J) (x y : W) :
    g (mix a i x y) i k = g y i k :=
  (hrow i _ _).1 (mix_here a i x y) k

include hrow in
theorem g_row_else (i l : I) (k : J) (h : l ≠ i) (x y : W) :
    g (mix a i x y) l k = g x l k :=
  (hrow l _ _).1 (mix_else a i l h x y) k

include hcol in
theorem g_col_here (j : J) (l : I) (x y : W) :
    g (mix b j x y) l j = g y l j :=
  (hcol j _ _).1 (mix_here b j x y) l

include hcol in
theorem g_col_else (j k : J) (l : I) (h : k ≠ j) (x y : W) :
    g (mix b j x y) l k = g x l k :=
  (hcol k _ _).1 (mix_else b j k h x y) l

include hrow hcol in
theorem grid_requires_interchange : Interchange a b := by
  intro i j x y z t
  apply g.injective
  funext l k
  by_cases hl : l=i
  · subst l
    by_cases hk : k=j
    · subst k
      rw [g_row_here a g hrow,g_col_here b g hcol,
        g_col_here b g hcol,g_row_here a g hrow]
    · rw [g_row_here a g hrow,g_col_else b g hcol j k i hk,
        g_col_else b g hcol j k i hk,g_row_here a g hrow]
  · by_cases hk : k=j
    · subst k
      rw [g_row_else a g hrow i l j hl,g_col_here b g hcol,
        g_col_here b g hcol,g_row_else a g hrow i l j hl]
    · rw [g_row_else a g hrow i l k hl,g_col_else b g hcol j k l hk,
        g_col_else b g hcol j k l hk,g_row_else a g hrow i l k hl]

include hrow hcol in
/-- Every compatible grid has the same cell kernel, regardless of reference. -/
theorem grid_cell_universal (o x y : W) (i : I) (j : J) :
    gridMap a b o x i j = gridMap a b o y i j ↔ g x i j = g y i j := by
  constructor
  · intro he
    have hr := (hrow i _ _).1 (congrArg Subtype.val he) j
    simpa only [g_col_here b g hcol] using hr
  · intro he
    apply Subtype.ext
    apply (hrow i _ _).2
    intro k
    by_cases hk : k=j
    · subst k
      simpa only [g_col_here b g hcol] using he
    · simp only [g_col_else b g hcol j k i hk]

end Necessity

/-- Abstract common grid iff, with dependent (possibly distinct) original factor types. -/
theorem common_grid_iff [Finite I] (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j)) (o : W) :
    Interchange a b ↔
    ∃ (C : I → J → Type z) (g : W ≃ (∀ i j,C i j)),
      (∀ i x y, a x i = a y i ↔ ∀ j, g x i j = g y i j) ∧
      (∀ j x y, b x j = b y j ↔ ∀ i, g x i j = g y i j) := by
  classical
  constructor
  · intro h
    refine ⟨fun i j => Cell a b o i j,gridEquiv a b h o,?_,?_⟩
    · intro i x y
      simpa [gridEquiv] using (grid_row_iff a b h o x y i).symm
    · intro j x y
      simpa [gridEquiv] using (grid_col_iff a b o x y j).symm
  · rintro ⟨C,g,hR,hC⟩
    exact grid_requires_interchange a b g hR hC

section ClosedColumns
variable [∀ i, TopologicalSpace (A i)]

/-- Closed actual first-chart image permits arbitrary product arity. -/
theorem closed_mix_assemble (a : W ≃ (∀ i,A i))
    (S : Set W) (hs : S.Nonempty)
    (hclosed : ∀ i x y, x ∈ S → y ∈ S → mix a i x y ∈ S)
    (himage : IsClosed (a '' S))
    (target : ∀ i,A i) (hcoord : ∀ i, ∃ w∈S, a w i = target i) :
    ∃ w∈S, a w=target := by
  classical
  have hm : ∀ F : Finset I, ∃ w∈S, ∀ i∈F, a w i = target i := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
        obtain ⟨w,hw⟩ := hs
        exact ⟨w,hw,by simp⟩
    | @insert i F hi ih =>
        obtain ⟨w,hw,hF⟩ := ih
        obtain ⟨v,hv,hi'⟩ := hcoord i
        refine ⟨mix a i w v,hclosed i w v hw hv,fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (mix_here a _ w v).trans hi'
        · exact (mix_else a i j (fun he => hi (he ▸ hj)) w v).trans (hF j hj)
  show target ∈ a '' S
  by_contra h
  have ht : target ∈ (a '' S)ᶜ := h
  obtain ⟨F,U,hU,hsub⟩ := (isOpen_pi_iff.1 himage.isOpen_compl) target ht
  obtain ⟨w,hw,hmatch⟩ := hm F
  have hp : a w ∈ (↑F : Set I).pi U := by
    intro i hi
    rw [hmatch i hi]
    exact (hU i hi).2
  exact (hsub hp) ⟨w,hw,rfl⟩

theorem grid_surjective_closed_columns (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (h : Interchange a b) (o : W) (hC : ∀ j, IsClosed (a '' Single b o j)) :
    Function.Surjective (gridMap a b o) := by
  classical
  intro target
  have hj : ∀ j, ∃ w ∈ Single b o j, a w = fun i => (target i j).1 := by
    intro j
    apply closed_mix_assemble a (Single b o j)
    · exact ⟨mix b j o o,⟨o,rfl⟩⟩
    · intro i x y hx hy
      exact single_closed a b h o i j hx hy
    · exact hC j
    · intro i
      obtain ⟨w,hw⟩ := (target i j).2
      exact ⟨mix b j o w,⟨w,rfl⟩,hw⟩
  choose w hw hw' using hj
  let q : W := b.symm (fun j => b (w j) j)
  have hs : ∀ j, mix b j o q = w j := by
    intro j
    apply b.injective
    funext k
    by_cases hk : k=j
    · subst k
      rw [mix_here]
      simp [q]
    · rw [mix_else b j k hk]
      obtain ⟨v,hv⟩ := hw j
      rw [← hv, mix_else b j k hk]
  refine ⟨q,?_⟩
  funext i j
  apply Subtype.ext
  change a (mix b j o q) i = (target i j).1
  rw [hs j,hw' j]

end ClosedColumns

section NativeMaps
variable {W' : Type*} {A' : I → Type z'} {B' : J → Type z'}

theorem mix_preserving_local (a : W ≃ (∀ i,A i)) (a' : W' ≃ (∀ i,A' i))
    (f : W → W') (hf : ∀ i x y, f (mix a i x y) = mix a' i (f x) (f y))
    (i : I) (x y : W) (he : a x i = a y i) :
    a' (f x) i = a' (f y) i := by
  have hx := hf i x y
  rw [mix_same a i x y he] at hx
  have hx' := congrArg (fun w => a' w i) hx
  change a' (f x) i = a' (mix a' i (f x) (f y)) i at hx'
  rwa [mix_here] at hx'

theorem native_map_on_cell (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (a' : W' ≃ (∀ i,A' i)) (b' : W' ≃ (∀ j,B' j))
    (h' : Interchange a' b') (f : W → W')
    (ha : ∀ i x y, f (mix a i x y) = mix a' i (f x) (f y))
    (hb : ∀ j x y, f (mix b j x y) = mix b' j (f x) (f y))
    (o : W) (o' : W') (x y : W) (i : I) (j : J)
    (he : gridMap a b o x i j = gridMap a b o y i j) :
    gridMap a' b' o' (f x) i j = gridMap a' b' o' (f y) i j := by
  have he' := mix_preserving_local a a' f ha i _ _ (congrArg Subtype.val he)
  rw [hb j o x,hb j o y] at he'
  apply Subtype.ext
  exact cell_anchor_forward a' b' h' (f o) o' (f x) (f y) i j he'

noncomputable def nativeCellMap (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (a' : W' ≃ (∀ i,A' i)) (b' : W' ≃ (∀ j,B' j))
    (f : W → W') (o : W) (o' : W') (i : I) (j : J) :
    Cell a b o i j → Cell a' b' o' i j :=
  fun c => gridMap a' b' o' (f (Classical.choose c.2)) i j

theorem nativeCellMap_commutes (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (a' : W' ≃ (∀ i,A' i)) (b' : W' ≃ (∀ j,B' j))
    (h' : Interchange a' b') (f : W → W')
    (ha : ∀ i x y, f (mix a i x y) = mix a' i (f x) (f y))
    (hb : ∀ j x y, f (mix b j x y) = mix b' j (f x) (f y))
    (o : W) (o' : W') (x : W) (i : I) (j : J) :
    nativeCellMap a b a' b' f o o' i j (gridMap a b o x i j) =
      gridMap a' b' o' (f x) i j := by
  classical
  unfold nativeCellMap
  apply native_map_on_cell a b a' b' h' f ha hb o o'
  apply Subtype.ext
  exact Classical.choose_spec (gridMap a b o x i j).2

theorem nativeCellMap_unique (a : W ≃ (∀ i,A i)) (b : W ≃ (∀ j,B j))
    (a' : W' ≃ (∀ i,A' i)) (b' : W' ≃ (∀ j,B' j))
    (f : W → W') (o : W) (o' : W') (i : I) (j : J)
    (g h : Cell a b o i j → Cell a' b' o' i j)
    (hg : ∀ x, g (gridMap a b o x i j) = gridMap a' b' o' (f x) i j)
    (hh : ∀ x, h (gridMap a b o x i j) = gridMap a' b' o' (f x) i j) :
    g=h := by
  funext c
  obtain ⟨x,hx⟩ := c.2
  have he : gridMap a b o x i j = c := Subtype.ext hx
  rw [← he,hg,hh]

end NativeMaps

section Boundaries
variable {I : Type*} {A : I → Type*} [DecidableEq I]
variable {G : I → Type*} {H : Type*} {R : Type*}

/-- A fiber is closed under independent block exchange. -/
def Rectangular {D : Type*} (a : W ≃ (∀ i,A i)) (q : W → D) : Prop :=
  ∀ x y, q x = q y → ∀ i, q (mix a i x y) = q x

/-- Individual actual named coordinate pins are rectangular. -/
theorem coordinate_pin_rectangular (a : W ≃ (∀ i,A i)) (S : Set I) :
    Rectangular a (fun w (i : S) => a w i.1) := by
  intro x y he i
  funext k
  have hk := congrFun he k
  change a (mix a i x y) k.1 = a x k.1
  change a x k.1 = a y k.1 at hk
  by_cases hki : k.1=i
  · rw [show a (mix a i x y) k.1 = a y k.1 by rw [hki,mix_here]]
    exact hk.symm
  · exact mix_else a i k.1 hki x y

theorem rectangular_fiber_iff [Finite I] (a : W ≃ (∀ i,A i))
    (q : W → H) :
    Rectangular a q ↔ ∀ x, ∀ target : (∀ i,A i),
      (∀ i, ∃ y, q y=q x ∧ a y i=target i) →
      ∃ y, q y=q x ∧ a y=target := by
  constructor
  · intro h x target hc
    let S := {w : W | q w=q x}
    have hs : S.Nonempty := ⟨x,rfl⟩
    have hmix : ∀ i u v, u∈S → v∈S → mix a i u v∈S := by
      intro i u v hu hv
      have hu' : q u=q x := hu
      have hv' : q v=q x := hv
      exact (h u v (hu'.trans hv'.symm) i).trans hu'
    exact finite_mix_assemble a S hs hmix target hc
  · intro h x y he i
    let target := a (mix a i x y)
    have hc : ∀ j, ∃ w, q w=q x ∧ a w j=target j := by
      intro j
      by_cases hj : j=i
      · subst j
        exact ⟨y,he.symm,(mix_here a i x y).symm⟩
      · exact ⟨x,rfl,(mix_else a i j hj x y).symm⟩
    obtain ⟨w,hw,ht⟩ := h x target hc
    have hw' := a.injective ht
    exact hw' ▸ hw

def Readout (rho : ∀ i,A i → G i) (x : ∀ i,A i) : ∀ i,G i :=
  fun i => rho i (x i)

def SepInjective (agg : (∀ i,G i) → H) : Prop :=
  ∀ i u v, (∀ j, j ≠ i → u j=v j) → agg u=agg v → u i=v i

theorem readout_update_eq (rho : ∀ i,A i → G i) (x y : ∀ i,A i) (i : I) :
    Readout rho (Function.update x i (y i)) =
      Function.update (Readout rho x) i (Readout rho y i) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [Readout]
  · simp [Readout,Function.update_of_ne hj]

theorem aggregate_rectangle_iff_readouts (rho : ∀ i,A i → G i)
    (agg : (∀ i,G i) → H) (hsep : SepInjective agg) :
    (∀ x y, agg (Readout rho x)=agg (Readout rho y) → ∀ i,
      agg (Readout rho (Function.update x i (y i)))=agg (Readout rho x)) ↔
      (∀ x y, agg (Readout rho x)=agg (Readout rho y) →
        Readout rho x=Readout rho y) := by
  constructor
  · intro h x y he
    funext i
    have hq := h x y he i
    rw [readout_update_eq] at hq
    have he' := hsep i (Function.update (Readout rho x) i (Readout rho y i))
      (Readout rho x) (fun j hj => Function.update_of_ne hj _ _) hq
    simpa only [Function.update_self] using he'.symm
  · intro h x y he i
    rw [readout_update_eq,← h x y he]
    congr 1
    funext j
    by_cases hj : j=i
    · subst j
      simp
    · exact Function.update_of_ne hj _ _

/-- Every rectangular refinement of a separately-injective aggregate determines every readout. -/
theorem aggregate_minimal_refinement (rho : ∀ i,A i → G i)
    (agg : (∀ i,G i) → H) (hsep : SepInjective agg)
    (q : (∀ i,A i) → R)
    (href : ∀ x y, q x=q y → agg (Readout rho x)=agg (Readout rho y))
    (hrect : ∀ x y, q x=q y → ∀ i, q (Function.update x i (y i))=q x) :
    ∀ x y, q x=q y → Readout rho x=Readout rho y := by
  intro x y he
  funext i
  have hv := href (Function.update x i (y i)) x (hrect x y he i)
  rw [readout_update_eq] at hv
  have h := hsep i (Function.update (Readout rho x) i (Readout rho y i))
      (Readout rho x) (fun j hj => Function.update_of_ne hj _ _) hv
  simpa only [Function.update_self] using h.symm

theorem readout_refinement_rectangular (rho : ∀ i,A i → G i) :
    ∀ x y, Readout rho x=Readout rho y → ∀ i,
      Readout rho (Function.update x i (y i))=Readout rho x := by
  intro x y he i
  rw [readout_update_eq,← he]
  funext j
  by_cases hj : j=i
  · subst j
    simp
  · exact Function.update_of_ne hj _ _

end Boundaries

section NamedScopes
variable {K : Type*} {Z : K → Type*} {T : K → Type*}

noncomputable def mixSet (P : Set K) (x y : ∀ k,Z k) : ∀ k,Z k := by
  classical
  exact fun k => if k ∈ P then y k else x k

def ExchangeClosed (S : Set (∀ k,Z k)) (P : Set K) : Prop :=
  ∀ x∈S, ∀ y∈S, mixSet P x y ∈ S

theorem mixSet_inter (P Q : Set K) (x y : ∀ k,Z k) :
    mixSet (P ∩ Q) x y = mixSet Q x (mixSet P x y) := by
  classical
  funext k
  by_cases hp : k∈P <;> by_cases hq : k∈Q <;> simp [mixSet,hp,hq]

theorem mixSet_union (P Q : Set K) (x y : ∀ k,Z k) :
    mixSet (P ∪ Q) x y = mixSet Q (mixSet P x y) y := by
  classical
  funext k
  by_cases hp : k∈P <;> by_cases hq : k∈Q <;> simp [mixSet,hp,hq]

theorem mixSet_compl (P : Set K) (x y : ∀ k,Z k) :
    mixSet Pᶜ x y = mixSet P y x := by
  classical
  funext k
  by_cases hp : k∈P <;> simp [mixSet,hp]

theorem exchange_inter (S : Set (∀ k,Z k)) (P Q : Set K)
    (hP : ExchangeClosed S P) (hQ : ExchangeClosed S Q) :
    ExchangeClosed S (P ∩ Q) := by
  intro x hx y hy
  rw [mixSet_inter]
  exact hQ x hx _ (hP x hx y hy)

theorem exchange_union (S : Set (∀ k,Z k)) (P Q : Set K)
    (hP : ExchangeClosed S P) (hQ : ExchangeClosed S Q) :
    ExchangeClosed S (P ∪ Q) := by
  intro x hx y hy
  rw [mixSet_union]
  exact hQ _ (hP x hx y hy) y hy

theorem exchange_compl (S : Set (∀ k,Z k)) (P : Set K)
    (hP : ExchangeClosed S P) :
    ExchangeClosed S Pᶜ := by
  intro x hx y hy
  rw [mixSet_compl]
  exact hP y hy x hx

theorem exchange_pinned (S : Set (∀ k,Z k)) (P R : Set K) (r : ∀ k,Z k)
    (hP : ExchangeClosed S P) :
    ExchangeClosed {x | x∈S ∧ ∀ k∈R,x k=r k} P := by
  classical
  intro x hx y hy
  refine ⟨hP x hx.1 y hy.1, ?_⟩
  intro k hk
  by_cases hp : k∈P
  · simpa [mixSet,hp] using hy.2 k hk
  · simpa [mixSet,hp] using hx.2 k hk

def LocalOn (S : Set (∀ k,Z k)) (f : (∀ k,Z k) → (∀ k,T k)) (P : Set K) : Prop :=
  ∀ x∈S, ∀ y∈S, (∀ k∈P,x k=y k) → ∀ k∈P,f x k=f y k

/-- Common named input closure + independent coarse locality yields genuine meet locality. -/
theorem operation_inter_local (S : Set (∀ k,Z k)) (f : (∀ k,Z k) → (∀ k,T k))
    (P Q : Set K) (hQ : ExchangeClosed S Q)
    (lP : LocalOn S f P) (lQ : LocalOn S f Q) :
    LocalOn S f (P ∩ Q) := by
  classical
  intro x hx y hy he k hk
  let z := mixSet Q x y
  have hz : z∈S := hQ x hx y hy
  have hxz : ∀ l∈P, x l=z l := by
    intro l hl
    by_cases h : l∈Q
    · simpa [z,mixSet,h] using he l ⟨hl,h⟩
    · simp [z,mixSet,h]
  have hzy : ∀ l∈Q, z l=y l := by
    intro l hl
    simp [z,mixSet,hl]
  exact (lP x hx z hz hxz k hk.1).trans (lQ z hz y hy hzy k hk.2)

end NamedScopes

section Obstruction
def shear : (Bool → Bool) ≃ (Bool → Bool) where
  toFun w i := if i then w false ^^ w true else w false
  invFun w i := if i then w false ^^ w true else w false
  left_inv w := by
    funext i
    cases i
    · rfl
    · change (w false ^^ (w false ^^ w true)) = w true
      rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  right_inv w := by
    funext i
    cases i
    · rfl
    · change (w false ^^ (w false ^^ w true)) = w true
      rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

/-- Exact original records can admit incompatible independent coordinate charts. -/
theorem shear_not_interchange :
    ¬ Interchange (Equiv.refl (Bool → Bool)) shear := by
  intro h
  let o : Bool→Bool := fun _ => false
  let d : Bool→Bool := fun i => !i
  have he := h true false o o o d
  have hef := congrFun he true
  change true = false at hef
  contradiction

theorem shear_no_compatible_grid :
    ¬ ∃ (C : Bool → Bool → Type) (g : (Bool→Bool) ≃ (∀ i j,C i j)),
      (∀ i x y, x i = y i ↔ ∀ j, g x i j = g y i j) ∧
      (∀ j x y, shear x j = shear y j ↔ ∀ i, g x i j = g y i j) := by
  rintro ⟨C,g,hR,hC⟩
  exact shear_not_interchange (grid_requires_interchange (Equiv.refl (Bool→Bool)) shear g hR hC)

end Obstruction

section Coherence
variable {X : Type*}
def MedialWith (m n : X → X → X) : Prop :=
  ∀ a b c d, m (n a b) (n c d)=n (m a c) (m b d)

def intersectSelector (m n : X → X → X) : X → X → X :=
  fun a b => m a (n a b)

theorem selector_meet_comm (m n : X → X → X) (h : MedialWith m n)
    (hm : ∀ x,m x x=x) (hn : ∀ x,n x x=x) :
    intersectSelector m n=intersectSelector n m := by
  funext x y
  have hi := h x x x y
  rw [hm,hn] at hi
  exact hi

theorem selector_meet_assoc (m n p : X → X → X) :
    intersectSelector (intersectSelector m n) p =
      intersectSelector m (intersectSelector n p) := by
  rfl

theorem selector_meet_medial (m n p : X → X → X)
    (hm : MedialWith m p) (hn : MedialWith n p) :
    MedialWith (intersectSelector m n) p := by
  intro a b c d
  unfold intersectSelector
  rw [hn,hm]

theorem selector_meet_idem (m n : X → X → X)
    (hm : ∀ x,m x x=x) (hn : ∀ x,n x x=x) :
    ∀ x, intersectSelector m n x x=x := by
  intro x
  simp [intersectSelector,hm,hn]

theorem selector_meet_morphism {Y : Type*}
    (m n : X→X→X) (m' n' : Y→Y→Y) (f : X→Y)
    (hm : ∀ x y,f (m x y)=m' (f x) (f y))
    (hn : ∀ x y,f (n x y)=n' (f x) (f y)) :
    ∀ x y,f (intersectSelector m n x y)=intersectSelector m' n' (f x) (f y) := by
  intro x y
  unfold intersectSelector
  rw [hm,hn]

end Coherence

end CommonTypedRefinement
