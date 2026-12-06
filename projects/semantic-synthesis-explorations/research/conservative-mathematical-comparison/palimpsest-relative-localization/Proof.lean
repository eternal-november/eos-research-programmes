import Mathlib

open CategoryTheory
universe u v

namespace RelativeSituation

variable {C : Type u} [Category.{v} C]

def Lift {B P M : C} (p : B ⟶ P) (b : B ⟶ M) :=
  {g : P ⟶ M // p ≫ g = b}

def compare {B P T M : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t) (b : B ⟶ M) :
    Lift t b → Lift p b :=
  fun g => ⟨a ≫ g.1, by rw [← Category.assoc, ha, g.2]⟩

theorem generic_split_mono {B P T : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t)
    (hs : Function.Surjective (compare a ha p)) :
    ∃ r : T ⟶ P, t ≫ r = p ∧ a ≫ r = 𝟙 P := by
  obtain ⟨r, hr⟩ := hs ⟨𝟙 P, by simp⟩
  exact ⟨r.1, r.2, congrArg Subtype.val hr⟩

theorem generic_reflection_right_inverse {B P T : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t)
    (hi : Function.Injective (compare a ha t))
    (r : T ⟶ P) (hr : t ≫ r = p) (hl : a ≫ r = 𝟙 P) :
    r ≫ a = 𝟙 T := by
  let x : Lift t t := ⟨r ≫ a, by rw [← Category.assoc, hr, ha]⟩
  let y : Lift t t := ⟨𝟙 T, by simp⟩
  have hxy : compare a ha t x = compare a ha t y := by
    apply Subtype.ext
    change a ≫ (r ≫ a) = a ≫ 𝟙 T
    rw [← Category.assoc, hl]
    simp
  exact congrArg Subtype.val (hi hxy)

theorem all_comparisons_bijective_of_inverse {B P T : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t)
    (r : T ⟶ P) (hr : t ≫ r = p)
    (hl : a ≫ r = 𝟙 P) (hR : r ≫ a = 𝟙 T) :
    ∀ (M : C) (b : B ⟶ M), Function.Bijective (compare a ha b) := by
  intro M b
  constructor
  · intro x y h
    apply Subtype.ext
    have hv : a ≫ x.1 = a ≫ y.1 := congrArg Subtype.val h
    calc
      x.1 = r ≫ (a ≫ x.1) := by rw [← Category.assoc, hR]; simp
      _ = r ≫ (a ≫ y.1) := by rw [hv]
      _ = y.1 := by rw [← Category.assoc, hR]; simp
  · intro x
    refine ⟨⟨r ≫ x.1, by rw [← Category.assoc, hr, x.2]⟩, ?_⟩
    apply Subtype.ext
    change a ≫ (r ≫ x.1) = x.1
    rw [← Category.assoc, hl]
    simp

theorem generic_tests_iff_all_bijective {B P T : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t) :
    (Function.Surjective (compare a ha p) ∧
      Function.Injective (compare a ha t)) ↔
    ∀ (M : C) (b : B ⟶ M), Function.Bijective (compare a ha b) := by
  constructor
  · rintro ⟨hs, hi⟩
    obtain ⟨r, hr, hl⟩ := generic_split_mono a ha hs
    exact all_comparisons_bijective_of_inverse a ha r hr hl
      (generic_reflection_right_inverse a ha hi r hr hl)
  · intro h
    exact ⟨(h P p).2, (h T t).1⟩

structure PushData {B P D : C} (p : B ⟶ P) (e : B ⟶ D) (N : C) where
  i : P ⟶ N
  j : D ⟶ N
  commute : p ≫ i = e ≫ j
  desc : ∀ (M : C) (g : P ⟶ M) (b : D ⟶ M), (p ≫ g = e ≫ b) → (N ⟶ M)
  fac_i : ∀ (M : C) (g : P ⟶ M) (b : D ⟶ M) (h : p ≫ g = e ≫ b),
    i ≫ desc M g b h = g
  fac_j : ∀ (M : C) (g : P ⟶ M) (b : D ⟶ M) (h : p ≫ g = e ≫ b),
    j ≫ desc M g b h = b
  hom_ext : ∀ (M : C) (g h : N ⟶ M), i ≫ g = i ≫ h →
    j ≫ g = j ≫ h → g = h

def pushCompare {B P D N M : C} {p : B ⟶ P} {e : B ⟶ D}
    (d : PushData p e N) (b : D ⟶ M) :
    Lift d.j b → Lift p (e ≫ b) :=
  fun g => ⟨d.i ≫ g.1, by rw [← Category.assoc, d.commute, Category.assoc, g.2]⟩

theorem push_fibre_bijective {B P D N M : C} {p : B ⟶ P} {e : B ⟶ D}
    (d : PushData p e N) (b : D ⟶ M) :
    Function.Bijective (pushCompare d b) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact d.hom_ext M x.1 y.1 (congrArg Subtype.val h) (x.2.trans y.2.symm)
  · intro g
    refine ⟨⟨d.desc M g.1 b g.2, d.fac_j M g.1 b g.2⟩, ?_⟩
    apply Subtype.ext
    exact d.fac_i M g.1 b g.2

def postLift {B P M K : C} {p : B ⟶ P} {b : B ⟶ M}
    (m : M ⟶ K) (g : Lift p b) : Lift p (b ≫ m) :=
  ⟨g.1 ≫ m, by rw [← Category.assoc, g.2]⟩

theorem push_fibre_natural_value {B P D N M K : C} {p : B ⟶ P} {e : B ⟶ D}
    (d : PushData p e N) (b : D ⟶ M) (m : M ⟶ K) (g : Lift d.j b) :
    (pushCompare d (b ≫ m) (postLift m g)).1 =
    (postLift m (pushCompare d b g)).1 := by
  exact (Category.assoc _ _ _).symm

theorem push_inverse_of_base_inverse {B P D N : C} {p : B ⟶ P} {e : B ⟶ D}
    (d : PushData p e N) (v : D ⟶ B)
    (hl : e ≫ v = 𝟙 B) (hr : v ≫ e = 𝟙 D) :
    ∃ r : N ⟶ P, d.i ≫ r = 𝟙 P ∧ r ≫ d.i = 𝟙 N := by
  have h : p ≫ 𝟙 P = e ≫ (v ≫ p) := by rw [← Category.assoc, hl]; simp
  let r := d.desc P (𝟙 P) (v ≫ p) h
  have hi : d.i ≫ r = 𝟙 P := d.fac_i P (𝟙 P) (v ≫ p) h
  have hj : d.j ≫ r = v ≫ p := d.fac_j P (𝟙 P) (v ≫ p) h
  refine ⟨r, hi, ?_⟩
  apply d.hom_ext
  · rw [← Category.assoc, hi]; simp
  · rw [← Category.assoc, hj, Category.assoc, d.commute, ← Category.assoc, hr]
    simp

theorem base_model_unique_expansion {B D M : C} (e : B ⟶ D) (v : D ⟶ B)
    (hl : e ≫ v = 𝟙 B) (hr : v ≫ e = 𝟙 D) (b : B ⟶ M) :
    ∃! b' : D ⟶ M, e ≫ b' = b := by
  refine ⟨v ≫ b, ?_, ?_⟩
  · change e ≫ (v ≫ b) = b
    rw [← Category.assoc, hl]; simp
  · intro y hy
    change e ≫ y = b at hy
    rw [← hy, ← Category.assoc, hr]
    simp

structure Roof (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) (A B : C) where
  X : C
  f : A ⟶ X
  s : B ⟶ X
  valid : W s

def Refines {W : ∀ {X Y : C}, (X ⟶ Y) → Prop} {A B : C}
    (r t : Roof W A B) : Prop :=
  ∃ (Z : C) (u : r.X ⟶ Z) (v : t.X ⟶ Z),
    W u ∧ W v ∧ r.f ≫ u = t.f ≫ v ∧ r.s ≫ u = t.s ≫ v

variable (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)

def Closed : Prop :=
  (∀ X : C, W (𝟙 X)) ∧
  (∀ {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z), W a → W b → W (a ≫ b))

def Ore : Prop :=
  ∀ {B X Y : C} (s : B ⟶ X) (g : B ⟶ Y), W s →
    ∃ (Z : C) (a : X ⟶ Z) (b : Y ⟶ Z), W b ∧ s ≫ a = g ≫ b

def TwoOre : Prop :=
  ∀ {B X Y : C} (s : B ⟶ X) (g : B ⟶ Y), W s → W g →
    ∃ (Z : C) (a : X ⟶ Z) (b : Y ⟶ Z), W a ∧ W b ∧ s ≫ a = g ≫ b

def Cancel : Prop :=
  ∀ {B X Y : C} (s : B ⟶ X) (a b : X ⟶ Y), W s → s ≫ a = s ≫ b →
    ∃ (Z : C) (u : Y ⟶ Z), W u ∧ a ≫ u = b ≫ u

theorem refinement_refl (hc : Closed W) {A B : C} (r : Roof W A B) :
    Refines r r := by
  exact ⟨r.X, 𝟙 _, 𝟙 _, hc.1 _, hc.1 _, rfl, rfl⟩

theorem refinement_symm {A B : C} {r t : Roof W A B} (h : Refines r t) :
    Refines t r := by
  obtain ⟨Z,u,v,hu,hv,hf,hs⟩ := h
  exact ⟨Z,v,u,hv,hu,hf.symm,hs.symm⟩

theorem refinement_trans (hc : Closed W) (ho : TwoOre W)
    {A B : C} {r t q : Roof W A B} (h : Refines r t) (k : Refines t q) :
    Refines r q := by
  obtain ⟨Z,u,v,hu,hv,hf,hs⟩ := h
  obtain ⟨Z',u',v',hu',hv',hf',hs'⟩ := k
  obtain ⟨R,a,b,ha,hb,hab⟩ := ho v u' hv hu'
  refine ⟨R,u ≫ a,v' ≫ b,hc.2 u a hu ha,hc.2 v' b hv' hb,?_,?_⟩
  · calc
      r.f ≫ (u ≫ a) = (r.f ≫ u) ≫ a := by rw [Category.assoc]
      _ = (t.f ≫ v) ≫ a := by rw [hf]
      _ = (t.f ≫ u') ≫ b := by simp only [Category.assoc, hab]
      _ = (q.f ≫ v') ≫ b := by rw [hf']
      _ = q.f ≫ (v' ≫ b) := by rw [Category.assoc]
  · calc
      r.s ≫ (u ≫ a) = (r.s ≫ u) ≫ a := by rw [Category.assoc]
      _ = (t.s ≫ v) ≫ a := by rw [hs]
      _ = (t.s ≫ u') ≫ b := by simp only [Category.assoc, hab]
      _ = (q.s ≫ v') ≫ b := by rw [hs']
      _ = q.s ≫ (v' ≫ b) := by rw [Category.assoc]

def combine (hc : Closed W) {A B D : C} (r : Roof W A B) (t : Roof W B D)
    {Z : C} (a : r.X ⟶ Z) (b : t.X ⟶ Z) (hb : W b) : Roof W A D :=
  ⟨Z, r.f ≫ a, t.s ≫ b, hc.2 t.s b t.valid hb⟩

theorem ore_choice_common_refinement (hc : Closed W) (ho : TwoOre W) (hcan : Cancel W)
    {A B D : C} (r : Roof W A B) (t : Roof W B D)
    {Z Z' : C} (a : r.X ⟶ Z) (b : t.X ⟶ Z) (hb : W b)
    (h : r.s ≫ a = t.f ≫ b)
    (a' : r.X ⟶ Z') (b' : t.X ⟶ Z') (hb' : W b')
    (h' : r.s ≫ a' = t.f ≫ b') :
    Refines (combine W hc r t a b hb) (combine W hc r t a' b' hb') := by
  obtain ⟨R,c,d,hc',hd,hbd⟩ := ho b b' hb hb'
  have he : r.s ≫ (a ≫ c) = r.s ≫ (a' ≫ d) := by
    calc
      r.s ≫ (a ≫ c) = (r.s ≫ a) ≫ c := by rw [Category.assoc]
      _ = (t.f ≫ b) ≫ c := by rw [h]
      _ = (t.f ≫ b') ≫ d := by simp only [Category.assoc, hbd]
      _ = (r.s ≫ a') ≫ d := by rw [h']
      _ = r.s ≫ (a' ≫ d) := by rw [Category.assoc]
  obtain ⟨S,u,hu,hu'⟩ := hcan r.s (a ≫ c) (a' ≫ d) r.valid he
  have he' : a ≫ (c ≫ u) = a' ≫ (d ≫ u) := by simpa only [Category.assoc] using hu'
  refine ⟨S,c ≫ u,d ≫ u,hc.2 c u hc' hu,hc.2 d u hd hu,?_,?_⟩
  · change (r.f ≫ a) ≫ (c ≫ u) = (r.f ≫ a') ≫ (d ≫ u)
    simp only [Category.assoc, he']
  · change (t.s ≫ b) ≫ (c ≫ u) = (t.s ≫ b') ≫ (d ≫ u)
    simp only [Category.assoc]
    rw [← Category.assoc b c u, ← Category.assoc b' d u, hbd]

theorem ore_associative_compatible_squares (hc : Closed W) (ho : Ore W)
    {A B D E : C} (r : Roof W A B) (t : Roof W B D) (q : Roof W D E)
    {Z V : C} (a : r.X ⟶ Z) (b : t.X ⟶ Z) (hb : W b)
    (h : r.s ≫ a = t.f ≫ b)
    (p : t.X ⟶ V) (k : q.X ⟶ V) (hk : W k)
    (j : t.s ≫ p = q.f ≫ k) :
    ∃ (U : C) (x : Z ⟶ U) (y : V ⟶ U), W y ∧ W (k ≫ y) ∧
      (t.s ≫ b) ≫ x = q.f ≫ (k ≫ y) ∧
      r.s ≫ (a ≫ x) = (t.f ≫ p) ≫ y ∧
      (r.f ≫ a) ≫ x = r.f ≫ (a ≫ x) ∧
      q.s ≫ (k ≫ y) = (q.s ≫ k) ≫ y := by
  obtain ⟨U,x,y,hy,hby⟩ := ho b p hb
  refine ⟨U,x,y,hy,hc.2 k y hk hy,?_,?_,Category.assoc _ _ _,(Category.assoc _ _ _).symm⟩
  · calc
      (t.s ≫ b) ≫ x = t.s ≫ (b ≫ x) := Category.assoc _ _ _
      _ = (t.s ≫ p) ≫ y := by rw [hby, Category.assoc]
      _ = q.f ≫ (k ≫ y) := by rw [j, Category.assoc]
  · calc
      r.s ≫ (a ≫ x) = (r.s ≫ a) ≫ x := (Category.assoc _ _ _).symm
      _ = (t.f ≫ b) ≫ x := by rw [h]
      _ = (t.f ≫ p) ≫ y := by simp only [Category.assoc, hby]

theorem generic_defect_disjunction {B P T : C} {p : B ⟶ P} {t : B ⟶ T}
    (a : P ⟶ T) (ha : p ≫ a = t)
    (h : ¬ ∀ (M : C) (b : B ⟶ M), Function.Bijective (compare a ha b)) :
    (¬ ∃ r : T ⟶ P, t ≫ r = p ∧ a ≫ r = 𝟙 P) ∨
      (∃ x y : Lift t t, x ≠ y ∧ compare a ha t x = compare a ha t y) := by
  classical
  by_cases hx : ∃ r : T ⟶ P, t ≫ r = p ∧ a ≫ r = 𝟙 P
  · right
    obtain ⟨r,hr,hl⟩ := hx
    have hR : r ≫ a ≠ 𝟙 T := fun h' =>
      h (all_comparisons_bijective_of_inverse a ha r hr hl h')
    let x : Lift t t := ⟨r ≫ a, by rw [← Category.assoc, hr, ha]⟩
    let y : Lift t t := ⟨𝟙 T, by simp⟩
    refine ⟨x,y,fun h' => hR (congrArg Subtype.val h'),?_⟩
    apply Subtype.ext
    change a ≫ (r ≫ a) = a ≫ 𝟙 T
    rw [← Category.assoc, hl]
    simp
  · exact Or.inl hx

def refineRoof (hc : Closed W) {A B Z : C} (r : Roof W A B)
    (k : r.X ⟶ Z) (hk : W k) : Roof W A B :=
  ⟨Z, r.f ≫ k, r.s ≫ k, hc.2 r.s k r.valid hk⟩

theorem one_refinement (hc : Closed W) {A B Z : C} (r : Roof W A B)
    (k : r.X ⟶ Z) (hk : W k) :
    Refines r (refineRoof W hc r k hk) := by
  refine ⟨Z,k,𝟙 Z,hk,hc.1 _,?_,?_⟩ <;> simp [refineRoof]

theorem left_roof_refinement_compat (hc : Closed W) (ho : Ore W)
    {A B D : C} (r : Roof W A B) (t : Roof W B D)
    {Z Z' : C} (a : r.X ⟶ Z) (b : t.X ⟶ Z) (hb : W b)
    (h : r.s ≫ a = t.f ≫ b)
    (k : r.X ⟶ Z') (hk : W k) :
    ∃ (U : C) (j : Z' ⟶ U) (l : Z ⟶ U), W l ∧ W (b ≫ l) ∧
      (r.s ≫ k) ≫ j = t.f ≫ (b ≫ l) ∧
      (r.f ≫ k) ≫ j = (r.f ≫ a) ≫ l := by
  obtain ⟨U,j,l,hl,hkl⟩ := ho k a hk
  refine ⟨U,j,l,hl,hc.2 b l hb hl,?_,?_⟩
  · rw [Category.assoc, hkl, ← Category.assoc, h, Category.assoc]
  · simp only [Category.assoc, hkl]

theorem right_roof_refinement_compat (hc : Closed W) (ho : TwoOre W)
    {A B D : C} (r : Roof W A B) (t : Roof W B D)
    {Z Z' : C} (a : r.X ⟶ Z) (b : t.X ⟶ Z) (hb : W b)
    (h : r.s ≫ a = t.f ≫ b)
    (k : t.X ⟶ Z') (hk : W k) :
    ∃ (U : C) (j : Z ⟶ U) (l : Z' ⟶ U), W j ∧ W l ∧ W (k ≫ l) ∧
      r.s ≫ (a ≫ j) = (t.f ≫ k) ≫ l ∧
      (t.s ≫ b) ≫ j = (t.s ≫ k) ≫ l := by
  obtain ⟨U,j,l,hj,hl,hbk⟩ := ho b k hb hk
  refine ⟨U,j,l,hj,hl,hc.2 k l hk hl,?_,?_⟩
  · rw [← Category.assoc, h, Category.assoc, hbk, ← Category.assoc]
  · simp only [Category.assoc, hbk]

universe uj vj
variable {J : Type uj} [Category.{vj} J]

/-- The actual universal property of the wide pushout at a vertex. -/
structure WideData (T : J ⥤ C) (U : J → C)
    (w : ∀ j, T.obj j ⟶ U j) (k : J) where
  obj : C
  spine : T.obj k ⟶ obj
  leg : ∀ j (_a : j ⟶ k), U j ⟶ obj
  fac : ∀ j (a : j ⟶ k), w j ≫ leg j a = T.map a ≫ spine
  desc : ∀ (M : C) (sp : T.obj k ⟶ M) (legs : ∀ j (_a : j ⟶ k), U j ⟶ M),
    (∀ j (a : j ⟶ k), w j ≫ legs j a = T.map a ≫ sp) → (obj ⟶ M)
  fac_spine : ∀ (M : C) (sp : T.obj k ⟶ M) (legs : ∀ j (_a : j ⟶ k), U j ⟶ M)
    (h : ∀ j (a : j ⟶ k), w j ≫ legs j a = T.map a ≫ sp),
    spine ≫ desc M sp legs h = sp
  fac_leg : ∀ (M : C) (sp : T.obj k ⟶ M) (legs : ∀ j (_a : j ⟶ k), U j ⟶ M)
    (h : ∀ j (a : j ⟶ k), w j ≫ legs j a = T.map a ≫ sp)
    j (a : j ⟶ k), leg j a ≫ desc M sp legs h = legs j a
  hom_ext : ∀ (M : C) (f g : obj ⟶ M), spine ≫ f = spine ≫ g →
    (∀ j (a : j ⟶ k), leg j a ≫ f = leg j a ≫ g) → f = g

variable {T : J ⥤ C} {U : J → C} {w : ∀ j, T.obj j ⟶ U j}
variable (D : ∀ k : J, WideData T U w k)

def wideMap {k l : J} (b : k ⟶ l) : (D k).obj ⟶ (D l).obj :=
  (D k).desc (D l).obj (T.map b ≫ (D l).spine)
    (fun j a => (D l).leg j (a ≫ b)) (by
      intro j a
      rw [(D l).fac j, Functor.map_comp, Category.assoc])

theorem wide_map_spine {k l : J} (b : k ⟶ l) :
    (D k).spine ≫ wideMap D b = T.map b ≫ (D l).spine := by
  exact (D k).fac_spine _ _ _ _

theorem wide_map_leg {j k l : J} (a : j ⟶ k) (b : k ⟶ l) :
    (D k).leg j a ≫ wideMap D b = (D l).leg j (a ≫ b) := by
  exact (D k).fac_leg _ _ _ _ j a

theorem wide_map_id (k : J) :
    wideMap D (𝟙 k) = 𝟙 (D k).obj := by
  apply (D k).hom_ext
  · rw [wide_map_spine]; simp
  · intro j a
    rw [wide_map_leg]; simp

theorem wide_map_comp {k l m : J} (b : k ⟶ l) (c : l ⟶ m) :
    wideMap D (b ≫ c) = wideMap D b ≫ wideMap D c := by
  apply (D k).hom_ext
  · rw [wide_map_spine, ← Category.assoc, wide_map_spine,
      Category.assoc, wide_map_spine, Functor.map_comp, Category.assoc]
  · intro j a
    calc
      (D k).leg j a ≫ wideMap D (b ≫ c) = (D m).leg j (a ≫ (b ≫ c)) := wide_map_leg D a _
      _ = (D m).leg j ((a ≫ b) ≫ c) := by rw [Category.assoc]
      _ = (D l).leg j (a ≫ b) ≫ wideMap D c := (wide_map_leg D _ c).symm
      _ = (D k).leg j a ≫ (wideMap D b ≫ wideMap D c) := by
        rw [← wide_map_leg D a b, Category.assoc]

def wideDiagram : J ⥤ C where
  obj := fun k => (D k).obj
  map := fun b => wideMap D b
  map_id := wide_map_id D
  map_comp := wide_map_comp D

def wideInclusion : T ⟶ wideDiagram D where
  app := fun k => (D k).spine
  naturality := by
    intro k l b
    exact (wide_map_spine D b).symm

theorem wide_inclusion_factors_all (k : J) :
    w k ≫ (D k).leg k (𝟙 k) = (wideInclusion D).app k := by
  rw [(D k).fac k]
  simp [wideInclusion]

end RelativeSituation
