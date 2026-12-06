import Mathlib

namespace GradeDescentCore

open CategoryTheory

section Quotients

variable {A B D E F : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

theorem equal_on_equal_quotient (q : A →+ B) (r : A →+ D)
    (hk : ∀ a, q a = 0 → r a = 0) {a a' : A} (he : q a = q a') :
    r a = r a' := by
  have hh := hk (a-a') (by rw [map_sub,he,sub_self])
  rwa [map_sub, sub_eq_zero] at hh

noncomputable def quotientFactor (q : A →+ B) (hq : Function.Surjective q)
    (r : A →+ D) (hk : ∀ a, q a = 0 → r a = 0) : B →+ D where
  toFun b := r (Classical.choose (hq b))
  map_zero' := by
    apply hk
    exact Classical.choose_spec (hq 0)
  map_add' b b' := by
    rw [← map_add]
    apply equal_on_equal_quotient q r hk
    rw [Classical.choose_spec (hq (b+b')), map_add, Classical.choose_spec (hq b),
      Classical.choose_spec (hq b')]

theorem quotientFactor_apply (q : A →+ B) (hq : Function.Surjective q)
    (r : A →+ D) (hk : ∀ a, q a = 0 → r a = 0) (a : A) :
    quotientFactor q hq r hk (q a) = r a :=
  equal_on_equal_quotient q r hk (Classical.choose_spec (hq (q a)))

theorem quotientFactor_unique (q : A →+ B) (hq : Function.Surjective q)
    (r : A →+ D) (hk : ∀ a, q a = 0 → r a = 0) (f : B →+ D)
    (hf : ∀ a, f (q a) = r a) : f = quotientFactor q hq r hk := by
  ext b
  obtain ⟨a,rfl⟩ := hq b
  rw [hf, quotientFactor_apply]

theorem quotientFactor_exists_iff (q : A →+ B) (hq : Function.Surjective q)
    (r : A →+ D) :
    (∃ f : B →+ D, ∀ a, f (q a) = r a) ↔ (∀ a, q a = 0 → r a = 0) := by
  constructor
  · rintro ⟨f,hf⟩ a ha
    rw [← hf, ha, map_zero]
  · intro hk
    exact ⟨quotientFactor q hq r hk, quotientFactor_apply q hq r hk⟩

/-- Factor an actual map through an injective presentation of its image. -/
noncomputable def imageFactor (ι : D →+ E) (hi : Function.Injective ι)
    (r : A →+ E) (hr : ∀ a, ∃ d, ι d = r a) : A →+ D where
  toFun a := Classical.choose (hr a)
  map_zero' := by
    apply hi
    calc
      ι (Classical.choose (hr 0)) = r 0 := Classical.choose_spec (hr 0)
      _ = 0 := map_zero r
      _ = ι 0 := (map_zero ι).symm
  map_add' a b := by
    apply hi
    calc
      ι (Classical.choose (hr (a+b))) = r (a+b) := Classical.choose_spec (hr (a+b))
      _ = r a + r b := map_add r a b
      _ = ι (Classical.choose (hr a)) + ι (Classical.choose (hr b)) :=
        congrArg₂ (· + ·) (Classical.choose_spec (hr a)).symm (Classical.choose_spec (hr b)).symm
      _ = ι (Classical.choose (hr a) + Classical.choose (hr b)) := (map_add ι _ _).symm

theorem imageFactor_apply (ι : D →+ E) (hi : Function.Injective ι)
    (r : A →+ E) (hr : ∀ a, ∃ d, ι d = r a) (a : A) :
    ι (imageFactor ι hi r hr a) = r a := Classical.choose_spec (hr a)

theorem imageFactor_unique (ι : D →+ E) (hi : Function.Injective ι)
    (r : A →+ E) (hr : ∀ a, ∃ d, ι d = r a) (f : A →+ D)
    (hf : ∀ a, ι (f a) = r a) : f = imageFactor ι hi r hr := by
  ext a
  apply hi
  rw [hf, imageFactor_apply]

/-- Actual kernel-to-cokernel factorization for discrepancies. -/
noncomputable def doubleFactor (q : A →+ B) (hq : Function.Surjective q)
    (ι : D →+ E) (hi : Function.Injective ι) (r : A →+ E)
    (hr : ∀ a, ∃ d, ι d = r a) (hk : ∀ a, q a = 0 → r a = 0) : B →+ D :=
  quotientFactor q hq (imageFactor ι hi r hr) (by
    intro a ha
    apply hi
    rw [map_zero,imageFactor_apply,hk a ha])

theorem doubleFactor_apply (q : A →+ B) (hq : Function.Surjective q)
    (ι : D →+ E) (hi : Function.Injective ι) (r : A →+ E)
    (hr : ∀ a, ∃ d, ι d = r a) (hk : ∀ a, q a = 0 → r a = 0) (a : A) :
    ι (doubleFactor q hq ι hi r hr hk (q a)) = r a := by
  unfold doubleFactor
  rw [quotientFactor_apply,imageFactor_apply]

theorem doubleFactor_unique (q : A →+ B) (hq : Function.Surjective q)
    (ι : D →+ E) (hi : Function.Injective ι) (r : A →+ E)
    (hr : ∀ a, ∃ d, ι d = r a) (hk : ∀ a, q a = 0 → r a = 0) (f : B →+ D)
    (hf : ∀ a, ι (f (q a)) = r a) : f = doubleFactor q hq ι hi r hr hk := by
  ext b
  obtain ⟨a,rfl⟩ := hq b
  apply hi
  rw [hf,doubleFactor_apply]

theorem universal_additive_extension_iff_retraction
    (ι : A →+ B) :
    (∀ g : A →+ A, ∃ u : B →+ A, u.comp ι = g) ↔
      ∃ r : B →+ A, r.comp ι = AddMonoidHom.id A := by
  constructor
  · intro h
    exact h (AddMonoidHom.id A)
  · rintro ⟨r,hr⟩ g
    refine ⟨g.comp r, ?_⟩
    ext x
    have hh := DFunLike.congr_fun hr x
    change r (ι x) = x at hh
    change g (r (ι x)) = g x
    rw [hh]

theorem retraction_supplies_any_grade (ι : A →+ B) (r : B →+ A)
    (hr : r.comp ι = AddMonoidHom.id A) (f : A →+ D) :
    (f.comp r).comp ι = f := by
  ext x
  change f (r (ι x)) = f x
  exact congrArg f (DFunLike.congr_fun hr x)

theorem potential_gauge_exists (d : F →+ A) (q : A →+ B)
    (hq : Function.Surjective q) (hex : ∀ a, q a = 0 ↔ ∃ x, d x = a)
    (u v : A →+ D) (he : ∀ x, u (d x) = v (d x)) :
    ∃! h : B →+ D, ∀ a, v a = u a + h (q a) := by
  let r := v-u
  have hk : ∀ a, q a = 0 → r a = 0 := by
    intro a ha
    obtain ⟨x,rfl⟩ := (hex a).mp ha
    change v (d x) - u (d x) = 0
    rw [he x, sub_self]
  let h := quotientFactor q hq r hk
  refine ⟨h, ?_, ?_⟩
  · intro a
    have hh := quotientFactor_apply q hq r hk a
    change h (q a) = v a - u a at hh
    rw [hh]
    abel
  · intro h' hh
    apply quotientFactor_unique q hq r hk h'
    intro a
    change h' (q a) = v a - u a
    rw [hh a]
    abel

end Quotients

section Cochains

universe u v w₁ w₂
variable {J : Type u} [Category.{v} J]
variable {C : J → Type w₁} {G : J → Type w₂}
  [∀ j, AddCommGroup (C j)] [∀ j, AddCommGroup (G j)]

abbrev C0 := ∀ i : J, C i →+ G i
abbrev C1 := ∀ {i j : J}, (i ⟶ j) → C i →+ G j
abbrev C2 := ∀ {i j k : J}, (i ⟶ j) → (j ⟶ k) → C i →+ G k

variable (cmap : ∀ {i j : J}, (i ⟶ j) → C i →+ C j)
  (gmap : ∀ {i j : J}, (i ⟶ j) → G i →+ G j)

def d0 (h : C0 (C:=C) (G:=G)) : C1 (C:=C) (G:=G) :=
  fun {i j} a => (gmap a).comp (h i) - (h j).comp (cmap a)

def d1 (m : C1 (C:=C) (G:=G)) : C2 (C:=C) (G:=G) :=
  fun {_ _ _} a b => (gmap b).comp (m a) - m (a ≫ b) + (m b).comp (cmap a)

def d2 (n : C2 (C:=C) (G:=G))
    {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) : C i →+ G l :=
  (gmap c).comp (n a b) - n a (b ≫ c) + n (a ≫ b) c - (n b c).comp (cmap a)

variable (cc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
    cmap (a ≫ b) = (cmap b).comp (cmap a))
  (gc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
    gmap (a ≫ b) = (gmap b).comp (gmap a))

include cc gc in
theorem d1_d0_zero (h : C0 (C:=C) (G:=G))
    {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    d1 cmap gmap (d0 cmap gmap h) a b = 0 := by
  ext x
  simp [d0,d1,cc,gc]

include cc gc in
theorem d2_d1_zero (m : C1 (C:=C) (G:=G))
    {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    d2 cmap gmap (d1 cmap gmap m) a b c = 0 := by
  ext x
  simp [d1,d2,cc,gc,Category.assoc]
  abel

theorem d0_zero_iff_natural (h : C0 (C:=C) (G:=G)) :
    (∀ {i j : J} (a : i ⟶ j), d0 cmap gmap h a = 0) ↔
      ∀ {i j : J} (a : i ⟶ j), (gmap a).comp (h i) = (h j).comp (cmap a) := by
  simp [d0, sub_eq_zero]

theorem d1_add (m n : C1 (C:=C) (G:=G))
    {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    d1 cmap gmap (fun a => m a+n a) a b =
      d1 cmap gmap m a b + d1 cmap gmap n a b := by
  ext x
  simp [d1]
  abel

theorem d0_add (h k : C0 (C:=C) (G:=G))
    {i j : J} (a : i ⟶ j) :
    d0 cmap gmap (fun i => h i+k i) a = d0 cmap gmap h a + d0 cmap gmap k a := by
  ext x
  simp [d0]
  abel

include cc gc in
theorem coboundary_change_preserves_cocycle (m : C1 (C:=C) (G:=G))
    (h : C0 (C:=C) (G:=G)) (hm : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
      d1 cmap gmap m a b = 0)
    {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    d1 cmap gmap (fun a => m a + d0 cmap gmap h a) a b = 0 := by
  rw [d1_add, hm, d1_d0_zero cmap gmap cc gc, add_zero]

theorem d2_add (m n : C2 (C:=C) (G:=G))
    {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    d2 cmap gmap (fun a b => m a b+n a b) a b c =
      d2 cmap gmap m a b c + d2 cmap gmap n a b c := by
  ext x
  simp [d2]
  abel

include cc gc in
theorem two_coboundary_change_preserves_cocycle (n : C2 (C:=C) (G:=G))
    (h : C1 (C:=C) (G:=G)) (hn : ∀ {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l),
      d2 cmap gmap n a b c = 0)
    {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    d2 cmap gmap (fun a b => n a b + d1 cmap gmap h a b) a b c = 0 := by
  rw [d2_add, hn, d2_d1_zero cmap gmap cc gc, add_zero]

end Cochains

end GradeDescentCore

namespace GradeDescentCore
open CategoryTheory

section NaturalLifts
universe u v
variable {J : Type u} [Category.{v} J]
variable {F L C G : J → Type*}
  [∀ j, AddCommGroup (F j)] [∀ j, AddCommGroup (L j)]
  [∀ j, AddCommGroup (C j)] [∀ j, AddCommGroup (G j)]

variable (D : ∀ i, F i →+ L i) (q : ∀ i, L i →+ C i)
variable (fmap : ∀ {i j : J}, (i ⟶ j) → F i →+ F j)
  (lmap : ∀ {i j : J}, (i ⟶ j) → L i →+ L j)
  (cmap : ∀ {i j : J}, (i ⟶ j) → C i →+ C j)
  (gmap : ∀ {i j : J}, (i ⟶ j) → G i →+ G j)

def LocalLift (D : ∀ i, F i →+ L i) (cost : ∀ i, F i →+ G i)
    (l : ∀ i, L i →+ G i) : Prop :=
  ∀ i x, l i (D i x) = cost i x

def IsNatural (lmap : ∀ {i j : J}, (i ⟶ j) → L i →+ L j)
    (gmap : ∀ {i j : J}, (i ⟶ j) → G i →+ G j)
    (l : ∀ i, L i →+ G i) : Prop :=
  ∀ {i j : J} (a : i ⟶ j) x, gmap a (l i x) = l j (lmap a x)

def MismatchEquation (q : ∀ i, L i →+ C i)
    (lmap : ∀ {i j : J}, (i ⟶ j) → L i →+ L j)
    (gmap : ∀ {i j : J}, (i ⟶ j) → G i →+ G j)
    (l : ∀ i, L i →+ G i) (m : C1 (C:=C) (G:=G)) : Prop :=
  ∀ {i j : J} (a : i ⟶ j) x,
    m a (q i x) = gmap a (l i x) - l j (lmap a x)

theorem local_lift_annihilates_kernel
    (cost : ∀ i, F i →+ G i) (l : ∀ i, L i →+ G i)
    (hl : LocalLift D cost l) (i : J) (x : F i) (hx : D i x = 0) :
    cost i x = 0 := by
  rw [← hl i x,hx,map_zero]

theorem actual_mismatch_exists
    (hq : ∀ i, Function.Surjective (q i))
    (hex : ∀ i x, q i x = 0 ↔ ∃ y, D i y = x)
    (hD : ∀ {i j : J} (a : i ⟶ j) x,
      lmap a (D i x) = D j (fmap a x))
    (cost : ∀ i, F i →+ G i)
    (hcost : ∀ {i j : J} (a : i ⟶ j) x, gmap a (cost i x) = cost j (fmap a x))
    (l : ∀ i, L i →+ G i) (hl : LocalLift D cost l) :
    ∃ m : C1 (C:=C) (G:=G), MismatchEquation q lmap gmap l m := by
  classical
  have hh : ∀ {i j : J} (a : i ⟶ j) (x : L i), q i x = 0 →
      ((gmap a).comp (l i) - (l j).comp (lmap a)) x = 0 := by
    intro i j a x hx
    obtain ⟨y,rfl⟩ := (hex i x).mp hx
    change gmap a (l i (D i y)) - l j (lmap a (D i y)) = 0
    rw [hl i y,hD a y,hl j (fmap a y),hcost a y,sub_self]
  refine ⟨fun {i j} a => quotientFactor (q i) (hq i)
      ((gmap a).comp (l i) - (l j).comp (lmap a)) (hh a), ?_⟩
  intro i j a x
  exact quotientFactor_apply _ _ _ _ x

theorem mismatch_zero_iff_natural
    (hq : ∀ i, Function.Surjective (q i))
    (l : ∀ i, L i →+ G i) (m : C1 (C:=C) (G:=G))
    (hm : MismatchEquation q lmap gmap l m) :
    (∀ {i j : J} (a : i ⟶ j), m a = 0) ↔ IsNatural lmap gmap l := by
  constructor
  · intro h i j a x
    have hh := hm a x
    change m a (q i x) = gmap a (l i x) - l j (lmap a x) at hh
    rw [h a,AddMonoidHom.zero_apply,eq_comm,sub_eq_zero] at hh
    exact hh
  · intro h i j a
    ext c
    obtain ⟨x,rfl⟩ := hq i c
    rw [hm a x,h a x,sub_self,AddMonoidHom.zero_apply]

theorem mismatch_cocycle
    (hq : ∀ i, Function.Surjective (q i))
    (hlc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
      lmap (a ≫ b) = (lmap b).comp (lmap a))
    (hgc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
      gmap (a ≫ b) = (gmap b).comp (gmap a))
    (hqc : ∀ {i j : J} (a : i ⟶ j) x, cmap a (q i x) = q j (lmap a x))
    (l : ∀ i, L i →+ G i) (m : C1 (C:=C) (G:=G))
    (hm : MismatchEquation q lmap gmap l m)
    {i j k : J} (a : i ⟶ j) (b : j ⟶ k) :
    d1 cmap gmap m a b = 0 := by
  ext c
  obtain ⟨x,rfl⟩ := hq i c
  change gmap b (m a (q i x)) - m (a ≫ b) (q i x) +
    m b (cmap a (q i x)) = 0
  rw [hm a x,hm (a ≫ b) x,hqc a x,hm b (lmap a x)]
  change gmap b (gmap a (l i x) - l j (lmap a x)) -
    (gmap (a ≫ b) (l i x) - l k (lmap (a ≫ b) x)) +
        (gmap b (l j (lmap a x)) - l k (lmap b (lmap a x))) = 0
  rw [hlc a b,hgc a b]
  simp

def gaugeShift (q : ∀ i, L i →+ C i) (l : ∀ i, L i →+ G i)
    (h : C0 (C:=C) (G:=G)) : ∀ i, L i →+ G i :=
  fun i => l i + (h i).comp (q i)

theorem gauge_preserves_local
    (hzero : ∀ i x, q i (D i x) = 0)
    (cost : ∀ i, F i →+ G i) (l : ∀ i, L i →+ G i)
    (hl : LocalLift D cost l) (h : C0 (C:=C) (G:=G)) :
    LocalLift D cost (gaugeShift q l h) := by
  intro i x
  change l i (D i x) + h i (q i (D i x)) = _
  rw [hl i x,hzero i x,map_zero,add_zero]

theorem all_local_lifts_are_gauge
    (hq : ∀ i, Function.Surjective (q i))
    (hex : ∀ i x, q i x = 0 ↔ ∃ y, D i y = x)
    (cost : ∀ i, F i →+ G i) (l l' : ∀ i, L i →+ G i)
    (hl : LocalLift D cost l) (hl' : LocalLift D cost l') :
    ∃ h : C0 (C:=C) (G:=G), l' = gaugeShift q l h := by
  classical
  have hh := fun i => potential_gauge_exists (D i) (q i) (hq i) (hex i)
    (l i) (l' i) (fun x => (hl i x).trans (hl' i x).symm)
  choose h hh using fun i => ExistsUnique.exists (hh i)
  refine ⟨h, ?_⟩
  funext i
  ext x
  exact hh i x

theorem gauge_unique
    (hq : ∀ i, Function.Surjective (q i))
    (l : ∀ i, L i →+ G i) (h h' : C0 (C:=C) (G:=G))
    (he : gaugeShift q l h = gaugeShift q l h') : h = h' := by
  funext i
  ext c
  obtain ⟨x,rfl⟩ := hq i c
  have hh := DFunLike.congr_fun (congrFun he i) x
  change l i x + h i (q i x) = l i x + h' i (q i x) at hh
  exact add_left_cancel hh

theorem gauge_changes_mismatch
    (hqc : ∀ {i j : J} (a : i ⟶ j) x, cmap a (q i x) = q j (lmap a x))
    (l : ∀ i, L i →+ G i) (m : C1 (C:=C) (G:=G))
    (hm : MismatchEquation q lmap gmap l m) (h : C0 (C:=C) (G:=G)) :
    MismatchEquation q lmap gmap (gaugeShift q l h) (fun a => m a + d0 cmap gmap h a) := by
  intro i j a x
  change m a (q i x) + (gmap a (h i (q i x)) - h j (cmap a (q i x))) =
    gmap a (l i x + h i (q i x)) -
      (l j (lmap a x) + h j (q j (lmap a x)))
  rw [hm a x,hqc a x,map_add]
  abel

theorem coherence_exact_criterion
    (hq : ∀ i, Function.Surjective (q i))
    (hex : ∀ i x, q i x = 0 ↔ ∃ y, D i y = x)
    (hqc : ∀ {i j : J} (a : i ⟶ j) x, cmap a (q i x) = q j (lmap a x))
    (cost : ∀ i, F i →+ G i) (l : ∀ i, L i →+ G i)
    (hl : LocalLift D cost l) (m : C1 (C:=C) (G:=G))
    (hm : MismatchEquation q lmap gmap l m) :
    (∃ l', LocalLift D cost l' ∧ IsNatural lmap gmap l') ↔
      ∃ h : C0 (C:=C) (G:=G), ∀ {i j : J} (a : i ⟶ j),
        m a + d0 cmap gmap h a = 0 := by
  constructor
  · rintro ⟨l',hl',hn⟩
    obtain ⟨h,rfl⟩ := all_local_lifts_are_gauge D q hq hex cost l l' hl hl'
    exact ⟨h,(mismatch_zero_iff_natural q lmap gmap hq _ _
      (gauge_changes_mismatch q lmap cmap gmap hqc l m hm h)).mpr hn⟩
  · rintro ⟨h,hh⟩
    refine ⟨gaugeShift q l h, gauge_preserves_local D q
      (fun i x => (hex i (D i x)).mpr ⟨x,rfl⟩) cost l hl h, ?_⟩
    exact (mismatch_zero_iff_natural q lmap gmap hq _ _
      (gauge_changes_mismatch q lmap cmap gmap hqc l m hm h)).mp hh

theorem natural_gauge_iff
    (hq : ∀ i, Function.Surjective (q i))
    (hqc : ∀ {i j : J} (a : i ⟶ j) x, cmap a (q i x) = q j (lmap a x))
    (l : ∀ i, L i →+ G i) (hn : IsNatural lmap gmap l)
    (h : C0 (C:=C) (G:=G)) :
    IsNatural lmap gmap (gaugeShift q l h) ↔ ∀ {i j : J} (a : i ⟶ j), d0 cmap gmap h a = 0 := by
  have hm : MismatchEquation q lmap gmap l (fun _ => 0) := by
    intro i j a x
    rw [hn a x,sub_self,AddMonoidHom.zero_apply]
  have hh : MismatchEquation q lmap gmap (gaugeShift q l h)
      (fun a => (0 : _ →+ _) + d0 cmap gmap h a) :=
    gauge_changes_mismatch q lmap cmap gmap hqc l (fun _ => 0) hm h
  have he := mismatch_zero_iff_natural q lmap gmap hq _ _ hh
  simpa using he.symm

end NaturalLifts
end GradeDescentCore

namespace GradeDescentCore
open CategoryTheory

section ExtensionComparisons
universe u v
variable {J : Type u} [Category.{v} J]
variable {C G E : J → Type*} [∀ j, AddCommGroup (C j)]
  [∀ j, AddCommGroup (G j)] [∀ j, AddCommGroup (E j)]
variable (ι : ∀ i, G i →+ E i) (π : ∀ i, E i →+ C i)
variable (cmap : ∀ {i j : J}, (i ⟶ j) → C i →+ C j)
  (gmap : ∀ {i j : J}, (i ⟶ j) → G i →+ G j)

abbrev ArrowLifts := ∀ {i j : J}, (i ⟶ j) → E i →+ E j

def RespectsEnds (φ : ArrowLifts (E:=E)) : Prop :=
  (∀ {i j : J} (a : i ⟶ j) x, φ a (ι i x) = ι j (gmap a x)) ∧
  (∀ {i j : J} (a : i ⟶ j) x, π j (φ a x) = cmap a (π i x))

def DefectEq (φ : ArrowLifts (E:=E)) (n : C2 (C:=C) (G:=G)) : Prop :=
  ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k) x,
    ι k (n a b (π i x)) = φ b (φ a x) - φ (a ≫ b) x

def Composes (φ : ArrowLifts (E:=E)) : Prop :=
  ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k) x,
    φ b (φ a x) = φ (a ≫ b) x

theorem actual_comparison_defect
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (hex : ∀ i x, π i x = 0 ↔ ∃ g, ι i g = x)
    (cc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
      cmap (a ≫ b) = (cmap b).comp (cmap a))
    (gc : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
      gmap (a ≫ b) = (gmap b).comp (gmap a))
    (φ : ArrowLifts (E:=E)) (hf : RespectsEnds ι π cmap gmap φ) :
    ∃ n : C2 (C:=C) (G:=G), DefectEq ι π φ n := by
  classical
  let r {i j k : J} (a : i ⟶ j) (b : j ⟶ k) : E i →+ E k :=
    (φ b).comp (φ a) - φ (a ≫ b)
  have hR : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k) x,
      ∃ g, ι k g = r a b x := by
    intro i j k a b x
    apply (hex k _).mp
    change π k (φ b (φ a x) - φ (a ≫ b) x) = 0
    rw [map_sub,hf.2 b (φ a x),hf.2 a x,hf.2 (a ≫ b) x]
    change cmap b (cmap a (π i x)) - cmap (a ≫ b) (π i x) = 0
    rw [cc a b]
    simp
  have hK : ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k) x,
      π i x = 0 → r a b x = 0 := by
    intro i j k a b x hx
    obtain ⟨g,rfl⟩ := (hex i x).mp hx
    change φ b (φ a (ι i g)) - φ (a ≫ b) (ι i g) = 0
    rw [hf.1 a g,hf.1 b (gmap a g),hf.1 (a ≫ b) g]
    change ι k (gmap b (gmap a g)) - ι k (gmap (a ≫ b) g) = 0
    rw [gc a b]
    simp
  refine ⟨fun {i j k} a b => doubleFactor (π i) (hp i) (ι k) (hi k)
    (r a b) (hR a b) (hK a b), ?_⟩
  intro i j k a b x
  exact doubleFactor_apply _ _ _ _ _ _ _ x

theorem comparison_defect_unique
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (φ : ArrowLifts (E:=E)) (n n' : C2 (C:=C) (G:=G))
    (hn : DefectEq ι π φ n) (hn' : DefectEq ι π φ n') :
    ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k), n a b = n' a b := by
  intro i j k a b
  ext c
  obtain ⟨x,rfl⟩ := hp i c
  apply hi k
  exact (hn a b x).trans (hn' a b x).symm

theorem comparison_defect_zero_iff
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (φ : ArrowLifts (E:=E)) (n : C2 (C:=C) (G:=G))
    (hn : DefectEq ι π φ n) :
    (∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k), n a b = 0) ↔ Composes φ := by
  constructor
  · intro hz i j k a b x
    have hh := hn a b x
    change ι k (n a b (π i x)) = φ b (φ a x) - φ (a ≫ b) x at hh
    rw [hz a b,AddMonoidHom.zero_apply,map_zero,eq_comm,sub_eq_zero] at hh
    exact hh
  · intro hc i j k a b
    ext c
    obtain ⟨x,rfl⟩ := hp i c
    apply hi k
    have hh := hn a b x
    change ι k (n a b (π i x)) = φ b (φ a x) - φ (a ≫ b) x at hh
    rw [hh,hc a b x,sub_self,AddMonoidHom.zero_apply,map_zero]

theorem comparison_defect_two_cocycle
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (φ : ArrowLifts (E:=E)) (hf : RespectsEnds ι π cmap gmap φ)
    (n : C2 (C:=C) (G:=G)) (hn : DefectEq ι π φ n)
    {i j k l : J} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) :
    d2 cmap gmap n a b c = 0 := by
  ext z
  obtain ⟨x,rfl⟩ := hp i z
  apply hi l
  change ι l (gmap c (n a b (π i x)) - n a (b ≫ c) (π i x) +
    n (a ≫ b) c (π i x) - n b c (cmap a (π i x))) = ι l 0
  rw [map_sub,map_add,map_sub,map_zero,← hf.1 c (n a b (π i x)),
      ← hf.2 a x]
  have h₁ := hn a b x
  have h₂ := hn a (b ≫ c) x
  have h₃ := hn (a ≫ b) c x
  have h₄ := hn b c (φ a x)
  change ι k (n a b (π i x)) = φ b (φ a x) - φ (a ≫ b) x at h₁
  change ι l (n a (b ≫ c) (π i x)) = φ (b ≫ c) (φ a x) - φ (a ≫ b ≫ c) x at h₂
  change ι l (n (a ≫ b) c (π i x)) = φ c (φ (a ≫ b) x) - φ ((a ≫ b) ≫ c) x at h₃
  change ι l (n b c (π j (φ a x))) = φ c (φ b (φ a x)) - φ (b ≫ c) (φ a x) at h₄
  rw [h₁,h₂,h₃,h₄,Category.assoc,map_sub]
  abel

def changeArrows (φ : ArrowLifts (E:=E)) (h : C1 (C:=C) (G:=G)) :
    ArrowLifts (E:=E) :=
  fun {i j} a => φ a + (ι j).comp ((h a).comp (π i))

theorem change_arrows_respects_ends
    (hz : ∀ i g, π i (ι i g) = 0)
    (φ : ArrowLifts (E:=E)) (hf : RespectsEnds ι π cmap gmap φ)
    (h : C1 (C:=C) (G:=G)) :
    RespectsEnds ι π cmap gmap (changeArrows ι π φ h) := by
  constructor
  · intro i j a x
    change φ a (ι i x) + ι j (h a (π i (ι i x))) = _
    rw [hf.1 a x,hz i x,map_zero,map_zero,add_zero]
  · intro i j a x
    change π j (φ a x + ι j (h a (π i x))) = _
    rw [map_add,hf.2 a x,hz j _,add_zero]

theorem change_arrows_changes_defect
    (hz : ∀ i g, π i (ι i g) = 0)
    (φ : ArrowLifts (E:=E)) (hf : RespectsEnds ι π cmap gmap φ)
    (n : C2 (C:=C) (G:=G)) (hn : DefectEq ι π φ n)
    (h : C1 (C:=C) (G:=G)) :
    DefectEq ι π (changeArrows ι π φ h)
      (fun a b => n a b + d1 cmap gmap h a b) := by
  intro i j k a b x
  change ι k (n a b (π i x) + (gmap b (h a (π i x)) - h (a ≫ b) (π i x) +
      h b (cmap a (π i x)))) =
    φ b (φ a x + ι j (h a (π i x))) +
      ι k (h b (π j (φ a x + ι j (h a (π i x))))) -
        (φ (a ≫ b) x + ι k (h (a ≫ b) (π i x)))
  have hn' := hn a b x
  change ι k (n a b (π i x)) = φ b (φ a x) - φ (a ≫ b) x at hn'
  rw [map_add,hn',map_add,map_sub,map_add,map_add,hf.1 b, map_add,hf.2 a,hz]
  simp only [map_zero,add_zero]
  abel

theorem all_comparisons_differ_by_cochain
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (hex : ∀ i x, π i x = 0 ↔ ∃ g, ι i g = x)
    (φ φ' : ArrowLifts (E:=E))
    (hf : RespectsEnds ι π cmap gmap φ) (hf' : RespectsEnds ι π cmap gmap φ') :
    ∃ h : C1 (C:=C) (G:=G), ∀ {i j : J} (a : i ⟶ j), φ' a = changeArrows ι π φ h a := by
  classical
  let r {i j : J} (a : i ⟶ j) : E i →+ E j := φ' a - φ a
  have hR : ∀ {i j : J} (a : i ⟶ j) x, ∃ g, ι j g = r a x := by
    intro i j a x
    apply (hex j _).mp
    change π j (φ' a x - φ a x) = 0
    rw [map_sub,hf'.2 a x,hf.2 a x,sub_self]
  have hK : ∀ {i j : J} (a : i ⟶ j) x, π i x = 0 → r a x = 0 := by
    intro i j a x hx
    obtain ⟨g,rfl⟩ := (hex i x).mp hx
    change φ' a (ι i g) - φ a (ι i g) = 0
    rw [hf'.1 a g,hf.1 a g,sub_self]
  let h {i j : J} (a : i ⟶ j) :=
    doubleFactor (π i) (hp i) (ι j) (hi j) (r a) (hR a) (hK a)
  refine ⟨h, ?_⟩
  intro i j a
  ext x
  change φ' a x = φ a x + ι j (h a (π i x))
  have he := doubleFactor_apply (π i) (hp i) (ι j) (hi j) (r a) (hR a) (hK a) x
  change ι j (h a (π i x)) = φ' a x - φ a x at he
  rw [he]
  abel

theorem comparison_coherence_exact
    (hi : ∀ i, Function.Injective (ι i)) (hp : ∀ i, Function.Surjective (π i))
    (hex : ∀ i x, π i x = 0 ↔ ∃ g, ι i g = x)
    (φ : ArrowLifts (E:=E)) (hf : RespectsEnds ι π cmap gmap φ)
    (n : C2 (C:=C) (G:=G)) (hn : DefectEq ι π φ n) :
    (∃ φ' : ArrowLifts (E:=E), RespectsEnds ι π cmap gmap φ' ∧ Composes φ') ↔
      ∃ h : C1 (C:=C) (G:=G), ∀ {i j k : J} (a : i ⟶ j) (b : j ⟶ k),
        n a b + d1 cmap gmap h a b = 0 := by
  have hz : ∀ i g, π i (ι i g) = 0 := fun i g => (hex i (ι i g)).mpr ⟨g,rfl⟩
  constructor
  · rintro ⟨φ',hf',hc⟩
    obtain ⟨h,hh⟩ := all_comparisons_differ_by_cochain ι π cmap gmap hi hp hex φ φ' hf hf'
    have hcomp : Composes (changeArrows ι π φ h) := by
      intro i j k a b x
      change changeArrows ι π φ h b (changeArrows ι π φ h a x) =
        changeArrows ι π φ h (a ≫ b) x
      rw [← hh b,← hh a,← hh (a ≫ b)]
      exact hc a b x
    exact ⟨h,(comparison_defect_zero_iff ι π hi hp _ _
      (change_arrows_changes_defect ι π cmap gmap hz φ hf n hn h)).mpr hcomp⟩
  · rintro ⟨h,hh⟩
    exact ⟨changeArrows ι π φ h, change_arrows_respects_ends ι π cmap gmap hz φ hf h,
      (comparison_defect_zero_iff ι π hi hp _ _
        (change_arrows_changes_defect ι π cmap gmap hz φ hf n hn h)).mp hh⟩

theorem normalized_change_identity
    (φ : ArrowLifts (E:=E)) (h : C1 (C:=C) (G:=G))
    (hf : ∀ i, φ (𝟙 i) = AddMonoidHom.id (E i))
    (hh : ∀ i, h (𝟙 i) = 0) (i : J) :
    changeArrows ι π φ h (𝟙 i) = AddMonoidHom.id (E i) := by
  ext x
  change φ (𝟙 i) x + ι i (h (𝟙 i) (π i x)) = x
  rw [hf i,hh i,AddMonoidHom.zero_apply,map_zero,add_zero]
  rfl

end ExtensionComparisons
end GradeDescentCore

namespace GradeDescentCore

section RelativeEvidence

variable {I P L Q C K G E F : Type*}
  [AddCommGroup I] [AddCommGroup P] [AddCommGroup L] [AddCommGroup Q]
  [AddCommGroup C] [AddCommGroup K] [AddCommGroup G] [AddCommGroup E]
  [AddCommGroup F]

/-- An authentic relative quotient square, with original prescribed section j:I→P. -/
theorem relative_square_injective
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (hi : Function.Injective i)
    (haj : ∀ x, a (j x) = i x)
    (hr : ∀ p, r p = 0 ↔ ∃ x, j x = p) :
    ∀ p p', a p = a p' → r p = r p' → p = p' := by
  intro p p' ha hrr
  have hz : r (p-p') = 0 := by rw [map_sub,hrr,sub_self]
  obtain ⟨x,hx⟩ := (hr _).mp hz
  have hh := haj x
  rw [hx,map_sub,ha,sub_self] at hh
  have hx0 : x = 0 := hi (hh.symm.trans (map_zero i).symm)
  rw [hx0,map_zero] at hx
  exact sub_eq_zero.mp hx.symm

theorem relative_square_surjective
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (q : L →+ C) (s : Q →+ C)
    (hsr : Function.Surjective r)
    (haj : ∀ x, a (j x) = i x)
    (hrj : ∀ x, r (j x) = 0)
    (hq : ∀ l, q l = 0 ↔ ∃ x, i x = l)
    (hcomm : ∀ p, q (a p) = s (r p)) :
    ∀ l y, q l = s y → ∃ p, a p = l ∧ r p = y := by
  intro l y he
  obtain ⟨p, hp⟩ := hsr y
  have hz : q (l-a p) = 0 := by rw [map_sub,hcomm p,hp,he,sub_self]
  obtain ⟨x,hx⟩ := (hq _).mp hz
  refine ⟨p+j x, ?_, ?_⟩
  · rw [map_add,haj x,hx]
    abel
  · rw [map_add,hp,hrj x,add_zero]

theorem relative_square_unique
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (q : L →+ C) (s : Q →+ C)
    (hi : Function.Injective i) (hsr : Function.Surjective r)
    (haj : ∀ x, a (j x) = i x)
    (hr : ∀ p, r p = 0 ↔ ∃ x, j x = p)
    (hq : ∀ l, q l = 0 ↔ ∃ x, i x = l)
    (hcomm : ∀ p, q (a p) = s (r p)) :
    ∀ l y, q l = s y → ∃! p, a p = l ∧ r p = y := by
  intro l y he
  obtain ⟨p,hpa,hpr⟩ := relative_square_surjective i j a r q s hsr haj
    (fun x => (hr _).mpr ⟨x,rfl⟩) hq hcomm l y he
  refine ⟨p,⟨hpa,hpr⟩,?_⟩
  rintro p' ⟨hpa',hpr'⟩
  exact relative_square_injective i j a r hi haj hr p' p
    (hpa'.trans hpa.symm) (hpr'.trans hpr.symm)

theorem relative_lift_from_quotient_section
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (q : L →+ C) (s : Q →+ C)
    (hi : Function.Injective i) (hsr : Function.Surjective r)
    (haj : ∀ x, a (j x) = i x)
    (hr : ∀ p, r p = 0 ↔ ∃ x, j x = p)
    (hq : ∀ l, q l = 0 ↔ ∃ x, i x = l)
    (hcomm : ∀ p, q (a p) = s (r p))
    (t : C →+ Q) (ht : ∀ c, s (t c) = c) :
    ∃ v : L →+ P, (∀ l, a (v l) = l) ∧
      (∀ l, r (v l) = t (q l)) ∧ (∀ x, v (i x) = j x) := by
  classical
  have hex : ∀ l, ∃ p, a p = l ∧ r p = t (q l) := by
    intro l
    exact ExistsUnique.exists (relative_square_unique i j a r q s hi hsr haj hr hq hcomm
      l (t (q l)) (ht _).symm)
  choose v hv using hex
  have hinj := relative_square_injective i j a r hi haj hr
  let vh : L →+ P :=
    { toFun := v
      map_zero' := by
        apply hinj
        · rw [(hv 0).1,map_zero]
        · rw [(hv 0).2,map_zero,map_zero,map_zero]
      map_add' l l' := by
        apply hinj
        · rw [(hv (l+l')).1,map_add,(hv l).1,(hv l').1]
        · rw [(hv (l+l')).2,map_add,map_add,map_add,(hv l).2,(hv l').2] }
  refine ⟨vh, fun l => (hv l).1, fun l => (hv l).2, ?_⟩
  intro x
  apply hinj
  · exact (hv (i x)).1.trans (haj x).symm
  · change r (v (i x)) = r (j x)
    rw [(hv (i x)).2,(hq (i x)).mpr ⟨x,rfl⟩,map_zero,(hr (j x)).mpr ⟨x,rfl⟩]

theorem quotient_section_from_relative_lift
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (q : L →+ C) (s : Q →+ C)
    (hsq : Function.Surjective q)
    (hrj : ∀ x, r (j x) = 0)
    (hq : ∀ l, q l = 0 ↔ ∃ x, i x = l)
    (hcomm : ∀ p, q (a p) = s (r p))
    (v : L →+ P) (hva : ∀ l, a (v l) = l)
    (hvj : ∀ x, v (i x) = j x) :
    ∃ t : C →+ Q, ∀ c, s (t c) = c := by
  have hk : ∀ l, q l = 0 → (r.comp v) l = 0 := by
    intro l hl
    obtain ⟨x,rfl⟩ := (hq l).mp hl
    change r (v (i x)) = 0
    rw [hvj x,hrj x]
  refine ⟨quotientFactor q hsq (r.comp v) hk, ?_⟩
  intro c
  obtain ⟨l,rfl⟩ := hsq c
  rw [quotientFactor_apply]
  change s (r (v l)) = q l
  rw [← hcomm (v l),hva l]

theorem relative_lift_iff_quotient_split
    (i : I →+ L) (j : I →+ P) (a : P →+ L) (r : P →+ Q)
    (q : L →+ C) (s : Q →+ C)
    (hi : Function.Injective i) (hsr : Function.Surjective r)
    (hsq : Function.Surjective q)
    (haj : ∀ x, a (j x) = i x)
    (hr : ∀ p, r p = 0 ↔ ∃ x, j x = p)
    (hq : ∀ l, q l = 0 ↔ ∃ x, i x = l)
    (hcomm : ∀ p, q (a p) = s (r p)) :
    (∃ v : L →+ P, (∀ l, a (v l) = l) ∧ (∀ x, v (i x) = j x)) ↔
      ∃ t : C →+ Q, ∀ c, s (t c) = c := by
  constructor
  · rintro ⟨v,hva,hvj⟩
    exact quotient_section_from_relative_lift i j a r q s hsq
      (fun x => (hr _).mpr ⟨x,rfl⟩) hq hcomm v hva hvj
  · rintro ⟨t,ht⟩
    obtain ⟨v,hva,_,hvj⟩ := relative_lift_from_quotient_section i j a r q s hi
      hsr haj hr hq hcomm t ht
    exact ⟨v,hva,hvj⟩

theorem evidence_lift_gauge
    (d : F →+ L) (q : L →+ C) (hq : Function.Surjective q)
    (hex : ∀ l, q l = 0 ↔ ∃ x, d x = l)
    (ι : K →+ E) (hi : Function.Injective ι) (π : E →+ G)
    (he : ∀ e, π e = 0 ↔ ∃ k, ι k = e)
    (u v : L →+ E)
    (hs : ∀ l, π (u l) = π (v l))
    (ho : ∀ x, u (d x) = v (d x)) :
    ∃! h : C →+ K, ∀ l, v l = u l + ι (h (q l)) := by
  let r := v-u
  have hR : ∀ l, ∃ k, ι k = r l := by
    intro l
    apply (he _).mp
    change π (v l-u l) = 0
    rw [map_sub,hs l,sub_self]
  have hK : ∀ l, q l = 0 → r l = 0 := by
    intro l hl
    obtain ⟨x,rfl⟩ := (hex l).mp hl
    change v (d x)-u (d x) = 0
    rw [ho x,sub_self]
  let h := doubleFactor q hq ι hi r hR hK
  refine ⟨h, ?_, ?_⟩
  · intro l
    have hh := doubleFactor_apply q hq ι hi r hR hK l
    change ι (h (q l)) = v l-u l at hh
    rw [hh]
    abel
  · intro h' hh
    apply doubleFactor_unique q hq ι hi r hR hK h'
    intro l
    change ι (h' (q l)) = v l-u l
    rw [hh l]
    abel

end RelativeEvidence

section SharpExamples

variable {G : Type*} [AddCommGroup G]

/-- Three binary native coordinates constrained by even parity:
    the exact cost extension condition over any abelian grade. -/
theorem parity_grade_exact (c0 c1 c2 c3 : G) :
    (∃ a0 a1 b0 b1 d0 d1 : G,
      c0 = a0+b0+d0 ∧ c1 = a0+b1+d1 ∧
      c2 = a1+b0+d1 ∧ c3 = a1+b1+d0) ↔
      ∃ x : G, x+x = c2+c3-c1-c0 := by
  constructor
  · rintro ⟨a0,a1,b0,b1,d0,d1,h0,h1,h2,h3⟩
    refine ⟨a1-a0,?_⟩
    rw [h2,h3,h1,h0]
    abel
  · rintro ⟨x,hx⟩
    refine ⟨c0,c0+x,0,c3-c0-x,0,c2-c0-x,?_⟩
    constructor
    · abel
    constructor
    · calc
        c1 = c2+c3-c0-(x+x) := by rw [hx]; abel
        _ = c0+(c3-c0-x)+(c2-c0-x) := by abel
    constructor <;> abel

theorem parity_integer_failure :
    ¬ ∃ a0 a1 b0 b1 d0 d1 : ℤ,
      1 = a0+b0+d0 ∧ (0 : ℤ) = a0+b1+d1 ∧
      0 = a1+b0+d1 ∧ 0 = a1+b1+d0 := by
  intro h
  obtain ⟨x,hx⟩ := (parity_grade_exact (1:ℤ) 0 0 0).mp h
  omega

theorem parity_rational_success (c0 c1 c2 c3 : ℚ) :
    ∃ a0 a1 b0 b1 d0 d1 : ℚ,
      c0 = a0+b0+d0 ∧ c1 = a0+b1+d1 ∧
      c2 = a1+b0+d1 ∧ c3 = a1+b1+d0 := by
  apply (parity_grade_exact c0 c1 c2 c3).mpr
  exact ⟨(c2+c3-c1-c0)/2,by ring⟩

theorem parity_binary_evidence_failure :
    ¬ ∃ a0 a1 b0 b1 d0 d1 : ZMod 2,
      1 = a0+b0+d0 ∧ (0 : ZMod 2) = a0+b1+d1 ∧
      0 = a1+b0+d1 ∧ 0 = a1+b1+d0 := by
  intro h
  obtain ⟨x,hx⟩ := (parity_grade_exact (1:ZMod 2) 0 0 0).mp h
  have hne : ∀ x : ZMod 2, x+x ≠ -1 := by decide
  exact hne x (by simpa using hx)

theorem parity_all_pair_projections (a b : ZMod 2) : ∃ d : ZMod 2, a+b+d = 0 :=
  ⟨-(a+b), add_neg_cancel _⟩

theorem parity_actual_missing_tuple : (0 : ZMod 2)+0+1 ≠ 0 := by decide

theorem cyclic_extension_individual_lifts (k : Fin 3) :
    (4+9*(k:ℕ)) % 9 = 4 ∧ (4+9*(k:ℕ)) % 3 = 1 := by
  omega

theorem cyclic_extension_no_order_three_lift (a : Fin 27)
    (ha : a.val % 9 = 4) : a.val ^ 3 % 27 = 10 := by
  have hh : ∀ a : Fin 27, a.val % 9 = 4 → a.val ^ 3 % 27 = 10 := by decide
  exact hh a ha

theorem cyclic_extension_action_impossible :
    ¬ ∃ a : Fin 27, a.val % 9 = 4 ∧ a.val ^ 3 % 27 = 1 := by
  rintro ⟨a,ha,hc⟩
  have hh := cyclic_extension_no_order_three_lift a ha
  omega

theorem evidence_scalar_gauge_dependent :
    (∃ t : ZMod 4, 2*t = 2 ∧ t.val % 2 = 1) ∧
    ¬ (∃ t : ZMod 4, 2*t = 2 ∧ t.val % 2 = 0) := by
  decide

theorem transport_span_distinct_costs :
    ¬ ∃ (u v : Bool → ℚ), u true + v false = 1 ∧ u true + v false = 2 := by
  rintro ⟨u,v,h1,h2⟩
  linarith

theorem transport_target_local_lifts (k : ℚ) :
    ∃ (u v : Bool → ℚ), u false + v false = 0 ∧ u true + v true = 0 ∧
      u true + v false = k ∧ u false + v true = -k := by
  exact ⟨fun a => if a then k else 0,fun b => if b then -k else 0,by simp,
    by simp,by simp,by simp⟩

end SharpExamples

end GradeDescentCore
