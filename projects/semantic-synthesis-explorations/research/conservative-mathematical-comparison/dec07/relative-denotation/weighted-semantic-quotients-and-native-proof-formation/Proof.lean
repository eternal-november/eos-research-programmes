import Mathlib

open CategoryTheory
universe u v

namespace WeightedNative

section Image
variable {C : Type u} [Category.{v} C]

theorem strong_image_factor_unique {A B X Y : C} (e : A ⟶ B) [StrongEpi e]
    (m : X ⟶ Y) [Mono m] (f : A ⟶ X) (g : B ⟶ Y)
    (h : f ≫ m = e ≫ g) :
    ∃! l : B ⟶ X, e ≫ l = f ∧ l ≫ m = g := by
  let sq : CommSq f e m g := ⟨h⟩
  letI : HasLiftingProperty e m := StrongEpi.llp m
  letI : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  refine ⟨sq.lift,⟨sq.fac_left,sq.fac_right⟩,?_⟩
  intro l hl
  exact (cancel_mono m).mp (hl.2.trans sq.fac_right.symm)

theorem image_equals_coherent_iff_strong_epi {A I C' : C}
    (e : A ⟶ I) [StrongEpi e] (m : I ⟶ C') [Mono m] :
    IsIso m ↔ StrongEpi (e ≫ m) := by
  constructor
  · intro h
    letI : IsIso m := h
    infer_instance
  · intro h
    letI : StrongEpi (e ≫ m) := h
    haveI : StrongEpi m := strongEpi_of_strongEpi e m
    exact isIso_of_mono_of_strongEpi m

theorem image_factorization_unique {A B I J : C}
    (e : A ⟶ I) [StrongEpi e] (m : I ⟶ B) [Mono m]
    (f : A ⟶ J) [StrongEpi f] (n : J ⟶ B) [Mono n]
    (h : e ≫ m = f ≫ n) :
    ∃ iso : I ≅ J, e ≫ iso.hom = f ∧ iso.hom ≫ n = m := by
  obtain ⟨p,hp,_⟩ := strong_image_factor_unique e n f m h.symm
  obtain ⟨q,hq,_⟩ := strong_image_factor_unique f m e n h
  have h1 : p ≫ q = 𝟙 I := by
    apply (cancel_mono m).mp
    rw [Category.assoc,hq.2,hp.2,Category.id_comp]
  have h2 : q ≫ p = 𝟙 J := by
    apply (cancel_mono n).mp
    rw [Category.assoc,hp.2,hq.2,Category.id_comp]
  exact ⟨⟨p,q,h1,h2⟩,hp⟩

theorem two_monics_joint_exactness {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    [Mono f] [Mono g] (h : IsIso (f ≫ g)) :
    IsIso f ∧ IsIso g := by
  letI : IsIso (f ≫ g) := h
  haveI : StrongEpi g := strongEpi_of_strongEpi f g
  have hg : IsIso g := isIso_of_mono_of_strongEpi g
  letI : IsIso g := hg
  have h' : f = (f ≫ g) ≫ inv g := by simp
  have hf : IsIso f := by rw [h']; infer_instance
  exact ⟨hf,hg⟩

theorem mono_composite_iso_implies_exact {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    [Mono g] (h : IsIso (f ≫ g)) :
    IsIso f ∧ IsIso g := by
  letI : IsIso (f ≫ g) := h
  haveI : StrongEpi g := strongEpi_of_strongEpi f g
  have hg : IsIso g := isIso_of_mono_of_strongEpi g
  letI : IsIso g := hg
  have h' : f = (f ≫ g) ≫ inv g := by simp
  have hf : IsIso f := by rw [h']; infer_instance
  exact ⟨hf,hg⟩

def identityArrowHom {X A B : C} (q : A ⟶ B) :
    (Arrow.mk (𝟙 X) ⟶ Arrow.mk q) ≃ (X ⟶ A) where
  toFun h := h.left
  invFun f := Arrow.homMk f (f ≫ q) (by simp)
  left_inv h := by
    apply Arrow.hom_ext
    · rfl
    · have hh := Arrow.w h
      simpa using hh
  right_inv f := rfl

theorem arrow_target_realizes_native_map {X A B : C} (q : A ⟶ B)
    (h : Arrow.mk (𝟙 X) ⟶ Arrow.mk q) :
    h.right = identityArrowHom q h ≫ q := by
  have hh := Arrow.w h
  exact (by simpa [identityArrowHom] using hh.symm)

theorem arrow_target_realizes_all_points {X A B : C} (q : A ⟶ B)
    (f : X ⟶ A) :
    ((identityArrowHom q).symm f).right = f ≫ q := rfl

theorem arrow_target_image_iff {X A B : C} (q : A ⟶ B) (b : X ⟶ B) :
    (∃ h : Arrow.mk (𝟙 X) ⟶ Arrow.mk q, h.right = b) ↔
      ∃ f : X ⟶ A, f ≫ q = b := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨identityArrowHom q h,(arrow_target_realizes_native_map q h).symm.trans hh⟩
  · rintro ⟨f,hf⟩
    exact ⟨(identityArrowHom q).symm f,(arrow_target_realizes_all_points q f).trans hf⟩

end Image

section Pointwise
variable {J : Type*} {H I : J → Type*}
variable (e : ∀ j, H j → I j)
variable (P : (∀ j,H j) → Prop) (Q : (∀ j,I j) → Prop)
variable (hQ : ∀ x, P x → Q (fun j => e j (x j)))

def coherentMap : {x : ∀ j,H j // P x} → {y : ∀ j,I j // Q y} :=
  fun x => ⟨fun j => e j (x.val j), hQ _ x.property⟩

theorem coherent_surj_iff_repair :
    Function.Surjective (coherentMap e P Q hQ) ↔
      ∀ y, Q y → ∃ x, P x ∧ ∀ j, e j (x j) = y j := by
  constructor
  · intro hs y hy
    obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
    exact ⟨x.val,x.property,fun j => congrFun (congrArg Subtype.val hx) j⟩
  · intro hr y
    obtain ⟨x,hx,he⟩ := hr y.val y.property
    exact ⟨⟨x,hx⟩,Subtype.ext (funext he)⟩

theorem coherent_inj_iff_no_erasure :
    Function.Injective (coherentMap e P Q hQ) ↔
    ∀ x x', P x → P x' → (∀ j, e j (x j) = e j (x' j)) → x = x' := by
  constructor
  · intro hi x x' h h' he
    exact congrArg Subtype.val (hi (a₁ := ⟨x,h⟩) (a₂ := ⟨x',h'⟩)
      (Subtype.ext (funext he)))
  · intro hi x x' he
    exact Subtype.ext (hi _ _ x.property x'.property
      (fun j => congrFun (congrArg Subtype.val he) j))

theorem coherent_exact_iff_two_defects :
    Function.Bijective (coherentMap e P Q hQ) ↔
      (∀ y, Q y → ∃ x, P x ∧ ∀ j, e j (x j) = y j) ∧
      (∀ x x', P x → P x' → (∀ j, e j (x j) = e j (x' j)) → x = x') := by
  rw [Function.Bijective,coherent_surj_iff_repair,coherent_inj_iff_no_erasure,and_comm]

theorem pointwise_surj_not_coherent :
    (∀ _ : PUnit, Function.Surjective (fun _ : Bool => PUnit.unit)) ∧
    ¬ Function.Surjective
      (fun x : {b : Bool // b = !b} => (PUnit.unit)) := by
  refine ⟨fun _ z => ⟨false,Subsingleton.elim _ _⟩,?_⟩
  intro hs
  obtain ⟨⟨b,hb⟩,_⟩ := hs PUnit.unit
  cases b <;> simp at hb

theorem liftable_coherence_of_sections (s : ∀ j,I j → H j)
    (hs : ∀ j y, e j (s j y) = y)
    (hc : ∀ y, Q y → P (fun j => s j (y j))) :
    Function.Surjective (coherentMap e P Q hQ) := by
  rw [coherent_surj_iff_repair]
  exact fun y hy => ⟨fun j => s j (y j),hc y hy,fun j => hs j (y j)⟩

theorem coherent_inj_from_pointwise_inj (he : ∀ j, Function.Injective (e j)) :
    Function.Injective (coherentMap e P Q hQ) := by
  rw [coherent_inj_iff_no_erasure]
  exact fun x x' _ _ h => funext (fun j => he j (h j))

end Pointwise

section Projectivity
variable {W X Y : Type*}

def mapFamilies (e : X → Y) : (W → X) → (W → Y) := fun f => e ∘ f

theorem mapFamilies_surj_of_surj (e : X → Y) (he : Function.Surjective e) :
    Function.Surjective (mapFamilies (W := W) e) := by
  intro b
  exact ⟨fun w => Classical.choose (he (b w)),
    funext (fun w => Classical.choose_spec (he (b w)))⟩

theorem projective_retract {A B : Type*} (i : A → B) (r : B → A)
    (h : ∀ a, r (i a) = a)
    (e : X → Y)
    (he : Function.Surjective (mapFamilies (W := B) e)) :
    Function.Surjective (mapFamilies (W := A) e) := by
  intro a
  obtain ⟨f,hf⟩ := he (a ∘ r)
  refine ⟨f ∘ i,funext (fun x => ?_)⟩
  have hh := congrFun hf (i x)
  change e (f (i x)) = a (r (i x)) at hh
  exact hh.trans (congrArg a (h x))

theorem projective_sum {J : Type*} (A : J → Type*) (e : X → Y)
    (he : ∀ j, Function.Surjective (mapFamilies (W := A j) e)) :
    Function.Surjective (mapFamilies (W := Sigma A) e) := by
  intro b
  let hs := fun j => he j (fun x => b ⟨j,x⟩)
  refine ⟨fun z => Classical.choose (hs z.1) z.2,?_⟩
  funext z
  exact congrFun (Classical.choose_spec (hs z.1)) z.2

theorem projectivity_splits_cover (e : X → W)
    (h : Function.Surjective (mapFamilies (W := W) e)) :
    ∃ s : W → X, ∀ w, e (s w) = w := by
  obtain ⟨s,hs⟩ := h id
  exact ⟨s,fun w => congrFun hs w⟩

theorem exact_all_family_points_iff_map_exact (e : X → Y) :
    (Function.Bijective (mapFamilies (W := PUnit) e)) ↔ Function.Bijective e := by
  constructor
  · intro h
    constructor
    · intro x x' hh
      have h' := h.1 (a₁ := fun _ => x) (a₂ := fun _ => x') (funext (fun _ => hh))
      exact congrFun h' PUnit.unit
    · intro y
      obtain ⟨f,hf⟩ := h.2 (fun _ => y)
      exact ⟨f PUnit.unit,congrFun hf PUnit.unit⟩
  · intro h
    exact ⟨fun f g he => funext (fun w => h.1 (congrFun he w)),
      mapFamilies_surj_of_surj e h.2⟩

end Projectivity

section RelativeRecords
variable {X Y A B G : Type*}
variable (e : X → Y) (d : A → B) (p : X → A) (q : Y → B)
variable (comm : ∀ x,q (e x) = d (p x)) (a : G → A)

def RawRecord := {r : G → X // ∀ g,p (r g) = a g}
def SemanticRecord := {s : G → Y // ∀ g,q (s g) = d (a g)}

def recordComparison : RawRecord p a → SemanticRecord d q a :=
  fun r => ⟨e ∘ r.val, fun g => (comm (r.val g)).trans (congrArg d (r.property g))⟩

theorem parameter_record_exact_iff :
    Function.Bijective (recordComparison e d p q comm a) ↔
      (∀ s : G → Y, (∀ g, q (s g) = d (a g)) →
        ∃ r : G → X, e ∘ r = s) ∧
      (∀ r : G → X, (∀ g, q (e (r g)) = d (a g)) →
        ∃ r' : G → X, (∀ g,p (r' g) = a g) ∧ e ∘ r' = e ∘ r) ∧
      (∀ r r' : G → X, (∀ g,p (r g) = a g) → (∀ g,p (r' g) = a g) →
        e ∘ r = e ∘ r' → r = r') := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro s hs
      obtain ⟨r,hr⟩ := h.2 ⟨s,hs⟩
      exact ⟨r.val,congrArg Subtype.val hr⟩
    · intro r hr
      obtain ⟨r',hr'⟩ := h.2 ⟨e ∘ r,hr⟩
      exact ⟨r'.val,r'.property,congrArg Subtype.val hr'⟩
    · intro r r' hr hr' he
      exact congrArg Subtype.val (h.1 (a₁ := ⟨r,hr⟩) (a₂ := ⟨r',hr'⟩)
        (Subtype.ext he))
  · rintro ⟨hc,hr,hi⟩
    constructor
    · intro r r' he
      exact Subtype.ext (hi _ _ r.property r'.property (congrArg Subtype.val he))
    · intro s
      obtain ⟨r,her⟩ := hc s.val s.property
      obtain ⟨r',hr',he⟩ := hr r (fun g => by
        have hh := congrFun her g
        exact (congrArg q hh).trans (s.property g))
      exact ⟨⟨r',hr'⟩,Subtype.ext (he.trans her)⟩

include comm in
theorem faithful_boundary_gives_repair (hd : Function.Injective d) :
    ∀ r : G → X, (∀ g,q (e (r g)) = d (a g)) →
      ∃ r' : G → X, (∀ g,p (r' g) = a g) ∧ e ∘ r' = e ∘ r :=
  fun r hr => ⟨r,fun g => hd ((comm (r g)).symm.trans (hr g)),rfl⟩

theorem faithful_record_gives_identity (he : Function.Injective e) :
    ∀ r r' : G → X, e ∘ r = e ∘ r' → r = r' :=
  fun _ _ hr => funext (fun g => he (congrFun hr g))

theorem actual_fixed_mark_required :
    (∃ s : PUnit → Bool, ∃ scalar : PUnit → Bool,
      (∀ g,s g = scalar g) ∧ ¬ (∀ g,s g = false)) := by
  exact ⟨fun _ => true,fun _ => true,fun _ => rfl,fun h => by
    have hh := h PUnit.unit
    cases hh⟩

end RelativeRecords

section ExactSequence
variable {K H I N M : Type*}
variable [AddGroup K] [AddGroup H] [AddGroup I] [AddGroup N] [AddGroup M]
variable (a : K →+ H) (b : H →+ I) (c : I →+ N) (d : N →+ M)

theorem left_defect_iff_zero_image (h : Function.Exact a b) :
    Function.Injective b ↔ ∀ x, a x = 0 := by
  constructor
  · intro hi x
    apply hi
    rw [b.map_zero]
    exact (h (a x)).2 ⟨x,rfl⟩
  · intro hz x y hxy
    have h0 : b (x - y) = 0 := by rw [map_sub,hxy,sub_self]
    obtain ⟨k,hk⟩ := (h (x-y)).1 h0
    exact sub_eq_zero.mp (hk ▸ hz k)

theorem right_defect_iff_zero_next_image (h : Function.Exact b c) :
    Function.Surjective b ↔ ∀ x,c x = 0 := by
  constructor
  · intro hs x
    exact (h x).2 (hs x)
  · intro hz x
    exact (h x).1 (hz x)

theorem zero_next_image_iff_next_inj (h : Function.Exact c d) :
    (∀ x,c x = 0) ↔ Function.Injective d := by
  exact (left_defect_iff_zero_image c d h).symm

theorem exact_middle_iff_two_obstructions (hab : Function.Exact a b)
    (hbc : Function.Exact b c) (hcd : Function.Exact c d) :
    Function.Bijective b ↔ (∀ k,a k = 0) ∧ Function.Injective d := by
  rw [Function.Bijective,left_defect_iff_zero_image a b hab,
    right_defect_iff_zero_next_image b c hbc,zero_next_image_iff_next_inj c d hcd]

theorem at_initial_degree_inj_iff_zero_kernel (ha : Function.Injective a)
    (hab : Function.Exact a b) :
    Function.Injective b ↔ ∀ k : K,k = 0 := by
  rw [left_defect_iff_zero_image a b hab]
  exact ⟨fun h k => ha ((h k).trans a.map_zero.symm),fun h k => by rw [h k,a.map_zero]⟩

theorem adjacent_exact_grade_kills_kernel (h0 : Function.Surjective b)
    (hbc : Function.Exact b c) (hcd : Function.Exact c d)
    (hd : ∀ n,d n = 0) : ∀ n : N,n = 0 := by
  intro n
  obtain ⟨i,hi⟩ := (hcd n).1 (hd n)
  have hc := (right_defect_iff_zero_next_image b c hbc).mp h0 i
  exact hi.symm.trans hc

theorem exact_separation_not_inj {A B : Type*}
    [AddGroup A] [AddGroup B] (q : A →+ B)
    (x : A) (hx : x ≠ 0) (hq : q x = 0) :
    ¬ Function.Injective q := by
  intro h
  exact hx (h (hq.trans q.map_zero.symm))

end ExactSequence

section ModularCounterexample

def modFourTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

theorem modFourTwo_surj : Function.Surjective modFourTwo := by
  intro x
  fin_cases x
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩

theorem modFourTwo_not_inj : ¬ Function.Injective modFourTwo := by
  intro h
  have he : modFourTwo 0 = modFourTwo 2 := by decide
  have h' := h he
  exact (by decide : (0 : ZMod 4) ≠ 2) h'

theorem two_torsion_collapses (f : ZMod 2 →+ ZMod 4) :
    modFourTwo (f 1) = 0 := by
  have h : f 1 + f 1 = 0 := by
    rw [← f.map_add]
    have he : (1 : ZMod 2) + 1 = 0 := by decide
    rw [he,f.map_zero]
  generalize h1 : f 1 = x at h ⊢
  fin_cases x
  · decide
  · exact False.elim ((by decide : (1 : ZMod 4) + 1 ≠ 0) h)
  · decide
  · exact False.elim ((by decide : (3 : ZMod 4) + 3 ≠ 0) h)

theorem weighted_cotensor_no_lift :
    ¬ ∃ f : ZMod 2 →+ ZMod 4, modFourTwo.comp f = AddMonoidHom.id (ZMod 2) := by
  rintro ⟨f,hf⟩
  have hh : modFourTwo (f 1) = 1 := by
    exact DFunLike.congr_fun hf 1
  have he := (two_torsion_collapses f).symm.trans hh
  exact (by decide : (0 : ZMod 2) ≠ 1) he

theorem split_cover_preserves_all_additive_weights {W A B : Type*}
    [AddGroup W] [AddGroup A] [AddGroup B]
    (q : A →+ B) (r : B →+ A) (h : ∀ b,q (r b) = b) :
    Function.Surjective (fun f : W →+ A => q.comp f) := by
  intro g
  exact ⟨r.comp g, DFunLike.ext _ _ (fun w => h (g w))⟩

end ModularCounterexample

section RelativeAdditive
variable {A B : Type*} [AddGroup A] [AddGroup B]

def torsorTranslate (f : A →+ B) (x : A) :
    {k : A // f k = 0} ≃ {y : A // f y = f x} where
  toFun k := ⟨k.val + x,by rw [map_add,k.property,zero_add]⟩
  invFun y := ⟨y.val - x,by rw [map_sub,y.property,sub_self]⟩
  left_inv k := Subtype.ext (add_sub_cancel_right k.val x)
  right_inv y := Subtype.ext (sub_add_cancel y.val x)

theorem lifts_are_torsor (f : A →+ B) (x : A) :
    Nonempty ({k : A // f k = 0} ≃ {y : A // f y = f x}) :=
  ⟨torsorTranslate f x⟩

theorem native_difference_iff (f : A →+ B) (x y : A) :
    f x = f y ↔ f (x-y) = 0 := by rw [map_sub,sub_eq_zero]

theorem lift_ambiguity_trivial_iff (f : A →+ B) (x : A) :
    (∀ y : A, f y = f x → y = x) ↔ Function.Injective f := by
  constructor
  · intro h y z he
    have hz : f ((y-z)+x) = f x := by rw [map_add,map_sub,he,sub_self,zero_add]
    have hn := h ((y-z)+x) hz
    have hk : y-z = 0 := by
      have eq' := congrArg (fun q : A => q-x) hn
      simpa using eq'
    exact sub_eq_zero.mp hk
  · intro h y hy
    exact h hy

end RelativeAdditive

section GradedExactness
variable (K H I : ℕ → Type*) [∀ n, AddGroup (K n)] [∀ n, AddGroup (H n)]
variable [∀ n, AddGroup (I n)]
variable (a : ∀ n, K n →+ H n) (b : ∀ n, H n →+ I n)
variable (c : ∀ n, I n →+ K (n+1))
variable (hab : ∀ n, Function.Exact (a n) (b n))
variable (hbc : ∀ n, Function.Exact (b n) (c n))
variable (hcd : ∀ n, Function.Exact (c n) (a (n+1)))
variable (h0 : Function.Injective (a 0))

include hab hbc hcd h0

theorem finite_grade_exact_iff (n : ℕ) :
    (∀ d ≤ n, Function.Bijective (b d)) ↔
    (∀ d ≤ n, ∀ k : K d,k = 0) ∧ Function.Injective (a (n+1)) := by
  constructor
  · intro he
    refine ⟨?_,((exact_middle_iff_two_obstructions (a n) (b n) (c n)
      (a (n+1)) (hab n) (hbc n) (hcd n)).mp (he n le_rfl)).2⟩
    intro d hd k
    have hz := (left_defect_iff_zero_image (a d) (b d) (hab d)).mp (he d hd).1 k
    have hi : Function.Injective (a d) := by
      cases d with
      | zero => exact h0
      | succ d =>
        exact ((exact_middle_iff_two_obstructions (a d) (b d) (c d)
          (a (d+1)) (hab d) (hbc d) (hcd d)).mp (he d (by omega))).2
    exact hi (hz.trans (a d).map_zero.symm)
  · rintro ⟨hz,hi⟩ d hd
    rw [exact_middle_iff_two_obstructions (a d) (b d) (c d)
      (a (d+1)) (hab d) (hbc d) (hcd d)]
    refine ⟨fun k => by rw [hz d hd k,(a d).map_zero],?_⟩
    by_cases hdn : d+1 ≤ n
    · intro x y _
      exact (hz (d+1) hdn x).trans (hz (d+1) hdn y).symm
    · have he : d = n := by omega
      subst d
      exact hi

theorem all_grade_exact_iff :
    (∀ d, Function.Bijective (b d)) ↔ ∀ d, ∀ k : K d,k = 0 := by
  constructor
  · intro h d
    exact ((finite_grade_exact_iff K H I a b c hab hbc hcd h0 d).mp
      (fun e _ => h e)).1 d le_rfl
  · intro h d
    apply ((finite_grade_exact_iff K H I a b c hab hbc hcd h0 d).mpr
      ⟨fun e _ => h e,fun x y _ => (h (d+1) x).trans (h (d+1) y).symm⟩) d le_rfl

end GradedExactness

end WeightedNative
