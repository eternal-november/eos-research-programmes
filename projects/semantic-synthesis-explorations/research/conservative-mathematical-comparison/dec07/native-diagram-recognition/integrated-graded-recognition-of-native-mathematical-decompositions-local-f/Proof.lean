import Mathlib
set_option autoImplicit false

namespace NativeRecognition
section LocalTransport
variable {M N : Type*} [Monoid M] [Monoid N]
variable (f : M →* N)
variable (J A B : Submonoid M)

abbrev Tuple := A × B
def prod (p : Tuple A B) : M := p.1.val * p.2.val

def Slide (p q : Tuple A B) : Prop :=
  ∃ j ∈ J, q.1.val = p.1.val*j ∧ p.2.val = j*q.2.val

def ComponentExact : Prop :=
  (∀ z : M, ∃ p : Tuple A B, prod A B p = z) ∧
  ∀ p q : Tuple A B, prod A B p = prod A B q → Relation.EqvGen (Slide J A B) p q

def MapTuple (p : Tuple A B) : Tuple (A.map f) (B.map f) :=
  (⟨f p.1.val,⟨p.1.val,p.1.property,rfl⟩⟩,
   ⟨f p.2.val,⟨p.2.val,p.2.property,rfl⟩⟩)

theorem map_tuple_prod (p : Tuple A B) :
    prod (A.map f) (B.map f) (MapTuple f A B p) = f (prod A B p) := by
  exact (map_mul f _ _).symm

theorem map_tuple_surj : Function.Surjective (MapTuple f A B) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx,ex⟩ := a.property
  obtain ⟨y,hy,ey⟩ := b.property
  refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
  ext <;> assumption

theorem map_tuple_inj (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B) :
    Function.Injective (MapTuple f A B) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    apply hA p.1.property q.1.property
    exact congrArg (fun t : Tuple (A.map f) (B.map f) => t.1.val) h
  · apply Subtype.ext
    apply hB p.2.property q.2.property
    exact congrArg (fun t : Tuple (A.map f) (B.map f) => t.2.val) h

theorem slide_preserves {p q : Tuple A B} (h : Slide J A B p q) :
    prod A B p = prod A B q := by
  obtain ⟨j,hj,e1,e2⟩ := h
  simp only [prod,e1,e2,mul_assoc]

theorem zigzag_preserves {p q : Tuple A B} (h : Relation.EqvGen (Slide J A B) p q) :
    prod A B p = prod A B q := by
  induction h with
  | rel x y e => exact slide_preserves J A B e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem slide_maps {p q : Tuple A B} (h : Slide J A B p q) :
    Slide (J.map f) (A.map f) (B.map f) (MapTuple f A B p) (MapTuple f A B q) := by
  obtain ⟨j,hj,e1,e2⟩ := h
  exact ⟨f j,⟨j,hj,rfl⟩,by simp only [MapTuple,e1,map_mul],by simp only [MapTuple,e2,map_mul]⟩

theorem slide_reflects (incA : J ≤ A) (incB : J ≤ B)
    (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B) {p q : Tuple A B}
    (h : Slide (J.map f) (A.map f) (B.map f) (MapTuple f A B p) (MapTuple f A B q)) :
    Slide J A B p q := by
  obtain ⟨nj,⟨j,hj,ej⟩,e1,e2⟩ := h
  refine ⟨j,hj,?_ ,?_⟩
  · apply hA q.1.property (A.mul_mem p.1.property (incA hj))
    rw [map_mul,ej]
    exact e1
  · apply hB p.2.property (B.mul_mem (incB hj) q.2.property)
    rw [map_mul,ej]
    exact e2

end LocalTransport

section Relation
variable {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (F : X → Y)

theorem map_path (hm : ∀ x y, r x y → s (F x) (F y)) {p q : X}
    (e : Relation.EqvGen r p q) : Relation.EqvGen s (F p) (F q) := by
  induction e with
  | rel x y h => exact Relation.EqvGen.rel _ _ (hm x y h)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem reflect_path (bij : Function.Bijective F)
    (hr : ∀ x y, s (F x) (F y) → r x y) {p q : X}
    (e : Relation.EqvGen s (F p) (F q)) : Relation.EqvGen r p q := by
  have aux : ∀ a b, Relation.EqvGen s a b →
      ∀ x y, F x = a → F y = b → Relation.EqvGen r x y := by
    intro a b h
    induction h with
    | rel a b h =>
      intro x y hx hy
      exact Relation.EqvGen.rel _ _ (hr x y (hx.symm ▸ hy.symm ▸ h))
    | refl a =>
      intro x y hx hy
      obtain rfl := bij.1 (hx.trans hy.symm)
      exact Relation.EqvGen.refl _
    | symm a b h ih =>
      intro x y hx hy
      exact (ih y x hy hx).symm
    | trans a b c h1 h2 ih1 ih2 =>
      intro x y hx hy
      obtain ⟨z,hz⟩ := bij.2 b
      exact (ih1 x z hx hz).trans _ _ _ (ih2 z y hz hy)
  exact aux _ _ e p q rfl rfl

end Relation

section ExactTransport
variable {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
variable (J A B : Submonoid M)

theorem typed_paths_iff (incA : J ≤ A) (incB : J ≤ B)
    (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B) (p q : Tuple A B) :
    Relation.EqvGen (Slide (J.map f) (A.map f) (B.map f))
      (MapTuple f A B p) (MapTuple f A B q) ↔ Relation.EqvGen (Slide J A B) p q := by
  constructor
  · exact reflect_path (MapTuple f A B) ⟨map_tuple_inj f A B hA hB,map_tuple_surj f A B⟩
      (fun x y => slide_reflects f J A B incA incB hA hB)
  · exact map_path (MapTuple f A B) (fun x y => slide_maps f J A B)

theorem target_exact_forces_inj (incA : J ≤ A) (incB : J ≤ B)
    (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B)
    (sourceCover : ∀ z : M, ∃ p : Tuple A B, prod A B p = z)
    (target : ComponentExact (J.map f) (A.map f) (B.map f)) :
    Function.Injective f := by
  intro x y h
  obtain ⟨p,hp⟩ := sourceCover x
  obtain ⟨q,hq⟩ := sourceCover y
  have eqn : prod (A.map f) (B.map f) (MapTuple f A B p) =
      prod (A.map f) (B.map f) (MapTuple f A B q) := by
    rw [map_tuple_prod,map_tuple_prod,hp,hq,h]
  have r := (typed_paths_iff f J A B incA incB hA hB p q).1 (target.2 _ _ eqn)
  exact hp.symm.trans ((zigzag_preserves J A B r).trans hq)

theorem target_exact_forces_surj
    (target : ComponentExact (J.map f) (A.map f) (B.map f)) :
    Function.Surjective f := by
  intro x
  obtain ⟨p,hp⟩ := target.1 x
  obtain ⟨q,rfl⟩ := map_tuple_surj f A B p
  exact ⟨prod A B q,(map_tuple_prod f A B q).symm.trans hp⟩

theorem exact_of_bij
    (source : ComponentExact J A B) (bij : Function.Bijective f) :
    ComponentExact (J.map f) (A.map f) (B.map f) := by
  constructor
  · intro z
    obtain ⟨x,hx⟩ := bij.2 z
    obtain ⟨p,hp⟩ := source.1 x
    exact ⟨MapTuple f A B p,by rw [map_tuple_prod,hp,hx]⟩
  · intro p q eqn
    obtain ⟨p',rfl⟩ := map_tuple_surj f A B p
    obtain ⟨q',rfl⟩ := map_tuple_surj f A B q
    rw [map_tuple_prod,map_tuple_prod] at eqn
    exact map_path (MapTuple f A B) (fun _ _ => slide_maps f J A B) (source.2 _ _ (bij.1 eqn))

theorem exact_target_iff_bij (incA : J ≤ A) (incB : J ≤ B)
    (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B) (source : ComponentExact J A B) :
    ComponentExact (J.map f) (A.map f) (B.map f) ↔ Function.Bijective f := by
  exact ⟨fun h => ⟨target_exact_forces_inj f J A B incA incB hA hB source.1 h,
    target_exact_forces_surj f J A B h⟩,exact_of_bij f J A B source⟩

end ExactTransport
section SafeSeam
variable {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
variable (A B : Submonoid M) (K : Submonoid N)

def SafeLift : Prop :=
  ∀ k ∈ K, ∀ p q : Tuple A B, f q.1.val = f p.1.val*k →
    f p.2.val = k*f q.2.val → prod A B p = prod A B q

theorem source_slide_formula (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B)
    {j k : M} (hj : j ∈ A) (hk : k ∈ B) {p q : Tuple A B}
    (h1 : f q.1.val = f p.1.val*f j) (h2 : f p.2.val = f k*f q.2.val) :
    q.1.val = p.1.val*j ∧ p.2.val = k*q.2.val := by
  constructor
  · apply hA q.1.property (A.mul_mem p.1.property hj)
    rw [map_mul]
    exact h1
  · apply hB p.2.property (B.mul_mem hk q.2.property)
    rw [map_mul]
    exact h2

theorem safe_if_common (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B)
    (common : K ≤ (A ⊓ B).map f) : SafeLift f A B K := by
  intro k hk p q h1 h2
  obtain ⟨j,hj,rfl⟩ := common hk
  obtain ⟨e1,e2⟩ := source_slide_formula f A B hA hB hj.1 hj.2 h1 h2
  simp only [prod,e1,e2,mul_assoc]

theorem safe_forces_common (coverA : K ≤ A.map f) (coverB : K ≤ B.map f)
    (h : SafeLift f A B K) : K ≤ (A ⊓ B).map f := by
  intro k hk
  obtain ⟨a,ha,ea⟩ := coverA hk
  obtain ⟨b,hb,eb⟩ := coverB hk
  let p : Tuple A B := (1,⟨b,hb⟩)
  let q : Tuple A B := (⟨a,ha⟩,1)
  have eqn := h k hk p q (by simpa [p,q] using ea) (by simpa [p,q] using eb)
  have e : b = a := by simpa [prod,p,q] using eqn
  exact ⟨a,⟨ha,e ▸ hb⟩,ea⟩

theorem safe_lift_iff (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B)
    (coverA : K ≤ A.map f) (coverB : K ≤ B.map f) :
    SafeLift f A B K ↔ K ≤ (A ⊓ B).map f :=
  ⟨safe_forces_common f A B K coverA coverB,safe_if_common f A B K hA hB⟩

end SafeSeam

section Fibers
variable {X Z : Type*} (rank : X → ℕ) (W : Set X)
def IsMin (q : X → Z) (x : X) : Prop :=
  ∀ y, q y = q x → rank x ≤ rank y

theorem marked_eligible (q : X → Z)
    (marked : ∀ x, IsMin rank q x ↔ x ∈ W) (x : X) (hx : x ∉ W) :
    ∃ w ∈ W, rank w < rank x := by
  classical
  let P : ℕ → Prop := fun n => ∃ y : X, q y = q x ∧ rank y = n
  have ex : ∃ n, P n := ⟨rank x,x,rfl,rfl⟩
  obtain ⟨w,hw,hr⟩ := Nat.find_spec ex
  have hm : IsMin rank q w := by
    intro y hy
    have h : P (rank y) := ⟨y,hy.trans hw,rfl⟩
    rw [hr]
    exact Nat.find_min' ex h
  have win := (marked w).1 hm
  have hx' : ¬ IsMin rank q x := fun hm => hx ((marked x).1 hm)
  unfold IsMin at hx'
  push_neg at hx'
  obtain ⟨z,hz,lt⟩ := hx'
  have l := hm z (hz.trans hw.symm)
  exact ⟨w,win,l.trans_lt lt⟩

theorem constructed_fibers (eligible : ∀ x, x ∉ W → ∃ w ∈ W, rank w < rank x) :
    ∃ q : X → W, ∀ x, IsMin rank q x ↔ x ∈ W := by
  classical
  have h : ∀ x, x ∉ W → ∃ w : W, rank w.val < rank x := by
    intro x hx
    obtain ⟨w,hw,lt⟩ := eligible x hx
    exact ⟨⟨w,hw⟩,lt⟩
  let q : X → W := fun x => if hx : x ∈ W then ⟨x,hx⟩ else Classical.choose (h x hx)
  have hself : ∀ x (hx : x ∈ W), q x = ⟨x,hx⟩ := fun x hx => by simp [q,hx]
  have hlow : ∀ x, x ∉ W → rank (q x).val < rank x := by
    intro x hn
    simp only [q, dif_neg hn]
    exact Classical.choose_spec (h x hn)
  refine ⟨q,fun x => ?_⟩
  constructor
  · intro hm
    by_contra hn
    let w : W := q x
    have eqn : q w.val = q x := hself w.val w.property
    exact (Nat.not_lt_of_ge (hm w.val eqn)) (hlow x hn)
  · intro hx y he
    by_cases hy : y ∈ W
    · have e := congrArg Subtype.val ((hself y hy).symm.trans (he.trans (hself x hx)))
      exact (congrArg rank e.symm).le
    · have lt := hlow y hy
      rw [he,hself x hx] at lt
      exact lt.le

theorem fixed_rank_partition_iff :
    (∃ q : X → X, ∀ x, IsMin rank q x ↔ x ∈ W) ↔
    ∀ x, x ∉ W → ∃ w ∈ W, rank w < rank x := by
  constructor
  · rintro ⟨q,hq⟩
    exact marked_eligible rank W q hq
  · intro h
    obtain ⟨q,hq⟩ := constructed_fibers rank W h
    refine ⟨fun x => (q x).val,fun x => ?_⟩
    rw [← hq x]
    constructor
    · intro hm y hy
      exact hm y (congrArg Subtype.val hy)
    · intro hm y hy
      exact hm y (Subtype.ext hy)

theorem cohab_winners_equal (q : X → Z) {x y : X}
    (hx : IsMin rank q x) (hy : IsMin rank q y) (he : q x = q y) : rank x = rank y :=
  Nat.le_antisymm (hx y he.symm) (hy x he)

theorem cohab_loser_gt (q : X → Z) {x y : X}
    (hx : IsMin rank q x) (hy : ¬ IsMin rank q y) (he : q x = q y) : rank x < rank y := by
  classical
  unfold IsMin at hy
  push_neg at hy
  obtain ⟨z,hz,hlt⟩ := hy
  exact (hx z (hz.trans he.symm)).trans_lt hlt

theorem representative_cert (q : X → W)
    (idem : ∀ x, q (q x).val = q x)
    (ties : ∀ x ∈ W, rank (q x).val = rank x)
    (losers : ∀ x, x ∉ W → rank (q x).val < rank x) :
    ∀ x, IsMin rank q x ↔ x ∈ W := by
  intro x
  constructor
  · intro h
    by_contra hn
    exact (Nat.not_lt_of_ge (h (q x).val (idem x))) (losers x hn)
  · intro hx z hz
    by_cases h : z ∈ W
    · rw [← ties x hx,← ties z h,hz]
    · rw [← ties x hx,← hz]
      exact (losers z h).le

end Fibers

section QuotientObstruction
variable {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
variable (J A B : Submonoid M)
theorem mixed_quotient_cannot_repair (incA : J ≤ A) (incB : J ≤ B)
    (hA : Set.InjOn f ↑A) (hB : Set.InjOn f ↑B) {p q : Tuple A B}
    (h : ¬ Relation.EqvGen (Slide J A B) p q) :
    ¬ Relation.EqvGen (Slide (J.map f) (A.map f) (B.map f))
      (MapTuple f A B p) (MapTuple f A B q) := by
  exact fun e => h ((typed_paths_iff f J A B incA incB hA hB p q).1 e)
end QuotientObstruction

section Orders
variable {A : Type*}
theorem no_order_if_conflict (u v : A) (r s : A → A → Prop)
    (h1 : r u v) (h2 : s v u) (lt : A → A → Prop)
    (asym : ∀ x y, lt x y → ¬lt y x)
    (a : ∀ x y, r x y → lt x y) (b : ∀ x y, s x y → lt x y) : False :=
  asym u v (a _ _ h1) (b _ _ h2)
end Orders

section Condensation
variable {X Y : Type*} (r s : X → X → Prop) (p : X → Y)

def BoundaryGraph (a b : Y) : Prop := ∃ x y, p x = a ∧ p y = b ∧ s x y

theorem new_path_projects {x y : X} (h : Relation.EqvGen s x y) :
    Relation.EqvGen (BoundaryGraph s p) (p x) (p y) :=
  map_path p (fun x y h => ⟨x,y,rfl,rfl,h⟩) h

theorem boundary_lifts (surj : Function.Surjective p)
    (inc : ∀ a b, r a b → s a b)
    (fib : ∀ a b, p a = p b → Relation.EqvGen r a b) {x y : X}
    (e : Relation.EqvGen (BoundaryGraph s p) (p x) (p y)) : Relation.EqvGen s x y := by
  have internal : ∀ a b, p a = p b → Relation.EqvGen s a b :=
    fun a b h => map_path (fun z : X => z) inc (fib a b h)
  have step : ∀ u v, Relation.EqvGen (BoundaryGraph s p) u v →
      ∀ a b : X, p a = u → p b = v → Relation.EqvGen s a b := by
    intro u v h
    induction h with
    | rel u v h =>
      intro a b ha hb
      obtain ⟨j,k,hj,hk,hs⟩ := h
      exact (internal a j (ha.trans hj.symm)).trans a j b
         ((Relation.EqvGen.rel j k hs).trans j k b (internal k b (hk.trans hb.symm)))
    | refl u =>
      intro a b ha hb
      exact internal a b (ha.trans hb.symm)
    | symm u v h ih =>
      intro a b ha hb
      exact (ih b a hb ha).symm
    | trans u v w h1 h2 ih1 ih2 =>
      intro a b ha hb
      obtain ⟨z,hz⟩ := surj v
      exact (ih1 a z ha hz).trans a z b (ih2 z b hz hb)
  exact step _ _ e x y rfl rfl

end Condensation

section RankConflict
variable {X Z : Type*} (r : X → ℕ) (q : X → Z)
theorem cohab_conflict {w v u : X} (hw : IsMin r q w) (hv : IsMin r q v)
    (h : r w < r v) (e1 : q w = q u) (e2 : q v = q u) : False :=
  (Nat.ne_of_lt h) (cohab_winners_equal r q hw hv (e1.trans e2.symm))
end RankConflict

section PrincipalMasks
variable {X : Type*} (Good : (X → X → Prop) → Prop)
def PossiblePair (x y : X) : Prop := ∃ p, Good p ∧ p x y

theorem greatest_rel_must_contain (q : X → X → Prop)
    (greatest : ∀ p, Good p → ∀ x y, p x y → q x y)
    {x y : X} (h : Relation.EqvGen (PossiblePair Good) x y)
    (refl : ∀ x, q x x) (symm : ∀ x y, q x y → q y x)
    (trans : ∀ x y z, q x y → q y z → q x z) : q x y := by
  induction h with
  | rel x y h =>
    obtain ⟨p,hp,hr⟩ := h
    exact greatest p hp _ _ hr
  | refl x => exact refl x
  | symm x y _ ih => exact symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact trans _ _ _ ih1 ih2

theorem join_if_greatest (q : X → X → Prop) (hgood : Good q)
    (greatest : ∀ p, Good p → ∀ x y, p x y → q x y)
    (refl : ∀ x, q x x) (symm : ∀ x y, q x y → q y x)
    (trans : ∀ x y z, q x y → q y z → q x z) (x y : X) :
    q x y ↔ Relation.EqvGen (PossiblePair Good) x y := by
  exact ⟨fun h => Relation.EqvGen.rel x y ⟨q,hgood,h⟩,
    fun h => greatest_rel_must_contain Good q greatest h refl symm trans⟩

end PrincipalMasks
end NativeRecognition
