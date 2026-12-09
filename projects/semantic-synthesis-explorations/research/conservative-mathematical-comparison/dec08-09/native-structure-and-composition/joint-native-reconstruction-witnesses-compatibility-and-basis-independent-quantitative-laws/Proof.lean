import Mathlib
namespace EndToEnd
universe u v
section Quotient
variable {R : Type u} {X : Type v} (s : Setoid R) (ev : R → X)
variable (respect : ∀ a b, s.r a b → ev a = ev b)

def decode : Quotient s → X := Quotient.lift ev respect

theorem decode_mk (r : R) : decode s ev respect ⟦r⟧ = ev r := rfl

theorem decode_surjective_iff :
    Function.Surjective (decode s ev respect) ↔ Function.Surjective ev := by
  constructor
  · intro h x
    obtain ⟨q,hq⟩ := h x
    induction q using Quotient.inductionOn with
    | _ r => exact ⟨r,hq⟩
  · intro h x
    obtain ⟨r,hr⟩ := h x
    exact ⟨⟦r⟧,hr⟩

theorem decode_injective_iff :
    Function.Injective (decode s ev respect) ↔
    ∀ a b, ev a = ev b → s.r a b := by
  constructor
  · intro h a b hab
    exact Quotient.exact (h hab)
  · intro h a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hab
        exact Quotient.sound (h a b hab)

theorem decode_bijective_iff :
    Function.Bijective (decode s ev respect) ↔
    (∀ a b, ev a = ev b → s.r a b) ∧ Function.Surjective ev := by
  rw [Function.Bijective,decode_injective_iff,decode_surjective_iff]

theorem equality_defect (a b : R) (h : ev a = ev b) (hne : ¬ s.r a b) :
    ¬ Function.Injective (decode s ev respect) := by
  intro hi
  exact hne ((decode_injective_iff s ev respect).mp hi a b h)

theorem support_defect (x : X) (h : ∀ a, ev a ≠ x) :
    ¬ Function.Surjective (decode s ev respect) := by
  intro hs
  obtain ⟨a,ha⟩ := (decode_surjective_iff s ev respect).mp hs x
  exact h a ha

theorem observation_unique {Y : Type*} (hs : Function.Surjective ev)
    (f g : X → Y) (h : ∀ r, f (ev r) = g (ev r)) : f = g := by
  funext x
  obtain ⟨r,rfl⟩ := hs x
  exact h r

theorem marked_decode {Y : Type*} (m : X → Y) (r : R) :
    m (decode s ev respect ⟦r⟧) = m (ev r) := rfl

end Quotient

structure Closure (X : Type u) where
  op : Set X → Set X
  ext : ∀ S, S ⊆ op S
  mono : ∀ {S T}, S ⊆ T → op S ⊆ op T
  idem : ∀ S, op (op S) = op S

section Retract
variable {X : Type u} (c : Closure X) (p : X → X)
variable (hp : ∀ x, p (p x) = p x)
variable (stable : ∀ S, p '' c.op S ⊆ c.op (p '' S))

def Fixed := {x : X // p x = x}
def raw (S : Set (Fixed p)) : Set X := Subtype.val '' S
def corner (S : Set (Fixed p)) : Set (Fixed p) := {x | x.val ∈ c.op (raw p S)}
def liftCut (T : Set (Fixed p)) : Set X := {x | (⟨p x,hp x⟩ : Fixed p) ∈ T}

theorem raw_fixed {S : Set (Fixed p)} {x : X} (hx : x ∈ raw p S) : p x = x := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact a.property

theorem raw_mem (S : Set (Fixed p)) (x : Fixed p) :
    x.val ∈ raw p S ↔ x ∈ S := by
  constructor
  · rintro ⟨a,ha,h⟩
    have : a = x := Subtype.ext h
    simpa [this] using ha
  · intro h
    exact ⟨x,h,rfl⟩

theorem project_raw (S : Set (Fixed p)) : p '' raw p S = raw p S := by
  apply Set.Subset.antisymm
  · rintro x ⟨a,ha,rfl⟩
    simpa [raw_fixed p ha] using ha
  · intro x hx
    exact ⟨x,hx,raw_fixed p hx⟩

theorem corner_ext (S : Set (Fixed p)) : S ⊆ corner c p S := by
  intro x hx
  exact c.ext _ ⟨x,hx,rfl⟩

theorem corner_mono {S T : Set (Fixed p)} (h : S ⊆ T) :
    corner c p S ⊆ corner c p T := by
  intro x hx
  exact c.mono (Set.image_mono h) hx

theorem raw_corner_subset (S : Set (Fixed p)) :
    raw p (corner c p S) ⊆ c.op (raw p S) := by
  rintro x ⟨a,ha,rfl⟩
  exact ha

theorem corner_idem (S : Set (Fixed p)) :
    corner c p (corner c p S) = corner c p S := by
  apply Set.Subset.antisymm
  · intro x hx
    have h := c.mono (raw_corner_subset c p S) hx
    simpa [c.idem] using h
  · exact corner_ext c p _

def cornerClosure : Closure (Fixed p) where
  op := corner c p
  ext := corner_ext c p
  mono := corner_mono c p
  idem := corner_idem c p

include hp stable in
theorem raw_corner_eq_projection (S : Set (Fixed p)) :
    raw p (corner c p S) = p '' c.op (raw p S) := by
  apply Set.Subset.antisymm
  · rintro x ⟨a,ha,rfl⟩
    exact ⟨a.val,ha,a.property⟩
  · rintro x ⟨a,ha,rfl⟩
    have h := stable (raw p S) ⟨a,ha,rfl⟩
    rw [project_raw] at h
    exact ⟨⟨p a,hp a⟩,h,rfl⟩

theorem raw_corner_same_grade (S : Set (Fixed p)) :
    c.op (raw p (corner c p S)) = c.op (raw p S) := by
  apply Set.Subset.antisymm
  · have h := c.mono (raw_corner_subset c p S)
    simpa [c.idem] using h
  · exact c.mono (Set.image_mono (corner_ext c p S))

theorem raw_subset_liftCut (T : Set (Fixed p)) :
    raw p T ⊆ liftCut p hp T := by
  rintro x ⟨a,ha,rfl⟩
  change (⟨p a.val,hp a.val⟩ : Fixed p) ∈ T
  have he : (⟨p a.val,hp a.val⟩ : Fixed p) = a := Subtype.ext a.property
  simpa [he] using ha

theorem projection_liftCut (T : Set (Fixed p)) :
    p '' liftCut p hp T = raw p T := by
  apply Set.Subset.antisymm
  · rintro x ⟨a,ha,rfl⟩
    exact ⟨⟨p a,hp a⟩,ha,rfl⟩
  · rintro x ⟨a,ha,rfl⟩
    exact ⟨a.val,raw_subset_liftCut p hp T ⟨a,ha,rfl⟩,a.property⟩

include stable in
theorem fixed_cut_iff (T : Set (Fixed p)) :
    corner c p T = T ↔ c.op (liftCut p hp T) = liftCut p hp T := by
  constructor
  · intro ht
    apply Set.Subset.antisymm
    · intro x hx
      have h := stable (liftCut p hp T) ⟨x,hx,rfl⟩
      rw [projection_liftCut] at h
      have h' : (⟨p x,hp x⟩ : Fixed p) ∈ corner c p T := h
      simpa [ht] using h'
    · exact c.ext _
  · intro ht
    apply Set.Subset.antisymm
    · intro x hx
      have h := c.mono (raw_subset_liftCut p hp T) hx
      rw [ht] at h
      change (⟨p x.val,hp x.val⟩ : Fixed p) ∈ T at h
      have he : (⟨p x.val,hp x.val⟩ : Fixed p) = x := Subtype.ext x.property
      simpa [he] using h
    · exact corner_ext c p T

theorem corner_inequality_iff (S T : Set (Fixed p)) :
    corner c p S ⊆ corner c p T ↔ c.op (raw p S) ⊆ c.op (raw p T) := by
  constructor
  · intro h
    have hh := c.mono (Set.image_mono (f := Subtype.val) h)
    change c.op (raw p (corner c p S)) ⊆ c.op (raw p (corner c p T)) at hh
    simpa only [raw_corner_same_grade] using hh
  · intro h x hx
    exact h hx

theorem corner_negative_iff (S T : Set (Fixed p)) :
    ¬ corner c p S ⊆ corner c p T ↔ ¬ c.op (raw p S) ⊆ c.op (raw p T) := by
  exact not_congr (corner_inequality_iff c p S T)


end Retract

section Sandwich
variable {M : Type u} [Monoid M] (d e : M) (hd : d*d=d) (he : e*e=e)
def sand (f : M) := d*f*e

include hd he in
theorem sand_idem (f : M) : sand d e (sand d e f) = sand d e f := by
  simp only [sand]
  calc
    d * (d*f*e) * e = (d*d)*f*(e*e) := by simp only [mul_assoc]
    _ = d*f*e := by rw [hd,he]

include hd he in
theorem sand_fixed_iff (f : M) : sand d e f = f ↔ d*f=f ∧ f*e=f := by
  constructor
  · intro h
    change d*f*e=f at h
    constructor
    · calc
        d*f = d*(d*f*e) := by rw [h]
        _ = d*f*e := by simp only [← mul_assoc,hd]
        _ = f := h
    · calc
        f*e = (d*f*e)*e := by rw [h]
        _ = d*f*e := by simp only [mul_assoc,he]
        _ = f := h
  · rintro ⟨h₁,h₂⟩
    simp [sand,h₁,h₂]

include hd he in
theorem sand_image_fixed (S : Set M) :
    ∀ x ∈ sand d e '' S, sand d e x = x := by
  rintro x ⟨f,hf,rfl⟩
  exact sand_idem d e hd he f

theorem stable_product {a c : M} {f g : M}
    (hf : f*a=f) (hg : c*g=g) : c*(g*f)*a=g*f := by
  calc
    c*(g*f)*a = (c*g)*(f*a) := by simp only [mul_assoc]
    _ = g*f := by rw [hg,hf]


end Sandwich

section Compatibility
variable {A B C A' B' C' : Type*}
variable (a : A → A') (b : B → B') (c : C → C')
variable (s : A → C) (t : B → C) (s' : A' → C') (t' : B' → C')
variable (hs : ∀ x, c (s x) = s' (a x)) (ht : ∀ y, c (t y) = t' (b y))

def pullMap : {z : A × B // s z.1 = t z.2} → {z : A' × B' // s' z.1 = t' z.2} :=
  fun z => ⟨(a z.val.1,b z.val.2),by rw [← hs,← ht,z.property]⟩

theorem pullMap_injective (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (pullMap a b c s t s' t' hs ht) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact ha (congrArg (fun z => z.val.1) h)
  · exact hb (congrArg (fun z => z.val.2) h)

theorem pullMap_surjective (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hc : Function.Injective c) :
    Function.Surjective (pullMap a b c s t s' t' hs ht) := by
  rintro ⟨⟨x,y⟩,hxy⟩
  obtain ⟨u,rfl⟩ := ha x
  obtain ⟨v,rfl⟩ := hb y
  have huv : s u = t v := hc (by rw [hs,ht]; exact hxy)
  exact ⟨⟨(u,v),huv⟩,rfl⟩

theorem pullMap_bijective (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hc : Function.Injective c) :
    Function.Bijective (pullMap a b c s t s' t' hs ht) :=
  ⟨pullMap_injective a b c s t s' t' hs ht ha.1 hb.1,
   pullMap_surjective a b c s t s' t' hs ht ha.2 hb.2 hc⟩


end Compatibility

end EndToEnd

namespace EndToEnd
open CategoryTheory
universe u₁ u₂ u₃ u₄
variable {A : Type u₁} {M : Type u₂} [Category.{u₃} A] [Category.{u₄} M]
variable (J : A ⥤ M) (W : M ⥤ Type (max u₁ u₂ u₃ u₄)) (X : M)

def WitnessCode := Σ P : A, (J.obj P ⟶ X) × W.obj (J.obj P)

def evaluateCode (z : WitnessCode J W X) : W.obj X := W.map z.2.1 z.2.2

inductive CodeStep : WitnessCode J W X → WitnessCode J W X → Prop
  | move (P Q : A) (u : P ⟶ Q) (a : J.obj Q ⟶ X) (w : W.obj (J.obj P)) :
    CodeStep ⟨P,J.map u ≫ a,w⟩ ⟨Q,a,W.map (J.map u) w⟩

theorem step_evaluation {a b : WitnessCode J W X} (h : CodeStep J W X a b) :
    evaluateCode J W X a = evaluateCode J W X b := by
  cases h
  simp [evaluateCode]

theorem zigzag_evaluation {a b : WitnessCode J W X}
    (h : Relation.EqvGen (CodeStep J W X) a b) :
    evaluateCode J W X a = evaluateCode J W X b := by
  induction h with
  | rel _ _ h => exact step_evaluation J W X h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def codeSetoid : Setoid (WitnessCode J W X) := Relation.EqvGen.setoid (CodeStep J W X)
def reconstructedWitness := Quotient (codeSetoid J W X)
def witnessDecode : reconstructedWitness J W X → W.obj X :=
  decode (codeSetoid J W X) (evaluateCode J W X) (fun _ _ => zigzag_evaluation J W X)

theorem witness_decode_exact :
    Function.Bijective (witnessDecode J W X) ↔
    ((∀ a b, evaluateCode J W X a = evaluateCode J W X b →
        Relation.EqvGen (CodeStep J W X) a b) ∧
     ∀ w : W.obj X, ∃ P : A, ∃ f : J.obj P ⟶ X, ∃ v : W.obj (J.obj P), W.map f v = w) := by
  rw [witnessDecode,decode_bijective_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    intro w
    obtain ⟨⟨P,f,v⟩,h⟩ := h₂ w
    exact ⟨P,f,v,h⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    intro w
    obtain ⟨P,f,v,h⟩ := h₂ w
    exact ⟨⟨P,f,v⟩,h⟩

variable {X} {Y Z : M}
def transportCode (h : X ⟶ Y) (z : WitnessCode J W X) : WitnessCode J W Y :=
  ⟨z.1,z.2.1 ≫ h,z.2.2⟩

theorem transport_evaluation (h : X ⟶ Y) (z : WitnessCode J W X) :
    evaluateCode J W Y (transportCode J W h z) = W.map h (evaluateCode J W X z) := by
  simp [evaluateCode,transportCode]

theorem transport_identity (z : WitnessCode J W X) :
    transportCode J W (𝟙 X) z = z := by
  cases z
  simp [transportCode]

theorem transport_composition (h : X ⟶ Y) (k : Y ⟶ Z) (z : WitnessCode J W X) :
    transportCode J W k (transportCode J W h z) = transportCode J W (h ≫ k) z := by
  simp [transportCode,Category.assoc]

theorem transport_step (h : X ⟶ Y) {a b : WitnessCode J W X}
    (hab : CodeStep J W X a b) :
    CodeStep J W Y (transportCode J W h a) (transportCode J W h b) := by
  cases hab with
  | move P Q u a w =>
    simpa only [transportCode,Category.assoc] using CodeStep.move (J := J) (W := W) P Q u (a ≫ h) w

theorem transport_zigzag (h : X ⟶ Y) {a b : WitnessCode J W X}
    (hab : Relation.EqvGen (CodeStep J W X) a b) :
    Relation.EqvGen (CodeStep J W Y) (transportCode J W h a) (transportCode J W h b) := by
  induction hab with
  | rel _ _ hrel => exact Relation.EqvGen.rel _ _ (transport_step J W h hrel)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂

def transportWitness (h : X ⟶ Y) : reconstructedWitness J W X → reconstructedWitness J W Y :=
  Quotient.map (transportCode J W h) (fun _ _ hab => transport_zigzag J W h hab)

theorem decode_transport (h : X ⟶ Y) (z : reconstructedWitness J W X) :
    witnessDecode J W Y (transportWitness J W h z) = W.map h (witnessDecode J W X z) := by
  induction z using Quotient.inductionOn with
  | _ z => exact transport_evaluation J W h z

theorem witness_identity (z : reconstructedWitness J W X) :
    transportWitness J W (𝟙 X) z = z := by
  induction z using Quotient.inductionOn with
  | _ z => exact congrArg (Quotient.mk (codeSetoid J W X)) (transport_identity J W z)

theorem witness_composition (h : X ⟶ Y) (k : Y ⟶ Z) (z : reconstructedWitness J W X) :
    transportWitness J W k (transportWitness J W h z) = transportWitness J W (h ≫ k) z := by
  induction z using Quotient.inductionOn with
  | _ z =>
    exact congrArg (Quotient.mk (codeSetoid J W Z)) (transport_composition J W h k z)


end EndToEnd
