import Mathlib
namespace O7Integration

universe u v w z

structure NC (O : Type u) where
  Hom : O → O → Type v
  ident : ∀ a, Hom a a
  comp : ∀ a b c, Hom b c → Hom a b → Hom a c
  left_id : ∀ a b (f : Hom a b), comp a b b (ident b) f = f
  right_id : ∀ a b (f : Hom a b), comp a a b f (ident a) = f
  assoc : ∀ a b c d (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp a b d (comp b c d h g) f = comp a c d h (comp a b c g f)

variable {O : Type u} (C : NC.{u,v} O)

structure Cone (d : O) where
  arrow : ∀ c, C.Hom d c
  natural : ∀ a b (f : C.Hom a b), C.comp d a b f (arrow a) = arrow b

variable {C}

def idem {d : O} (c : Cone C d) : C.Hom d d := c.arrow d

theorem cone_absorbs {d a : O} (c : Cone C d) (f : C.Hom d a) :
    C.comp d d a f (idem c) = c.arrow a := c.natural d a f

theorem cone_idempotent {d : O} (c : Cone C d) :
    C.comp d d d (idem c) (idem c) = idem c := c.natural d d (idem c)

theorem cone_arrow_fixed {d a : O} (c : Cone C d) :
    C.comp d d a (c.arrow a) (idem c) = c.arrow a :=
  cone_absorbs c (c.arrow a)

theorem cone_unique_fixed {d a : O} (c : Cone C d) (f : C.Hom d a) :
    C.comp d d a f (idem c) = f ↔ f = c.arrow a := by
  rw [cone_absorbs c f]
  exact eq_comm

structure Diag (C : NC.{u,v} O) where
  F : O → Type w
  map : ∀ a b, C.Hom a b → F a → F b
  map_id : ∀ a (x : F a), map a a (C.ident a) x = x
  map_comp : ∀ a b c (g : C.Hom b c) (f : C.Hom a b) (x : F a),
    map a c (C.comp a b c g f) x = map b c g (map a b f x)

def IsSec (J : Diag C) (s : ∀ a, J.F a) : Prop :=
  ∀ a b (f : C.Hom a b), J.map a b f (s a) = s b

def Sec (J : Diag C) := {s : ∀ a, J.F a // IsSec J s}

def transported (J : Diag C) {d : O} (c : Cone C d) (x : J.F d) :
    ∀ a, J.F a := fun a => J.map d a (c.arrow a) x

theorem transported_section (J : Diag C) {d : O} (c : Cone C d) (x : J.F d) :
    IsSec J (transported J c x) := by
  intro a b f
  dsimp [transported]
  rw [← J.map_comp, c.natural]

theorem section_of_inhabited (J : Diag C) {d : O} (c : Cone C d)
    (h : Nonempty (J.F d)) : Nonempty (Sec J) := by
  obtain ⟨x⟩ := h
  exact ⟨⟨transported J c x,transported_section J c x⟩⟩

theorem section_eval_fixed (J : Diag C) {d : O} (c : Cone C d) (s : Sec J) :
    J.map d d (idem c) (s.1 d) = s.1 d := s.2 d d (idem c)

theorem section_determines (J : Diag C) {d : O} (c : Cone C d) (s : Sec J) (a : O) :
    transported J c (s.1 d) a = s.1 a := s.2 d a (c.arrow a)

theorem transported_eval (J : Diag C) {d : O} (c : Cone C d) (x : J.F d) :
    transported J c x d = J.map d d (idem c) x := rfl

theorem transported_eval_fixed (J : Diag C) {d : O} (c : Cone C d) (x : J.F d)
    (h : J.map d d (idem c) x = x) : transported J c x d = x := h

theorem act_idem (J : Diag C) {d : O} (c : Cone C d) (x : J.F d) :
    J.map d d (idem c) (J.map d d (idem c) x) = J.map d d (idem c) x := by
  rw [← J.map_comp,cone_idempotent]

theorem sections_equal_of_eval (J : Diag C) {d : O} (c : Cone C d) (s t : Sec J)
    (h : s.1 d = t.1 d) : s = t := by
  apply Subtype.ext
  funext a
  rw [← section_determines J c s a, ← section_determines J c t a,h]

def Fixed (J : Diag C) {d : O} (c : Cone C d) :=
  {x : J.F d // J.map d d (idem c) x = x}

def sectionFixedEquiv (J : Diag C) {d : O} (c : Cone C d) : Sec J ≃ Fixed J c where
  toFun s := ⟨s.1 d,section_eval_fixed J c s⟩
  invFun x := ⟨transported J c x.1,transported_section J c x.1⟩
  left_inv s := by
    apply Subtype.ext
    funext a
    exact section_determines J c s a
  right_inv x := Subtype.ext x.2

structure NatMap (J K : Diag C) where
  map : ∀ a, J.F a → K.F a
  natural : ∀ a b (f : C.Hom a b) (x : J.F a),
    map b (J.map a b f x) = K.map a b f (map a x)

def secMap {J K : Diag C} (η : NatMap J K) (s : Sec J) : Sec K :=
  ⟨fun a => η.map a (s.1 a), by
    intro a b f
    rw [← η.natural,s.2]⟩

theorem secMap_eval {J K : Diag C} (η : NatMap J K) (s : Sec J) (d : O) :
    (secMap η s).1 d = η.map d (s.1 d) := rfl

theorem transport_nat {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (x : J.F d) (a : O) :
    η.map a (transported J c x a) = transported K c (η.map d x) a :=
  η.natural d a (c.arrow a) x

theorem root_surj_sec_surj {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (he : Function.Surjective (η.map d)) : Function.Surjective (secMap η) := by
  intro t
  obtain ⟨x,hx⟩ := he (t.1 d)
  refine ⟨⟨transported J c x,transported_section J c x⟩,?_⟩
  apply Subtype.ext
  funext a
  change η.map a (transported J c x a) = t.1 a
  rw [transport_nat η c x a,hx,section_determines K c t a]

theorem pointwise_surj_sec_surj {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (he : ∀ a, Function.Surjective (η.map a)) : Function.Surjective (secMap η) :=
  root_surj_sec_surj η c (he d)

def fixedMap {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (x : Fixed J c) : Fixed K c :=
  ⟨η.map d x.1,by rw [← η.natural,x.2]⟩

theorem fixedMap_surj {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (he : Function.Surjective (η.map d)) : Function.Surjective (fixedMap η c) := by
  intro t
  obtain ⟨x,hx⟩ := he t.1
  refine ⟨⟨J.map d d (idem c) x,act_idem J c x⟩,?_⟩
  apply Subtype.ext
  change η.map d (J.map d d (idem c) x) = t.1
  rw [η.natural,hx,t.2]

theorem sec_fixed_square {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d)
    (s : Sec J) :
    sectionFixedEquiv K c (secMap η s) = fixedMap η c (sectionFixedEquiv J c s) := rfl

theorem sec_inj_iff_fixed {J K : Diag C} (η : NatMap J K) {d : O} (c : Cone C d) :
    Function.Injective (secMap η) ↔ Function.Injective (fixedMap η c) := by
  constructor
  · intro h x y he
    apply (sectionFixedEquiv J c).symm.injective
    apply h
    apply (sectionFixedEquiv K c).injective
    rw [sec_fixed_square,sec_fixed_square,Equiv.apply_symm_apply,Equiv.apply_symm_apply,he]
  · intro h x y he
    apply (sectionFixedEquiv J c).injective
    apply h
    rw [← sec_fixed_square,← sec_fixed_square,he]

end O7Integration

namespace O7Integration
universe u v w z
variable {O : Type u} (C : NC.{u,v} O)

def ReprSum : Diag C where
  F a := Σ d, C.Hom d a
  map a b f x := ⟨x.1,C.comp x.1 a b f x.2⟩
  map_id a x := by
    rcases x with ⟨d,g⟩
    simp only [C.left_id]
  map_comp a b c g f x := by
    rcases x with ⟨d,h⟩
    simp only [C.assoc]

theorem reprsum_inhabited (a : O) : Nonempty ((ReprSum C).F a) :=
  ⟨⟨a,C.ident a⟩⟩

theorem reprsum_label_invariant (s : Sec (ReprSum C)) {a b : O}
    (f : C.Hom a b) : (s.1 a).1 = (s.1 b).1 := by
  exact congrArg Sigma.fst (s.2 a b f)

def NativeConnected : Prop := ∀ l : O → O,
  (∀ a b, C.Hom a b → l a = l b) → ∀ a b, l a = l b

theorem reprsum_constant_label (hC : NativeConnected C) (s : Sec (ReprSum C))
    (a b : O) : (s.1 a).1 = (s.1 b).1 :=
  hC (fun c => (s.1 c).1) (fun _ _ f => reprsum_label_invariant C s f) a b

theorem cone_gives_reprsum (d : O) (c : Cone C d) : Nonempty (Sec (ReprSum C)) := by
  refine ⟨⟨fun a => ⟨d,c.arrow a⟩,?_⟩⟩
  intro a b f
  change (⟨d,C.comp d a b f (c.arrow a)⟩ : Sigma (fun d => C.Hom d b)) = ⟨d,c.arrow b⟩
  rw [c.natural]

theorem reprsum_gives_cone (hC : NativeConnected C) (a0 : O)
    (s : Sec (ReprSum C)) : ∃ d, Nonempty (Cone C d) := by
  let d := (s.1 a0).1
  have hl : ∀ a, (s.1 a).1 = d := fun a => reprsum_constant_label C hC s a a0
  let arr : ∀ a, C.Hom d a := fun a => cast (congrArg (fun d => C.Hom d a) (hl a)) (s.1 a).2
  have hr : ∀ a, (⟨d,arr a⟩ : Sigma (fun d => C.Hom d a)) = s.1 a := by
    intro a
    apply Sigma.ext (hl a).symm
    change arr a ≍ (s.1 a).2
    exact cast_heq (congrArg (fun d => C.Hom d a) (hl a)) (s.1 a).2
  refine ⟨d,⟨⟨arr,?_⟩⟩⟩
  intro a b f
  have he := s.2 a b f
  rw [← hr a,← hr b] at he
  change (⟨d,C.comp d a b f (arr a)⟩ : Sigma (fun d => C.Hom d b)) = ⟨d,arr b⟩ at he
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem reprsum_iff_cone (hC : NativeConnected C) (a0 : O) :
    Nonempty (Sec (ReprSum C)) ↔ ∃ d, Nonempty (Cone C d) := by
  constructor
  · rintro ⟨s⟩
    exact reprsum_gives_cone C hC a0 s
  · rintro ⟨d,⟨c⟩⟩
    exact cone_gives_reprsum C d c

theorem no_cone_obstructs_all_nonempty (hC : NativeConnected C) (a0 : O)
    (h : ¬ ∃ d, Nonempty (Cone C d)) :
    (∀ x, Nonempty ((ReprSum C).F x)) ∧ ¬ Nonempty (Sec (ReprSum C)) := by
  exact ⟨reprsum_inhabited C,fun hs => h ((reprsum_iff_cone C hC a0).mp hs)⟩

theorem all_diagrams_inhabited_iff_cone (hC : NativeConnected C) (a0 : O) :
    (∀ J : Diag.{u,v,max u v} C, (∀ a, Nonempty (J.F a)) → Nonempty (Sec J)) ↔
    ∃ d, Nonempty (Cone C d) := by
  constructor
  · intro h
    exact (reprsum_iff_cone C hC a0).mp (h (ReprSum C) (reprsum_inhabited C))
  · rintro ⟨d,⟨c⟩⟩ J hJ
    exact section_of_inhabited J c (hJ d)

section Quotients
variable (D : NC.{u,z} O)
structure HomQuot where
  map : ∀ a b, C.Hom a b → D.Hom a b
  map_id : ∀ a, map a a (C.ident a) = D.ident a
  map_comp : ∀ a b c (g : C.Hom b c) (f : C.Hom a b),
    map a c (C.comp a b c g f) = D.comp a b c (map b c g) (map a b f)

variable {C D}
def pulled (q : HomQuot C D) (J : Diag D) : Diag C where
  F := J.F
  map a b f := J.map a b (q.map a b f)
  map_id a x := by rw [q.map_id,J.map_id]
  map_comp a b c g f x := by rw [q.map_comp,J.map_comp]

theorem pulled_section_iff (q : HomQuot C D) (h : ∀ a b, Function.Surjective (q.map a b))
    (J : Diag D) (x : ∀ a, J.F a) : IsSec (pulled q J) x ↔ IsSec J x := by
  constructor
  · intro hx a b f
    obtain ⟨g,rfl⟩ := h a b f
    exact hx a b g
  · intro hx a b f
    exact hx a b (q.map a b f)

theorem hom_support_same (q : HomQuot C D) (h : ∀ a b, Function.Surjective (q.map a b))
    (a b : O) : Nonempty (C.Hom a b) ↔ Nonempty (D.Hom a b) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨q.map a b f⟩
  · rintro ⟨g⟩
    obtain ⟨f,_⟩ := h a b g
    exact ⟨f⟩

def mapCone (q : HomQuot C D) (h : ∀ a b, Function.Surjective (q.map a b))
    {d : O} (c : Cone C d) : Cone D d where
  arrow a := q.map d a (c.arrow a)
  natural a b f := by
    obtain ⟨g,rfl⟩ := h a b f
    rw [← q.map_comp,c.natural]

theorem mapcone_idem (q : HomQuot C D) (h : ∀ a b, Function.Surjective (q.map a b))
    {d : O} (c : Cone C d) : idem (mapCone q h c) = q.map d d (idem c) := rfl

theorem quotient_comma_arrow (q : HomQuot C D) (h : ∀ a b, Function.Surjective (q.map a b))
    {d a b : O} (c : Cone C d) (f : D.Hom a b) :
    D.comp d a b f (q.map d a (c.arrow a)) = q.map d b (c.arrow b) :=
  (mapCone q h c).natural a b f

theorem quotient_comma_naturality {d a b : O} (c : Cone C d) (f : C.Hom a b) :
    C.comp d a b f (c.arrow a) = c.arrow b := c.natural a b f
end Quotients

section Comma
variable {P : Type w} {D : NC.{w,z} P}
variable (obj : O → P)
variable (map : ∀ a b, C.Hom a b → D.Hom (obj a) (obj b))
variable (compLaw : ∀ a b c (g : C.Hom b c) (f : C.Hom a b),
  map a c (C.comp a b c g f) = D.comp (obj a) (obj b) (obj c) (map b c g) (map a b f))
variable {C}
def incomingLabel {d a : O} (c : Cone C d) {y : P} (f : D.Hom (obj a) y) :
    D.Hom (obj d) y := D.comp (obj d) (obj a) y f (map d a (c.arrow a))

include compLaw in
theorem incoming_label_fixed {d a : O} (c : Cone C d) {y : P}
    (f : D.Hom (obj a) y) :
    D.comp (obj d) (obj d) y (incomingLabel obj map c f) (map d d (idem c)) =
      incomingLabel obj map c f := by
  unfold incomingLabel
  rw [D.assoc, ← compLaw, cone_arrow_fixed]

include compLaw in
theorem incoming_label_natural {d a b : O} (c : Cone C d) {y : P}
    (f : D.Hom (obj a) y) (g : D.Hom (obj b) y) (h : C.Hom a b)
    (he : D.comp (obj a) (obj b) y g (map a b h) = f) :
    incomingLabel obj map c f = incomingLabel obj map c g := by
  unfold incomingLabel
  rw [← he,D.assoc,← compLaw,c.natural]

theorem incoming_fixed_has_label {d : O} (c : Cone C d) {y : P}
    (f : D.Hom (obj d) y) (hf : D.comp (obj d) (obj d) y f (map d d (idem c)) = f) :
    incomingLabel obj map c f = f := hf

end Comma
end O7Integration
