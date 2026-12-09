import Mathlib

open CategoryTheory

namespace NativeSorts

universe u v
variable {C : Type u} [Category.{v} C]

def Retr (P Q : C) : Prop :=
  ∃ s : P ⟶ Q, ∃ r : Q ⟶ P, s ≫ r = 𝟙 P

def Reaches (P Q : C) : Prop := Nonempty (P ⟶ Q)

def Mutual (P Q : C) : Prop := Reaches P Q ∧ Reaches Q P

theorem retr_refl (P : C) : Retr P P :=
  ⟨𝟙 P,𝟙 P,by simp⟩

theorem retr_trans {P Q R : C} (h : Retr P Q) (k : Retr Q R) : Retr P R := by
  obtain ⟨s,r,hs⟩ := h
  obtain ⟨t,u,ht⟩ := k
  refine ⟨s ≫ t,u ≫ r,?_⟩
  rw [Category.assoc,← Category.assoc t u r,ht,Category.id_comp,hs]

theorem reach_refl (P : C) : Reaches P P := ⟨𝟙 P⟩

theorem reach_trans {P Q R : C} (h : Reaches P Q) (k : Reaches Q R) : Reaches P R := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨f ≫ g⟩

theorem mutual_refl (P : C) : Mutual P P := ⟨reach_refl P,reach_refl P⟩

theorem mutual_symm {P Q : C} (h : Mutual P Q) : Mutual Q P := ⟨h.2,h.1⟩

theorem mutual_trans {P Q R : C} (h : Mutual P Q) (k : Mutual Q R) : Mutual P R :=
  ⟨reach_trans h.1 k.1,reach_trans k.2 h.2⟩

theorem retr_mutual {P Q : C} (h : Retr P Q) : Mutual P Q := by
  obtain ⟨s,r,_⟩ := h
  exact ⟨⟨s⟩,⟨r⟩⟩

theorem shared_retract_mutual {P Q H : C} (h : Retr P H) (k : Retr Q H) : Mutual P Q :=
  mutual_trans (retr_mutual h) (mutual_symm (retr_mutual k))

structure FiniteSums (C : Type u) [Category.{v} C] where
  obj : ∀ n : ℕ, (Fin n → C) → C
  inj : ∀ (n : ℕ) (A : Fin n → C) (i : Fin n), A i ⟶ obj n A
  desc : ∀ (n : ℕ) (A : Fin n → C) (X : C), (∀ i, A i ⟶ X) → (obj n A ⟶ X)
  fac : ∀ n A X (f : ∀ i, A i ⟶ X) i, inj n A i ≫ desc n A X f = f i
  hom_ext : ∀ n A X (f g : obj n A ⟶ X), (∀ i, inj n A i ≫ f = inj n A i ≫ g) → f = g

variable (S : FiniteSums C)

def zeroObj : C := S.obj 0 (fun i => Fin.elim0 i)

theorem zero_has_map (X : C) : Reaches (zeroObj S) X :=
  ⟨S.desc 0 (fun i => Fin.elim0 i) X (fun i => Fin.elim0 i)⟩

def sumMap {n : ℕ} {A B : Fin n → C} (f : ∀ i, A i ⟶ B i) :
    S.obj n A ⟶ S.obj n B :=
  S.desc n A _ (fun i => f i ≫ S.inj n B i)

theorem sumMap_inj {n : ℕ} {A B : Fin n → C} (f : ∀ i, A i ⟶ B i) (i : Fin n) :
    S.inj n A i ≫ sumMap S f = f i ≫ S.inj n B i :=
  S.fac _ _ _ _ _

theorem sumMap_id {n : ℕ} (A : Fin n → C) :
    sumMap S (fun i => 𝟙 (A i)) = 𝟙 (S.obj n A) := by
  apply S.hom_ext
  intro i
  rw [sumMap_inj]
  simp

theorem sumMap_comp {n : ℕ} {A B D : Fin n → C} (f : ∀ i, A i ⟶ B i)
    (g : ∀ i, B i ⟶ D i) :
    sumMap S f ≫ sumMap S g = sumMap S (fun i => f i ≫ g i) := by
  apply S.hom_ext
  intro i
  rw [← Category.assoc, sumMap_inj, Category.assoc, sumMap_inj, sumMap_inj]
  simp

theorem sum_retract {n : ℕ} {A B : Fin n → C} (h : ∀ i, Retr (A i) (B i)) :
    Retr (S.obj n A) (S.obj n B) := by
  classical
  choose s r hs using h
  refine ⟨sumMap S s,sumMap S r,?_⟩
  rw [sumMap_comp]
  have hfun : (fun i => s i ≫ r i) = fun i => 𝟙 (A i) := funext hs
  rw [hfun,sumMap_id]

theorem sum_inclusion_reaches {n : ℕ} (A : Fin n → C) (i : Fin n) :
    Reaches (A i) (S.obj n A) := ⟨S.inj n A i⟩

theorem sum_reaches_of_all {n : ℕ} (A : Fin n → C) (X : C)
    (h : ∀ i, Reaches (A i) X) : Reaches (S.obj n A) X := by
  classical
  exact ⟨S.desc n A X (fun i => Classical.choice (h i))⟩

theorem sum_reach_each {n : ℕ} (A : Fin n → C) (X : C)
    (h : Reaches (S.obj n A) X) (i : Fin n) : Reaches (A i) X :=
  reach_trans (sum_inclusion_reaches S A i) h

theorem component_retract_of_maps {n : ℕ} (A : Fin n → C) (i : Fin n)
    (h : ∀ j, Reaches (A j) (A i)) : Retr (A i) (S.obj n A) := by
  classical
  let f : ∀ j, A j ⟶ A i := fun j =>
    if hj : j = i then eqToHom (congrArg A hj) else Classical.choice (h j)
  refine ⟨S.inj n A i, S.desc n A (A i) f,?_⟩
  rw [S.fac n A (A i) f i]
  simp [f]

theorem mutual_components_retract {n : ℕ} (A : Fin n → C)
    (h : ∀ i j, Mutual (A i) (A j)) (i : Fin n) :
    Retr (A i) (S.obj n A) :=
  component_retract_of_maps S A i (fun j => (h j i).1)

def Generates (G : Set C) : Prop :=
  ∀ P : C, ∃ (n : ℕ) (A : Fin n → C), (∀ i, A i ∈ G) ∧ Retr P (S.obj n A)

def Nonzero (P : C) : Prop := ¬ Retr P (zeroObj S)

def Prime (P : C) : Prop :=
  Nonzero S P ∧ ∀ n (A : Fin n → C), Retr P (S.obj n A) → ∃ i, Retr P (A i)

theorem generates_mono {G H : Set C} (h : G ⊆ H) (gen : Generates S G) :
    Generates S H := by
  intro P
  obtain ⟨n,A,ha,hr⟩ := gen P
  exact ⟨n,A,fun i => h (ha i),hr⟩

theorem generated_by_covered {G H : Set C} (gen : Generates S G)
    (cover : ∀ P ∈ G, ∃ Q ∈ H, Retr P Q) : Generates S H := by
  intro P
  obtain ⟨n,A,ha,hr⟩ := gen P
  choose B hb hret using fun i => cover (A i) (ha i)
  exact ⟨n,B,hb,retr_trans hr (sum_retract S hret)⟩

theorem finite_bundle_generates {n : ℕ} (A : Fin n → C)
    (gen : Generates S (Set.range A)) (h : ∀ i j, Mutual (A i) (A j)) :
    Generates S ({S.obj n A} : Set C) := by
  apply generated_by_covered S gen
  rintro P ⟨i,rfl⟩
  exact ⟨_,rfl,mutual_components_retract S A h i⟩

theorem nonzero_retract_nonempty {P : C} (hp : Nonzero S P)
    {n : ℕ} (A : Fin n → C) (h : Retr P (S.obj n A)) : 0 < n := by
  cases n with
  | zero =>
    have hA : A = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [hA] at h
    exact False.elim (hp h)
  | succ n => exact Nat.zero_lt_succ n

theorem singleton_gen_reaches (G P : C) (gen : Generates S ({G} : Set C)) :
    Reaches P G := by
  obtain ⟨n,A,hA,hr⟩ := gen P
  apply reach_trans (retr_mutual hr).1
  apply sum_reaches_of_all
  intro i
  have h : A i = G := hA i
  exact ⟨eqToHom h⟩

theorem singleton_gen_nonzero_reached (G P : C) (gen : Generates S ({G} : Set C))
    (hp : Nonzero S P) : Reaches G P := by
  obtain ⟨n,A,hA,hr⟩ := gen P
  have hn := nonzero_retract_nonempty S hp A hr
  let i : Fin n := ⟨0,hn⟩
  have h : A i = G := hA i
  have h1 : Reaches G (A i) := ⟨eqToHom h.symm⟩
  exact reach_trans h1 (reach_trans (sum_inclusion_reaches S A i) (retr_mutual hr).2)

theorem one_sort_necessary (G : C) (gen : Generates S ({G} : Set C))
    {P Q : C} (hp : Nonzero S P) (hq : Nonzero S Q) : Mutual P Q :=
  ⟨reach_trans (singleton_gen_reaches S G P gen) (singleton_gen_nonzero_reached S G Q gen hq),
    reach_trans (singleton_gen_reaches S G Q gen) (singleton_gen_nonzero_reached S G P gen hp)⟩

theorem one_sort_impossible {P Q : C} (hp : Nonzero S P) (hq : Nonzero S Q)
    (h : ¬ Mutual P Q) : ¬ ∃ G, Generates S ({G} : Set C) := by
  rintro ⟨G,gen⟩
  exact h (one_sort_necessary S G gen hp hq)

theorem prime_covered {G : Set C} (gen : Generates S G) {P : C}
    (hp : Prime S P) : ∃ Q ∈ G, Retr P Q := by
  obtain ⟨n,A,hA,hr⟩ := gen P
  obtain ⟨i,hi⟩ := hp.2 n A hr
  exact ⟨A i,hA i,hi⟩

theorem covers_no_two_mutual_classes {P Q H : C} (notSame : ¬ Mutual P Q)
    (p : Retr P H) : ¬ Retr Q H := by
  intro q
  exact notSame (shared_retract_mutual p q)

theorem prime_finite_support {P H : C} (hp : Prime S P) (h : Retr P H)
    {n : ℕ} (A : Fin n → C) (hH : Retr H (S.obj n A)) :
    ∃ i, Retr P (A i) :=
  hp.2 n A (retr_trans h hH)

theorem prime_finite_class_support {P H : C} (hp : Prime S P) (h : Retr P H)
    {n : ℕ} (A : Fin n → C) (hH : Retr H (S.obj n A)) :
    ∃ i, Retr P (A i) ∧ Mutual P (A i) := by
  obtain ⟨i,hi⟩ := prime_finite_support S hp h A hH
  exact ⟨i,hi,retr_mutual hi⟩

theorem retract_cofinal_generates {G H : Set C}
    (gen : Generates S G)
    (cofinal : ∀ P ∈ G, ∃ Q ∈ H, Retr P Q) : Generates S H :=
  generated_by_covered S gen cofinal

theorem finite_cofinal_block {n : ℕ} (A : Fin n → C)
    {G : Set C} (cofinal : ∀ P ∈ G, ∃ i, Retr P (A i))
    (h : ∀ i j, Mutual (A i) (A j)) :
    ∀ P ∈ G, Retr P (S.obj n A) := by
  intro P hP
  obtain ⟨i,hi⟩ := cofinal P hP
  exact retr_trans hi (mutual_components_retract S A h i)

theorem class_selector_injective {K : Type u} (cl : C → K)
    (hcl : ∀ P Q, Mutual P Q → cl P = cl Q) (p H : K → C)
    (hrepr : ∀ i, cl (p i) = i) (cover : ∀ i, Retr (p i) (H i)) :
    Function.Injective H := by
  intro i j hij
  have hi := cover i
  rw [hij] at hi
  have h := hcl _ _ (shared_retract_mutual hi (cover j))
  simpa only [hrepr] using h

def Uncovered (G : Set C) (P : C) : Prop := ¬ ∃ Q ∈ G, Retr P Q

theorem uncovered_upward {G : Set C} {P Q : C} (hr : Retr P Q)
    (h : Uncovered G P) : Uncovered G Q := by
  rintro ⟨R,hR,hqr⟩
  exact h ⟨R,hR,retr_trans hr hqr⟩

theorem protected_prime_additional {G H : Set C} (gen : Generates S (G ∪ H))
    {P : C} (hp : Prime S P) (h : Uncovered G P) : ∃ Q ∈ H, Retr P Q := by
  obtain ⟨Q,hQ,hr⟩ := prime_covered S gen hp
  rcases hQ with hQ | hQ
  · exact False.elim (h ⟨Q,hQ,hr⟩)
  · exact ⟨Q,hQ,hr⟩

theorem protected_cofinal_cover {G H Pr : Set C}
    (gen : Generates S Pr)
    (cover : ∀ P ∈ Pr, Uncovered G P → ∃ Q ∈ H, Retr P Q) :
    Generates S (G ∪ H) := by
  classical
  apply generated_by_covered S gen
  intro P hp
  by_cases h : Uncovered G P
  · obtain ⟨Q,hQ,hr⟩ := cover P hp h
    exact ⟨Q,Or.inr hQ,hr⟩
  · have h' : ∃ Q ∈ G, Retr P Q := Classical.not_not.mp h
    obtain ⟨Q,hQ,hr⟩ := h'
    exact ⟨Q,Or.inl hQ,hr⟩

end NativeSorts

namespace NativeSorts

universe u v
variable {C : Type u} [Category.{v} C]

section ExactCarrier
variable {P F X Y : C} (s : P ⟶ F) (r : F ⟶ P) (hs : s ≫ r = 𝟙 P)

def fixedReadout (e : F ⟶ F) (X : C) := {a : F ⟶ X // e ≫ a = a}

include hs in
theorem split_idempotent : (r ≫ s) ≫ (r ≫ s) = r ≫ s := by
  calc
    (r ≫ s) ≫ (r ≫ s) = r ≫ (s ≫ r) ≫ s := by simp
    _ = r ≫ s := by rw [hs]; simp

def embedReadout (a : P ⟶ X) : fixedReadout (r ≫ s) X :=
  ⟨r ≫ a,by rw [Category.assoc,← Category.assoc s r a,hs,Category.id_comp]⟩

def decodeReadout (a : fixedReadout (r ≫ s) X) : P ⟶ X := s ≫ a.val

theorem decode_embed (a : P ⟶ X) :
    decodeReadout s r (embedReadout s r hs a) = a := by
  change s ≫ r ≫ a = a
  rw [← Category.assoc,hs,Category.id_comp]

theorem embed_decode (a : fixedReadout (r ≫ s) X) :
    embedReadout s r hs (decodeReadout s r a) = a := by
  apply Subtype.ext
  change r ≫ s ≫ a.val = a.val
  rw [← Category.assoc]
  exact a.property

def splitReadoutEquiv (X : C) : (P ⟶ X) ≃ fixedReadout (r ≫ s) X where
  toFun := embedReadout s r hs
  invFun := decodeReadout s r
  left_inv := decode_embed s r hs
  right_inv := embed_decode s r hs

theorem split_readout_natural (a : P ⟶ X) (b : X ⟶ Y) :
    (embedReadout s r hs (a ≫ b)).val = (embedReadout s r hs a).val ≫ b := by
  simp [embedReadout,Category.assoc]

theorem split_decode_natural (a : fixedReadout (r ≫ s) X) (b : X ⟶ Y) :
    decodeReadout s r a ≫ b = s ≫ (a.val ≫ b) := by
  simp [decodeReadout,Category.assoc]

include hs in
theorem split_precomp_injective : Function.Injective (fun a : P ⟶ X => r ≫ a) := by
  intro a b h
  have h' := congrArg (fun z : F ⟶ X => s ≫ z) h
  simpa only [← Category.assoc,hs,Category.id_comp] using h'

end ExactCarrier

structure Presentation {D F P : C} (a b : D ⟶ F) (q : F ⟶ P) where
  equalizes : a ≫ q = b ≫ q
  desc : ∀ (X : C) (h : F ⟶ X), a ≫ h = b ≫ h → (P ⟶ X)
  fac : ∀ (X : C) (h : F ⟶ X) (hh : a ≫ h = b ≫ h), q ≫ desc X h hh = h
  uniq : ∀ (X : C) (h : F ⟶ X) (hh : a ≫ h = b ≫ h) (g : P ⟶ X),
    q ≫ g = h → g = desc X h hh

section Coeq
variable {D F P Q X Y : C} {a b : D ⟶ F} {q : F ⟶ Q}
variable (p : Presentation a b q)

include p in
theorem presentation_precomp_eq (g : Q ⟶ X) : a ≫ (q ≫ g) = b ≫ (q ≫ g) := by
  simp only [← Category.assoc,p.equalizes]

include p in
theorem presentation_cancel {g h : Q ⟶ X} (eq : q ≫ g = q ≫ h) : g = h := by
  have hc := presentation_precomp_eq p h
  exact (p.uniq X (q ≫ h) hc g eq).trans
    (p.uniq X (q ≫ h) hc h rfl).symm

def equationReadout (a b : D ⟶ F) (X : C) := {f : F ⟶ X // a ≫ f = b ≫ f}

def equationEmbed (g : Q ⟶ X) : equationReadout a b X :=
  ⟨q ≫ g,presentation_precomp_eq p g⟩

def equationDecode (f : equationReadout a b X) : Q ⟶ X :=
  p.desc X f.val f.property

theorem eq_decode_embed (g : Q ⟶ X) :
    equationDecode p (equationEmbed p g) = g := by
  exact (p.uniq X _ _ g rfl).symm

theorem eq_embed_decode (f : equationReadout a b X) :
    equationEmbed p (equationDecode p f) = f := by
  apply Subtype.ext
  exact p.fac X f.val f.property

def equationEquiv (X : C) : (Q ⟶ X) ≃ equationReadout a b X where
  toFun := equationEmbed p
  invFun := equationDecode p
  left_inv := eq_decode_embed p
  right_inv := eq_embed_decode p

theorem eq_embed_natural (g : Q ⟶ X) (h : X ⟶ Y) :
    (equationEmbed p (g ≫ h)).val = (equationEmbed p g).val ≫ h := by
  simp [equationEmbed,Category.assoc]

variable (s : P ⟶ Q) (r : Q ⟶ P) (hs : s ≫ r = 𝟙 P)
variable (l : F ⟶ F) (hl : l ≫ q = q ≫ r ≫ s)

def extraEquationReadout (a b : D ⟶ F) (l : F ⟶ F) (X : C) :=
  {f : F ⟶ X // a ≫ f = b ≫ f ∧ l ≫ f = f}

include p in
theorem retract_presentation_original (g : P ⟶ X) :
    a ≫ (q ≫ r ≫ g) = b ≫ (q ≫ r ≫ g) :=
  presentation_precomp_eq p (r ≫ g)

include hs hl in
theorem retract_presentation_extra (g : P ⟶ X) :
    l ≫ (q ≫ r ≫ g) = q ≫ r ≫ g := by
  calc
    l ≫ (q ≫ r ≫ g) = (l ≫ q) ≫ r ≫ g := by simp
    _ = q ≫ r ≫ s ≫ r ≫ g := by rw [hl]; simp
    _ = q ≫ r ≫ g := by rw [← Category.assoc s r g,hs,Category.id_comp]

def extraEquationEmbed (g : P ⟶ X) : extraEquationReadout a b l X :=
  ⟨q ≫ r ≫ g,retract_presentation_original p r g,retract_presentation_extra s r hs l hl g⟩

def extraEquationDecode (f : extraEquationReadout a b l X) : P ⟶ X :=
  s ≫ p.desc X f.val f.property.1

include hl in
theorem extra_equation_desc (f : extraEquationReadout a b l X) :
    q ≫ r ≫ extraEquationDecode p s l f = f.val := by
  change q ≫ r ≫ s ≫ p.desc X f.val f.property.1 = f.val
  rw [← Category.assoc q r (s ≫ p.desc X f.val f.property.1),
      ← Category.assoc (q ≫ r) s _, Category.assoc q r s, ← hl]
  rw [Category.assoc,p.fac,f.property.2]

include hs hl in
theorem extra_equation_uniqueness (f : extraEquationReadout a b l X) (g : P ⟶ X)
    (hg : q ≫ r ≫ g = f.val) :
    g = extraEquationDecode p s l f := by
  have hh := extra_equation_desc p s r l hl f
  have hq : q ≫ (r ≫ g) = q ≫ (r ≫ extraEquationDecode p s l f) := hg.trans hh.symm
  have hr := presentation_cancel p hq
  have h := congrArg (fun z : Q ⟶ X => s ≫ z) hr
  simpa only [← Category.assoc,hs,Category.id_comp] using h

theorem extra_embed_decode (f : extraEquationReadout a b l X) :
    extraEquationEmbed p s r hs l hl (extraEquationDecode p s l f) = f := by
  apply Subtype.ext
  exact extra_equation_desc p s r l hl f

theorem extra_decode_embed (g : P ⟶ X) :
    extraEquationDecode p s l (extraEquationEmbed p s r hs l hl g) = g :=
  (extra_equation_uniqueness p s r hs l hl (extraEquationEmbed p s r hs l hl g) g rfl).symm

def retractEquationEquiv (X : C) :
    (P ⟶ X) ≃ extraEquationReadout a b l X where
  toFun := extraEquationEmbed p s r hs l hl
  invFun := extraEquationDecode p s l
  left_inv := extra_decode_embed p s r hs l hl
  right_inv := extra_embed_decode p s r hs l hl

theorem extra_embed_natural (g : P ⟶ X) (h : X ⟶ Y) :
    (extraEquationEmbed p s r hs l hl (g ≫ h)).val =
      (extraEquationEmbed p s r hs l hl g).val ≫ h := by
  simp [extraEquationEmbed,Category.assoc]

end Coeq

section NaturalEquation
variable {F P F' P' X D D' : C}
variable (a b : D ⟶ F) (a' b' : D' ⟶ F') (q : F ⟶ P) (q' : F' ⟶ P')
variable (p : Presentation a b q) (p' : Presentation a' b' q')

theorem term_lift_readout (v : P' ⟶ P) (l : F' ⟶ F) (hl : l ≫ q = q' ≫ v)
    (g : P ⟶ X) : l ≫ (equationEmbed p g).val = (equationEmbed p' (v ≫ g)).val := by
  change l ≫ q ≫ g = q' ≫ v ≫ g
  rw [← Category.assoc,hl,Category.assoc]

include p p' in
theorem term_lift_respects_equations (v : P' ⟶ P) (l : F' ⟶ F) (hl : l ≫ q = q' ≫ v)
    (f : equationReadout a b X) : a' ≫ (l ≫ f.val) = b' ≫ (l ≫ f.val) := by
  have h := term_lift_readout a b a' b' q q' p p' v l hl (equationDecode p f)
  rw [eq_embed_decode] at h
  rw [h]
  exact (equationEmbed p' (v ≫ equationDecode p f)).property

include p in
theorem any_lift_same_readout (v : P' ⟶ P) (l k : F' ⟶ F)
    (hl : l ≫ q = q' ≫ v) (hk : k ≫ q = q' ≫ v) (f : equationReadout a b X) :
    l ≫ f.val = k ≫ f.val := by
  have eq : q ≫ equationDecode p f = f.val := p.fac X f.val f.property
  rw [← eq,← Category.assoc l q _,← Category.assoc k q _,hl,hk]

end NaturalEquation

end NativeSorts


namespace NativeSorts

inductive Four
  | a | b | c | d
  deriving DecidableEq

inductive Six
  | base : Four → Six
  | u | v
  deriving DecidableEq

def firstMap : Six → Four
  | .base x => x
  | .u => .a
  | .v => .b

def secondMap : Six → Four
  | .base x => x
  | .u => .d
  | .v => .c

def colour : Four → Bool
  | .a => false
  | .b => true
  | .c => true
  | .d => false

theorem reflexive_first (x : Four) : firstMap (Six.base x) = x := rfl

theorem reflexive_second (x : Four) : secondMap (Six.base x) = x := rfl

theorem colour_respects_generating (x : Six) :
    colour (firstMap x) = colour (secondMap x) := by
  cases x <;> rfl

def generatedPair {P : Type} (x y : P → Four) : Prop :=
    ∃ z : P → Six, x = firstMap ∘ z ∧ y = secondMap ∘ z

theorem generating_preserves_colour {P : Type} (p : P) {x y : P → Four}
    (h : generatedPair x y) : colour (x p) = colour (y p) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact colour_respects_generating (z p)

theorem generated_preserves_colour {P : Type} (p : P) {x y : P → Four}
    (h : Relation.EqvGen generatedPair x y) : colour (x p) = colour (y p) := by
  induction h with
  | rel _ _ h => exact generating_preserves_colour p h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem constants_not_identified {P : Type} (p : P) :
    ¬ Relation.EqvGen generatedPair (fun _ : P => Four.a) (fun _ : P => Four.b) := by
  intro h
  have h' := generated_preserves_colour p h
  change false = true at h'
  exact Bool.noConfusion h'

theorem poset_forces_all_equal {T : Type} [PartialOrder T] (a b c d : T)
    (hab : a ≤ b) (hcd : c ≤ d) (had : a = d) (hbc : b = c) :
    a = b ∧ a = c ∧ a = d := by
  have hba : b ≤ a := by rwa [hbc,had]
  have heq := le_antisymm hab hba
  exact ⟨heq,heq.trans hbc,had⟩

end NativeSorts
