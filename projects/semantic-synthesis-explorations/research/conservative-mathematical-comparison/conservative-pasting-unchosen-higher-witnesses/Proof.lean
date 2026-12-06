import Mathlib
open CategoryTheory
namespace ConservativePasting
universe u v w

section Categorical
variable {C : Type u} [Category.{v} C]

def RetractionExists {A B : C} (h : A ⟶ B) : Prop :=
  ∃ r : B ⟶ A, h ≫ r = 𝟙 A

def Extension {A B : C} (h : A ⟶ B) (Y : C) : Prop :=
  Function.Surjective (fun g : B ⟶ Y => h ≫ g)

theorem retraction_extension {A B : C} {h : A ⟶ B}
    (hr : RetractionExists h) (Y : C) : Extension h Y := by
  obtain ⟨r,hr⟩ := hr
  intro f
  refine ⟨r ≫ f,?_⟩
  change h ≫ (r ≫ f) = f
  rw [← Category.assoc,hr,Category.id_comp]

theorem extension_at_domain_retract {A B : C} (h : A ⟶ B)
    (he : Extension h A) : RetractionExists h :=
  he (𝟙 A)

theorem universal_extension_iff_split {A B : C} (h : A ⟶ B) :
    (∀ Y, Extension h Y) ↔ RetractionExists h :=
  ⟨fun h' => extension_at_domain_retract h (h' A),
    fun hr Y => retraction_extension hr Y⟩

theorem extension_iso {A B X Y : C} (h : A ⟶ B) (e : X ≅ Y)
    (hx : Extension h X) : Extension h Y := by
  intro f
  obtain ⟨g,hg⟩ := hx (f ≫ e.inv)
  refine ⟨g ≫ e.hom,?_⟩
  change h ≫ g = f ≫ e.inv at hg
  change h ≫ (g ≫ e.hom) = f
  rw [← Category.assoc,hg,Category.assoc,e.inv_hom_id,Category.comp_id]

theorem extension_iso_iff {A B X Y : C} (h : A ⟶ B) (e : X ≅ Y) :
    Extension h X ↔ Extension h Y :=
  ⟨extension_iso h e,extension_iso h e.symm⟩

theorem extension_retract {A B X Y : C} (h : A ⟶ B)
    (s : X ⟶ Y) (r : Y ⟶ X) (hr : s ≫ r = 𝟙 X)
    (hy : Extension h Y) : Extension h X := by
  intro f
  obtain ⟨g,hg⟩ := hy (f ≫ s)
  refine ⟨g ≫ r,?_⟩
  change h ≫ g = f ≫ s at hg
  change h ≫ (g ≫ r) = f
  rw [← Category.assoc,hg,Category.assoc,hr,Category.comp_id]

theorem extension_comp {A B D Y : C} (f : A ⟶ B) (g : B ⟶ D)
    (hf : Extension f Y) (hg : Extension g Y) : Extension (f ≫ g) Y := by
  intro p
  obtain ⟨q,hq⟩ := hf p
  obtain ⟨r,hr⟩ := hg q
  change f ≫ q = p at hq
  change g ≫ r = q at hr
  refine ⟨r,?_⟩
  change (f ≫ g) ≫ r = p
  rw [Category.assoc,hr,hq]

theorem split_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : RetractionExists f) (hg : RetractionExists g) :
    RetractionExists (f ≫ g) :=
  (universal_extension_iff_split _).mp
    (fun Y => extension_comp f g (retraction_extension hf Y) (retraction_extension hg Y))

theorem split_of_composite_retraction {A B D : C} (h : A ⟶ B) (m : B ⟶ D)
    (r : D ⟶ A) (hr : (h ≫ m) ≫ r = 𝟙 A) : RetractionExists h :=
  ⟨m ≫ r,by rw [← Category.assoc,hr]⟩

theorem split_of_composite_iso {A B D : C} (h : A ⟶ B) (m : B ⟶ D)
    (e : A ≅ D) (he : h ≫ m = e.hom) : RetractionExists h := by
  exact split_of_composite_retraction h m e.inv (by rw [he,e.hom_inv_id])

theorem split_of_completed_mark {A B D : C} (h : A ⟶ B) (m : B ⟶ D)
    [IsIso (h ≫ m)] : RetractionExists h :=
  split_of_composite_iso h m (asIso (h ≫ m)) rfl

theorem split_one_factor {A B D : C} (h : A ⟶ B) (m : B ⟶ D)
    (hr : RetractionExists (h ≫ m)) : RetractionExists h := by
  obtain ⟨r,hr⟩ := hr
  exact split_of_composite_retraction h m r hr

theorem universal_unique_extension_iso {A B : C} (h : A ⟶ B)
    (he : ∀ Y : C, Function.Bijective (fun g : B ⟶ Y => h ≫ g)) : IsIso h := by
  obtain ⟨r,hr⟩ := (he A).2 (𝟙 A)
  change h ≫ r = 𝟙 A at hr
  have h' : r ≫ h = 𝟙 B := (he B).1 (by
    change h ≫ (r ≫ h) = h ≫ 𝟙 B
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])
  exact ⟨⟨r,hr,h'⟩⟩

theorem iso_universal_unique_extension {A B : C} (h : A ⟶ B) [IsIso h] (Y : C) :
    Function.Bijective (fun g : B ⟶ Y => h ≫ g) := by
  constructor
  · intro g g' hgg'
    exact (cancel_epi h).mp hgg'
  · intro f
    refine ⟨inv h ≫ f,?_⟩
    simp

theorem universal_unique_iff_iso {A B : C} (h : A ⟶ B) :
    (∀ Y : C, Function.Bijective (fun g : B ⟶ Y => h ≫ g)) ↔ IsIso h := by
  constructor
  · exact universal_unique_extension_iso h
  · intro hh
    letI := hh
    exact iso_universal_unique_extension h

theorem split_and_cancel_iff_iso {A B : C} (h : A ⟶ B) :
    (RetractionExists h ∧ ∀ Y : C, Function.Injective (fun g : B ⟶ Y => h ≫ g)) ↔ IsIso h := by
  constructor
  · rintro ⟨hs,hi⟩
    exact universal_unique_extension_iso h (fun Y => ⟨hi Y,retraction_extension hs Y⟩)
  · intro hI
    have hh := (universal_unique_iff_iso h).mpr hI
    exact ⟨extension_at_domain_retract h (hh A).2,fun Y => (hh Y).1⟩

structure PasteData {A B : C} (h : A ⟶ B) where
  target : C
  embed : B ⟶ target
  compareIso : A ≅ target
  law : h ≫ embed = compareIso.hom

def PasteData.ret {A B : C} {h : A ⟶ B} (p : PasteData h) : B ⟶ A :=
  p.embed ≫ p.compareIso.inv

theorem paste_ret_law {A B : C} {h : A ⟶ B} (p : PasteData h) :
    h ≫ p.ret = 𝟙 A := by
  rw [PasteData.ret,← Category.assoc,p.law,p.compareIso.hom_inv_id]

def pasteOfRet {A B : C} {h : A ⟶ B} (r : B ⟶ A) (hr : h ≫ r = 𝟙 A) :
    PasteData h := ⟨A,r,Iso.refl A,hr⟩

theorem pasteOfRet_ret {A B : C} {h : A ⟶ B} (r : B ⟶ A) (hr : h ≫ r = 𝟙 A) :
    (pasteOfRet r hr).ret = r := by
  simp [pasteOfRet,PasteData.ret]

def pasteCompare {A B : C} {h : A ⟶ B} (p q : PasteData h) : p.target ≅ q.target :=
  p.compareIso.symm.trans q.compareIso

theorem paste_compare_mark {A B : C} {h : A ⟶ B} (p q : PasteData h)
    (he : p.ret = q.ret) :
    p.embed ≫ (pasteCompare p q).hom = q.embed := by
  change p.embed ≫ (p.compareIso.inv ≫ q.compareIso.hom) = q.embed
  rw [← Category.assoc]
  change p.ret ≫ q.compareIso.hom = q.embed
  rw [he,PasteData.ret,Category.assoc,q.compareIso.inv_hom_id,Category.comp_id]

theorem paste_compare_forced {A B : C} {h : A ⟶ B} (p q : PasteData h)
    (f : p.target ⟶ q.target) (hf : p.embed ≫ f = q.embed) :
    f = (pasteCompare p q).hom := by
  have h1 : p.compareIso.hom ≫ f = q.compareIso.hom := by
    rw [← p.law,← q.law,Category.assoc,hf]
  apply (cancel_epi p.compareIso.hom).mp
  rw [h1]
  change q.compareIso.hom = p.compareIso.hom ≫ (p.compareIso.inv ≫ q.compareIso.hom)
  simp [← Category.assoc]

theorem paste_equal_retractions_iff {A B : C} {h : A ⟶ B} (p q : PasteData h) :
    p.ret = q.ret ↔ ∃ f : p.target ⟶ q.target, p.embed ≫ f = q.embed := by
  constructor
  · intro he
    exact ⟨(pasteCompare p q).hom,paste_compare_mark p q he⟩
  · rintro ⟨f,hf⟩
    have e := paste_compare_forced p q f hf
    rw [PasteData.ret,PasteData.ret,← hf,e]
    simp [pasteCompare,Category.assoc]

theorem paste_compare_unique {A B : C} {h : A ⟶ B} (p q : PasteData h)
    (he : p.ret = q.ret) :
    ∃! f : p.target ⟶ q.target, p.embed ≫ f = q.embed := by
  exact ⟨(pasteCompare p q).hom,paste_compare_mark p q he,
    fun f hf => paste_compare_forced p q f hf⟩

theorem paste_exists_iff_split {A B : C} (h : A ⟶ B) :
    Nonempty (PasteData h) ↔ RetractionExists h := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.ret,paste_ret_law p⟩
  · rintro ⟨r,hr⟩
    exact ⟨pasteOfRet r hr⟩

theorem unique_paste_extension_cancellation {A B : C} {h : A ⟶ B}
    (p : PasteData h) {X : C} {f g : p.target ⟶ X}
    (he : p.embed ≫ f = p.embed ≫ g) : f=g := by
  apply (cancel_epi p.compareIso.hom).mp
  rw [← p.law,Category.assoc,Category.assoc,he]

end Categorical

section Marks
variable {S : Type u} {K : Type v} {Y : Type w}

def PastingSetoid (R : S → S → Prop) : Setoid S where
  r := Relation.EqvGen R
  iseqv := ⟨fun a => Relation.EqvGen.refl a,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

def SafeMarks (R : S → S → Prop) (k : K → S) : Prop :=
  ∀ x y, Relation.EqvGen R (k x) (k y) → x=y

def pasteQuotient (R : S → S → Prop) (x : S) : Quotient (PastingSetoid R) :=
  Quotient.mk _ x

theorem generated_eq_sound (R : S → S → Prop) (f : S → Y)
    (hf : ∀ x y, R x y → f x = f y) {x y : S} (h : Relation.EqvGen R x y) :
    f x=f y := by
  induction h with
  | rel a b h => exact hf a b h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h h' ih ih' => exact ih.trans ih'

theorem marks_safe_iff (R : S → S → Prop) (k : K → S) :
    SafeMarks R k ↔ Function.Injective (pasteQuotient R ∘ k) := by
  constructor
  · intro h x y hxy
    exact h x y (Quotient.exact hxy)
  · intro h x y hxy
    exact h (Quotient.sound hxy)

theorem marks_necessary (R : S → S → Prop) (k : K → S)
    (f : S → Y) (hf : ∀ x y, R x y → f x = f y)
    (hi : Function.Injective (f ∘ k)) : SafeMarks R k := by
  intro x y h
  exact hi (generated_eq_sound R f hf h)

theorem marks_quotient_sufficient (R : S → S → Prop) (k : K → S)
    (h : SafeMarks R k) :
    (∀ x y, R x y → pasteQuotient R x = pasteQuotient R y) ∧
      Function.Injective (pasteQuotient R ∘ k) :=
  ⟨fun x y hxy => Quotient.sound (Relation.EqvGen.rel x y hxy),(marks_safe_iff R k).mp h⟩

theorem generated_eq_monotone {R R' : S → S → Prop}
    (h : ∀ x y, R x y → R' x y) {x y : S} (he : Relation.EqvGen R x y) :
    Relation.EqvGen R' x y := by
  induction he with
  | rel a b hab => exact Relation.EqvGen.rel a b (h a b hab)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c h h' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem marks_safety_antitone {R R' : S → S → Prop} (k : K → S)
    (h : ∀ x y, R x y → R' x y) (hs : SafeMarks R' k) : SafeMarks R k :=
  fun x y he => hs x y (generated_eq_monotone h he)

theorem marks_embedding_post (R : S → S → Prop) (k : K → S)
    (f : Quotient (PastingSetoid R) → Y) (hf : Function.Injective f)
    (hs : SafeMarks R k) : Function.Injective (f ∘ pasteQuotient R ∘ k) := by
  intro x y he
  exact (marks_safe_iff R k).mp hs (hf he)

theorem existing_mark_collision_irremovable (R : S → S → Prop) (k : K → S)
    (x y : K) (hne : x≠y) (he : Relation.EqvGen R (k x) (k y))
    (f : S → Y) (hf : ∀ a b, R a b → f a = f b) :
    ¬ Function.Injective (f ∘ k) := by
  intro hi
  exact hne (hi (generated_eq_sound R f hf he))

theorem marks_preserve_distinction (R : S → S → Prop) (k : K → S)
    (hs : SafeMarks R k) {x y : K} (he : x≠y) :
    pasteQuotient R (k x) ≠ pasteQuotient R (k y) := by
  intro h
  exact he ((marks_safe_iff R k).mp hs h)

end Marks

section Attachment
variable {A B X Y : Type u}

def CellComplement (i : A → B) := {b : B // b ∉ Set.range i}

def Attached (i : A → B) (X : Type u) := X ⊕ CellComplement i

noncomputable def attachCell (i : A → B) (f : A → X) (b : B) :
    Attached i X := by
  classical
  exact if h : b ∈ Set.range i then Sum.inl (f (Classical.choose h))
    else Sum.inr ⟨b,h⟩

theorem attach_old (i : A → B) (f : A → X) (hi : Function.Injective i) (a : A) :
    attachCell i f (i a) = Sum.inl (f a) := by
  classical
  have h : i a ∈ Set.range i := ⟨a,rfl⟩
  have he : Classical.choose h = a := hi (Classical.choose_spec h)
  simp [attachCell,h,he]

theorem attach_new (i : A → B) (f : A → X) (b : B)
    (h : b ∉ Set.range i) :
    attachCell i f b = Sum.inr ⟨b,h⟩ := by
  classical
  simp [attachCell,h]

theorem old_attachment_injective (i : A → B) :
    Function.Injective (Sum.inl : X → Attached i X) :=
  fun _ _ h => Sum.inl.inj h

theorem attachment_old_new_distinct (i : A → B) (x : X) (b : CellComplement i) :
    (Sum.inl x : Attached i X) ≠ Sum.inr b := by
  intro h
  cases h

def attachMap (i : A → B) (s : X → Y) (t : B → Y) : Attached i X → Y :=
  Sum.elim s (fun b => t b.1)

theorem attachMap_left (i : A → B) (s : X → Y) (t : B → Y) (x : X) :
    attachMap i s t (Sum.inl x) = s x := rfl

theorem attachMap_right (i : A → B) (f : A → X) (s : X → Y) (t : B → Y)
    (h : ∀ a, s (f a) = t (i a)) (b : B) :
    attachMap i s t (attachCell i f b) = t b := by
  classical
  by_cases hb : b ∈ Set.range i
  · have hh := Classical.choose_spec hb
    simp [attachCell,hb,attachMap, h,hh]
  · simp [attachCell,hb,attachMap]

theorem attachMap_unique (i : A → B) (f : A → X) (s : X → Y) (t : B → Y)
    (g : Attached i X → Y)
    (hl : ∀ x, g (Sum.inl x) = s x)
    (hr : ∀ b, g (attachCell i f b) = t b) :
    g = attachMap i s t := by
  funext y
  cases y with
  | inl x => exact hl x
  | inr b =>
    have h1 := hr b.1
    rw [attach_new i f b.1 b.2] at h1
    exact h1

theorem attachment_pushout_iff (i : A → B) (f : A → X) (hi : Function.Injective i)
    (s : X → Y) (t : B → Y) :
    (∀ a, s (f a)=t (i a)) ↔
      ∃! g : Attached i X → Y, (∀ x, g (Sum.inl x) = s x) ∧
        (∀ b, g (attachCell i f b) = t b) := by
  constructor
  · intro h
    refine ⟨attachMap i s t,⟨attachMap_left i s t,attachMap_right i f s t h⟩,?_⟩
    intro g hg
    exact attachMap_unique i f s t g hg.1 hg.2
  · rintro ⟨g,⟨hl,hr⟩,_⟩ a
    have hh := hr (i a)
    rw [attach_old i f hi,hl] at hh
    exact hh

end Attachment

section SymmetricReplacement
variable {X : Type u} {C : Type v}

def TagInv (τ : X → X) : X ⊕ (Bool × C) → X ⊕ (Bool × C)
  | Sum.inl x => Sum.inl (τ x)
  | Sum.inr (b,c) => Sum.inr (!b,c)

theorem tag_inv_involutive (τ : X → X) (h : Function.Involutive τ) :
    Function.Involutive (TagInv (C:=C) τ) := by
  intro x
  cases x with
  | inl x => simp [TagInv,h x]
  | inr bc =>
    rcases bc with ⟨b,c⟩
    cases b <;> rfl

theorem tag_old_fixed_iff (τ : X → X) (x : X) :
    TagInv (C:=C) τ (Sum.inl x) = Sum.inl x ↔ τ x=x := by
  simp [TagInv]

theorem tag_new_not_fixed (τ : X → X) (b : Bool) (c : C) :
    TagInv τ (Sum.inr (b,c)) ≠ Sum.inr (b,c) := by
  cases b <;> simp [TagInv]

theorem fixed_old_iff (τ : X → X) (z : X ⊕ (Bool × C)) :
    TagInv τ z = z ↔ ∃ x, z=Sum.inl x ∧ τ x=x := by
  cases z with
  | inl x => simp [TagInv]
  | inr bc =>
    rcases bc with ⟨b,c⟩
    simp [tag_new_not_fixed]

theorem fixed_original_exact (z : X ⊕ (Bool × C)) :
    TagInv id z = z ↔ ∃ x : X, z=Sum.inl x := by
  rw [fixed_old_iff]
  simp

theorem weak_completion_choices_not_principal_set
    {A B Y : Type u} (h : A → B) (i : A → Y) (hi : Function.Injective i)
    (f : B → Y) (hf : f ∘ h = i)
    (τ : Y → Y) (hτ : τ ∘ i = i)
    (hfix : ∀ y, τ y = y → ∃ a, i a = y)
    (hu : ∀ g : B → Y, g ∘ h = i → g=f) :
    ∃ r : B → A, r ∘ h = id := by
  have eq : τ ∘ f = f := hu (τ ∘ f) (by rw [Function.comp_assoc,hf,hτ])
  have hf' (b : B) : τ (f b)=f b := congrFun eq b
  classical
  let r : B → A := fun b => Classical.choose (hfix (f b) (hf' b))
  have hr (b : B) : i (r b)=f b := Classical.choose_spec (hfix (f b) (hf' b))
  refine ⟨r,?_⟩
  funext a
  apply hi
  change i (r (h a)) = i a
  rw [hr]
  exact congrFun hf a

theorem unique_extension_forces_fixed_images
    {A B Y : Type u} (h : A → B) (i : A → Y)
    (f : B → Y) (hf : f ∘ h = i)
    (τ : Y → Y) (hτ : τ ∘ i = i)
    (hu : ∀ g : B → Y, g ∘ h = i → g=f) (b : B) :
    τ (f b)=f b := by
  have eq : τ ∘ f = f := hu (τ ∘ f) (by rw [Function.comp_assoc,hf,hτ])
  exact congrFun eq b

end SymmetricReplacement


section DimensionBudget
variable (a b : ℕ → ℕ)

theorem monotone_grid_step (i : ℕ)
    (ha : a i ≤ a (i+1)) (hb : b i ≤ b (i+1))
    (hstrict : a i < a (i+1) ∨ b i < b (i+1)) :
    a i + b i < a (i+1) + b (i+1) := by omega

theorem strict_grid_sum_bound (n : ℕ)
    (ha : ∀ i<n, a i ≤ a (i+1))
    (hb : ∀ i<n, b i ≤ b (i+1))
    (hs : ∀ i<n, a i < a (i+1) ∨ b i < b (i+1)) :
    a 0 + b 0 + n ≤ a n + b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h0 := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
      (fun i hi => hs i (by omega))
    have h1 := monotone_grid_step a b n (ha n (by omega)) (hb n (by omega)) (hs n (by omega))
    omega

theorem simplex_pair_dimension (d m n : ℕ)
    (ha : ∀ i<n, a i ≤ a (i+1))
    (hb : ∀ i<n, b i ≤ b (i+1))
    (hs : ∀ i<n, a i < a (i+1) ∨ b i < b (i+1))
    (hd : a n ≤ d) (hm : b n ≤ m) : n ≤ d+m := by
  have h := strict_grid_sum_bound a b n ha hb hs
  omega

theorem cell_parameter_budget (r d n m : ℕ) (hn : n≤d) (h : d+m≤r+1) :
    n+m≤r+1 := by omega

theorem connectivity_budget_integer (r d m : ℤ)
    (h : m≤r-d+1) : d+m≤r+1 := by omega

theorem existence_budget (r d : ℤ) (h : d≤r+1) : -1≤r-d := by omega

end DimensionBudget

section ParallelLawCounterexample

def relA (x y : Unit ⊕ Bool) : Prop := x = .inl () ∧ y = .inr false

def relB (x y : Bool ⊕ Bool) : Prop :=
  ∃ b : Bool, x = .inl b ∧ (y = .inr false ∨ y = .inr b)

def compA : Unit ⊕ Bool → Bool
  | .inl _ => false
  | .inr b => b

def inclAB : Unit ⊕ Bool → Bool ⊕ Bool
  | .inl _ => .inl false
  | .inr b => .inr b

theorem relA_preserves_comp (x y : Unit ⊕ Bool) (h : relA x y) :
    compA x = compA y := by
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem A_components_distinct :
    ¬ Relation.EqvGen relA (Sum.inr false) (Sum.inr true) := by
  intro h
  have h' := generated_eq_sound relA compA relA_preserves_comp h
  cases h'

theorem B_components_merge :
    Relation.EqvGen relB (Sum.inr false) (Sum.inr true) := by
  have h1 : relB (Sum.inl true) (Sum.inr false) := ⟨true,rfl,Or.inl rfl⟩
  have h2 : relB (Sum.inl true) (Sum.inr true) := ⟨true,rfl,Or.inr rfl⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1))
    (Relation.EqvGen.rel _ _ h2)

theorem inclAB_respects (x y : Unit ⊕ Bool) (h : relA x y) :
    relB (inclAB x) (inclAB y) := by
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨false,rfl,Or.inl rfl⟩

def pastedComponentMap :
    Quotient (PastingSetoid relA) → Quotient (PastingSetoid relB) :=
  Quotient.lift (fun x => pasteQuotient relB (inclAB x)) (by
    intro x y h
    apply Quotient.sound
    change Relation.EqvGen relB (inclAB x) (inclAB y)
    change Relation.EqvGen relA x y at h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ (inclAB_respects x y h)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')

theorem paste_components_not_injective :
    ¬ Function.Injective pastedComponentMap := by
  intro h
  have he : pasteQuotient relA (Sum.inr false) = pasteQuotient relA (Sum.inr true) :=
    h (Quotient.sound B_components_merge)
  exact A_components_distinct (Quotient.exact he)

theorem local_monos_split :
    (∃ r : Bool → Unit, r ∘ (fun _ : Unit => false) = id) ∧
      (∃ r : Bool → Bool, r ∘ id = id) := by
  exact ⟨⟨fun _ => (),by funext a; cases a; rfl⟩,⟨id,rfl⟩⟩

theorem no_global_component_retraction :
    ¬ ∃ r : Quotient (PastingSetoid relB) → Quotient (PastingSetoid relA),
      r ∘ pastedComponentMap = id := by
  rintro ⟨r,hr⟩
  apply paste_components_not_injective
  intro x y h
  have e : r (pastedComponentMap x) = r (pastedComponentMap y) := congrArg r h
  have hx := congrFun hr x
  have hy := congrFun hr y
  exact hx.symm.trans (e.trans hy)

end ParallelLawCounterexample


section StrictPrincipality
variable {C : Type u} [Category.{v} C]

theorem unique_endomorphism_under_retract_iso {A B : C} (i : A ⟶ B) (r : B ⟶ A)
    (hr : i ≫ r = 𝟙 A) (hu : ∀ f : B ⟶ B, i ≫ f = i → f = 𝟙 B) :
    IsIso i := by
  have h' : r ≫ i = 𝟙 B := hu (r ≫ i) (by rw [← Category.assoc,hr,Category.id_comp])
  exact ⟨⟨r,hr,h'⟩⟩

theorem unique_map_into_fixed_factor
    {A B E : C} (i : A ⟶ B) (j : A ⟶ E) (τ : E ⟶ E)
    (ht : j ≫ τ = j) (f : B ⟶ E) (hf : i ≫ f = j)
    (hu : ∀ g : B ⟶ E, i ≫ g = j → g=f) : f ≫ τ = f :=
  hu (f ≫ τ) (by rw [← Category.assoc,hf,ht])

end StrictPrincipality

section NaturalImageFactor
variable {I : Type u} {H : I → I → Type v}
variable {X Y E : I → Type w}

theorem actual_natural_image_factor
    (xa : ∀ {i j}, H i j → X i → X j)
    (ya : ∀ {i j}, H i j → Y i → Y j)
    (ea : ∀ {i j}, H i j → E i → E j)
    (emb : ∀ i, X i → E i) (f : ∀ i, Y i → E i)
    (hi : ∀ i, Function.Injective (emb i))
    (hin : ∀ {i j} (a : H i j) (x : X i), emb j (xa a x) = ea a (emb i x))
    (hfn : ∀ {i j} (a : H i j) (y : Y i), f j (ya a y) = ea a (f i y))
    (himg : ∀ i y, ∃ x, emb i x = f i y) :
    ∃ r : ∀ i, Y i → X i,
        (∀ i y, emb i (r i y) = f i y) ∧
        (∀ {i j} (a : H i j) (y : Y i), r j (ya a y) = xa a (r i y)) := by
  classical
  let r : ∀ i, Y i → X i := fun i y => Classical.choose (himg i y)
  have hr (i : I) (y : Y i) : emb i (r i y) = f i y := Classical.choose_spec (himg i y)
  refine ⟨r,hr,?_⟩
  intro i j a y
  apply hi j
  rw [hr,hin,hr,hfn]

theorem actual_image_factor_unique (emb : ∀ i, X i → E i)
    (f : ∀ i, Y i → E i) (hi : ∀ i, Function.Injective (emb i))
    (r s : ∀ i, Y i → X i) (hr : ∀ i y, emb i (r i y)=f i y)
    (hs : ∀ i y, emb i (s i y)=f i y) : r=s := by
  funext i y
  exact hi i ((hr i y).trans (hs i y).symm)

end NaturalImageFactor

end ConservativePasting
