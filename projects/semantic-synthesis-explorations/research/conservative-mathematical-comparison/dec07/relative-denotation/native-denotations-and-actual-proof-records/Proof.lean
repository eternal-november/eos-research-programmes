import Mathlib

open CategoryTheory
universe u v w

namespace NativeDenotation

section Categorical
variable {C : Type u} [Category.{v} C]

def Fibre {P Q M : C} (i : P ⟶ Q) (a : P ⟶ M) :=
  {b : Q ⟶ M // i ≫ b = a}

def fibreMap {P Q M N : C} (i : P ⟶ Q) (a : P ⟶ M) (m : M ⟶ N) :
    Fibre i a → Fibre i (a ≫ m) :=
  fun b => ⟨b.val ≫ m, by rw [← Category.assoc, b.property]⟩

def WeakLift {P Q M N : C} (i : P ⟶ Q) (m : M ⟶ N) : Prop :=
  ∀ a : P ⟶ M, (Nonempty (Fibre i (a ≫ m))) → Nonempty (Fibre i a)

def ExactLift {P Q M N : C} (i : P ⟶ Q) (m : M ⟶ N) : Prop :=
  ∀ a : P ⟶ M, Function.Bijective (fibreMap i a m)

theorem fibreMap_id {P Q M : C} (i : P ⟶ Q) (a : P ⟶ M) (b : Fibre i a) :
    (fibreMap i a (𝟙 M) b).val = b.val := by simp [fibreMap]

theorem fibreMap_comp {P Q M N O : C} (i : P ⟶ Q) (a : P ⟶ M)
    (m : M ⟶ N) (n : N ⟶ O) (b : Fibre i a) :
    (fibreMap i a (m ≫ n) b).val =
      (fibreMap i (a ≫ m) n (fibreMap i a m b)).val := by
  simp [fibreMap, Category.assoc]

theorem fibreMap_monic {P Q M N : C} (i : P ⟶ Q) (a : P ⟶ M)
    (m : M ⟶ N) [Mono m] : Function.Injective (fibreMap i a m) := by
  intro b c h
  apply Subtype.ext
  apply (cancel_mono m).mp
  exact congrArg Subtype.val h

theorem exact_implies_weak {P Q M N : C} (i : P ⟶ Q) (m : M ⟶ N)
    (h : ExactLift i m) : WeakLift i m := by
  intro a hb
  obtain ⟨b⟩ := hb
  obtain ⟨g, _⟩ := (h a).2 b
  exact ⟨g⟩

theorem retraction_weak {P Q M N : C} (i : P ⟶ Q) (m : M ⟶ N)
    (r : N ⟶ M) (h : m ≫ r = 𝟙 M) : WeakLift i m := by
  intro a hb
  obtain ⟨b⟩ := hb
  refine ⟨⟨b.val ≫ r, ?_⟩⟩
  rw [← Category.assoc, b.property, Category.assoc, h, Category.comp_id]

theorem weak_comp {P Q M N O : C} (i : P ⟶ Q)
    (m : M ⟶ N) (n : N ⟶ O) (hm : WeakLift i m) (hn : WeakLift i n) :
    WeakLift i (m ≫ n) := by
  intro a h
  apply hm a
  apply hn (a ≫ m)
  simpa only [Category.assoc] using h

theorem all_assignments_iff_split {P Q : C} (i : P ⟶ Q) :
    (∀ (M : C) (a : P ⟶ M), Nonempty (Fibre i a)) ↔
      ∃ r : Q ⟶ P, i ≫ r = 𝟙 P := by
  constructor
  · intro h
    obtain ⟨r⟩ := h P (𝟙 P)
    exact ⟨r.val, r.property⟩
  · rintro ⟨r, hr⟩ M a
    exact ⟨⟨r ≫ a, by rw [← Category.assoc, hr, Category.id_comp]⟩⟩

theorem weak_at_generic_reflects_split {P Q N : C} (i : P ⟶ Q)
    (m : P ⟶ N) (hm : WeakLift i m) (b : Q ⟶ N)
    (hb : i ≫ b = m) : ∃ r : Q ⟶ P, i ≫ r = 𝟙 P := by
  have h : Nonempty (Fibre i ((𝟙 P) ≫ m)) :=
    ⟨⟨b, by simpa using hb⟩⟩
  obtain ⟨r⟩ := hm (𝟙 P) h
  exact ⟨r.val, r.property⟩

theorem exact_iff_unique_fill {P Q M N : C} (i : P ⟶ Q) (m : M ⟶ N) :
    ExactLift i m ↔
    ∀ (a : P ⟶ M) (b : Q ⟶ N), i ≫ b = a ≫ m →
      ∃! g : Q ⟶ M, i ≫ g = a ∧ g ≫ m = b := by
  constructor
  · intro h a b hb
    obtain ⟨g, hg⟩ := (h a).2 (⟨b,hb⟩ : Fibre i (a ≫ m))
    refine ⟨g.val, ⟨g.property, congrArg Subtype.val hg⟩, ?_⟩
    intro g' hg'
    have he : fibreMap i a m ⟨g',hg'.1⟩ = fibreMap i a m g := by
      apply Subtype.ext
      exact hg'.2.trans (congrArg Subtype.val hg).symm
    exact congrArg Subtype.val ((h a).1 he)
  · intro h a
    constructor
    · intro g g' he
      obtain ⟨x, hx, hu⟩ := h a (g.val ≫ m)
        (by rw [← Category.assoc, g.property])
      have h1 := hu g.val ⟨g.property,rfl⟩
      have h2 := hu g'.val ⟨g'.property,(congrArg Subtype.val he).symm⟩
      exact Subtype.ext (h1.trans h2.symm)
    · intro b
      obtain ⟨g,hg,_⟩ := h a b.val b.property
      exact ⟨⟨g,hg.1⟩,Subtype.ext hg.2⟩

theorem exact_comp {P Q M N O : C} (i : P ⟶ Q) (m : M ⟶ N) (n : N ⟶ O)
    (hm : ExactLift i m) (hn : ExactLift i n) : ExactLift i (m ≫ n) := by
  rw [exact_iff_unique_fill] at *
  intro a b hb
  obtain ⟨g,hg,hug⟩ := hn (a ≫ m) b (by simpa only [Category.assoc] using hb)
  obtain ⟨x,hx,hux⟩ := hm a g hg.1
  refine ⟨x, ⟨hx.1, ?_⟩, ?_⟩
  · rw [← Category.assoc, hx.2, hg.2]
  · intro y hy
    apply hux
    refine ⟨hy.1,hug (y ≫ m) ?_⟩
    exact ⟨by rw [← Category.assoc,hy.1], by simpa only [Category.assoc] using hy.2⟩

end Categorical

section Functions
variable {A B C D : Type*}

theorem composite_bijective_of_factors (f : A → B) (g : B → C)
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (g ∘ f) := ⟨hg.1.comp hf.1,hg.2.comp hf.2⟩

theorem factor_bijective_of_comp_and_second_inj (f : A → B) (g : B → C)
    (h : Function.Bijective (g ∘ f)) (hg : Function.Injective g) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hf : Function.Injective f := fun _ _ h' => h.1 (congrArg g h')
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := h.2 (g b)
    exact ⟨a,hg ha⟩
  have hgs : Function.Surjective g := by
    intro c
    obtain ⟨a,ha⟩ := h.2 c
    exact ⟨f a,ha⟩
  exact ⟨⟨hf,hs⟩,⟨hg,hgs⟩⟩

theorem factor_bijective_of_comp_and_first_surj (f : A → B) (g : B → C)
    (h : Function.Bijective (g ∘ f)) (hf : Function.Surjective f) :
    Function.Bijective f ∧ Function.Bijective g := by
  apply factor_bijective_of_comp_and_second_inj f g h
  intro b b' he
  obtain ⟨a,ha⟩ := hf b
  obtain ⟨a',ha'⟩ := hf b'
  have h' : a = a' := h.1 (by simpa only [Function.comp_apply,ha,ha'] using he)
  exact ha.symm.trans (h'.symm ▸ ha')

def ValueFibre (p : A → B) (a : B) := {x : A // p x = a}

def liftFibre (p : A → B) (q : C → D) (e : A → C) (d : B → D)
    (h : ∀ x, q (e x) = d (p x)) (a : B) :
    ValueFibre p a → ValueFibre q (d a) :=
  fun x => ⟨e x.val, (h x.val).trans (congrArg d x.property)⟩

theorem exact_fibre_iff_three_conditions (p : A → B) (q : C → D)
    (e : A → C) (d : B → D) (h : ∀ x, q (e x) = d (p x)) (a : B) :
    Function.Bijective (liftFibre p q e d h a) ↔
      (∀ z, q z = d a → ∃ x, e x = z) ∧
      (∀ x, q (e x) = d a → ∃ x', p x' = a ∧ e x' = e x) ∧
      (∀ x y, p x = a → p y = a → e x = e y → x = y) := by
  constructor
  · intro hb
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx⟩ := hb.2 ⟨z,hz⟩
      exact ⟨x.val,congrArg Subtype.val hx⟩
    · intro x hx
      obtain ⟨x',hx'⟩ := hb.2 ⟨e x,hx⟩
      exact ⟨x'.val,x'.property,congrArg Subtype.val hx'⟩
    · intro x y hx hy he
      exact congrArg Subtype.val (hb.1 (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩)
        (Subtype.ext he))
  · rintro ⟨hc,hr,hi⟩
    constructor
    · intro x y he
      exact Subtype.ext (hi x.val y.val x.property y.property (congrArg Subtype.val he))
    · intro z
      obtain ⟨x,hx⟩ := hc z.val z.property
      obtain ⟨x',hx',he⟩ := hr x (by rw [hx,z.property])
      exact ⟨⟨x',hx'⟩,Subtype.ext (he.trans hx)⟩

theorem exact_fibre_of_inj_boundary_surj_records (p : A → B) (q : C → D)
    (e : A → C) (d : B → D) (h : ∀ x, q (e x) = d (p x)) (a : B)
    (hd : Function.Injective d) (he : Function.Bijective e) :
    Function.Bijective (liftFibre p q e d h a) := by
  rw [exact_fibre_iff_three_conditions]
  refine ⟨fun z _ => he.2 z, ?_, fun x y _ _ hxy => he.1 hxy⟩
  intro x hx
  exact ⟨x,hd ((h x).symm.trans hx),rfl⟩

theorem boundary_repair_iff (p : A → B) (e : A → C) (d : B → D) (a : B) :
    (∀ x, d (p x) = d a → ∃ x', p x' = a ∧ e x' = e x) ↔
    {z | ∃ x, p x = a ∧ e x = z} =
      {z | ∃ x, d (p x) = d a ∧ e x = z} := by
  constructor
  · intro h
    ext z
    constructor
    · rintro ⟨x,hx,hz⟩
      exact ⟨x,congrArg d hx,hz⟩
    · rintro ⟨x,hx,hz⟩
      obtain ⟨x',hx',he⟩ := h x hx
      exact ⟨x',hx',he.trans hz⟩
  · intro h x hx
    have hz : e x ∈ {z | ∃ x, d (p x) = d a ∧ e x = z} :=
      ⟨x,hx,rfl⟩
    rw [← h] at hz
    exact hz

theorem new_record_even_with_injective_boundary :
    ¬ Function.Surjective (fun _ : PUnit => false) := by
  intro h
  obtain ⟨_,he⟩ := h true
  cases he

theorem erased_record_identity :
    ¬ Function.Injective (fun _ : Bool => PUnit.unit) := by
  intro h
  have : false = true := h rfl
  cases this

theorem strict_boundary_failure :
    (fun _ : Bool => PUnit.unit) false = (fun _ : Bool => PUnit.unit) true ∧
      ¬ ∃ _ : PUnit, false = true := by simp

theorem composite_can_hide_middle :
    Function.Bijective ((fun _ : Bool => PUnit.unit) ∘ (fun _ : PUnit => false)) ∧
    ¬ Function.Surjective (fun _ : PUnit => false) ∧
    ¬ Function.Injective (fun _ : Bool => PUnit.unit) := by
  exact ⟨⟨fun a b _ => Subsingleton.elim a b,fun c => ⟨PUnit.unit,Subsingleton.elim _ _⟩⟩,
    new_record_even_with_injective_boundary,erased_record_identity⟩

end Functions

section GenericSquare
variable {A B C D : Type*}

def FibreAt (f : B → A) (a : A) := {b : B // f b = a}

def transportFibre (f : B → A) (g : D → C) (u : A ≃ C) (v : B ≃ D)
    (h : ∀ b, g (v b) = u (f b)) (a : A) :
    FibreAt f a ≃ FibreAt g (u a) where
  toFun b := ⟨v b.val, by rw [h,b.property]⟩
  invFun d := ⟨v.symm d.val, u.injective (by
    rw [← h,v.apply_symm_apply,d.property])⟩
  left_inv b := Subtype.ext (v.symm_apply_apply b.val)
  right_inv d := Subtype.ext (v.apply_symm_apply d.val)

theorem transportFibre_preserves_identity (f : B → A) (g : D → C)
    (u : A ≃ C) (v : B ≃ D) (h : ∀ b, g (v b) = u (f b)) (a : A)
    (b b' : FibreAt f a) :
    transportFibre f g u v h a b = transportFibre f g u v h a b' ↔ b = b' :=
  (transportFibre f g u v h a).injective.eq_iff

theorem transportFibre_preserves_nonempty (f : B → A) (g : D → C)
    (u : A ≃ C) (v : B ≃ D) (h : ∀ b, g (v b) = u (f b)) (a : A) :
    Nonempty (FibreAt f a) ↔ Nonempty (FibreAt g (u a)) :=
  ⟨fun ⟨b⟩ => ⟨transportFibre f g u v h a b⟩,
    fun ⟨d⟩ => ⟨(transportFibre f g u v h a).symm d⟩⟩

end GenericSquare

section Library
variable {J : Type*} (X : J → Type*) (E : J → J → Type*)
variable (act : ∀ {j k}, E j k → X j → X k)

def Coherent :=
  {x : ∀ j, X j // ∀ j k (e : E j k), act e (x j) = x k}

def coherentInclusion : Coherent X E act → (∀ j,X j) := Subtype.val

theorem coherentInclusion_inj : Function.Injective (coherentInclusion X E act) :=
  Subtype.val_injective

theorem same_denotation_kernel {A : Type*} (c : A → Coherent X E act) (x y : A) :
    c x = c y ↔ ∀ j, (c x).val j = (c y).val j := by
  constructor
  · intro h j
    rw [h]
  · intro h
    exact Subtype.ext (funext h)

theorem coherent_iff_actual_family (P : J → Type*) (a : ∀ j,P j)
    (p : ∀ j, X j → P j) :
    Nonempty {x : Coherent X E act // ∀ j, p j (x.val j) = a j} ↔
      ∃ x : ∀ j, X j, (∀ j, p j (x j) = a j) ∧
        (∀ j k (e : E j k), act e (x j) = x k) := by
  constructor
  · rintro ⟨⟨x,hx⟩⟩
    exact ⟨x.val,hx,x.property⟩
  · rintro ⟨x,hx,hc⟩
    exact ⟨⟨⟨x,hc⟩,hx⟩⟩

theorem pointwise_iff_actual_product (P : J → Type*) (a : ∀ j,P j)
    (p : ∀ j, X j → P j) :
    (∀ j, ∃ x, p j x = a j) ↔ ∃ x : ∀ j, X j, ∀ j, p j (x j) = a j := by
  classical
  constructor
  · intro h
    exact ⟨fun j => Classical.choose (h j),fun j => Classical.choose_spec (h j)⟩
  · rintro ⟨x,hx⟩ j
    exact ⟨x j,hx j⟩

theorem coherent_implies_pointwise (P : J → Type*) (a : ∀ j,P j)
    (p : ∀ j, X j → P j) :
    Nonempty {x : Coherent X E act // ∀ j, p j (x.val j) = a j} →
    ∀ j, ∃ x, p j x = a j := by
  rintro ⟨⟨x,hx⟩⟩ j
  exact ⟨x.val j,hx j⟩

theorem adding_library_arrows_restricts {E' : J → J → Type*}
    (act' : ∀ {j k}, E' j k → X j → X k)
    (f : ∀ j k, E j k → E' j k)
    (h : ∀ j k e x, act' (f j k e) x = act e x)
    (y : Coherent X E' act') : ∃ z : Coherent X E act, z.val = y.val := by
  refine ⟨⟨y.val, ?_⟩,rfl⟩
  intro j k e
  exact (h j k e (y.val j)).symm.trans (y.property j k (f j k e))

theorem incoherent_swap :
    Nonempty (PUnit → Bool) ∧
    ¬ Nonempty (Coherent (fun _ : PUnit => Bool) (fun _ _ => PUnit)
      (fun {_ _} _ b => !b)) := by
  refine ⟨⟨fun _ => false⟩,?_⟩
  rintro ⟨x⟩
  have h := x.property PUnit.unit PUnit.unit PUnit.unit
  cases h' : x.val PUnit.unit <;> simp [h'] at h

theorem discrete_library_all_families (x : ∀ j, X j) :
    ∃ y : Coherent X (fun _ _ => Empty) (fun {_ _} e => nomatch e), y.val = x := by
  refine ⟨⟨x,?_⟩,rfl⟩
  intro j k e
  exact nomatch e
end Library

section Equalizer

variable {A B C D : Type*}

def EqPoint (f g : A → B) := {a : A // f a = g a}

def NativeImage (e : A → C) : Set C := Set.range e

def EqualizerImage (f g : A → B) (e : A → C) : Set C :=
  Set.range (fun x : EqPoint f g => e x.val)

theorem equality_repair_iff_image (f g : A → B) (e : A → C) (r : B → D) :
    (∀ x, r (f x) = r (g x) → ∃ y, f y = g y ∧ e y = e x) ↔
    {z | ∃ x, r (f x) = r (g x) ∧ e x = z} = EqualizerImage f g e := by
  constructor
  · intro h
    ext z
    constructor
    · rintro ⟨x,hx,hz⟩
      obtain ⟨y,hy,he⟩ := h x hx
      exact ⟨⟨y,hy⟩,he.trans hz⟩
    · rintro ⟨⟨x,hx⟩,hz⟩
      exact ⟨x,congrArg r hx,hz⟩
  · intro h x hx
    have hz : e x ∈ {z | ∃ x, r (f x) = r (g x) ∧ e x = z} :=
      ⟨x,hx,rfl⟩
    rw [h] at hz
    obtain ⟨⟨y,hy⟩,he⟩ := hz
    exact ⟨y,hy,he⟩

theorem equalizer_image_included (f g : A → B) (e : A → C) (r : B → D) :
    EqualizerImage f g e ⊆ {z | ∃ x, r (f x) = r (g x) ∧ e x = z} := by
  rintro z ⟨⟨x,hx⟩,hz⟩
  exact ⟨x,congrArg r hx,hz⟩

theorem equalizer_repair_of_faithful_readout (f g : A → B) (e : A → C) (r : B → D)
    (h : Function.Injective r) :
    ∀ x, r (f x) = r (g x) → ∃ y, f y = g y ∧ e y = e x :=
  fun x hx => ⟨x,h hx,rfl⟩

theorem equalizer_repair_failure :
    ¬ (∀ x : PUnit, (fun _ : Bool => PUnit.unit) ((fun _ : PUnit => false) x)
      = (fun _ : Bool => PUnit.unit) ((fun _ : PUnit => true) x) →
      ∃ y : PUnit, (fun _ : PUnit => false) y = (fun _ : PUnit => true) y ∧ y = x) := by
  intro h
  obtain ⟨_,he,_⟩ := h PUnit.unit rfl
  cases he

theorem product_semantic_images (f : A → B) (g : C → D) :
    Set.range (fun p : A × C => (f p.1,g p.2)) = Set.range f ×ˢ Set.range g := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨⟨x,congrArg Prod.fst h⟩,⟨y,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨(x,y),Prod.ext hx hy⟩

theorem kernel_transport_iff {S T : Type*} (f : A → S) (g : B → T) (F : A → B) :
    (∀ x y, f x = f y → g (F x) = g (F y)) ↔
      ∃ h : Set.range f → T, ∀ x, h ⟨f x,⟨x,rfl⟩⟩ = g (F x) := by
  classical
  constructor
  · intro hk
    let h : Set.range f → T := fun z => g (F (Classical.choose z.property))
    refine ⟨h,?_⟩
    intro x
    exact hk _ _ (Classical.choose_spec (show f x ∈ Set.range f from ⟨x,rfl⟩))
  · rintro ⟨h,hh⟩ x y he
    rw [← hh x,← hh y]
    congr 1
    exact Subtype.ext he

end Equalizer

section AdjunctionCore
variable {C : Type u} [Category.{v} C]
variable {D : Type w} [Category D]
variable {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)

def adjointFibre {P Q M : C} (i : P ⟶ Q) (a : P ⟶ M) :
    Fibre (L.map i) (L.map a) ≃ Fibre i (a ≫ adj.unit.app M) where
  toFun b := ⟨adj.homEquiv Q (L.obj M) b.val, by
    rw [← adj.homEquiv_naturality_left i b.val,b.property,adj.homEquiv_unit,
      adj.unit_naturality]⟩
  invFun b := ⟨(adj.homEquiv Q (L.obj M)).symm b.val, by
    apply (adj.homEquiv P (L.obj M)).injective
    rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply,b.property,
      adj.homEquiv_unit,adj.unit_naturality]⟩
  left_inv b := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv b := Subtype.ext (Equiv.apply_symm_apply _ _)

theorem adjoint_exact_intertwining {P Q M : C} (i : P ⟶ Q) (a : P ⟶ M)
    (b : Fibre i a) :
    (adjointFibre adj i a
      ⟨L.map b.val,by rw [← L.map_comp,b.property]⟩).val =
    (fibreMap i a (adj.unit.app M) b).val := by
  change adj.homEquiv Q (L.obj M) (L.map b.val) = b.val ≫ adj.unit.app M
  rw [adj.homEquiv_unit,adj.unit_naturality]

theorem adjunct_existence {P Q M : C} (i : P ⟶ Q) (a : P ⟶ M) :
    Nonempty (Fibre (L.map i) (L.map a)) ↔
      Nonempty (Fibre i (a ≫ adj.unit.app M)) :=
  ⟨fun ⟨b⟩ => ⟨adjointFibre adj i a b⟩,
    fun ⟨b⟩ => ⟨(adjointFibre adj i a).symm b⟩⟩

theorem adjunction_weak_reflects_split {P Q : C}
    (i : P ⟶ Q) (h : WeakLift i (adj.unit.app P))
    (r : L.obj Q ⟶ L.obj P) (hr : L.map i ≫ r = 𝟙 (L.obj P)) :
    ∃ r' : Q ⟶ P, i ≫ r' = 𝟙 P := by
  have hh : Nonempty (Fibre (L.map i) (L.map (𝟙 P))) :=
    ⟨⟨r,by simpa only [L.map_id] using hr⟩⟩
  obtain ⟨r'⟩ := h (𝟙 P) ((adjunct_existence adj i (𝟙 P)).mp hh)
  exact ⟨r'.val,r'.property⟩

theorem split_preserved_by_functor {P Q : C} (i : P ⟶ Q)
    (r : Q ⟶ P) (h : i ≫ r = 𝟙 P) :
    L.map i ≫ L.map r = 𝟙 (L.obj P) := by
  rw [← L.map_comp,h,L.map_id]

include adj in
theorem all_contexts_extend_iff_all_target_contexts_extend {P Q : C}
    (i : P ⟶ Q) :
    (∀ (M : D) (a : L.obj P ⟶ M), Nonempty (Fibre (L.map i) a)) ↔
      ∀ (M : D) (a : P ⟶ U.obj M), Nonempty (Fibre i a) := by
  constructor
  · intro h M a
    obtain ⟨b⟩ := h M ((adj.homEquiv P M).symm a)
    refine ⟨⟨adj.homEquiv Q M b.val, ?_⟩⟩
    rw [← adj.homEquiv_naturality_left,b.property,Equiv.apply_symm_apply]
  · intro h M a
    obtain ⟨b⟩ := h M (adj.homEquiv P M a)
    refine ⟨⟨(adj.homEquiv Q M).symm b.val,?_⟩⟩
    apply (adj.homEquiv P M).injective
    rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply,b.property]

theorem exact_weak_from_unit_iso {P Q M : C} (i : P ⟶ Q)
    (r : U.obj (L.obj M) ⟶ M)
    (h1 : adj.unit.app M ≫ r = 𝟙 M)
    (h2 : r ≫ adj.unit.app M = 𝟙 (U.obj (L.obj M))) :
    ExactLift i (adj.unit.app M) := by
  rw [exact_iff_unique_fill]
  intro a b hb
  refine ⟨b ≫ r,⟨?_,?_⟩,?_⟩
  · rw [← Category.assoc,hb,Category.assoc,h1]
    exact Category.comp_id (show P ⟶ M from a)
  · rw [Category.assoc,h2]
    exact Category.comp_id (show Q ⟶ U.obj (L.obj M) from b)
  · intro g hg
    calc
      g = g ≫ (adj.unit.app M ≫ r) := by
        rw [h1]
        exact (Category.comp_id (show Q ⟶ M from g)).symm
      _ = b ≫ r := by rw [← Category.assoc,hg.2]

end AdjunctionCore


section EqualizerCategorical
open CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [HasEqualizers C]
variable {D : Type w} [Category D]

def EqRecord {A B X : C} (f g : A ⟶ B) (h : X ⟶ A) :=
  {k : X ⟶ equalizer f g // k ≫ equalizer.ι f g = h}

theorem native_equalizer_witness_iff {A B X : C} (f g : A ⟶ B) (h : X ⟶ A) :
    Nonempty (EqRecord f g h) ↔ h ≫ f = h ≫ g := by
  constructor
  · rintro ⟨⟨k,hk⟩⟩
    rw [← hk,Category.assoc,Category.assoc,equalizer.condition]
  · intro hh
    exact ⟨⟨equalizer.lift h hh,equalizer.lift_ι h hh⟩⟩

theorem native_equalizer_witness_subsingleton {A B X : C} (f g : A ⟶ B)
    (h : X ⟶ A) (k l : EqRecord f g h) : k = l := by
  apply Subtype.ext
  exact equalizer.hom_ext (k.property.trans l.property.symm)

theorem sem_eq_repair_iff_native_equalizer_factor (F : C ⥤ D)
    {A B X : C} (f g : A ⟶ B) (h : X ⟶ A) :
    (∃ k : X ⟶ equalizer f g, F.map (k ≫ equalizer.ι f g) = F.map h) ↔
    ∃ h' : X ⟶ A, h' ≫ f = h' ≫ g ∧ F.map h' = F.map h := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k ≫ equalizer.ι f g,by rw [Category.assoc,Category.assoc,equalizer.condition],hk⟩
  · rintro ⟨h',he,hk⟩
    exact ⟨equalizer.lift h' he,by rw [equalizer.lift_ι,hk]⟩

theorem all_equalizer_record_reflection_iff_faithful (F : C ⥤ D) :
    (∀ {A B : C} (f g : A ⟶ B), F.map f = F.map g → f = g) ↔
    (∀ {A B X : C} (f g : A ⟶ B) (h : X ⟶ A),
      F.map (h ≫ f) = F.map (h ≫ g) → Nonempty (EqRecord f g h)) := by
  constructor
  · intro hf A B X f g h he
    exact (native_equalizer_witness_iff f g h).mpr (hf _ _ he)
  · intro hr A B f g he
    have h' : F.map ((𝟙 A) ≫ f) = F.map ((𝟙 A) ≫ g) := by
      simpa only [Category.id_comp] using he
    have hn := (native_equalizer_witness_iff f g (𝟙 A)).mp (hr f g (𝟙 A) h')
    simpa only [Category.id_comp] using hn

end EqualizerCategorical

end NativeDenotation
