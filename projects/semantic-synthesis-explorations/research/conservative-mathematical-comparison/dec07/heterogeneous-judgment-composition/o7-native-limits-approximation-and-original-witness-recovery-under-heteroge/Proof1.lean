import Mathlib
namespace O7ApproxTopology

section Relative
variable {X Y B C : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Y] [TopologicalSpace C]
variable (f : X → B) (A : Set X) (S : Set B)

def NativeOpenAt (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set B, IsOpen V ∧ f x ∈ V ∧
      ∀ b ∈ S, b ∈ V → ∃ a ∈ A, a ∈ U ∧ f a = b

def Matched (g : Y → B) (T : Set Y) (x : X) (y : Y) : Prop :=
  ∀ (U : Set X) (W : Set Y), IsOpen U → x ∈ U → IsOpen W → y ∈ W →
    ∃ a ∈ A, a ∈ U ∧ ∃ t ∈ T, t ∈ W ∧ f a = g t

theorem native_open_pullback {x : X} (hf : NativeOpenAt f A S x)
    (g : Y → B) (T : Set Y) (hg : Continuous g) (hT : Set.MapsTo g T S)
    {y : Y} (hy : y ∈ closure T) (hm : f x = g y) :
    Matched f A g T x y := by
  intro U W hU hx hW hyW
  obtain ⟨V,hV,hfx,hcover⟩ := hf U hU hx
  have hopen : IsOpen (W ∩ g ⁻¹' V) := hW.inter (hV.preimage hg)
  have hmem : y ∈ W ∩ g ⁻¹' V := ⟨hyW,by change g y ∈ V; rw [← hm]; exact hfx⟩
  obtain ⟨t,ht⟩ := mem_closure_iff.mp hy _ hopen hmem
  obtain ⟨a,haA,haU,he⟩ := hcover (g t) (hT ht.2) ht.1.2
  exact ⟨a,haA,haU,t,ht.2,ht.1.1,he⟩

theorem native_open_test_id {x : X} (hf : NativeOpenAt f A S x)
    (T : Set B) (hT : T ⊆ S) (hy : f x ∈ closure T) :
    Matched f A id T x (f x) :=
  native_open_pullback f A S hf id T continuous_id hT hy rfl

theorem native_open_necessary {x : X}
    (H : ∀ T : Set B, T ⊆ S → f x ∈ closure T → Matched f A id T x (f x)) :
    NativeOpenAt f A S x := by
  classical
  intro U hU hx
  by_contra hn
  let Bad : Set B := {b | b ∈ S ∧ ¬ ∃ a ∈ A, a ∈ U ∧ f a = b}
  have hsub : Bad ⊆ S := fun _ hb => hb.1
  have hcl : f x ∈ closure Bad := by
    apply mem_closure_iff.mpr
    intro V hV hfx
    by_contra hne
    apply hn
    refine ⟨V,hV,hfx,?_⟩
    intro b hbS hbV
    by_contra hb
    exact hne ⟨b,hbV,⟨hbS,hb⟩⟩
  obtain ⟨a,haA,haU,t,ht,_htU,he⟩ := H Bad hsub hcl U Set.univ hU hx isOpen_univ (Set.mem_univ _)
  exact ht.2 ⟨a,haA,haU,he⟩

theorem native_open_exact_universal_id (x : X) :
    NativeOpenAt f A S x ↔
      ∀ T : Set B, T ⊆ S → f x ∈ closure T → Matched f A id T x (f x) :=
  ⟨fun h T hT hc => native_open_test_id f A S h T hT hc,
   native_open_necessary f A S⟩

theorem native_open_comp (h : B → C) (R : Set C) {x : X}
    (hf : NativeOpenAt f A S x) (hh : NativeOpenAt h S R (f x)) :
    NativeOpenAt (h ∘ f) A R x := by
  intro U hU hx
  obtain ⟨V,hV,hfx,hF⟩ := hf U hU hx
  obtain ⟨W,hW,hhfx,hH⟩ := hh V hV hfx
  refine ⟨W,hW,hhfx,?_⟩
  intro c hcR hcW
  obtain ⟨b,hbS,hbV,he⟩ := hH c hcR hcW
  obtain ⟨a,haA,haU,he'⟩ := hF b hbS hbV
  exact ⟨a,haA,haU,by simp [he',he]⟩

theorem native_open_for_identity (x : X) : NativeOpenAt id Set.univ Set.univ x := by
  intro U hU hx
  exact ⟨U,hU,hx,fun b _ hb => ⟨b,Set.mem_univ _,hb,rfl⟩⟩

theorem native_open_implies_actual_onto_near (x : X) (h : NativeOpenAt f A S x) :
    ∃ V : Set B, IsOpen V ∧ f x ∈ V ∧ S ∩ V ⊆ f '' A := by
  obtain ⟨V,hV,hx,hc⟩ := h Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨V,hV,hx,fun b hb => by obtain ⟨a,ha,_,he⟩ := hc b hb.1 hb.2; exact ⟨a,ha,he⟩⟩

theorem actual_point_missing_blocks_open (x : X) (hx : f x ∈ S)
    (hmiss : f x ∉ f '' A) : ¬ NativeOpenAt f A S x := by
  intro h
  obtain ⟨V,_,hmem,hsub⟩ := native_open_implies_actual_onto_near f A S x h
  exact hmiss (hsub ⟨hx,hmem⟩)

end Relative

section Mismatch
variable {Z : Type*} [TopologicalSpace Z]
variable (A : Set Z) (r : Z → ℝ)
def Relax (e : ℝ) : Set Z := {x | x ∈ A ∧ r x ≤ e}
def Virtual : Set Z := {x | r x = 0}

omit [TopologicalSpace Z] in
theorem relax_mono {e t : ℝ} (h : e ≤ t) : Relax A r e ⊆ Relax A r t :=
  fun _ hx => ⟨hx.1,hx.2.trans h⟩

omit [TopologicalSpace Z] in
theorem native_zero_in_relax {e : ℝ} (he : 0 ≤ e) :
    A ∩ Virtual r ⊆ Relax A r e := by
  intro x hx
  exact ⟨hx.1,by rw [show r x = 0 from hx.2]; exact he⟩

theorem closure_relax_bound (hr : Continuous r) (e : ℝ) :
    closure (Relax A r e) ⊆ {x | r x ≤ e} :=
  closure_minimal (fun _ hx => hx.2) (isClosed_le hr continuous_const)

theorem virtual_in_every_relax (hA : Dense A) (hr : Continuous r)
    {x : Z} (hx : r x = 0) (e : ℝ) (he : 0 < e) :
    x ∈ closure (Relax A r e) := by
  apply mem_closure_iff.mpr
  intro U hU hxU
  let W : Set Z := U ∩ {p | r p < e}
  have hW : IsOpen W := hU.inter (isOpen_lt hr continuous_const)
  have hxW : x ∈ W := ⟨hxU,by change r x < e; rw [hx]; exact he⟩
  obtain ⟨m,hmA,hmW⟩ := hA.exists_mem_open hW ⟨x,hxW⟩
  exact ⟨m,hmW.1,hmA,hmW.2.le⟩

theorem relaxation_limit_exact (hA : Dense A) (hr : Continuous r) (hpos : ∀ x, 0 ≤ r x) :
    {x | ∀ e > (0:ℝ), x ∈ closure (Relax A r e)} = Virtual r := by
  ext x
  constructor
  · intro hx
    change r x = 0
    apply le_antisymm _ (hpos x)
    by_contra h
    have hp : 0 < r x := lt_of_not_ge h
    have hbound := closure_relax_bound A r hr (r x / 2) (hx _ (by linarith))
    change r x ≤ r x / 2 at hbound
    linarith
  · intro hx e he
    exact virtual_in_every_relax A r hA hr hx e he

theorem exact_closure_subset_virtual (hr : Continuous r) :
    closure (A ∩ Virtual r) ⊆ Virtual r := by
  apply closure_minimal Set.inter_subset_right
  exact isClosed_eq hr continuous_const

theorem exact_closure_subset_relax_limit {e : ℝ} (he : 0 ≤ e) :
    closure (A ∩ Virtual r) ⊆ closure (Relax A r e) :=
  closure_mono (native_zero_in_relax A r he)

end Mismatch

section Projection
variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
variable (f : P → Z)

theorem closed_image_closure (hf : Continuous f) (hc : IsClosedMap f) (A : Set P) :
    f '' closure A = closure (f '' A) := by
  apply Set.Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    have H : closure A ⊆ f ⁻¹' closure (f '' A) :=
      closure_minimal (fun a ha => subset_closure ⟨a,ha,rfl⟩) (isClosed_closure.preimage hf)
    exact H hx
  · exact closure_minimal (Set.image_mono subset_closure) (hc _ isClosed_closure)

theorem all_closure_images_closed (h : ∀ A : Set P, f '' closure A = closure (f '' A)) :
    IsClosedMap f := by
  intro A ha
  have hh := h A
  rw [ha.closure_eq] at hh
  rw [hh]
  exact isClosed_closure

theorem projection_closed_iff (hf : Continuous f) :
    IsClosedMap f ↔ ∀ A : Set P, f '' closure A = closure (f '' A) :=
  ⟨fun hc => closed_image_closure f hf hc,all_closure_images_closed f⟩

theorem dense_projection_closure (hf : Continuous f) (hc : IsClosedMap f) (A : Set P)
    (hA : Dense A) : closure (f '' A) = Set.range f := by
  rw [← closed_image_closure f hf hc A,hA.closure_eq,Set.image_univ]

end Projection
end O7ApproxTopology
