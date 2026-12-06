import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace RelativeDoctrine
universe u v u' v'
section Categorical
variable {C : Type u} [Category.{v} C]
def MarkedFactor {X A B : C} (e : X ⟶ A) (f : X ⟶ B) :=
  {h : A ⟶ B // e ≫ h = f}
def markedPrecomp {X P A B : C}
    {p : X ⟶ P} {e : X ⟶ A} {f : X ⟶ B}
    (r : P ⟶ A) (hr : p ≫ r = e) (h : MarkedFactor e f) :
    MarkedFactor p f :=
  ⟨r ≫ h.1, by rw [← Category.assoc, hr, h.2]⟩
theorem precomp_surj_iff_split_mono {P A : C} (r : P ⟶ A) :
    (∀ B : C, Function.Surjective (fun h : A ⟶ B => r ≫ h)) ↔
      ∃ s : A ⟶ P, r ≫ s = 𝟙 P := by
  constructor
  · intro h
    exact h P (𝟙 P)
  · rintro ⟨s, hs⟩ B k
    refine ⟨s ≫ k, ?_⟩
    change r ≫ (s ≫ k) = k
    rw [← Category.assoc, hs, Category.id_comp]
theorem precomp_inj_iff_epi {P A : C} (r : P ⟶ A) :
    (∀ B : C, Function.Injective (fun h : A ⟶ B => r ≫ h)) ↔ Epi r := by
  constructor
  · intro h
    exact ⟨fun a b eq => h _ eq⟩
  · intro h B a b hab
    exact (cancel_epi r).mp hab
theorem precomp_bij_iff_iso {P A : C} (r : P ⟶ A) :
    (∀ B : C, Function.Bijective (fun h : A ⟶ B => r ≫ h)) ↔ IsIso r := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (precomp_surj_iff_split_mono r).mp (fun B => (h B).2)
    have hsr : s ≫ r = 𝟙 A := by
      apply (h A).1
      change r ≫ (s ≫ r) = r ≫ 𝟙 A
      rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
    exact ⟨⟨s, hs, hsr⟩⟩
  · intro h B
    constructor
    · exact (precomp_inj_iff_epi r).mpr inferInstance B
    · exact (precomp_surj_iff_split_mono r).mpr ⟨inv r, IsIso.hom_inv_id r⟩ B
theorem marked_surj_iff_split {X P A : C} (p : X ⟶ P) (e : X ⟶ A)
    (r : P ⟶ A) (hr : p ≫ r = e) :
    (∀ (B : C) (f : X ⟶ B), Function.Surjective (markedPrecomp (f := f) r hr)) ↔
      ∃ s : A ⟶ P, r ≫ s = 𝟙 P := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h P p ⟨𝟙 P, Category.comp_id p⟩
    exact ⟨s.1, congrArg Subtype.val hs⟩
  · rintro ⟨s, hs⟩ B f k
    have he : e ≫ s = p := by rw [← hr, Category.assoc, hs, Category.comp_id]
    refine ⟨⟨s ≫ k.1, by rw [← Category.assoc, he, k.2]⟩, ?_⟩
    apply Subtype.ext
    change r ≫ (s ≫ k.1) = k.1
    rw [← Category.assoc, hs, Category.id_comp]
theorem marked_inj_iff_epi {X P A : C} (p : X ⟶ P) (e : X ⟶ A)
    (r : P ⟶ A) (hr : p ≫ r = e) :
    (∀ (B : C) (f : X ⟶ B), Function.Injective (markedPrecomp (f := f) r hr)) ↔ Epi r := by
  constructor
  · intro h
    apply (precomp_inj_iff_epi r).mp
    intro B a b hab
    change r ≫ a = r ≫ b at hab
    have he : e ≫ b = e ≫ a := by
      rw [← hr, Category.assoc, ← hab, ← Category.assoc]
    have hh : markedPrecomp r hr (f := e ≫ a)
      (⟨a, rfl⟩ : MarkedFactor e (e ≫ a)) =
      markedPrecomp r hr (f := e ≫ a) ⟨b, he⟩ := by
        apply Subtype.ext
        exact hab
    exact congrArg Subtype.val (h B (e ≫ a) hh)
  · intro h B f a b hab
    apply Subtype.ext
    apply (cancel_epi r).mp
    exact congrArg Subtype.val hab
theorem marked_bij_iff_iso {X P A : C} (p : X ⟶ P) (e : X ⟶ A)
    (r : P ⟶ A) (hr : p ≫ r = e) :
    (∀ (B : C) (f : X ⟶ B), Function.Bijective (markedPrecomp (f := f) r hr)) ↔
      IsIso r := by
  constructor
  · intro h
    have he := (marked_inj_iff_epi p e r hr).mp (fun B f => (h B f).1)
    obtain ⟨s, hs⟩ := (marked_surj_iff_split p e r hr).mp (fun B f => (h B f).2)
    have hsr : s ≫ r = 𝟙 A := by
      apply (cancel_epi r).mp
      rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
    exact ⟨⟨s, hs, hsr⟩⟩
  · intro h B f
    exact ⟨(marked_inj_iff_epi p e r hr).mpr inferInstance B f,
      (marked_surj_iff_split p e r hr).mpr ⟨inv r, IsIso.hom_inv_id r⟩ B f⟩
theorem marked_comp {X P A B Y : C} {p : X ⟶ P} {e : X ⟶ A}
    {q : X ⟶ B} {f : X ⟶ Y} (r : P ⟶ A) (s : A ⟶ B)
    (hr : p ≫ r = e) (hs : e ≫ s = q) (h : MarkedFactor q f) :
    markedPrecomp r hr (markedPrecomp s hs h) =
    markedPrecomp (r ≫ s) (by rw [← Category.assoc, hr, hs]) h := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm
end Categorical

section Relative
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable {L : D ⥤ C} {U : C ⥤ D}
theorem mate_counit (adj : L ⊣ U) (X : C) :
    adj.homEquiv (U.obj X) X (adj.counit.app X) = 𝟙 (U.obj X) := by
  simp [Adjunction.homEquiv_apply]
theorem marked_mate_iff (adj : L ⊣ U) {X B : C} {Y : D}
    (y : U.obj X ⟶ Y) (f : X ⟶ B) (h : L.obj Y ⟶ B) :
    y ≫ adj.homEquiv Y B h = U.map f ↔
      L.map y ≫ h = adj.counit.app X ≫ f := by
  rw [← adj.homEquiv_naturality_left]
  rw [← Category.id_comp (U.map f), ← mate_counit adj X]
  rw [← adj.homEquiv_naturality_right]
  exact (adj.homEquiv (U.obj X) B).injective.eq_iff
noncomputable def relativeEquiv (adj : L ⊣ U) {X B : C} {Y : D}
    (y : U.obj X ⟶ Y) (f : X ⟶ B)
    [HasPushout (adj.counit.app X) (L.map y)] :
    MarkedFactor (pushout.inl (adj.counit.app X) (L.map y)) f ≃
      MarkedFactor y (U.map f) where
  toFun h := ⟨adj.homEquiv Y B (pushout.inr _ _ ≫ h.1), by
    apply (marked_mate_iff adj y f _).mpr
    rw [← Category.assoc, ← pushout.condition, Category.assoc, h.2]⟩
  invFun h := ⟨pushout.desc f ((adj.homEquiv Y B).symm h.1) (by
    symm
    apply (marked_mate_iff adj y f _).mp
    rw [Equiv.apply_symm_apply]
    exact h.2), by simp⟩
  left_inv h := by
    apply Subtype.ext
    apply pushout.hom_ext
    · simpa using h.2.symm
    · simp
  right_inv h := by
    apply Subtype.ext
    simp
noncomputable def relativeCounit (adj : L ⊣ U) {X A : C} (e : X ⟶ A)
    [HasPushout (adj.counit.app X) (L.map (U.map e))] :
    pushout (adj.counit.app X) (L.map (U.map e)) ⟶ A :=
  pushout.desc e (adj.counit.app A) (by simp)
theorem relativeCounit_mark (adj : L ⊣ U) {X A : C} (e : X ⟶ A)
    [HasPushout (adj.counit.app X) (L.map (U.map e))] :
    pushout.inl _ _ ≫ relativeCounit adj e = e := by
  simp [relativeCounit]
theorem relativeCounit_right (adj : L ⊣ U) {X A : C} (e : X ⟶ A)
    [HasPushout (adj.counit.app X) (L.map (U.map e))] :
    pushout.inr _ _ ≫ relativeCounit adj e = adj.counit.app A := by
  simp [relativeCounit]
def interpretedFactor {X A B : C} {e : X ⟶ A} {f : X ⟶ B}
    (h : MarkedFactor e f) : MarkedFactor (U.map e) (U.map f) :=
  ⟨U.map h.1, by rw [← U.map_comp, h.2]⟩
theorem interpreted_factor_is_counit (adj : L ⊣ U) {X A B : C}
    (e : X ⟶ A) (f : X ⟶ B)
    [HasPushout (adj.counit.app X) (L.map (U.map e))]
    (h : MarkedFactor e f) :
    relativeEquiv adj (U.map e) f
      (markedPrecomp (relativeCounit adj e) (relativeCounit_mark adj e) h) =
      interpretedFactor (U := U) h := by
  apply Subtype.ext
  change adj.homEquiv _ _ (pushout.inr _ _ ≫ (relativeCounit adj e ≫ h.1)) = _
  rw [← Category.assoc, relativeCounit_right, adj.homEquiv_naturality_right, mate_counit, Category.id_comp]
  rfl
end Relative
section Probe
variable {C : Type u} [Category.{v} C]
def BoundaryData {P0 A0 P1 B : C} (r0 : P0 ⟶ A0) (i0 : P0 ⟶ P1) :=
  {f : (A0 ⟶ B) × (P1 ⟶ B) // r0 ≫ f.1 = i0 ≫ f.2}
noncomputable def boundaryEquiv {P0 A0 P1 B : C} (r0 : P0 ⟶ A0)
    (i0 : P0 ⟶ P1) [HasPushout r0 i0] :
    (pushout r0 i0 ⟶ B) ≃ BoundaryData (B := B) r0 i0 where
  toFun f := ⟨(pushout.inl _ _ ≫ f, pushout.inr _ _ ≫ f), by
    rw [← Category.assoc, ← Category.assoc, pushout.condition]⟩
  invFun f := pushout.desc f.1.1 f.1.2 f.2
  left_inv f := by
    apply pushout.hom_ext <;> simp
  right_inv f := by
    apply Subtype.ext
    apply Prod.ext <;> simp
def boundaryRestriction {P0 A0 P1 A1 B : C} {r0 : P0 ⟶ A0}
    {i0 : P0 ⟶ P1} (i1 : A0 ⟶ A1) (r1 : P1 ⟶ A1)
    (h : r0 ≫ i1 = i0 ≫ r1) (f : A1 ⟶ B) :
      BoundaryData (B := B) r0 i0 :=
  ⟨(i1 ≫ f, r1 ≫ f), by rw [← Category.assoc, ← Category.assoc, h]⟩
theorem boundary_factor {P0 A0 P1 A1 B : C} {r0 : P0 ⟶ A0}
    {i0 : P0 ⟶ P1} (i1 : A0 ⟶ A1) (r1 : P1 ⟶ A1)
    (h : r0 ≫ i1 = i0 ≫ r1) [HasPushout r0 i0] (f : A1 ⟶ B) :
    boundaryRestriction i1 r1 h f =
      boundaryEquiv r0 i0 (pushout.desc i1 r1 h ≫ f) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [boundaryRestriction,boundaryEquiv]
theorem probe_surj_iff_split {P0 A0 P1 A1 : C} {r0 : P0 ⟶ A0}
    {i0 : P0 ⟶ P1} (i1 : A0 ⟶ A1) (r1 : P1 ⟶ A1)
    (h : r0 ≫ i1 = i0 ≫ r1) [HasPushout r0 i0] :
    (∀ B : C, Function.Surjective (boundaryRestriction (B := B) i1 r1 h)) ↔
    ∃ s : A1 ⟶ pushout r0 i0, pushout.desc i1 r1 h ≫ s = 𝟙 _ := by
  rw [← precomp_surj_iff_split_mono (pushout.desc i1 r1 h)]
  constructor
  · intro hs B q
    obtain ⟨f, hf⟩ := hs B (boundaryEquiv r0 i0 q)
    refine ⟨f, (boundaryEquiv r0 i0).injective ?_⟩
    rw [← boundary_factor]
    exact hf
  · intro hs B q
    obtain ⟨f, hf⟩ := hs B ((boundaryEquiv r0 i0).symm q)
    refine ⟨f, ?_⟩
    change pushout.desc i1 r1 h ≫ f = _ at hf
    rw [boundary_factor, hf, Equiv.apply_symm_apply]
theorem probe_inj_iff_epi {P0 A0 P1 A1 : C} {r0 : P0 ⟶ A0}
    {i0 : P0 ⟶ P1} (i1 : A0 ⟶ A1) (r1 : P1 ⟶ A1)
    (h : r0 ≫ i1 = i0 ≫ r1) [HasPushout r0 i0] :
    (∀ B : C, Function.Injective (boundaryRestriction (B := B) i1 r1 h)) ↔
    Epi (pushout.desc i1 r1 h) := by
  rw [← precomp_inj_iff_epi (pushout.desc i1 r1 h)]
  constructor
  · intro hs B a b hab
    apply hs B
    rw [boundary_factor, boundary_factor]
    exact congrArg (boundaryEquiv r0 i0) hab
  · intro hs B a b hab
    apply hs B
    apply (boundaryEquiv r0 i0).injective
    rw [← boundary_factor, ← boundary_factor]
    exact hab
theorem probe_bij_iff_iso {P0 A0 P1 A1 : C} {r0 : P0 ⟶ A0}
    {i0 : P0 ⟶ P1} (i1 : A0 ⟶ A1) (r1 : P1 ⟶ A1)
    (h : r0 ≫ i1 = i0 ≫ r1) [HasPushout r0 i0] :
    (∀ B : C, Function.Bijective (boundaryRestriction (B := B) i1 r1 h)) ↔
    IsIso (pushout.desc i1 r1 h) := by
  rw [← precomp_bij_iff_iso (pushout.desc i1 r1 h)]
  constructor
  · intro hs
    have h1 := (probe_inj_iff_epi i1 r1 h).mp (fun B => (hs B).1)
    have h2 := (probe_surj_iff_split i1 r1 h).mp (fun B => (hs B).2)
    exact fun B => ⟨(precomp_inj_iff_epi _).mpr h1 B,
      (precomp_surj_iff_split_mono _).mpr h2 B⟩
  · intro hs
    have h1 := (precomp_inj_iff_epi (pushout.desc i1 r1 h)).mp (fun B => (hs B).1)
    have h2 := (precomp_surj_iff_split_mono (pushout.desc i1 r1 h)).mp (fun B => (hs B).2)
    exact fun B => ⟨(probe_inj_iff_epi i1 r1 h).mpr h1 B,
      (probe_surj_iff_split i1 r1 h).mpr h2 B⟩
end Probe

section Mates
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
theorem postcomp_bij_iff_iso {P A : C} (r : P ⟶ A) :
    (∀ B : C, Function.Bijective (fun h : B ⟶ P => h ≫ r)) ↔ IsIso r := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (h A).2 (𝟙 A)
    change s ≫ r = 𝟙 A at hs
    have hrs : r ≫ s = 𝟙 P := by
      apply (h P).1
      change (r ≫ s) ≫ r = 𝟙 P ≫ r
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    exact ⟨⟨s, hrs, hs⟩⟩
  · intro h B
    constructor
    · intro a b hab
      exact (cancel_mono r).mp hab
    · intro k
      refine ⟨k ≫ inv r, ?_⟩
      change (k ≫ inv r) ≫ r = k
      simp
variable {F G : C ⥤ D} {U V : D ⥤ C}
def rightMateApp (a : F ⊣ U) (b : G ⊣ V) (β : G ⟶ F) (Y : D) :
    U.obj Y ⟶ V.obj Y :=
  b.homEquiv (U.obj Y) Y (β.app (U.obj Y) ≫ a.counit.app Y)
theorem mate_intertwines (a : F ⊣ U) (b : G ⊣ V) (β : G ⟶ F)
    {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    b.homEquiv X Y (β.app X ≫ f) =
      a.homEquiv X Y f ≫ rightMateApp a b β Y := by
  rw [rightMateApp, ← b.homEquiv_naturality_left]
  congr 1
  have hf : F.map (a.homEquiv X Y f) ≫ a.counit.app Y = f := by
    simpa only [Adjunction.homEquiv_symm_apply] using (a.homEquiv X Y).symm_apply_apply f
  rw [← Category.assoc, β.naturality, Category.assoc, hf]
theorem rightMate_natural (a : F ⊣ U) (b : G ⊣ V) (β : G ⟶ F)
    {X Y : D} (f : X ⟶ Y) :
    U.map f ≫ rightMateApp a b β Y =
      rightMateApp a b β X ≫ V.map f := by
  have h := mate_intertwines a b β (a.counit.app X ≫ f)
  rw [a.homEquiv_naturality_right] at h
  change b.homEquiv (U.obj X) Y (β.app (U.obj X) ≫ a.counit.app X ≫ f) =
    (a.homEquiv (U.obj X) X (a.counit.app X) ≫ U.map f) ≫ rightMateApp a b β Y at h
  rw [mate_counit, Category.id_comp] at h
  rw [← h, rightMateApp, ← b.homEquiv_naturality_right, Category.assoc]
theorem mate_equivalent_exactness (a : F ⊣ U) (b : G ⊣ V) (β : G ⟶ F) :
    (∀ X : C, IsIso (β.app X)) ↔ (∀ Y : D, IsIso (rightMateApp a b β Y)) := by
  constructor
  · intro hx Y
    apply (postcomp_bij_iff_iso _).mp
    intro X
    have h := (precomp_bij_iff_iso (β.app X)).mpr (hx X) Y
    constructor
    · intro g k hk
      apply (a.homEquiv X Y).symm.injective
      apply h.1
      apply (b.homEquiv X Y).injective
      rw [mate_intertwines, mate_intertwines, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hk
    · intro g
      obtain ⟨f,hf⟩ := h.2 ((b.homEquiv X Y).symm g)
      refine ⟨a.homEquiv X Y f, ?_⟩
      change a.homEquiv X Y f ≫ rightMateApp a b β Y = g
      rw [← mate_intertwines]
      change β.app X ≫ f = _ at hf
      rw [hf, Equiv.apply_symm_apply]
  · intro hy X
    apply (precomp_bij_iff_iso _).mp
    intro Y
    have h := (postcomp_bij_iff_iso (rightMateApp a b β Y)).mpr (hy Y) X
    constructor
    · intro f g hfg
      apply (a.homEquiv X Y).injective
      apply h.1
      change a.homEquiv X Y f ≫ rightMateApp a b β Y = a.homEquiv X Y g ≫ rightMateApp a b β Y
      rw [← mate_intertwines, ← mate_intertwines]
      exact congrArg (b.homEquiv X Y) hfg
    · intro g
      obtain ⟨k,hk⟩ := h.2 (b.homEquiv X Y g)
      refine ⟨(a.homEquiv X Y).symm k, ?_⟩
      apply (b.homEquiv X Y).injective
      rw [mate_intertwines, Equiv.apply_symm_apply]
      exact hk
end Mates
section ActualRepresentatives
universe w z
variable {C : Type u} {B : Type u'} [Category.{v} C] [Category.{v'} B]
abbrev Rep (P : C ⥤ Type w) (ρ : C ⥤ B) (t : B) :=
  Σ x : C, (P.obj x) × (ρ.obj x ⟶ t)
inductive RepRel (P : C ⥤ Type w) (ρ : C ⥤ B) (t : B) :
    Rep P ρ t → Rep P ρ t → Prop
  | step {x y : C} (f : x ⟶ y) (a : P.obj x) (h : ρ.obj y ⟶ t) :
      RepRel P ρ t ⟨x, a, ρ.map f ≫ h⟩ ⟨y, P.map f a, h⟩
def postRep {P : C ⥤ Type w} {ρ : C ⥤ B} {t t' : B} (k : t ⟶ t') :
    Rep P ρ t → Rep P ρ t'
  | ⟨x, a, h⟩ => ⟨x, a, h ≫ k⟩
theorem postRep_rel {P : C ⥤ Type w} {ρ : C ⥤ B} {t t' : B}
    (k : t ⟶ t') {a b : Rep P ρ t} (h : RepRel P ρ t a b) :
    RepRel P ρ t' (postRep k a) (postRep k b) := by
  cases h with
  | step f a h =>
    simp only [postRep, Category.assoc]
    exact RepRel.step f a (h ≫ k)
theorem postRep_equiv {P : C ⥤ Type w} {ρ : C ⥤ B} {t t' : B}
    (k : t ⟶ t') {a b : Rep P ρ t}
    (h : Relation.EqvGen (RepRel P ρ t) a b) :
    Relation.EqvGen (RepRel P ρ t') (postRep k a) (postRep k b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (postRep_rel k h)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c h h' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
def adjRepValue {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} (r : Rep P ρ t) : P.obj (g.obj t) :=
  P.map (a.homEquiv r.1 t r.2.2) r.2.1
theorem adjRepValue_rel {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} {r s : Rep P ρ t}
    (h : RepRel P ρ t r s) :
    adjRepValue a r = adjRepValue a s := by
  cases h with
  | step f w k =>
    simp only [adjRepValue, a.homEquiv_naturality_left, P.map_comp]
    rfl
theorem adjRepValue_eqv {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} {r s : Rep P ρ t}
    (h : Relation.EqvGen (RepRel P ρ t) r s) :
    adjRepValue a r = adjRepValue a s := by
  induction h with
  | rel _ _ h => exact adjRepValue_rel a h
  | refl _ => rfl
  | symm _ _ h ih => exact ih.symm
  | trans _ _ _ h h' ih ih' => exact ih.trans ih'
theorem adjRep_canonical {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} (r : Rep P ρ t) :
    Relation.EqvGen (RepRel P ρ t) r
      ⟨g.obj t, adjRepValue a r, a.counit.app t⟩ := by
  rcases r with ⟨x,w,h⟩
  have hh : ρ.map (a.homEquiv x t h) ≫ a.counit.app t = h := by
    simpa only [Adjunction.homEquiv_symm_apply] using (a.homEquiv x t).symm_apply_apply h
  have hrel := RepRel.step (P := P) (ρ := ρ) (a.homEquiv x t h) w (a.counit.app t)
  rw [hh] at hrel
  exact Relation.EqvGen.rel _ _ hrel
theorem adjRep_canonical_value {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} (w : P.obj (g.obj t)) :
    adjRepValue a ⟨g.obj t, w, a.counit.app t⟩ = w := by
  change P.map (a.homEquiv (g.obj t) t (a.counit.app t)) w = w
  rw [mate_counit, P.map_id]
  rfl
theorem adjRepValue_surj {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) (t : B) : Function.Surjective (adjRepValue (P := P) a (t := t)) := by
  intro w
  exact ⟨⟨g.obj t,w,a.counit.app t⟩,adjRep_canonical_value a w⟩
theorem adjRepValue_eq_iff {P : C ⥤ Type w} {ρ : C ⥤ B} {g : B ⥤ C}
    (a : ρ ⊣ g) {t : B} (r s : Rep P ρ t) :
    adjRepValue a r = adjRepValue a s ↔ Relation.EqvGen (RepRel P ρ t) r s := by
  constructor
  · intro hh
    have h1 := adjRep_canonical a r
    have h2 := adjRep_canonical a s
    rw [hh] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · exact adjRepValue_eqv a
structure ActualCone (P : C ⥤ Type w) (ρ : C ⥤ B) (m : B) where
  leg : ∀ x : C, P.obj x → (m ⟶ ρ.obj x)
  compat : ∀ {x y : C} (f : x ⟶ y) (a : P.obj x),
    leg x a ≫ ρ.map f = leg y (P.map f a)
def coneValue {P : C ⥤ Type w} {ρ : C ⥤ B} {m t : B} (k : ActualCone P ρ m)
    (r : Rep P ρ t) : m ⟶ t := k.leg r.1 r.2.1 ≫ r.2.2
theorem coneValue_rel {P : C ⥤ Type w} {ρ : C ⥤ B} {m t : B}
    (k : ActualCone P ρ m) {r s : Rep P ρ t} (h : RepRel P ρ t r s) :
    coneValue k r = coneValue k s := by
  cases h
  simp only [coneValue, ← Category.assoc, k.compat]
theorem coneValue_eqv {P : C ⥤ Type w} {ρ : C ⥤ B} {m t : B}
    (k : ActualCone P ρ m) {r s : Rep P ρ t}
    (h : Relation.EqvGen (RepRel P ρ t) r s) : coneValue k r = coneValue k s := by
  induction h with
  | rel _ _ h => exact coneValue_rel k h
  | refl _ => rfl
  | symm _ _ h ih => exact ih.symm
  | trans _ _ _ h h' ih ih' => exact ih.trans ih'
def SplitRecord {P : C ⥤ Type w} {ρ : C ⥤ B} {m : B} (k : ActualCone P ρ m) :=
  ∃ (x : C) (a : P.obj x) (s : ρ.obj x ⟶ m), k.leg x a ≫ s = 𝟙 m
theorem cone_surj_iff_split_record {P : C ⥤ Type w} {ρ : C ⥤ B} {m : B}
    (k : ActualCone P ρ m) :
    (∀ t : B, Function.Surjective (coneValue (t := t) k)) ↔ SplitRecord k := by
  constructor
  · intro h
    obtain ⟨⟨x,a,s⟩,hs⟩ := h m (𝟙 m)
    exact ⟨x,a,s,hs⟩
  · rintro ⟨x,a,s,hs⟩ t h
    refine ⟨⟨x,a,s ≫ h⟩,?_⟩
    change k.leg x a ≫ (s ≫ h) = h
    rw [← Category.assoc, hs, Category.id_comp]
def ZigzagCondition {P : C ⥤ Type w} {ρ : C ⥤ B} {m : B}
    (k : ActualCone P ρ m) (x : C) (a : P.obj x) (s : ρ.obj x ⟶ m) : Prop :=
  ∀ (y : C) (b : P.obj y),
    Relation.EqvGen (RepRel P ρ (ρ.obj y))
      ⟨y,b,𝟙 (ρ.obj y)⟩ ⟨x,a,s ≫ k.leg y b⟩
theorem zigzag_iff_cone_eq_implies_rel {P : C ⥤ Type w} {ρ : C ⥤ B}
    {m : B} (k : ActualCone P ρ m) (x : C) (a : P.obj x)
    (s : ρ.obj x ⟶ m) (hs : k.leg x a ≫ s = 𝟙 m) :
    ZigzagCondition k x a s ↔
      ∀ (t : B) (r r' : Rep P ρ t),
        coneValue k r = coneValue k r' → Relation.EqvGen (RepRel P ρ t) r r' := by
  constructor
  · intro h t r r' heq
    rcases r with ⟨y,b,g⟩
    rcases r' with ⟨y',b',g'⟩
    have h1 := postRep_equiv g (h y b)
    have h2 := postRep_equiv g' (h y' b')
    simp only [postRep, Category.id_comp, Category.assoc] at h1 h2
    change k.leg y b ≫ g = k.leg y' b' ≫ g' at heq
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro h y b
    apply h (ρ.obj y)
    change k.leg y b ≫ 𝟙 (ρ.obj y) = k.leg x a ≫ (s ≫ k.leg y b)
    rw [← Category.assoc, hs, Category.id_comp, Category.comp_id]
theorem complete_cone_iff_record_and_zigzags {P : C ⥤ Type w} {ρ : C ⥤ B}
    {m : B} (k : ActualCone P ρ m) :
    ((∀ t : B, Function.Surjective (coneValue (t := t) k)) ∧
      ∀ (t : B) (r r' : Rep P ρ t),
        coneValue k r = coneValue k r' → Relation.EqvGen (RepRel P ρ t) r r') ↔
    ∃ (x : C) (a : P.obj x) (s : ρ.obj x ⟶ m),
      k.leg x a ≫ s = 𝟙 m ∧ ZigzagCondition k x a s := by
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨x,a,s,hs⟩ := (cone_surj_iff_split_record k).mp h1
    exact ⟨x,a,s,hs,(zigzag_iff_cone_eq_implies_rel k x a s hs).mpr h2⟩
  · rintro ⟨x,a,s,hs,hz⟩
    exact ⟨(cone_surj_iff_split_record k).mpr ⟨x,a,s,hs⟩,
      (zigzag_iff_cone_eq_implies_rel k x a s hs).mp hz⟩
end ActualRepresentatives
section Absolute
universe w z z'
variable {C : Type u} {B : Type u'} {E : Type z}
  [Category.{v} C] [Category.{v'} B] [Category.{z'} E]
structure ImageCone (P : C ⥤ Type w) (ρ : C ⥤ B) (H : B ⥤ E) (q : E) where
  leg : ∀ x : C, P.obj x → (q ⟶ H.obj (ρ.obj x))
  compat : ∀ {x y : C} (f : x ⟶ y) (a : P.obj x),
    leg x a ≫ H.map (ρ.map f) = leg y (P.map f a)
def imageConeValue {P : C ⥤ Type w} {ρ : C ⥤ B} {H : B ⥤ E} {q : E} {t : B}
    (k : ImageCone P ρ H q) (r : Rep P ρ t) : q ⟶ H.obj t :=
  k.leg r.1 r.2.1 ≫ H.map r.2.2
theorem imageConeValue_rel {P : C ⥤ Type w} {ρ : C ⥤ B} {H : B ⥤ E}
    {q : E} {t : B} (k : ImageCone P ρ H q) {r s : Rep P ρ t}
    (h : RepRel P ρ t r s) : imageConeValue k r = imageConeValue k s := by
  cases h
  simp only [imageConeValue, H.map_comp, ← Category.assoc, k.compat]
theorem imageConeValue_eqv {P : C ⥤ Type w} {ρ : C ⥤ B} {H : B ⥤ E}
    {q : E} {t : B} (k : ImageCone P ρ H q) {r s : Rep P ρ t}
    (h : Relation.EqvGen (RepRel P ρ t) r s) : imageConeValue k r = imageConeValue k s := by
  induction h with
  | rel _ _ h => exact imageConeValue_rel k h
  | refl _ => rfl
  | symm _ _ h ih => exact ih.symm
  | trans _ _ _ h h' ih ih' => exact ih.trans ih'
theorem split_zigzag_absolute_limit {P : C ⥤ Type w} {ρ : C ⥤ B} {m : B}
    {H : B ⥤ E} {q : E} (k : ActualCone P ρ m)
    (x : C) (a : P.obj x) (s : ρ.obj x ⟶ m)
    (hs : k.leg x a ≫ s = 𝟙 m) (hz : ZigzagCondition k x a s)
    (c : ImageCone P ρ H q) :
    ∃! f : q ⟶ H.obj m, ∀ (y : C) (b : P.obj y),
      f ≫ H.map (k.leg y b) = c.leg y b := by
  refine ⟨c.leg x a ≫ H.map s,?_,?_⟩
  · intro y b
    have h := imageConeValue_eqv c (hz y b)
    simp only [imageConeValue, H.map_id, Category.comp_id, H.map_comp] at h
    rw [Category.assoc]
    exact h.symm
  · intro f hf
    calc f = f ≫ H.map (k.leg x a ≫ s) := by rw [hs,H.map_id,Category.comp_id]
      _ = c.leg x a ≫ H.map s := by rw [H.map_comp,← Category.assoc,hf x a]
end Absolute

section Combined
universe w w' z z' q q'
variable {C : Type u} {D : Type u'} {B : Type w} {E : Type z}
  [Category.{v} C] [Category.{v'} D] [Category.{w'} B] [Category.{z'} E]
variable {ρ : C ⥤ B} {σ : D ⥤ E} {U : C ⥤ D} {T : B ⥤ E} {M : E ⥤ B}
variable {g : B ⥤ C} {h : E ⥤ D} {L : D ⥤ C}
def principalApp (a : ρ ⊣ g) (b : σ ⊣ h) (α : U ⋙ σ ⟶ ρ ⋙ T) (z : B) :
    U.obj (g.obj z) ⟶ h.obj (T.obj z) :=
  b.homEquiv _ _ (α.app (g.obj z) ≫ T.map (a.counit.app z))
def directMateApp (m : M ⊣ T) (α : U ⋙ σ ⟶ ρ ⋙ T) (x : C) :
    M.obj (σ.obj (U.obj x)) ⟶ ρ.obj x :=
  (m.homEquiv _ _).symm (α.app x)
def leftMateApp (l : L ⊣ U) (m : M ⊣ T) (α : U ⋙ σ ⟶ ρ ⋙ T) (y : D) :
    M.obj (σ.obj y) ⟶ ρ.obj (L.obj y) :=
  (m.homEquiv _ _).symm (σ.map (l.unit.app y) ≫ α.app (L.obj y))
theorem directMate_factor (l : L ⊣ U) (m : M ⊣ T) (α : U ⋙ σ ⟶ ρ ⋙ T)
    (x : C) :
    leftMateApp l m α (U.obj x) ≫ ρ.map (l.counit.app x) = directMateApp m α x := by
  apply (m.homEquiv (σ.obj (U.obj x)) (ρ.obj x)).injective
  rw [m.homEquiv_naturality_right]
  simp only [leftMateApp,directMateApp,Equiv.apply_symm_apply]
  have hh := α.naturality (l.counit.app x)
  change σ.map (U.map (l.counit.app x)) ≫ α.app x =
    α.app (L.obj (U.obj x)) ≫ T.map (ρ.map (l.counit.app x)) at hh
  rw [Category.assoc, ← hh, ← Category.assoc, ← σ.map_comp]
  simp
theorem actual_recomputed_mate (a : ρ ⊣ g) (b : σ ⊣ h) (m : M ⊣ T)
    (α : U ⋙ σ ⟶ ρ ⋙ T) {x : C} {z : B} (f : x ⟶ g.obj z) :
    (m.homEquiv (σ.obj (U.obj x)) z).symm
      ((b.homEquiv (U.obj x) (T.obj z)).symm
        (U.map f ≫ principalApp a b α z)) =
    directMateApp m α x ≫ (a.homEquiv x z).symm f := by
  apply (m.homEquiv (σ.obj (U.obj x)) z).injective
  rw [Equiv.apply_symm_apply,m.homEquiv_naturality_right]
  simp only [directMateApp,Equiv.apply_symm_apply,principalApp]
  rw [← b.homEquiv_naturality_left,Equiv.symm_apply_apply]
  have hh := α.naturality f
  change σ.map (U.map f) ≫ α.app (g.obj z) =
    α.app x ≫ T.map (ρ.map f) at hh
  rw [← Category.assoc,hh,Category.assoc,← T.map_comp,Adjunction.homEquiv_symm_apply]
end Combined
section Thin
universe w z
variable {C : Type u} {D : Type u'} {B : Type w} {E : Type z}
  [PartialOrder C] [PartialOrder D] [PartialOrder B] [PartialOrder E]
variable {ρ : C → B} {σ : D → E} {g : B → C} {h : E → D}
variable {U : C → D} {T : B → E} {M : E → B} {L : D → C}
theorem thin_principal_inequality (a : GaloisConnection ρ g) (b : GaloisConnection σ h)
    (sq : ∀ x, σ (U x) ≤ T (ρ x)) (ht : Monotone T) (z : B) :
    U (g z) ≤ h (T z) := by
  apply (b _ _).mp
  exact (sq _).trans (ht ((a _ _).mpr le_rfl))
theorem thin_nonadjoint_exact (a : GaloisConnection ρ g) (b : GaloisConnection σ h)
    (m : GaloisConnection M T) (hu : Monotone U)
    (sq : ∀ x, σ (U x) ≤ T (ρ x)) :
    (∀ z, U (g z) = h (T z)) ↔
      ∀ y, ∃ x, y ≤ U x ∧ ρ x = M (σ y) := by
  constructor
  · intro he y
    let z := M (σ y)
    refine ⟨g z,?_,?_⟩
    · rw [he]
      exact (b _ _).mp ((m _ _).mp le_rfl)
    · apply le_antisymm ((a _ _).mpr le_rfl)
      have hy : y ≤ U (g z) := by rw [he]; exact (b _ _).mp ((m _ _).mp le_rfl)
      exact (m _ _).mpr ((b.monotone_l hy).trans (sq _))
  · intro hs z
    apply le_antisymm (thin_principal_inequality a b sq m.monotone_u z)
    obtain ⟨x,hx,he⟩ := hs (h (T z))
    have hz : ρ x ≤ z := by
      rw [he]
      exact (m _ _).mpr ((b _ _).mpr le_rfl)
    exact hx.trans (hu ((a _ _).mp hz))
theorem thin_left_mate_iff (a : GaloisConnection ρ g) (b : GaloisConnection σ h)
    (m : GaloisConnection M T) (l : GaloisConnection L U)
    (sq : ∀ x, σ (U x) ≤ T (ρ x)) :
    (∀ z, U (g z) = h (T z)) ↔ ∀ y, M (σ y) = ρ (L y) := by
  rw [thin_nonadjoint_exact a b m l.monotone_u sq]
  constructor
  · intro he y
    obtain ⟨x,hx,heq⟩ := he y
    apply le_antisymm
    · exact (m _ _).mpr ((b.monotone_l ((l _ _).mp le_rfl)).trans (sq _))
    · rw [← heq]
      exact a.monotone_l ((l _ _).mpr hx)
  · intro he y
    exact ⟨L y,(l _ _).mp le_rfl,(he y).symm⟩
theorem thin_composite_no_hide {B : Type u'} {C : Type w}
    [PartialOrder B] [PartialOrder C]
    {x y : B} {z : C} (v : B → C)
    (hv : ∀ {a b}, v a ≤ v b → a ≤ b)
    (hv' : Monotone v) (hxy : x ≤ y) (hyz : v y ≤ z) (he : v x = z) :
    x = y ∧ v y = z := by
  have h1 : v x ≤ v y := hv' hxy
  have h2 : v y ≤ v x := he.symm ▸ hyz
  have h3 := le_antisymm h1 h2
  exact ⟨le_antisymm hxy (hv h2),h3.symm.trans he⟩
end Thin
section FiniteCounterexamples
def diagonal (b : Bool) := (b,b)
def firstBound (b : Bool × Bool) := b.1
def firstPrincipal (b : Bool) := (b,true)
theorem diagonal_first_law (b : Bool) : firstBound (diagonal b) = b := rfl
theorem first_bound_principal : GaloisConnection firstBound firstPrincipal := by
  intro a b
  change a.1 ≤ b ↔ a.1 ≤ b ∧ a.2 ≤ true
  simp
theorem principal_diag_fails : diagonal false ≠ firstPrincipal false := by decide
theorem diag_recomputed_exact (a b : Bool) :
    (a ≤ b) ↔ diagonal a ≤ firstPrincipal b := by
  change a ≤ b ↔ a ≤ b ∧ a ≤ true
  simp
theorem diagonal_witness_not_surjective :
    ¬ Function.Surjective (fun x : Bool => (x,x)) := by
  intro h
  obtain ⟨x,hx⟩ := h (false,true)
  cases x <;> contradiction
theorem projected_endpoint_witness_exact :
    Function.Bijective (fun x : Bool => ((x,x) : Bool × Bool).1) := Function.bijective_id
end FiniteCounterexamples
end RelativeDoctrine
