import Mathlib

namespace DefectRemoval
universe u
open CategoryTheory

section Trace
variable {J : Type u} [Category.{u} J] (O : J → Type u)

def Trace (i : J) := (j : J) → (i ⟶ j) → O j

def restrictTrace {i j : J} (f : i ⟶ j) (t : Trace O i) : Trace O j :=
  fun k g => t k (f ≫ g)

theorem restrict_id {i : J} (t : Trace O i) :
    restrictTrace O (𝟙 i) t = t := by
  funext j f
  simp [restrictTrace]

theorem restrict_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (t : Trace O i) :
    restrictTrace O g (restrictTrace O f t) = restrictTrace O (f ≫ g) t := by
  funext l h
  simp [restrictTrace, Category.assoc]

variable {O} {D : J ⥤ Type u} (obs : (i : J) → D.obj i → O i)

def trace {i : J} (x : D.obj i) : Trace O i :=
  fun j f => obs j (D.map f x)

theorem trace_read {i : J} (x : D.obj i) : trace obs x i (𝟙 i) = obs i x := by
  simp [trace]

theorem trace_natural {i j : J} (f : i ⟶ j) (x : D.obj i) :
    trace obs (D.map f x) = restrictTrace O f (trace obs x) := by
  funext k g
  simp [trace, restrictTrace]

def Realized (i : J) : Set (Trace O i) := Set.range (fun x : D.obj i => trace obs x)

theorem trace_realized {i : J} (x : D.obj i) : trace obs x ∈ Realized obs i :=
  ⟨x, rfl⟩

theorem realized_closed {i j : J} (f : i ⟶ j) {t : Trace O i} (ht : t ∈ Realized obs i) :
    restrictTrace O f t ∈ Realized obs j := by
  obtain ⟨x, rfl⟩ := ht
  exact ⟨D.map f x, trace_natural obs f x⟩

theorem kernel_step {i j : J} (f : i ⟶ j) {x y : D.obj i}
    (h : trace obs x = trace obs y) : trace obs (D.map f x) = trace obs (D.map f y) := by
  rw [trace_natural, trace_natural, h]

theorem kernel_observed {i : J} {x y : D.obj i} (h : trace obs x = trace obs y) :
    obs i x = obs i y := by
  simpa [trace] using congrArg (fun t : Trace O i => t i (𝟙 i)) h

theorem kernel_greatest (r : (i : J) → D.obj i → D.obj i → Prop)
    (step : ∀ {i j : J} (f : i ⟶ j) {x y : D.obj i}, r i x y → r j (D.map f x) (D.map f y))
    (safe : ∀ {i : J} {x y : D.obj i}, r i x y → obs i x = obs i y)
    {i : J} {x y : D.obj i} (h : r i x y) : trace obs x = trace obs y := by
  funext j f
  exact safe (step f h)

theorem exact_old_id {i : J} (h : Function.Injective (obs i)) {x y : D.obj i} :
    trace obs x = trace obs y ↔ x = y := by
  exact ⟨fun hxy => h (kernel_observed obs hxy), fun hxy => congrArg _ hxy⟩

variable {D' : J ⥤ Type u} (obs' : (i : J) → D'.obj i → O i)

theorem witness_image_exists (h : ∀ i, Realized obs' i = Realized obs i) {i : J} (x' : D'.obj i) :
    ∃ x : D.obj i, trace obs x = trace obs' x' := by
  have ht := trace_realized obs' x'
  rwa [h i] at ht

end Trace


section Records
variable {J K : Type u} [Category.{u} J] [Category.{u} K]
variable (P : J ⥤ K) (D : J ⥤ Type u) (C : K ⥤ Type u)

def Lab := (j : J) → C.obj (P.obj j) → D.obj j

def LabelLaw (t : Lab P D C) := ∀ {i j : J} (f : i ⟶ j) (c : C.obj (P.obj i)),
  D.map f (t i c) = t j (C.map (P.map f) c)

def RawRecord (k : K) := (j : J) → (k ⟶ P.obj j) → D.obj j

def Valid {k : K} (s : RawRecord P D k) := ∀ {i j : J} (f : i ⟶ j) (a : k ⟶ P.obj i),
  D.map f (s i a) = s j (a ≫ P.map f)

def Family := (k : K) → C.obj k → RawRecord P D k

def Move (r : Family P D C) := ∀ {k l : K} (g : k ⟶ l) (c : C.obj k) (j : J) (a : l ⟶ P.obj j),
  r l (C.map g c) j a = r k c j (g ≫ a)

def propagate (t : Lab P D C) : Family P D C := fun _ c j a => t j (C.map a c)

def recover (r : Family P D C) : Lab P D C := fun j c => r (P.obj j) c j (𝟙 (P.obj j))

theorem propagate_valid (t : Lab P D C) (h : LabelLaw P D C t) (k : K) (c : C.obj k) :
    Valid P D (propagate P D C t k c) := by
  intro i j f a
  simpa [propagate] using h f (C.map a c)

theorem propagate_move (t : Lab P D C) : Move P D C (propagate P D C t) := by
  intro k l g c j a
  simp [propagate]

theorem recover_propagate (t : Lab P D C) : recover P D C (propagate P D C t) = t := by
  funext j c
  simp [propagate, recover]

theorem propagate_recover (r : Family P D C) (h : Move P D C r) :
    propagate P D C (recover P D C r) = r := by
  funext k c j a
  simpa [propagate, recover] using h a c j (𝟙 _)

theorem recover_valid (r : Family P D C) (h : Move P D C r)
    (v : ∀ k c, Valid P D (r k c)) : LabelLaw P D C (recover P D C r) := by
  intro i j f c
  have h₁ := v (P.obj i) c f (𝟙 _)
  have h₂ := h (P.map f) c j (𝟙 _)
  simpa [recover] using (show D.map f (r (P.obj i) c i (𝟙 _)) =
      r (P.obj j) (C.map (P.map f) c) j (𝟙 _) by simpa using
        (h₁.trans (by simpa using h₂.symm)))

def propagationEquiv :
    {t : Lab P D C // LabelLaw P D C t} ≃
    {r : Family P D C // Move P D C r ∧ ∀ k c, Valid P D (r k c)} where
  toFun t := ⟨propagate P D C t.val, propagate_move P D C t.val, propagate_valid P D C t.val t.property⟩
  invFun r := ⟨recover P D C r.val, recover_valid P D C r.val r.property.1 r.property.2⟩
  left_inv t := Subtype.ext (recover_propagate P D C t.val)
  right_inv r := Subtype.ext (propagate_recover P D C r.val r.property.1)

theorem record_iff :
    (∃ t : Lab P D C, LabelLaw P D C t) ↔
    (∃ r : Family P D C, Move P D C r ∧ ∀ k c, Valid P D (r k c)) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨propagate P D C t, propagate_move P D C t, propagate_valid P D C t h⟩
  · rintro ⟨r,h,v⟩
    exact ⟨recover P D C r, recover_valid P D C r h v⟩

end Records

section Orbit
variable {G X : Type u} [Group G] [MulAction G X]

def orbital (x : X) := {y : X // ∃ g : G, g • x = y}

instance orbitAction (x : X) : MulAction G (orbital (G:=G) x) where
  smul g y := ⟨g • y.val, by
    obtain ⟨h, hh⟩ := y.property
    exact ⟨g*h, by rw [mul_smul, hh]⟩⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g h y.val)

def orbPoint (x : X) : orbital (G:=G) x := ⟨x, 1, one_smul G x⟩

def eqMap {C : Type u} [MulAction G C] (f : C → X) : Prop :=
  ∀ (g : G) c, f (g • c) = g • f c

theorem orbit_proj (x : X) : eqMap (G:=G) (fun y : orbital (G:=G) x => y.val) := by
  intro g y
  rfl

theorem equiv_fixed {C : Type u} [MulAction G C] (f : C → X) (H : eqMap (G:=G) f) (c : C)
    (hc : ∀ g : G, g • c = c) : ∀ g : G, g • f c = f c := by
  intro g
  rw [← H g c, hc]

theorem orbit_contained_in_image {C : Type u} [MulAction G C] (f : C → X)
    (H : eqMap (G:=G) f) (c : C) (y : orbital (G:=G) (f c)) : y.val ∈ Set.range f := by
  obtain ⟨g, hg⟩ := y.property
  exact ⟨g • c, (H g c).trans hg⟩

noncomputable def liftOrb {C : Type u} [MulAction G C] (f : C → X)
    (H : eqMap (G:=G) f) (c : C) (y : orbital (G:=G) (f c)) : C :=
  Classical.choose (orbit_contained_in_image f H c y)

theorem liftOrb_spec {C : Type u} [MulAction G C] (f : C → X)
    (H : eqMap (G:=G) f) (c : C) (y : orbital (G:=G) (f c)) :
    f (liftOrb f H c y) = y.val :=
  Classical.choose_spec (orbit_contained_in_image f H c y)

theorem liftOrb_inj {C : Type u} [MulAction G C] (f : C → X)
    (H : eqMap (G:=G) f) (c : C) : Function.Injective (liftOrb f H c) := by
  intro y z he
  exact Subtype.ext ((liftOrb_spec f H c y).symm.trans
    ((congrArg f he).trans (liftOrb_spec f H c z)))

theorem orbit_card_lower {C : Type u} [MulAction G C] [Fintype C] (f : C → X)
    (H : eqMap (G:=G) f) (c : C) [Fintype (orbital (G:=G) (f c))] :
    Fintype.card (orbital (G:=G) (f c)) ≤ Fintype.card C :=
  Fintype.card_le_of_injective _ (liftOrb_inj f H c)

theorem orbit_finite_of_finite_chart {C : Type u} [MulAction G C] [Finite C]
    (f : C → X) (H : eqMap (G:=G) f) (c : C) : Finite (orbital (G:=G) (f c)) :=
  Finite.of_injective _ (liftOrb_inj f H c)

theorem fixed_of_all_representatives {C : Type u} [MulAction G C]
    (f : C → X) (H : eqMap (G:=G) f) (c : C) (h : ∀ d : C, f d = f c) :
    ∀ g : G, g • f c = f c := by
  intro g
  rw [← H g c]
  exact h _


def budgetRepair (n : ℕ) : Prop :=
  ∃ (C : Type u) (A : MulAction G C), letI := A
    ∃ (_ : C) (_ : C ↪ Fin n) (f : C → X), eqMap (G:=G) f

theorem budget_iff_orbit (n : ℕ) :
    budgetRepair (G:=G) (X:=X) n ↔ ∃ x : X, Nonempty (orbital (G:=G) x ↪ Fin n) := by
  constructor
  · rintro ⟨C,A,c,j,f,h⟩
    letI : MulAction G C := A
    exact ⟨f c, ⟨(⟨liftOrb f h c, liftOrb_inj f h c⟩ : orbital (G:=G) (f c) ↪ C).trans j⟩⟩
  · rintro ⟨x, ⟨j⟩⟩
    exact ⟨orbital (G:=G) x, inferInstance, orbPoint (G:=G) x, j, Subtype.val, orbit_proj x⟩

theorem repair_mono {m n : ℕ} (h : m ≤ n) (r : budgetRepair (G:=G) (X:=X) m) :
    budgetRepair (G:=G) (X:=X) n := by
  obtain ⟨x, ⟨j⟩⟩ := (budget_iff_orbit m).mp r
  exact (budget_iff_orbit n).mpr ⟨x, ⟨j.trans (Fin.castLEEmb h)⟩⟩

variable {Y : Type u} [MulAction G Y]

theorem project_repair (f : X → Y) (hf : eqMap (G:=G) f) {n : ℕ}
    (r : budgetRepair (G:=G) (X:=X) n) : budgetRepair (G:=G) (X:=Y) n := by
  obtain ⟨C,A,c,j,t,ht⟩ := r
  letI : MulAction G C := A
  refine ⟨C,A,c,j,f ∘ t,?_⟩
  intro g d
  exact (congrArg f (ht g d)).trans (hf g (t d))

theorem repair_by_mutual_maps (f : X → Y) (d : Y → X) (hf : eqMap (G:=G) f)
    (hd : eqMap (G:=G) d) (n : ℕ) :
    budgetRepair (G:=G) (X:=X) n ↔ budgetRepair (G:=G) (X:=Y) n :=
  ⟨project_repair f hf, project_repair d hd⟩

theorem base_stabilized (f : X → Y) (hf : eqMap (G:=G) f) (x : X)
    {g : G} (h : g • x = x) : g • f x = f x := by
  rw [← hf, h]

end Orbit
end DefectRemoval