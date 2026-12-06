import Mathlib

/- Pure groupoid descent: actual arrows in homotopy fibers and
   trivial monodromy criterion for a constant family. -/
namespace PalimpsestWeak

universe u v w

structure Gpd where
  Obj : Type u
  Arr : Obj → Obj → Type u
  id : (x : Obj) → Arr x x
  comp : {x y z : Obj} → Arr y z → Arr x y → Arr x z
  inv : {x y : Obj} → Arr x y → Arr y x
  assoc : ∀ {a b c d} (h : Arr c d) (g : Arr b c) (f : Arr a b),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {a b} (f : Arr a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Arr a b), comp f (id a) = f
  inv_comp : ∀ {a b} (f : Arr a b), comp (inv f) f = id a
  comp_inv : ∀ {a b} (f : Arr a b), comp f (inv f) = id b

theorem Gpd.left_cancel (G : Gpd.{u}) {a b c : G.Obj} (g : G.Arr b c)
    {f h : G.Arr a b} (eq : G.comp g f = G.comp g h) : f = h := by
  have x := congrArg (G.comp (G.inv g)) eq
  simpa only [← G.assoc,G.inv_comp,G.id_comp] using x

theorem Gpd.right_cancel (G : Gpd.{u}) {a b c : G.Obj} (f : G.Arr a b)
    {g h : G.Arr b c} (eq : G.comp g f = G.comp h f) : g = h := by
  have x := congrArg (fun k => G.comp k (G.inv f)) eq
  simpa only [G.assoc,G.comp_inv,G.comp_id] using x

structure Functor (G : Gpd.{u}) (H : Gpd.{v}) where
  obj : G.Obj → H.Obj
  arr : {a b : G.Obj} → G.Arr a b → H.Arr (obj a) (obj b)
  map_id : ∀ a, arr (G.id a) = H.id (obj a)
  map_comp : ∀ {a b c} (g : G.Arr b c) (f : G.Arr a b),
    arr (G.comp g f) = H.comp (arr g) (arr f)

def FiberObj {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) (y : H.Obj) :=
  {x : G.Obj // Nonempty (H.Arr (F.obj x) y)}

/- Retain actual comparison arrows rather than mere object existence. -/
structure RealFiber {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) (y : H.Obj) where
  x : G.Obj
  comparison : H.Arr (F.obj x) y

def FiberArr {G : Gpd.{u}} {H : Gpd.{v}} {F : Functor G H} {y : H.Obj}
    (p q : RealFiber F y) :=
  {f : G.Arr p.x q.x // H.comp q.comparison (F.arr f) = p.comparison}

def EssentiallySurjective {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) : Prop :=
  ∀ y, Nonempty (RealFiber F y)

def Full {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) : Prop :=
  ∀ a b, Function.Surjective (fun f : G.Arr a b => F.arr f)

def Faithful {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) : Prop :=
  ∀ a b, Function.Injective (fun f : G.Arr a b => F.arr f)

def ContractibleFiber {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) (y : H.Obj) : Prop :=
  Nonempty (RealFiber F y) ∧ ∀ p q : RealFiber F y, Nonempty (Unique (FiberArr p q))

theorem full_iff_fibers_connected {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) :
    Full F ↔ ∀ y (p q : RealFiber F y), Nonempty (FiberArr p q) := by
  constructor
  · intro h y p q
    obtain ⟨f,hf⟩ := h p.x q.x (H.comp (H.inv q.comparison) p.comparison)
    refine ⟨⟨f,?_⟩⟩
    change F.arr f = H.comp (H.inv q.comparison) p.comparison at hf
    rw [hf,← H.assoc,H.comp_inv,H.id_comp]
  · intro h a b k
    let p : RealFiber F (F.obj b) := ⟨a,k⟩
    let q : RealFiber F (F.obj b) := ⟨b,H.id (F.obj b)⟩
    obtain ⟨f⟩ := h _ p q
    refine ⟨f.val,?_⟩
    simpa only [p,q,FiberArr,H.id_comp] using f.property

theorem faithful_iff_fibers_thin {G : Gpd.{u}} {H : Gpd.{v}} (F : Functor G H) :
    Faithful F ↔ ∀ y (p q : RealFiber F y), Subsingleton (FiberArr p q) := by
  constructor
  · intro h y p q
    constructor
    intro f g
    apply Subtype.ext
    apply h p.x q.x
    apply H.left_cancel q.comparison
    exact f.property.trans g.property.symm
  · intro h a b f g e
    let p : RealFiber F (F.obj b) := ⟨a,F.arr f⟩
    let q : RealFiber F (F.obj b) := ⟨b,H.id _⟩
    let f' : FiberArr p q := ⟨f,H.id_comp _⟩
    let g' : FiberArr p q := ⟨g,(H.id_comp _).trans e.symm⟩
    exact congrArg Subtype.val ((h _ p q).elim f' g')

theorem equivalence_grade_iff_contractible_fibers {G : Gpd.{u}} {H : Gpd.{v}}
    (F : Functor G H) :
    (EssentiallySurjective F ∧ Full F ∧ Faithful F) ↔ ∀ y, ContractibleFiber F y := by
  constructor
  · rintro ⟨ess,full,faith⟩ y
    refine ⟨ess y,?_⟩
    intro p q
    obtain ⟨f⟩ := (full_iff_fibers_connected F).mp full y p q
    letI := (faithful_iff_fibers_thin F).mp faith y p q
    exact ⟨⟨⟨f⟩,fun z => Subsingleton.elim z f⟩⟩
  · intro h
    refine ⟨fun y => (h y).1,(full_iff_fibers_connected F).mpr ?_,
      (faithful_iff_fibers_thin F).mpr ?_⟩
    · intro y p q
      obtain ⟨v⟩ := (h y).2 p q
      exact ⟨v.default⟩
    · intro y p q
      obtain ⟨v⟩ := (h y).2 p q
      exact ⟨fun a b => (v.uniq a).trans (v.uniq b).symm⟩

def Connected (J : Gpd.{u}) : Prop := ∀ a b, Nonempty (J.Arr a b)

def constFunctor (J : Gpd.{u}) (W : Gpd.{v}) (x : W.Obj) : Functor J W where
  obj _ := x
  arr _ := W.id x
  map_id _ := rfl
  map_comp _ _ := (W.id_comp _).symm

structure Transformation {J : Gpd.{u}} {W : Gpd.{v}} (F G : Functor J W) where
  component : ∀ j, W.Arr (F.obj j) (G.obj j)
  natural : ∀ {a b} (f : J.Arr a b), W.comp (G.arr f) (component a) =
    W.comp (component b) (F.arr f)

@[ext] theorem Transformation.ext {J : Gpd.{u}} {W : Gpd.{v}} {F G : Functor J W}
    {f g : Transformation F G} (h : ∀ j, f.component j = g.component j) : f = g := by
  cases f
  cases g
  congr
  funext j
  exact h j

def constTransformation (J : Gpd.{u}) (W : Gpd.{v}) {x y : W.Obj} (f : W.Arr x y) :
    Transformation (constFunctor J W x) (constFunctor J W y) :=
  ⟨fun _ => f,fun _ => (W.id_comp f).trans (W.comp_id f).symm⟩

theorem constant_fully_faithful_connected (J : Gpd.{u}) (W : Gpd.{v}) (j₀ : J.Obj)
    (conn : Connected J) (x y : W.Obj) :
    Function.Bijective (constTransformation J W (x := x) (y := y)) := by
  constructor
  · intro f g e
    exact congrArg (fun t => t.component j₀) e
  · intro t
    refine ⟨t.component j₀,?_⟩
    ext j
    obtain ⟨f⟩ := conn j₀ j
    have e := t.natural f
    change W.comp (W.id y) (t.component j₀) = W.comp (t.component j) (W.id x) at e
    simpa only [W.id_comp,W.comp_id] using e

def TrivialMonodromy {J : Gpd.{u}} {W : Gpd.{v}} (F : Functor J W) : Prop :=
  ∀ a (l : J.Arr a a), F.arr l = W.id (F.obj a)

theorem monodromy_trivial_of_constant {J : Gpd.{u}} {W : Gpd.{v}} (F : Functor J W)
    (x : W.Obj) (t : Transformation (constFunctor J W x) F) :
    TrivialMonodromy F := by
  intro a l
  apply W.right_cancel (t.component a)
  have e := t.natural l
  change W.comp (F.arr l) (t.component a) = W.comp (t.component a) (W.id x) at e
  rw [W.comp_id] at e
  exact e.trans (W.id_comp _).symm

theorem path_independence {J : Gpd.{u}} {W : Gpd.{v}} (F : Functor J W)
    (h : TrivialMonodromy F) {a b : J.Obj} (p q : J.Arr a b) : F.arr p = F.arr q := by
  have e := h a (J.comp (J.inv q) p)
  rw [F.map_comp] at e
  apply W.left_cancel (F.arr (J.inv q))
  have eq := F.map_comp (J.inv q) q
  rw [J.inv_comp,F.map_id] at eq
  exact e.trans eq

theorem constant_exists_iff_trivial_monodromy {J : Gpd.{u}} {W : Gpd.{v}}
    (j₀ : J.Obj) (conn : Connected J) (F : Functor J W) :
    (∃ x : W.Obj, Nonempty (Transformation (constFunctor J W x) F)) ↔ TrivialMonodromy F := by
  constructor
  · rintro ⟨x,⟨t⟩⟩
    exact monodromy_trivial_of_constant F x t
  · intro h
    classical
    let q (a : J.Obj) : J.Arr j₀ a := Classical.choice (conn j₀ a)
    refine ⟨F.obj j₀,⟨⟨fun a => F.arr (q a),?_⟩⟩⟩
    intro a b f
    change W.comp (F.arr f) (F.arr (q a)) = W.comp (F.arr (q b)) (W.id (F.obj j₀))
    rw [←F.map_comp,W.comp_id]
    exact path_independence F h _ _

end PalimpsestWeak

namespace ExtensionDescent

variable {Q E G : Type*} [Group Q] [Group E] [Group G]

def Defect (s : Q → E) (q r : Q) := s q * s r * (s (q*r))⁻¹

theorem defect_in_kernel (p : E →* G) (rho : Q →* G) (s : Q → E)
    (hs : ∀ q, p (s q) = rho q) (q r : Q) :
    p (Defect s q r) = 1 := by
  simp only [Defect,map_mul,map_inv,hs,mul_inv_cancel]

theorem correction_iff_multiplicative (s k : Q → E) (q r : Q) :
    (k q * s q) * (k r * s r) = k (q*r) * s (q*r) ↔
      k q * s q * k r * (s q)⁻¹ * Defect s q r = k (q*r) := by
  constructor
  · intro h
    calc
      k q * s q * k r * (s q)⁻¹ * Defect s q r =
          ((k q * s q)*(k r*s r)) * (s (q*r))⁻¹ := by unfold Defect; group
      _ = k (q*r) := by rw [h]; group
  · intro h
    calc
      (k q * s q) * (k r * s r) =
          (k q * s q * k r * (s q)⁻¹ * Defect s q r) * s (q*r) := by unfold Defect; group
      _ = k (q*r)*s (q*r) := by rw [h]

theorem splitting_iff_correction (p : E →* G) (rho : Q →* G) (s : Q → E)
    (hs : ∀ q, p (s q) = rho q) :
    (∃ t : Q →* E, ∀ q, p (t q) = rho q) ↔
      ∃ k : Q → E, (∀ q, p (k q) = 1) ∧
        ∀ q r, k q * s q * k r * (s q)⁻¹ * Defect s q r = k (q*r) := by
  constructor
  · rintro ⟨t,ht⟩
    let k (q : Q) := t q * (s q)⁻¹
    have hk (q : Q) : k q * s q = t q := by dsimp [k]; group
    refine ⟨k,fun q => ?_,fun q r => ?_⟩
    · dsimp [k]
      simp only [map_mul,map_inv,ht,hs,mul_inv_cancel]
    · apply (correction_iff_multiplicative s k q r).mp
      simp only [hk,map_mul]
  · rintro ⟨k,hk,hcorr⟩
    let f (q : Q) : E := k q * s q
    have mul (a b : Q) : f (a*b) = f a * f b :=
      ((correction_iff_multiplicative s k a b).mpr (hcorr a b)).symm
    have one : f 1 = 1 := by
      have e := mul 1 1
      rw [one_mul] at e
      apply mul_left_cancel (a := f 1)
      rw [←e,mul_one]
    refine ⟨{toFun := f, map_one' := one, map_mul' := mul},fun q => ?_⟩
    change p (k q * s q) = rho q
    simp only [map_mul,hk,hs,one_mul]


def mod4to2 : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

theorem mod4to2_surj : Function.Surjective mod4to2 := by decide

theorem mod4to2_has_no_section :
    ¬ ∃ f : ZMod 2 →+ ZMod 4, ∀ x, mod4to2 (f x) = x := by
  rintro ⟨f,hf⟩
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  have et : f 1 + f 1 = 0 := by
    rw [←f.map_add,e,f.map_zero]
  have impossible : ∀ x : ZMod 4, x+x = 0 → mod4to2 x ≠ 1 := by decide
  exact impossible (f 1) et (hf 1)

end ExtensionDescent
