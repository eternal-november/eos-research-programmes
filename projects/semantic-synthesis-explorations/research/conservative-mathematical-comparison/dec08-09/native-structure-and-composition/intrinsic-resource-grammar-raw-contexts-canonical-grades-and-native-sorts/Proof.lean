import Mathlib
namespace IntrinsicGrammar

section Context
variable {M : Type*} [Monoid M] (L : M → Prop)
def CLe (x y : M) : Prop := ∀ l r, L (l * x * r) → L (l * y * r)
def CEq (x y : M) : Prop := CLe L x y ∧ CLe L y x

theorem cle_refl (x : M) : CLe L x x := by
  intro _ _ h
  exact h
theorem cle_trans {x y z : M} (hxy : CLe L x y) (hyz : CLe L y z) :
    CLe L x z := by
  intro l r h
  exact hyz l r (hxy l r h)
theorem cle_left {x y : M} (h : CLe L x y) (a : M) :
    CLe L (a*x) (a*y) := by
  intro l r hl
  have hx : L ((l*a)*x*r) := by simpa [mul_assoc] using hl
  simpa [mul_assoc] using h (l*a) r hx
theorem cle_right {x y : M} (h : CLe L x y) (a : M) :
    CLe L (x*a) (y*a) := by
  intro l r hl
  have hx : L (l*x*(a*r)) := by simpa [mul_assoc] using hl
  simpa [mul_assoc] using h l (a*r) hx
theorem cle_mul {x y z w : M} (hxy : CLe L x y) (hzw : CLe L z w) :
    CLe L (x*z) (y*w) :=
  cle_trans L (cle_right L hxy z) (cle_left L hzw y)
theorem ceq_refl (x : M) : CEq L x x := ⟨cle_refl L x, cle_refl L x⟩
theorem ceq_symm {x y : M} (h : CEq L x y) : CEq L y x := ⟨h.2,h.1⟩
theorem ceq_trans {x y z : M} (h : CEq L x y) (k : CEq L y z) :
    CEq L x z := ⟨cle_trans L h.1 k.1, cle_trans L k.2 h.2⟩
theorem ceq_mul {x y z w : M} (h : CEq L x y) (k : CEq L z w) :
    CEq L (x*z) (y*w) := ⟨cle_mul L h.1 k.1, cle_mul L h.2 k.2⟩
theorem acceptance_monotone {x y : M} (h : CLe L x y) (hx : L x) : L y := by
  simpa using h 1 1 (by simpa using hx)
theorem ceq_acceptance {x y : M} (h : CEq L x y) : L x ↔ L y :=
  ⟨acceptance_monotone L h.1, acceptance_monotone L h.2⟩

theorem recognizable_order {Q : Type*} [Monoid Q] [Preorder Q]
    (q : M →* Q) (U : Q → Prop)
    (hU : ∀ {a b}, a ≤ b → U a → U b)
    (hm : ∀ {a b : Q}, a ≤ b → ∀ l r : Q, l*a*r ≤ l*b*r)
    (hL : ∀ x, L x ↔ U (q x)) {x y : M} (hxy : q x ≤ q y) :
    CLe L x y := by
  intro l r hx
  apply (hL _).mpr
  apply hU (show q (l*x*r) ≤ q (l*y*r) by
    simpa only [map_mul] using hm hxy (q l) (q r))
  exact (hL _).mp hx

theorem recognizable_kernel {Q : Type*} [Monoid Q]
    (q : M →* Q) (U : Q → Prop) (hL : ∀ x, L x ↔ U (q x))
    {x y : M} (he : q x = q y) : CEq L x y := by
  constructor <;> intro l r hx
  · apply (hL _).mpr
    simpa only [map_mul, ← he] using (hL _).mp hx
  · apply (hL _).mpr
    simpa only [map_mul, he] using (hL _).mp hx

theorem all_contexts_readout_descends {V : Type*} (q : M → V) {x y : M}
    (h : ∀ v, CEq (fun z => q z = v) x y) : q x = q y := by
  have hxy := acceptance_monotone (fun z => q z = q x) (h (q x)).1 rfl
  exact hxy.symm

theorem meet_from_word_copy_delete
    (hc : ∀ z, CLe L z (z*z)) (hd : ∀ z, CLe L z 1) (x y z : M) :
    CLe L z (x*y) ↔ CLe L z x ∧ CLe L z y := by
  have hx : CLe L (x*y) x := by
    simpa using cle_left L (hd y) x
  have hy : CLe L (x*y) y := by
    simpa using cle_right L (hd x) y
  constructor
  · intro h
    exact ⟨cle_trans L h hx, cle_trans L h hy⟩
  · rintro ⟨h1,h2⟩
    exact cle_trans L (hc z) (cle_mul L h1 h2)

theorem word_copy_delete_forces_commutation
    (hc : ∀ z, CLe L z (z*z)) (hd : ∀ z, CLe L z 1) (x y : M) :
    CEq L (x*y) (y*x) := by
  have hxy : CLe L (x*y) x ∧ CLe L (x*y) y :=
    (meet_from_word_copy_delete L hc hd x y (x*y)).mp (cle_refl L _)
  have hyx : CLe L (y*x) y ∧ CLe L (y*x) x :=
    (meet_from_word_copy_delete L hc hd y x (y*x)).mp (cle_refl L _)
  exact ⟨(meet_from_word_copy_delete L hc hd y x (x*y)).mpr ⟨hxy.2,hxy.1⟩,
    (meet_from_word_copy_delete L hc hd x y (y*x)).mpr ⟨hyx.2,hyx.1⟩⟩

def RelRespects (L : M → Prop) (R : M → M → Prop) : Prop :=
  ∀ x y, R x y → CLe L x y
def RComp (R S : M → M → Prop) (x z : M) : Prop :=
  ∃ y, R x y ∧ S y z
def RTensor (R S : M → M → Prop) (x y : M) : Prop :=
  ∃ a b c d, x = a*c ∧ y = b*d ∧ R a b ∧ S c d

theorem respects_identity : RelRespects L Eq := by
  intro x y h
  subst y
  exact cle_refl L x
theorem respects_comp {R S : M → M → Prop}
    (hR : RelRespects L R) (hS : RelRespects L S) :
    RelRespects L (RComp R S) := by
  rintro x z ⟨y,hxy,hyz⟩
  exact cle_trans L (hR x y hxy) (hS y z hyz)
theorem respects_tensor {R S : M → M → Prop}
    (hR : RelRespects L R) (hS : RelRespects L S) :
    RelRespects L (RTensor R S) := by
  rintro x y ⟨a,b,c,d,rfl,rfl,hab,hcd⟩
  exact cle_mul L (hR a b hab) (hS c d hcd)

end Context

section CategoryReconstruction
universe u v w
variable {O : Type u} (X : O → Type v)
structure RawCategory where
  allowed : ∀ {i j}, (X i → X j) → Prop
  identity : ∀ i, allowed (id : X i → X i)
  compose : ∀ {i j k} {f : X i → X j} {g : X j → X k},
    allowed f → allowed g → allowed (g ∘ f)

namespace RawCategory
variable {X} (C : RawCategory X)
def Stable {I : Type w} (R : ∀ i, Set (I → X i)) : Prop :=
  ∀ {i j} (f : X i → X j), C.allowed f →
    ∀ a, a ∈ R i → (f ∘ a) ∈ R j
def Orbit {I : Type w} {i : O} (a : I → X i) (j : O) : Set (I → X j) :=
  {b | ∃ f : X i → X j, C.allowed f ∧ b = f ∘ a}
def Preserves {I : Type w} {i j : O} (f : X i → X j) : Prop :=
  ∀ R : ∀ k, Set (I → X k), C.Stable R →
    ∀ a, a ∈ R i → (f ∘ a) ∈ R j

theorem orbit_seed {I : Type w} {i : O} (a : I → X i) :
    a ∈ C.Orbit a i := ⟨id, C.identity i, rfl⟩
theorem orbit_stable {I : Type w} {i : O} (a : I → X i) :
    C.Stable (C.Orbit a) := by
  intro j k g hg b hb
  obtain ⟨f,hf,rfl⟩ := hb
  exact ⟨g ∘ f, C.compose hf hg, rfl⟩
theorem allowed_preserves {I : Type w} {i j : O} {f : X i → X j}
    (hf : C.allowed f) : C.Preserves (I:=I) f := by
  intro R hR a ha
  exact hR f hf a ha

theorem full_row_exact {i j : O} (f : X i → X j) :
    C.allowed f ↔ C.Preserves (I:=X i) f := by
  constructor
  · exact C.allowed_preserves
  · intro hf
    have hout := hf (C.Orbit (id : X i → X i))
      (C.orbit_stable id) id (C.orbit_seed id)
    obtain ⟨g,hg,heq⟩ := hout
    have hfg : f = g := by simpa using heq
    exact hfg.symm ▸ hg

theorem rows_exact_interpolation {I : Type w} {i j : O} (f : X i → X j) :
    C.Preserves (I:=I) f ↔
      ∀ a : I → X i, ∃ g : X i → X j, C.allowed g ∧ f ∘ a = g ∘ a := by
  constructor
  · intro hf a
    exact hf (C.Orbit a) (C.orbit_stable a) a (C.orbit_seed a)
  · intro hf R hR a ha
    obtain ⟨g,hg,heq⟩ := hf a
    rw [heq]
    exact hR g hg a ha

theorem full_orbit_countertest {i j : O} (f : X i → X j)
    (hn : ¬ C.allowed f) :
    C.Stable (C.Orbit (id : X i → X i)) ∧
      id ∈ C.Orbit (id : X i → X i) i ∧
      f ∉ C.Orbit (id : X i → X i) j := by
  refine ⟨C.orbit_stable id, C.orbit_seed id, ?_⟩
  rintro ⟨g,hg,hfg⟩
  have he : f = g := by simpa using hfg
  exact hn (he.symm ▸ hg)

theorem same_invariants_same_maps (D : RawCategory X)
    (hs : ∀ (i : O) (R : ∀ k, Set (X i → X k)), C.Stable R ↔ D.Stable R)
    {i j : O} (f : X i → X j) : C.allowed f ↔ D.allowed f := by
  rw [C.full_row_exact f, D.full_row_exact f]
  constructor <;> intro hf R hR a ha
  · exact hf R ((hs i R).mpr hR) a ha
  · exact hf R ((hs i R).mp hR) a ha
end RawCategory
end CategoryReconstruction

section Retracts
variable {X Y Z V : Type*}
def Fixed (e : X → X) := {x // e x = x}
def StableMap (e : X → X) (d : Y → Y) (f : X → Y) : Prop :=
  d ∘ f ∘ e = f

theorem stable_left {e : X → X} {d : Y → Y} {f : X → Y}
    (hd : d ∘ d = d) (hf : StableMap e d f) : d ∘ f = f := by
  calc d ∘ f = d ∘ (d ∘ f ∘ e) := by rw [hf]
       _ = (d ∘ d) ∘ f ∘ e := rfl
       _ = f := by rw [hd]; exact hf

theorem stable_right {e : X → X} {d : Y → Y} {f : X → Y}
    (he : e ∘ e = e) (hf : StableMap e d f) : f ∘ e = f := by
  calc f ∘ e = (d ∘ f ∘ e) ∘ e := by rw [hf]
       _ = d ∘ f ∘ (e ∘ e) := rfl
       _ = f := by rw [he]; exact hf

theorem stable_comp {e : X → X} {d : Y → Y} {q : Z → Z}
    {f : X → Y} {g : Y → Z}
    (he : e ∘ e = e) (hq : q ∘ q = q)
    (hf : StableMap e d f) (hg : StableMap d q g) :
    StableMap e q (g ∘ f) := by
  have hfr := stable_right he hf
  have hgl := stable_left hq hg
  change q ∘ (g ∘ f) ∘ e = g ∘ f
  calc q ∘ (g ∘ f) ∘ e = (q ∘ g) ∘ (f ∘ e) := rfl
       _ = g ∘ f := by rw [hgl,hfr]

theorem idempotent_image_fixed (e : X → X) (he : e ∘ e = e) (x : X) :
    e (e x) = e x := congrFun he x

def retractMap (e : X → X) (he : e ∘ e = e) : X → Fixed e :=
  fun x => ⟨e x, idempotent_image_fixed e he x⟩

theorem retract_section (e : X → X) (he : e ∘ e = e) :
    retractMap e he ∘ Subtype.val = (id : Fixed e → Fixed e) := by
  funext x
  apply Subtype.ext
  exact x.property

theorem readout_descends_iff (e : X → X) (he : e ∘ e = e) (c : X → V) :
    (∃ d : Fixed e → V, c = d ∘ retractMap e he) ↔ c ∘ e = c := by
  constructor
  · rintro ⟨d,rfl⟩
    funext x
    change d (retractMap e he (e x)) = d (retractMap e he x)
    congr 1
    apply Subtype.ext
    exact idempotent_image_fixed e he x
  · intro hc
    refine ⟨fun x => c x.val, ?_⟩
    funext x
    exact (congrFun hc x).symm

theorem literal_record_descends_iff (e : X → X) (he : e ∘ e = e) :
    (∃ d : Fixed e → X, (id : X → X) = d ∘ retractMap e he) ↔ e = id := by
  simpa using readout_descends_iff e he (id : X → X)
end Retracts

end IntrinsicGrammar
