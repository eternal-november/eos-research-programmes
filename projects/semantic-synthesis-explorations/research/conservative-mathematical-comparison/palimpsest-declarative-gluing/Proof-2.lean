import Mathlib

/- Relational named structures and uniformly unique positive probes.
   A probe is a presented relative diagram with one distinguished coordinate.
   This formalizes the infinitary small-probe core without a compactness theorem. -/
namespace PalimpsestRigidCore

universe u

structure Signature where
  S : Type u
  R : Type u
  ar : R → ℕ
  sort : (r : R) → Fin (ar r) → S

structure Structure (sig : Signature.{u}) where
  C : sig.S → Type u
  rel : (r : sig.R) → ((i : Fin (sig.ar r)) → C (sig.sort r i)) → Prop

structure Hom {sig : Signature.{u}} (A B : Structure sig) where
  f : (s : sig.S) → A.C s → B.C s
  preserve : ∀ r a, A.rel r a → B.rel r (fun i => f (sig.sort r i) (a i))

@[ext] theorem Hom.ext {sig : Signature.{u}} {A B : Structure sig}
    {f g : Hom A B} (h : ∀ s x, f.f s x = g.f s x) : f = g := by
  cases f
  cases g
  congr
  funext s x
  exact h s x

def Hom.id {sig : Signature.{u}} (A : Structure sig) : Hom A A :=
  ⟨fun _ x => x, fun _ _ h => h⟩

def Hom.comp {sig : Signature.{u}} {A B C : Structure sig} (g : Hom B C) (f : Hom A B) :
    Hom A C where
  f s x := g.f s (f.f s x)
  preserve r a h := g.preserve r _ (f.preserve r a h)

theorem comp_assoc {sig : Signature.{u}} {A B C D : Structure sig}
    (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    Hom.comp (Hom.comp h g) f = Hom.comp h (Hom.comp g f) := rfl

def Product {sig : Signature.{u}} {K : Type u} (M : K → Structure sig) : Structure sig where
  C s := ∀ k, (M k).C s
  rel r a := ∀ k, (M k).rel r (fun i => a i k)

def proj {sig : Signature.{u}} {K : Type u} (M : K → Structure sig) (k : K) :
    Hom (Product M) (M k) := ⟨fun _ x => x k, fun _ _ h => h k⟩

structure Probe {sig : Signature.{u}} (U : Structure sig) (s : sig.S) where
  P : Structure sig
  a : Hom U P
  x : P.C s

def Witness {sig : Signature.{u}} {U M : Structure sig} {s : sig.S}
    (p : Probe U s) (h : Hom U M) (x : M.C s) : Prop :=
  ∃ f : Hom p.P M, Hom.comp f p.a = h ∧ f.f s p.x = x

theorem witness_transport {sig : Signature.{u}} {U M N : Structure sig} {s : sig.S}
    {p : Probe U s} {h : Hom U M} {k : Hom U N} {x : M.C s}
    (f : Hom M N) (e : Hom.comp f h = k) (w : Witness p h x) :
    Witness p k (f.f s x) := by
  obtain ⟨g,eg,vg⟩ := w
  refine ⟨Hom.comp f g,by rw [comp_assoc,eg,e],?_⟩
  change f.f s (g.f s p.x) = f.f s x
  rw [vg]

def NamedProbe {sig : Signature.{u}} {U : Structure sig} (s : sig.S) (x : U.C s) :
    Probe U s := ⟨U, Hom.id U,x⟩

theorem named_probe_unique {sig : Signature.{u}} {U M : Structure sig}
    (h : Hom U M) (s : sig.S) (x : U.C s) :
    ∃! y, Witness (NamedProbe s x) h y := by
  refine ⟨h.f s x,⟨h,rfl,rfl⟩,?_⟩
  rintro y ⟨g,e,v⟩
  exact v.symm.trans (congrArg (fun f => f.f s x) e)

/- Admissibility is an actual condition on a named interpretation, not assumed
   closed under products or induced substructures. -/
variable {sig : Signature.{u}} {U : Structure sig}
abbrev Admissible (U : Structure sig) :=
  (M : Structure sig) → Hom U M → Prop

def Uniform (L : Admissible U) {s : sig.S} (p : Probe U s) : Prop :=
  ∀ (M : Structure sig) (h : Hom U M), L M h → ∃! y, Witness p h y

def CoreMember {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (s : sig.S) (x : ∀ k, (M k).C s) : Prop :=
  ∃ p : Probe U s, Uniform L p ∧ ∀ k, Witness p (h k) (x k)

def Core {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k)) (L : Admissible U) :
    Structure sig where
  C s := {x : ∀ k, (M k).C s // CoreMember h L s x}
  rel r a := ∀ k, (M k).rel r (fun i => (a i).val k)

def coreName {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) : Hom U (Core h L) where
  f s x := ⟨fun k => (h k).f s x,
    ⟨NamedProbe s x,fun _ h' _ => named_probe_unique h' s x,
      fun k => ⟨h k,rfl,rfl⟩⟩⟩
  preserve r a w k := (h k).preserve r a w

def coreProj {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (k : K) : Hom (Core h L) (M k) :=
  ⟨fun _ x => x.val k,fun _ _ w => w k⟩

theorem core_proj_names {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (k : K) :
    Hom.comp (coreProj h L k) (coreName h L) = h k := rfl

def Cover {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) : Prop :=
  ∀ (N : Structure sig) (b : Hom U N), L N b →
    ∃ k, ∃ f : Hom (M k) N, Hom.comp f (h k) = b

theorem exists_core_map {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (cover : Cover h L)
    (N : Structure sig) (b : Hom U N) (a : L N b) :
    ∃ f : Hom (Core h L) N, Hom.comp f (coreName h L) = b := by
  obtain ⟨k,r,e⟩ := cover N b a
  exact ⟨Hom.comp r (coreProj h L k),by rw [comp_assoc,core_proj_names,e]⟩

theorem core_probe_witness {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (factors : ∀ k, L (M k) (h k))
    (valid : L (Core h L) (coreName h L)) (s : sig.S) (d : (Core h L).C s) :
    ∃ p : Probe U s, Uniform L p ∧ Witness p (coreName h L) d := by
  obtain ⟨p,hp,hw⟩ := d.property
  obtain ⟨c,hc,_⟩ := hp _ _ valid
  have eq : c = d := by
    apply Subtype.ext
    funext k
    have e := witness_transport (coreProj h L k) (core_proj_names h L k) hc
    obtain ⟨w,_,hu⟩ := hp (M k) (h k) (factors k)
    exact (hu _ e).trans (hu _ (hw k)).symm
  exact ⟨p,hp,eq ▸ hc⟩

theorem core_map_unique {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (factors : ∀ k, L (M k) (h k))
    (valid : L (Core h L) (coreName h L)) {N : Structure sig} {b : Hom U N}
    (a : L N b) {f g : Hom (Core h L) N}
    (ef : Hom.comp f (coreName h L) = b) (eg : Hom.comp g (coreName h L) = b) :
    f = g := by
  ext s d
  obtain ⟨p,hp,hw⟩ := core_probe_witness h L factors valid s d
  obtain ⟨v,_,hu⟩ := hp N b a
  exact (hu _ (witness_transport f ef hw)).trans
    (hu _ (witness_transport g eg hw)).symm

def Initial (L : Admissible U) {I : Structure sig} (a : Hom U I) : Prop :=
  L I a ∧ ∀ (N : Structure sig) (b : Hom U N), L N b →
    ∃! f : Hom I N, Hom.comp f a = b

theorem core_is_initial {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (cover : Cover h L) (factors : ∀ k, L (M k) (h k))
    (valid : L (Core h L) (coreName h L)) :
    Initial L (coreName h L) := by
  refine ⟨valid,?_⟩
  intro N b a
  obtain ⟨f,ef⟩ := exists_core_map h L cover N b a
  exact ⟨f,ef,fun g eg => core_map_unique h L factors valid a eg ef⟩

theorem initial_coordinate_probe (L : Admissible U) {I : Structure sig} {a : Hom U I}
    (ini : Initial L a) (s : sig.S) (x : I.C s) :
    Uniform L ⟨I,a,x⟩ := by
  intro M h valid
  obtain ⟨f,ef,hf⟩ := ini.2 M h valid
  refine ⟨f.f s x,⟨f,ef,rfl⟩,?_⟩
  rintro y ⟨g,eg,v⟩
  exact v.symm.trans (congrArg (fun j => j.f s x) (hf g eg))

theorem initial_iso_core {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (cover : Cover h L) (factors : ∀ k, L (M k) (h k))
    {I : Structure sig} {a : Hom U I} (ini : Initial L a) :
    ∃ f : Hom I (Core h L), ∃ g : Hom (Core h L) I,
      Hom.comp f a = coreName h L ∧ Hom.comp g (coreName h L) = a ∧
      Hom.comp g f = Hom.id I ∧ Hom.comp f g = Hom.id (Core h L) := by
  classical
  have each (k : K) : ∃ f : Hom I (M k), Hom.comp f a = h k :=
    (ini.2 _ _ (factors k)).exists
  choose z ez using each
  let f : Hom I (Core h L) :=
    ⟨fun s x => ⟨fun k => (z k).f s x,
      ⟨⟨I,a,x⟩,initial_coordinate_probe L ini s x,fun k => ⟨z k,ez k,rfl⟩⟩⟩,
      fun r a w k => (z k).preserve r a w⟩
  have ef : Hom.comp f a = coreName h L := by
    ext s x
    apply Subtype.ext
    funext k
    exact congrArg (fun g => g.f s x) (ez k)
  obtain ⟨k,r,er⟩ := cover I a ini.1
  let g := Hom.comp r (coreProj h L k)
  have eg : Hom.comp g (coreName h L) = a := by
    rw [comp_assoc,core_proj_names,er]
  refine ⟨f,g,ef,eg,?_,?_⟩
  · obtain ⟨w,ew,hw⟩ := ini.2 I a ini.1
    have e₁ : Hom.comp (Hom.comp g f) a = a := by
      rw [comp_assoc,ef,eg]
    have e₂ : Hom.comp (Hom.id I) a = a := rfl
    exact (hw _ e₁).trans (hw _ e₂).symm
  · ext s x
    apply Subtype.ext
    funext j
    obtain ⟨p,hp,hx⟩ := x.property
    have e := witness_transport r er (hx k)
    have w := witness_transport (z j) (ez j) e
    obtain ⟨v,_,hu⟩ := hp (M j) (h j) (factors j)
    exact (hu _ w).trans (hu _ (hx j)).symm

def IsoClosed (L : Admissible U) : Prop :=
  ∀ (A B : Structure sig) (a : Hom U A) (b : Hom U B)
    (f : Hom A B) (g : Hom B A),
    Hom.comp f a = b → Hom.comp g b = a →
    Hom.comp g f = Hom.id A → Hom.comp f g = Hom.id B →
    L A a → L B b

theorem universal_core_iff {K : Type u} {M : K → Structure sig} (h : ∀ k, Hom U (M k))
    (L : Admissible U) (cover : Cover h L) (factors : ∀ k, L (M k) (h k))
    (iso : IsoClosed L) :
    (∃ (I : Structure sig) (a : Hom U I), Initial L a) ↔
      L (Core h L) (coreName h L) := by
  constructor
  · rintro ⟨I,a,ini⟩
    obtain ⟨f,g,ef,eg,e₁,e₂⟩ := initial_iso_core h L cover factors ini
    exact iso I _ a _ f g ef eg e₁ e₂ ini.1
  · intro valid
    exact ⟨_,_,core_is_initial h L cover factors valid⟩


structure Test (U : Structure sig) where
  Old : Structure sig
  P : Structure sig
  Q : Structure sig
  j : Hom Old U
  v : Hom P Q
  a : Hom P Old

def OldFiber (t : Test U) :=
  {x : Hom t.Q t.Old // Hom.comp x t.v = t.a}

def NewFiber {N : Structure sig} (t : Test U) (b : Hom U N) :=
  {x : Hom t.Q N // Hom.comp x t.v = Hom.comp (Hom.comp b t.j) t.a}

def oldToNew {N : Structure sig} (t : Test U) (b : Hom U N) :
    OldFiber t → NewFiber t b :=
  fun x => ⟨Hom.comp (Hom.comp b t.j) x.val, by rw [comp_assoc,x.property]⟩

theorem core_injection {K : Type u} [Nonempty K] {M : K → Structure sig}
    (h : ∀ k, Hom U (M k)) (L : Admissible U) (t : Test U)
    (hi : ∀ k, Function.Injective (oldToNew t (h k))) :
    Function.Injective (oldToNew t (coreName h L)) := by
  intro a b e
  obtain ⟨k⟩ := ‹Nonempty K›
  apply hi k
  apply Subtype.ext
  exact congrArg (fun x => Hom.comp (coreProj h L k) x.val) e

theorem core_exists_grade {K : Type u} [Nonempty K] {M : K → Structure sig}
    (h : ∀ k, Hom U (M k)) (L : Admissible U) (t : Test U)
    (htruth : ∀ k, Nonempty (OldFiber t) ↔ Nonempty (NewFiber t (h k))) :
    Nonempty (OldFiber t) ↔ Nonempty (NewFiber t (coreName h L)) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨oldToNew t (coreName h L) x⟩
  · rintro ⟨x⟩
    obtain ⟨k⟩ := ‹Nonempty K›
    apply (htruth k).mpr
    refine ⟨⟨Hom.comp (coreProj h L k) x.val,?_⟩⟩
    rw [comp_assoc,x.property,←comp_assoc,←comp_assoc,core_proj_names]

theorem core_surjectivity_iff_agreement {K : Type u} {M : K → Structure sig}
    (h : ∀ k, Hom U (M k)) (L : Admissible U) (t : Test U) :
    Function.Surjective (oldToNew t (coreName h L)) ↔
      ∀ x : NewFiber t (coreName h L), ∃ a : OldFiber t,
        ∀ k, Hom.comp (coreProj h L k) x.val = (oldToNew t (h k) a).val := by
  constructor
  · intro hs x
    obtain ⟨a,ha⟩ := hs x
    exact ⟨a,fun k => by rw [←ha];rfl⟩
  · intro hag x
    obtain ⟨a,ha⟩ := hag x
    refine ⟨a,?_⟩
    apply Subtype.ext
    ext s y
    apply Subtype.ext
    funext k
    exact (congrArg (fun f => f.f s y) (ha k)).symm

theorem probe_uniform_restrict {L L' : Admissible U}
    (h : ∀ N b, L' N b → L N b) {s : sig.S} {p : Probe U s}
    (hp : Uniform L p) : Uniform L' p :=
  fun N b a => hp N b (h N b a)

theorem restriction_map {K K' : Type u} {M : K → Structure sig} {M' : K' → Structure sig}
    (h : ∀ k, Hom U (M k)) (h' : ∀ k, Hom U (M' k)) (L L' : Admissible U)
    (cov : Cover h L) (fac' : ∀ k, L' (M' k) (h' k))
    (sm : ∀ N b, L' N b → L N b) :
    ∃ f : Hom (Core h L) (Core h' L'), Hom.comp f (coreName h L) = coreName h' L' := by
  classical
  have each (k : K') : ∃ j : K, ∃ f : Hom (M j) (M' k),
      Hom.comp f (h j) = h' k :=
    cov _ _ (sm _ _ (fac' k))
  choose j z ez using each
  have w (s : sig.S) (x : (Core h L).C s) :
      CoreMember h' L' s (fun k => (z k).f s (x.val (j k))) := by
    obtain ⟨p,hp,hw⟩ := x.property
    exact ⟨p,probe_uniform_restrict sm hp,fun k =>
      witness_transport (z k) (ez k) (hw (j k))⟩
  let f : Hom (Core h L) (Core h' L') :=
    ⟨fun s x => ⟨_,w s x⟩,fun r a e k => (z k).preserve r _ (e (j k))⟩
  refine ⟨f,?_⟩
  ext s x
  apply Subtype.ext
  funext k
  exact congrArg (fun g => g.f s x) (ez k)

end PalimpsestRigidCore
