import Mathlib
open CategoryTheory
universe u v w
namespace Admissibility
variable {C : Type u} [Category.{v} C]

def solverCore (K : C → Prop) {X : C} (S : Sieve X) : Sieve X :=
  Sieve.generate (fun {Y} f => K Y ∧ S.arrows f)

theorem core_mem_iff {K : C → Prop} {X Y : C} (S : Sieve X) (a : Y ⟶ X) :
    (solverCore K S).arrows a ↔
    ∃ Z : C, ∃ b : Y ⟶ Z, ∃ c : Z ⟶ X,
      (K Z ∧ S.arrows c) ∧ b ≫ c = a := Iff.rfl

theorem core_le (K : C → Prop) {X : C} (S : Sieve X) : solverCore K S ≤ S := by
  intro Y a ha
  obtain ⟨Z,b,c,⟨_,hc⟩,rfl⟩ := (core_mem_iff S a).mp ha
  exact S.downward_closed hc b

theorem chart_core_iff {K : C → Prop} {X Y : C} (S : Sieve X) (a : Y ⟶ X)
    (h : K Y) : (solverCore K S).arrows a ↔ S.arrows a := by
  constructor
  · exact fun ha => core_le K S a ha
  · intro ha
    exact (core_mem_iff S a).mpr ⟨Y,𝟙 Y,a,⟨h,ha⟩,Category.id_comp _⟩

theorem core_mono (K : C → Prop) {X : C} : Monotone (solverCore K (X:=X)) := by
  intro S T h Y a ha
  obtain ⟨Z,b,c,⟨hk,hc⟩,e⟩ := (core_mem_iff S a).mp ha
  exact (core_mem_iff T a).mpr ⟨Z,b,c,⟨hk,h c hc⟩,e⟩

theorem core_congr_of_chart {K : C → Prop} {X : C} (S T : Sieve X)
    (h : ∀ {Y : C} (a : Y ⟶ X), K Y → (S.arrows a ↔ T.arrows a)) :
    solverCore K S = solverCore K T := by
  apply Sieve.ext
  intro Y a
  simp only [core_mem_iff]
  constructor
  · rintro ⟨Z,b,c,⟨hk,hc⟩,e⟩
    exact ⟨Z,b,c,⟨hk,(h c hk).mp hc⟩,e⟩
  · rintro ⟨Z,b,c,⟨hk,hc⟩,e⟩
    exact ⟨Z,b,c,⟨hk,(h c hk).mpr hc⟩,e⟩

theorem core_idempotent (K : C → Prop) {X : C} (S : Sieve X) :
    solverCore K (solverCore K S) = solverCore K S :=
  core_congr_of_chart _ _ (fun a h => chart_core_iff S a h)

theorem core_greatest (K : C → Prop) {X : C} (S T : Sieve X)
    (hT : solverCore K T = T) : T ≤ solverCore K S ↔ T ≤ S := by
  constructor
  · intro h
    exact le_trans h (core_le K S)
  · intro h
    rw [← hT]
    exact core_mono K h

def Dense (J : GrothendieckTopology C) (K : C → Prop) : Prop :=
  ∀ X, solverCore K (⊤ : Sieve X) ∈ J X

theorem core_covers (J : GrothendieckTopology C) (K : C → Prop)
    (dense : Dense J K) {X : C} {S : Sieve X} (hS : S ∈ J X) :
    solverCore K S ∈ J X := by
  apply J.transitive hS
  intro Y a ha
  apply J.superset_covering _ (dense Y)
  intro Z b hb
  obtain ⟨U,c,d,⟨hk,_⟩,hcd⟩ := (core_mem_iff (⊤ : Sieve Y) b).mp hb
  change (solverCore K S).arrows (b ≫ a)
  exact (core_mem_iff S (b ≫ a)).mpr ⟨U,c,d ≫ a,⟨hk,S.downward_closed ha d⟩,
    by rw [← Category.assoc,hcd]⟩

def reindex (K : C → Prop) {X Y : C} (f : Y ⟶ X) (S : Sieve X) : Sieve Y :=
  solverCore K (S.pullback f)

theorem reindex_covers (J : GrothendieckTopology C) (K : C → Prop)
    (dense : Dense J K) {X Y : C} (f : Y ⟶ X) {S : Sieve X} (h : S ∈ J X) :
    reindex K f S ∈ J Y := core_covers J K dense (J.pullback_stable f h)

theorem reindex_id (K : C → Prop) {X : C} (S : Sieve X) (h : solverCore K S = S) :
    reindex K (𝟙 X) S = S := by
  unfold reindex
  rw [← h]
  apply core_congr_of_chart
  intro Y a hk
  change (solverCore K S).arrows (a ≫ 𝟙 X) ↔ S.arrows a
  rw [Category.comp_id, chart_core_iff _ _ hk]

theorem reindex_comp (K : C → Prop) {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (S : Sieve X) :
    reindex K g (reindex K f S) = reindex K (g ≫ f) S := by
  unfold reindex
  apply core_congr_of_chart
  intro U a hk
  change (solverCore K (S.pullback f)).arrows (a ≫ g) ↔ S.arrows (a ≫ (g ≫ f))
  rw [chart_core_iff _ _ hk]
  change S.arrows ((a ≫ g) ≫ f) ↔ S.arrows (a ≫ (g ≫ f))
  rw [Category.assoc]

theorem reindex_meet (K : C → Prop) {X Y : C} (f : Y ⟶ X) (S T : Sieve X) :
    reindex K f (solverCore K (S ⊓ T)) =
      solverCore K (reindex K f S ⊓ reindex K f T) := by
  unfold reindex
  apply core_congr_of_chart
  intro U a hk
  change (solverCore K (S ⊓ T)).arrows (a ≫ f) ↔
    (solverCore K (S.pullback f)).arrows a ∧ (solverCore K (T.pullback f)).arrows a
  rw [chart_core_iff _ _ hk, chart_core_iff _ _ hk, chart_core_iff _ _ hk]
  rfl

theorem reindex_join (K : C → Prop) {X Y : C} (f : Y ⟶ X) (S T : Sieve X) :
    reindex K f (S ⊔ T) = reindex K f S ⊔ reindex K f T := by
  apply Sieve.ext
  intro U a
  change (solverCore K ((S ⊔ T).pullback f)).arrows a ↔
    (solverCore K (S.pullback f)).arrows a ∨ (solverCore K (T.pullback f)).arrows a
  simp only [core_mem_iff]
  constructor
  · rintro ⟨Z,b,c,⟨hk,hc⟩,e⟩
    change S.arrows (c ≫ f) ∨ T.arrows (c ≫ f) at hc
    rcases hc with hc|hc
    · exact Or.inl ⟨Z,b,c,⟨hk,hc⟩,e⟩
    · exact Or.inr ⟨Z,b,c,⟨hk,hc⟩,e⟩
  · rintro (⟨Z,b,c,⟨hk,hc⟩,e⟩|⟨Z,b,c,⟨hk,hc⟩,e⟩)
    · exact ⟨Z,b,c,⟨hk,Or.inl hc⟩,e⟩
    · exact ⟨Z,b,c,⟨hk,Or.inr hc⟩,e⟩

theorem reindex_top (K : C → Prop) {X Y : C} (f : Y ⟶ X) :
    reindex K f (solverCore K (⊤ : Sieve X)) = solverCore K ⊤ := by
  unfold reindex
  apply core_congr_of_chart
  intro U a hk
  change (solverCore K (⊤ : Sieve X)).arrows (a ≫ f) ↔ (⊤ : Sieve Y).arrows a
  rw [chart_core_iff _ _ hk]
  rfl

end Admissibility

namespace Admissibility
open CategoryTheory
variable {C : Type u} [Category.{v} C]

def principal {X Y : C} (f : Y ⟶ X) : Sieve X := Sieve.pushforward f ⊤

theorem push_core (K : C → Prop) {X Y : C} (f : Y ⟶ X) (T : Sieve Y)
    (hT : solverCore K T = T) : solverCore K (Sieve.pushforward f T) = Sieve.pushforward f T := by
  apply le_antisymm (core_le K _)
  intro Z a ha
  obtain ⟨b,rfl,hb⟩ := ha
  rw [← hT] at hb
  obtain ⟨V,p,q,⟨hk,hq⟩,rfl⟩ := (core_mem_iff T b).mp hb
  exact (core_mem_iff _ _).mpr ⟨V,p,q ≫ f,⟨hk,⟨q,rfl,hq⟩⟩,by rw [Category.assoc]⟩

theorem push_adjunction (K : C → Prop) {X Y : C} (f : Y ⟶ X) (S : Sieve X) (T : Sieve Y)
    (hT : solverCore K T = T) :
    Sieve.pushforward f T ≤ S ↔ T ≤ reindex K f S := by
  rw [reindex,core_greatest K (S.pullback f) T hT]
  constructor
  · intro h Z a ha
    exact h (a ≫ f) ⟨a,rfl,ha⟩
  · intro h Z a ha
    obtain ⟨b,rfl,hb⟩ := ha
    exact h b hb

theorem push_cover_iff (J : GrothendieckTopology C) {X Y : C} (f : Y ⟶ X)
    (T : Sieve Y) (hT : T ∈ J Y) :
    Sieve.pushforward f T ∈ J X ↔ principal f ∈ J X := by
  constructor
  · intro h
    apply J.superset_covering _ h
    intro Z a ha
    obtain ⟨b,e,_⟩ := ha
    exact ⟨b,e,trivial⟩
  · intro hp
    apply J.transitive hp
    intro Z a ha
    obtain ⟨b,rfl,_⟩ := ha
    apply J.superset_covering _ (J.pullback_stable b hT)
    intro W p h
    change (Sieve.pushforward f T).arrows (p ≫ b ≫ f)
    refine ⟨p ≫ b,by rw [Category.assoc],h⟩

theorem push_composes {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (T : Sieve Z) :
    Sieve.pushforward f (Sieve.pushforward g T) = Sieve.pushforward (g ≫ f) T :=
  (Sieve.pushforward_comp T).symm

theorem principal_pullback {X Y X' Y' : C} (f : Y ⟶ X) (g : X' ⟶ X)
    (f' : Y' ⟶ X') (h : Y' ⟶ Y) (pb : IsPullback f' h g f) :
    (principal f).pullback g = principal f' := by
  apply Sieve.ext
  intro Z a
  constructor
  · rintro ⟨t,e,_⟩
    exact ⟨pb.lift a t e.symm,pb.lift_fst _ _ _,trivial⟩
  · rintro ⟨b,rfl,_⟩
    refine ⟨b ≫ h,?_,trivial⟩
    rw [Category.assoc,← pb.toCommSq.w, ← Category.assoc]

theorem base_change (K : C → Prop) {X Y X' Y' : C} (f : Y ⟶ X) (g : X' ⟶ X)
    (f' : Y' ⟶ X') (h : Y' ⟶ Y) (pb : IsPullback f' h g f) (T : Sieve Y) :
    reindex K g (Sieve.pushforward f T) = Sieve.pushforward f' (reindex K h T) := by
  have hs : solverCore K (reindex K h T) = reindex K h T := core_idempotent _ _
  have hs' := push_core K f' (reindex K h T) hs
  rw [← hs']
  unfold reindex
  apply core_congr_of_chart
  intro V a hk
  constructor
  · intro ha
    change (Sieve.pushforward f T).arrows (a ≫ g) at ha
    obtain ⟨t,e,ht⟩ := ha
    let b := pb.lift a t e.symm
    refine ⟨b,pb.lift_fst _ _ _,?_⟩
    apply (chart_core_iff (T.pullback h) b hk).mpr
    change T.arrows (b ≫ h)
    rw [pb.lift_snd]
    exact ht
  · rintro ⟨b,rfl,hb⟩
    have hb' : T.arrows (b ≫ h) := (chart_core_iff (T.pullback h) b hk).mp hb
    refine ⟨b ≫ h,?_,hb'⟩
    rw [Category.assoc,← pb.toCommSq.w, ← Category.assoc]

theorem base_change_cover (J : GrothendieckTopology C) {X Y X' Y' : C}
    (f : Y ⟶ X) (g : X' ⟶ X) (f' : Y' ⟶ X') (h : Y' ⟶ Y)
    (pb : IsPullback f' h g f) (hf : principal f ∈ J X) :
    principal f' ∈ J X' := by
  rw [← principal_pullback f g f' h pb]
  exact J.pullback_stable g hf

def avoids (K : C → Prop) {X Y : C} (a : Y ⟶ X) : Sieve X :=
  Sieve.generate (fun {Z} b => K Z ∧ ¬ ∃ c : Y ⟶ Z, c ≫ b = a)

theorem avoids_omits (K : C → Prop) {X Y : C} (a : Y ⟶ X) :
    ¬ (avoids K a).arrows a := by
  rintro ⟨Z,c,b,⟨_,hn⟩,e⟩
  exact hn ⟨c,e⟩

theorem avoids_core (K : C → Prop) {X Y : C} (a : Y ⟶ X) :
    solverCore K (avoids K a) = avoids K a := by
  apply le_antisymm (core_le K _)
  intro Z p hp
  obtain ⟨U,c,b,⟨hk,hn⟩,e⟩ := hp
  exact (core_mem_iff _ _).mpr ⟨U,c,b,⟨hk,⟨U,𝟙 U,b,⟨hk,hn⟩,Category.id_comp _⟩⟩,e⟩

theorem avoids_greatest (K : C → Prop) {X Y : C} (a : Y ⟶ X) (S : Sieve X)
    (hS : solverCore K S = S) (h : ¬ S.arrows a) : S ≤ avoids K a := by
  intro Z p hp
  rw [← hS] at hp
  obtain ⟨U,c,b,⟨hk,hb⟩,e⟩ := (core_mem_iff S p).mp hp
  refine ⟨U,c,b,⟨hk,?_⟩,e⟩
  rintro ⟨d,hd⟩
  apply h
  rw [← hd]
  exact S.downward_closed hb d

theorem indispensable_iff (J : GrothendieckTopology C) (K : C → Prop)
    {X Y : C} (a : Y ⟶ X) :
    (∀ S : Sieve X, S ∈ J X → solverCore K S = S → S.arrows a) ↔
      ¬ avoids K a ∈ J X := by
  constructor
  · intro h ha
    exact avoids_omits K a (h _ ha (avoids_core K a))
  · intro h S hs he
    by_contra hn
    exact h (J.superset_covering (avoids_greatest K a S he hn) hs)

end Admissibility

namespace Admissibility
open CategoryTheory
variable {C : Type u} [Category.{v} C]

theorem maximal_topology_test (Ps : Set (Cᵒᵖ ⥤ Type v)) {X : C} (S : Sieve X) :
    S ∈ Sheaf.finestTopology Ps X ↔
    ∀ P ∈ Ps, ∀ (Y : C) (f : Y ⟶ X), Presieve.IsSheafFor P (S.pullback f).arrows := by
  unfold Sheaf.finestTopology
  rw [GrothendieckTopology.mem_sInf]
  constructor
  · intro h P hp Y f
    exact h _ ⟨P,hp,rfl⟩ Y f
  · intro h J hj
    obtain ⟨P,hp,rfl⟩ := hj
    exact h P hp

theorem new_grade_shrinks (Ps Qs : Set (Cᵒᵖ ⥤ Type v)) (h : Ps ⊆ Qs)
    {X : C} (S : Sieve X) (hs : S ∈ Sheaf.finestTopology Qs X) :
    S ∈ Sheaf.finestTopology Ps X := by
  rw [maximal_topology_test] at hs ⊢
  exact fun P hp => hs P (h hp)

theorem joint_grades (Ps Qs : Set (Cᵒᵖ ⥤ Type v)) {X : C} (S : Sieve X) :
    S ∈ Sheaf.finestTopology (Ps ∪ Qs) X ↔
      S ∈ Sheaf.finestTopology Ps X ∧ S ∈ Sheaf.finestTopology Qs X := by
  simp only [maximal_topology_test]
  constructor
  · intro h
    exact ⟨fun P hp => h P (Or.inl hp),fun P hp => h P (Or.inr hp)⟩
  · rintro ⟨hP,hQ⟩ P (hp|hq)
    · exact hP P hp
    · exact hQ P hq

structure RecordLaw (C : Type u) [Category.{v} C] where
  obj : C → Type w
  res : ∀ {X Y : C}, (Y ⟶ X) → obj X → obj Y
  res_id : ∀ {X} (x : obj X), res (𝟙 X) x = x
  res_comp : ∀ {X Y Z} (f : Y ⟶ X) (g : Z ⟶ Y) (x : obj X),
    res (g ≫ f) x = res g (res f x)

structure Match (E : RecordLaw.{u,v,w} C) {X : C} (S : Sieve X) where
  val : ∀ {Y : C} (a : Y ⟶ X), S.arrows a → E.obj Y
  compat : ∀ {Y Z : C} (a : Y ⟶ X) (ha : S.arrows a) (b : Z ⟶ Y),
    E.res b (val a ha) = val (b ≫ a) (S.downward_closed ha b)

def restrictRecord (E : RecordLaw.{u,v,w} C) {X : C} (S : Sieve X) (x : E.obj X) :
    Match E S where
  val := fun a _ => E.res a x
  compat := by intro Y Z a ha b; rw [E.res_comp]

theorem match_ext {E : RecordLaw.{u,v,w} C} {X : C} {S : Sieve X}
    (m n : Match E S) (h : ∀ {Y : C} (a : Y ⟶ X) (ha : S.arrows a), m.val a ha = n.val a ha) :
    m = n := by
  cases m with
  | mk mv mc =>
    cases n with
    | mk nv nc =>
      have eq : @mv = @nv := by
        funext Y a ha
        exact h a ha
      subst nv
      rfl

def AtlasExact (E : RecordLaw.{u,v,w} C) (K : C → Prop) : Prop :=
  ∀ X, Function.Bijective (restrictRecord E (solverCore K (⊤ : Sieve X)))

theorem separate_atlas (E : RecordLaw.{u,v,w} C) (K : C → Prop)
    (hE : AtlasExact E K) {X : C} {x y : E.obj X}
    (h : ∀ {Y : C} (a : Y ⟶ X), K Y → E.res a x = E.res a y) : x = y := by
  apply (hE X).1
  apply match_ext
  intro Z b hb
  obtain ⟨Y,a,c,⟨hk,_⟩,rfl⟩ := (core_mem_iff (⊤ : Sieve X) b).mp hb
  change E.res (a ≫ c) x = E.res (a ≫ c) y
  rw [E.res_comp,E.res_comp,h c hk]

structure KMatch (E : RecordLaw.{u,v,w} C) (K : C → Prop) {X : C} (S : Sieve X) where
  val : ∀ {Y : C} (a : Y ⟶ X), K Y → S.arrows a → E.obj Y
  compat : ∀ {Y Z : C} (a : Y ⟶ X) (hY : K Y) (ha : S.arrows a)
    (b : Z ⟶ Y) (hZ : K Z),
    E.res b (val a hY ha) = val (b ≫ a) hZ (S.downward_closed ha b)

def restrictK {E : RecordLaw.{u,v,w} C} (K : C → Prop) {X : C} {S : Sieve X}
    (m : Match E S) : KMatch E K S where
  val := fun a _ h => m.val a h
  compat := fun a _ h b _ => m.compat a h b

theorem factor_independent {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X Y Z U V : C} {S : Sieve X}
    (m : KMatch E K S) (f : Y ⟶ X) (hf : S.arrows f)
    (k : U ⟶ Y) (hk : K U) (l : V ⟶ Y) (hl : K V)
    (b : Z ⟶ U) (c : Z ⟶ V) (eq : b ≫ k = c ≫ l) :
    E.res b (m.val (k ≫ f) hk (S.downward_closed hf k)) =
    E.res c (m.val (l ≫ f) hl (S.downward_closed hf l)) := by
  apply separate_atlas E K hE
  intro W d hd
  rw [← E.res_comp,← E.res_comp,m.compat _ hk _ (d ≫ b) hd,
    m.compat _ hl _ (d ≫ c) hd]
  have he : (d ≫ b) ≫ (k ≫ f) = (d ≫ c) ≫ (l ≫ f) := by
    rw [← Category.assoc (d ≫ b) k,Category.assoc d b,Category.assoc d c,
      eq,Category.assoc,Category.assoc]
  congr 1

noncomputable def liftLocal {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X Y : C} {S : Sieve X}
    (m : KMatch E K S) (f : Y ⟶ X) (hf : S.arrows f) :
    Match E (solverCore K (⊤ : Sieve Y)) := by
  classical
  let U {Z : C} (g : Z ⟶ Y) (hg : (solverCore K (⊤ : Sieve Y)).arrows g) : C :=
    Classical.choose ((core_mem_iff _ g).mp hg)
  let b {Z : C} (g : Z ⟶ Y) (hg : (solverCore K (⊤ : Sieve Y)).arrows g) : Z ⟶ U g hg :=
    Classical.choose (Classical.choose_spec ((core_mem_iff _ g).mp hg))
  let k {Z : C} (g : Z ⟶ Y) (hg : (solverCore K (⊤ : Sieve Y)).arrows g) : U g hg ⟶ Y :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec ((core_mem_iff _ g).mp hg)))
  have hpk {Z : C} (g : Z ⟶ Y) (hg : (solverCore K (⊤ : Sieve Y)).arrows g) :
      (K (U g hg) ∧ (⊤ : Sieve Y).arrows (k g hg)) ∧ b g hg ≫ k g hg = g :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((core_mem_iff _ g).mp hg)))
  refine ⟨fun g hg => E.res (b g hg) (m.val (k g hg ≫ f) (hpk g hg).1.1
      (S.downward_closed hf (k g hg))),?_⟩
  intro Z W g hg d
  rw [← E.res_comp]
  apply factor_independent hE m f hf
  rw [Category.assoc,(hpk g hg).2,(hpk (d ≫ g) ((solverCore K (⊤ : Sieve Y)).downward_closed hg d)).2]

theorem liftLocal_factor {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X Y Z U : C} {S : Sieve X}
    (m : KMatch E K S) (f : Y ⟶ X) (hf : S.arrows f)
    (g : Z ⟶ Y) (hg : (solverCore K (⊤ : Sieve Y)).arrows g)
    (k : U ⟶ Y) (hk : K U) (b : Z ⟶ U) (hbk : b ≫ k = g) :
    (liftLocal hE m f hf).val g hg =
      E.res b (m.val (k ≫ f) hk (S.downward_closed hf k)) := by
  unfold liftLocal
  apply factor_independent hE m f hf
  rw [hbk]
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((core_mem_iff _ g).mp hg)))).2

theorem atlas_extend_local {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X Y : C} {S : Sieve X}
    (m : KMatch E K S) (f : Y ⟶ X) (hf : S.arrows f) :
    ∃! x : E.obj Y, ∀ {Z : C} (k : Z ⟶ Y) (hk : K Z),
      E.res k x = m.val (k ≫ f) hk (S.downward_closed hf k) := by
  obtain ⟨x,hx⟩ := (hE Y).2 (liftLocal hE m f hf)
  have hh {Z : C} (k : Z ⟶ Y) (hk : K Z) :
      E.res k x = m.val (k ≫ f) hk (S.downward_closed hf k) := by
    have hk' := (chart_core_iff (⊤ : Sieve Y) k hk).mpr trivial
    have he := congrArg (fun r : Match E (solverCore K (⊤ : Sieve Y)) => r.val k hk') hx
    change E.res k x = (liftLocal hE m f hf).val k hk' at he
    rw [he,liftLocal_factor hE m f hf k hk' k hk (𝟙 Z) (Category.id_comp _), E.res_id]
  refine ⟨x,hh,?_⟩
  intro y hy
  exact separate_atlas E K hE (fun k hk => (hy k hk).trans (hh k hk).symm)

theorem kmatch_ext {E : RecordLaw.{u,v,w} C} {K : C → Prop} {X : C} {S : Sieve X}
    (m n : KMatch E K S)
    (h : ∀ {Y : C} (a : Y ⟶ X) (hk : K Y) (ha : S.arrows a), m.val a hk ha = n.val a hk ha) :
    m = n := by
  cases m with
  | mk mv mc =>
    cases n with
    | mk nv nc =>
      have eq : @mv = @nv := by
        funext Y a hk ha
        exact h a hk ha
      subst nv
      rfl

theorem atlas_extension_of_matching {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X : C} {S : Sieve X} (m : KMatch E K S) :
    ∃! n : Match E S, restrictK K n = m := by
  classical
  have hex {Y : C} (f : Y ⟶ X) (hf : S.arrows f) := atlas_extend_local hE m f hf
  let val {Y : C} (f : Y ⟶ X) (hf : S.arrows f) : E.obj Y := Classical.choose (hex f hf)
  have hval {Y Z : C} (f : Y ⟶ X) (hf : S.arrows f) (k : Z ⟶ Y) (hk : K Z) :
      E.res k (val f hf) = m.val (k ≫ f) hk (S.downward_closed hf k) :=
    (Classical.choose_spec (hex f hf)).1 k hk
  let n : Match E S := {
    val := val
    compat := by
      intro Y Z f hf b
      apply separate_atlas E K hE
      intro W k hk
      rw [← E.res_comp,hval f hf (k ≫ b) hk,hval (b ≫ f) (S.downward_closed hf b) k hk]
      congr 1
      exact Category.assoc k b f }
  have hn : restrictK K n = m := by
    apply kmatch_ext
    intro Y a hk ha
    change val a ha = m.val a hk ha
    have eq := hval a ha (𝟙 Y) hk
    simpa only [E.res_id, Category.id_comp] using eq
  refine ⟨n,hn,?_⟩
  intro p hp
  apply match_ext
  intro Y f hf
  apply separate_atlas E K hE
  intro Z k hk
  rw [p.compat f hf k]
  change p.val (k ≫ f) (S.downward_closed hf k) = E.res k (val f hf)
  rw [hval f hf k hk]
  exact congrArg (fun q : KMatch E K S => q.val (k ≫ f) hk (S.downward_closed hf k)) hp

end Admissibility

namespace Admissibility
open CategoryTheory
variable {C : Type u} [Category.{v} C]

def pullMatch {E : RecordLaw.{u,v,w} C} {X Y : C} {S : Sieve X}
    (m : Match E S) (f : Y ⟶ X) : Match E (S.pullback f) where
  val := fun a ha => m.val (a ≫ f) ha
  compat := by
    intro Z W a ha b
    rw [m.compat (a ≫ f) ha b]
    congr 1
    exact (Category.assoc b a f).symm

theorem pull_section {E : RecordLaw.{u,v,w} C} {X Y : C} {S : Sieve X}
    (x : E.obj X) (f : Y ⟶ X) :
    pullMatch (restrictRecord E S x) f = restrictRecord E (S.pullback f) (E.res f x) := by
  apply match_ext
  intro Z a ha
  exact E.res_comp f a x

theorem atlas_section_bijective {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X : C} :
    Function.Bijective (fun x : E.obj X => restrictK K (restrictRecord E (⊤ : Sieve X) x)) := by
  constructor
  · intro x y hx
    apply separate_atlas E K hE
    intro Y a hk
    exact congrArg (fun m : KMatch E K (⊤ : Sieve X) => m.val a hk trivial) hx
  · intro m
    obtain ⟨n,hn,_⟩ := atlas_extension_of_matching hE m
    let x := n.val (𝟙 X) trivial
    refine ⟨x,?_⟩
    apply kmatch_ext
    intro Y a hk ha
    change E.res a x = m.val a hk ha
    have eq := n.compat (𝟙 X) trivial a
    change E.res a x = n.val (a ≫ 𝟙 X) _ at eq
    have eq' : E.res a x = n.val a ha := by simpa only [Category.comp_id] using eq
    rw [eq']
    exact congrArg (fun r : KMatch E K (⊤ : Sieve X) => r.val a hk ha) hn

theorem dense_local_context_exact {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X : C} (S : Sieve X)
    (localExact : ∀ {Y : C} (f : Y ⟶ X), K Y →
      Function.Bijective (restrictRecord E (S.pullback f))) :
    Function.Bijective (restrictRecord E S) := by
  classical
  constructor
  · intro x y eq
    apply separate_atlas E K hE
    intro Y f hk
    apply (localExact f hk).1
    rw [← pull_section, ← pull_section, eq]
  · intro m
    have hex {Y : C} (f : Y ⟶ X) (hk : K Y) :
        ∃ x : E.obj Y, restrictRecord E (S.pullback f) x = pullMatch m f :=
      (localExact f hk).2 _
    let x {Y : C} (f : Y ⟶ X) (hk : K Y) : E.obj Y := Classical.choose (hex f hk)
    have hx {Y : C} (f : Y ⟶ X) (hk : K Y) :
        restrictRecord E (S.pullback f) (x f hk) = pullMatch m f :=
      Classical.choose_spec (hex f hk)
    have hxval {Y Z : C} (f : Y ⟶ X) (hk : K Y) (a : Z ⟶ Y)
        (ha : S.arrows (a ≫ f)) :
        E.res a (x f hk) = m.val (a ≫ f) ha :=
      congrArg (fun n : Match E (S.pullback f) => n.val a ha) (hx f hk)
    let y : KMatch E K (⊤ : Sieve X) := {
      val := fun f hk _ => x f hk
      compat := by
        intro Y Z f hk hf b hb
        apply (localExact (b ≫ f) hb).1
        apply match_ext
        intro W a ha
        change E.res a (E.res b (x f hk)) = E.res a (x (b ≫ f) hb)
        have ha' : S.arrows ((a ≫ b) ≫ f) := by
          simpa only [Category.assoc] using ha
        rw [← E.res_comp, hxval f hk (a ≫ b) ha', hxval (b ≫ f) hb a ha]
        congr 1
        exact Category.assoc a b f }
    obtain ⟨t,ht⟩ := (atlas_section_bijective hE).2 y
    have htval {Y : C} (f : Y ⟶ X) (hk : K Y) : E.res f t = x f hk :=
      congrArg (fun n : KMatch E K (⊤ : Sieve X) => n.val f hk trivial) ht
    refine ⟨t,?_⟩
    apply match_ext
    intro Z a ha
    change E.res a t = m.val a ha
    apply separate_atlas E K hE
    intro W k hk
    have hk' : S.arrows (k ≫ a) := S.downward_closed ha k
    have hid : S.arrows (𝟙 W ≫ (k ≫ a)) := by simpa only [Category.id_comp] using hk'
    have he := hxval (k ≫ a) hk (𝟙 W) hid
    have he' : x (k ≫ a) hk = m.val (k ≫ a) hk' := by
      simpa only [E.res_id,Category.id_comp] using he
    rw [← E.res_comp,htval (k ≫ a) hk,he',m.compat a ha k]

theorem dense_all_context_test {E : RecordLaw.{u,v,w} C} {K : C → Prop}
    (hE : AtlasExact E K) {X : C} (S : Sieve X) :
    (∀ {Y : C} (f : Y ⟶ X), Function.Bijective (restrictRecord E (S.pullback f))) ↔
      (∀ {Y : C} (f : Y ⟶ X), K Y → Function.Bijective (restrictRecord E (S.pullback f))) := by
  constructor
  · intro h Y f _
    exact h f
  · intro h Y f
    apply dense_local_context_exact hE
    intro Z a hk
    rw [← Sieve.pullback_comp]
    exact h (a ≫ f) hk

def LocalBest {A : Type*} (R : A → A → Prop) (S : Set A) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, R x y

theorem grade_rival_exact {W : Type*} {I : Type*} {Y : I → Type*}
    (r : ∀ i, W → Y i) (R : W → W → Prop) (L : ∀ i, Y i → Y i → Prop)
    (hl : ∀ a b, R a b ↔ ∀ i, L i (r i a) (r i b))
    (S : Set W) (x : W) :
    LocalBest R S x ↔
      x ∈ S ∧ ∀ i, ∀ y ∈ r i '' S, L i (r i x) y := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro i _ ⟨z,hz,rfl⟩
    exact (hl x z).mp (h z hz) i
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro z hz
    exact (hl x z).mpr (fun i => h i (r i z) ⟨z,hz,rfl⟩)

theorem optimum_bijection {W V : Type*} (e : W ≃ V)
    (R : W → W → Prop) (Q : V → V → Prop)
    (hq : ∀ x y, R x y ↔ Q (e x) (e y)) (S : Set W) (x : W) :
    LocalBest R S x ↔ LocalBest Q (e '' S) (e x) := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hq x z).mp (h z hz)
  · rintro ⟨hx,h⟩
    obtain ⟨w,hw,he⟩ := hx
    have h' : w = x := e.injective he
    subst w
    exact ⟨hw,fun z hz => (hq x z).mpr (h (e z) ⟨z,hz,rfl⟩)⟩

end Admissibility

namespace Admissibility
open CategoryTheory
variable {C : Type u} [Category.{v} C]

theorem finite_meet_covers (J : GrothendieckTopology C) {X : C} {A : Type*}
    (F : Finset A) (s : A → Sieve X) (hs : ∀ a ∈ F, s a ∈ J X) : F.inf s ∈ J X := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using J.top_mem X
  | insert a F ha ih =>
    rw [Finset.inf_insert]
    exact J.intersection_covering (hs a (Finset.mem_insert_self a F))
      (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))

def GoodChoice (J : GrothendieckTopology C) (K : C → Prop) (X : C) :=
  {S : Sieve X // S ∈ J X ∧ solverCore K S = S}

def ChartArrow (K : C → Prop) (X : C) := Σ K' : {Y : C // K Y}, K'.1 ⟶ X

def codeChoice (J : GrothendieckTopology C) (K : C → Prop) (X : C)
    (S : GoodChoice J K X) : Set (ChartArrow K X) :=
  {a | S.1.arrows a.2}

theorem codeChoice_injective (J : GrothendieckTopology C) (K : C → Prop) (X : C) :
    Function.Injective (codeChoice J K X) := by
  intro S T h
  apply Subtype.ext
  rw [← S.2.2,← T.2.2]
  apply core_congr_of_chart
  intro Y a hk
  let z : ChartArrow K X := ⟨⟨Y,hk⟩,a⟩
  have he : z ∈ codeChoice J K X S ↔ z ∈ codeChoice J K X T := by rw [h]
  exact he

theorem finite_solver_principal (J : GrothendieckTopology C) (K : C → Prop) (X : C)
    (dense : Dense J K) [Finite (ChartArrow K X)] :
    ∃ S : GoodChoice J K X, ∀ T : GoodChoice J K X, S.1 ≤ T.1 := by
  classical
  letI : Finite (GoodChoice J K X) := Finite.of_injective (codeChoice J K X) (codeChoice_injective J K X)
  letI : Fintype (GoodChoice J K X) := Fintype.ofFinite _
  let q : Sieve X := (Finset.univ : Finset (GoodChoice J K X)).inf (fun T => T.1)
  have hq : q ∈ J X := finite_meet_covers J _ _ (fun T _ => T.2.1)
  refine ⟨⟨solverCore K q, core_covers J K dense hq,core_idempotent K q⟩,?_⟩
  intro T
  exact le_trans (core_le K q) (Finset.inf_le (Finset.mem_univ T))

theorem indispensable_minimal (J : GrothendieckTopology C) (K : C → Prop) (X : C)
    (S : GoodChoice J K X) (hS : ∀ T : GoodChoice J K X, S.1 ≤ T.1)
    {Y : C} (a : Y ⟶ X) :
    S.1.arrows a ↔ ¬ avoids K a ∈ J X := by
  rw [← indispensable_iff J K a]
  constructor
  · intro ha T ht hcore
    exact hS ⟨T,ht,hcore⟩ a ha
  · intro h
    exact h S.1 S.2.1 S.2.2

theorem finite_nonextension {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {I : Type*} {B : I → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, T2Space (B i)]
    (r : ∀ i, A → B i) (hr : ∀ i, Continuous (r i)) (m : ∀ i, B i)
    (hn : ¬ ∃ x : A, ∀ i, r i x = m i) :
    ∃ F : Finset I, ¬ ∃ x : A, ∀ i ∈ F, r i x = m i := by
  classical
  let D (i : I) : Set A := {x | r i x = m i}
  have hc : ∀ i, IsClosed (D i) := fun i => isClosed_eq (hr i) continuous_const
  have he : (Set.univ : Set A) ∩ ⋂ i, D i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn ⟨x,fun i => Set.mem_iInter.mp hx.2 i⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subfamily_closed D hc he
  refine ⟨F,?_⟩
  rintro ⟨x,hx⟩
  have hmem : x ∈ (Set.univ : Set A) ∩ ⋂ i ∈ F, D i := by
    refine ⟨Set.mem_univ _,Set.mem_iInter.mpr ?_⟩
    intro i
    exact Set.mem_iInter.mpr (fun hi => hx i hi)
  rw [hF] at hmem
  exact hmem

theorem compact_joint_fip {I : Type*} {B : I → Type*} [∀ i, TopologicalSpace (B i)]
    [∀ i, CompactSpace (B i)] {J : Type*}
    (D : J → Set (∀ i, B i)) (hD : ∀ j, IsClosed (D j))
    (hf : ∀ F : Finset J, ∃ x : ∀ i, B i, ∀ j ∈ F, x ∈ D j) :
    ∃ x : ∀ i, B i, ∀ j, x ∈ D j := by
  classical
  by_contra h
  have he : (Set.univ : Set (∀ i, B i)) ∩ ⋂ j, D j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h ⟨x,Set.mem_iInter.mp hx.2⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subfamily_closed D hD he
  obtain ⟨x,hx⟩ := hf F
  have hm : x ∈ (Set.univ : Set (∀ i, B i)) ∩ ⋂ j ∈ F, D j := by
    refine ⟨Set.mem_univ _,Set.mem_iInter.mpr ?_⟩
    intro j
    exact Set.mem_iInter.mpr (fun hj => hx j hj)
  rw [hF] at hm
  exact hm

theorem finite_partial_obstruction_iff {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {I : Type*} {B : I → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, T2Space (B i)]
    (r : ∀ i, A → B i) (hr : ∀ i, Continuous (r i)) (M : Set (∀ i, B i)) :
    (¬ ∀ m ∈ M, ∃ x : A, ∀ i, r i x = m i) ↔
    (∃ m ∈ M, ∃ F : Finset I, ¬ ∃ x : A, ∀ i ∈ F, r i x = m i) := by
  classical
  constructor
  · intro h
    push_neg at h
    obtain ⟨m,hm,hx⟩ := h
    have hn : ¬ ∃ x : A, ∀ i, r i x = m i := by
      rintro ⟨x,h⟩
      obtain ⟨i,hi⟩ := hx x
      exact hi (h i)
    exact ⟨m,hm,finite_nonextension r hr m hn⟩
  · rintro ⟨m,hm,F,hF⟩ h
    obtain ⟨x,hx⟩ := h m hm
    exact hF ⟨x,fun i _ => hx i⟩

end Admissibility
