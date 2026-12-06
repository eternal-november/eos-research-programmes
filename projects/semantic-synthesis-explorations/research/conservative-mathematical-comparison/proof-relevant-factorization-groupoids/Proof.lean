import Mathlib
open CategoryTheory
namespace ProofRelevantFlattening

universe u v u' v'
section GroupoidFibre
variable {C : Type u} {D : Type u'} [Groupoid.{v} C] [Groupoid.{v'} D]

def FibreObj (F : C ⥤ D) (y : D) := Σ x : C, F.obj x ⟶ y

def Compatible (F : C ⥤ D) {y : D} (a b : FibreObj F y) (r : a.1 ⟶ b.1) : Prop :=
  F.map r ≫ b.2 = a.2

def ExactGroupoidFibre (F : C ⥤ D) (y : D) : Prop :=
  Nonempty (FibreObj F y) ∧ ∀ a b : FibreObj F y, ∃! r : a.1 ⟶ b.1, Compatible F a b r

def FullMap (F : C ⥤ D) : Prop :=
  ∀ (x x' : C) (h : F.obj x ⟶ F.obj x'), ∃ g : x ⟶ x', F.map g = h

def FaithfulMap (F : C ⥤ D) : Prop :=
  ∀ (x x' : C) (g h : x ⟶ x'), F.map g = F.map h → g = h

def CoversObjects (F : C ⥤ D) : Prop := ∀ y : D, Nonempty (FibreObj F y)

theorem compatible_id (F : C ⥤ D) {y : D} (a : FibreObj F y) :
    Compatible F a a (𝟙 a.1) := by
  simp [Compatible]

theorem compatible_comp (F : C ⥤ D) {y : D} (a b c : FibreObj F y)
    (r : a.1 ⟶ b.1) (s : b.1 ⟶ c.1)
    (hr : Compatible F a b r) (hs : Compatible F b c s) :
    Compatible F a c (r ≫ s) := by
  unfold Compatible at *
  rw [F.map_comp,Category.assoc,hs,hr]

theorem compatible_target_iff (F : C ⥤ D) {y : D} (a b : FibreObj F y)
    (r : a.1 ⟶ b.1) :
    Compatible F a b r ↔ F.map r = a.2 ≫ inv b.2 := by
  unfold Compatible
  constructor
  · intro h
    calc
      F.map r = (F.map r ≫ b.2) ≫ inv b.2 := by simp
      _ = a.2 ≫ inv b.2 := by rw [h]
  · intro h
    rw [h]
    simp

theorem fibre_automorphism_kernel (F : C ⥤ D) {y : D} (a : FibreObj F y)
    (r : a.1 ⟶ a.1) :
    Compatible F a a r ↔ F.map r = 𝟙 (F.obj a.1) := by
  rw [compatible_target_iff]
  simp

theorem exact_fibres_imply_full (F : C ⥤ D) (h : ∀ y, ExactGroupoidFibre F y) :
    FullMap F := by
  intro x x' g
  let a : FibreObj F (F.obj x') := ⟨x,g⟩
  let b : FibreObj F (F.obj x') := ⟨x',𝟙 _⟩
  obtain ⟨r,hr,_⟩ := (h _).2 a b
  refine ⟨r,?_⟩
  simpa [Compatible,a,b] using hr

theorem exact_fibres_imply_faithful (F : C ⥤ D) (h : ∀ y, ExactGroupoidFibre F y) :
    FaithfulMap F := by
  intro x x' g r he
  let a : FibreObj F (F.obj x') := ⟨x,F.map g⟩
  let b : FibreObj F (F.obj x') := ⟨x',𝟙 _⟩
  obtain ⟨w,hw,hu⟩ := (h _).2 a b
  have hg : Compatible F a b g := by simp [Compatible,a,b]
  have hr : Compatible F a b r := by simp [Compatible,a,b,he]
  exact (hu g hg).trans (hu r hr).symm

theorem exact_fibres_imply_covers (F : C ⥤ D) (h : ∀ y, ExactGroupoidFibre F y) :
    CoversObjects F := by
  intro y
  exact (h y).1

theorem full_faithful_covers_imply_exact (F : C ⥤ D)
    (hf : FullMap F) (hh : FaithfulMap F) (he : CoversObjects F) :
    ∀ y, ExactGroupoidFibre F y := by
  intro y
  refine ⟨he y,?_⟩
  intro a b
  obtain ⟨r,hr⟩ := hf a.1 b.1 (a.2 ≫ inv b.2)
  refine ⟨r,(compatible_target_iff F a b r).mpr hr,?_⟩
  intro s hs
  apply hh a.1 b.1
  exact ((compatible_target_iff F a b s).mp hs).trans hr.symm

theorem groupoid_exact_iff (F : C ⥤ D) :
    (∀ y, ExactGroupoidFibre F y) ↔ FullMap F ∧ FaithfulMap F ∧ CoversObjects F := by
  constructor
  · intro h
    exact ⟨exact_fibres_imply_full F h,exact_fibres_imply_faithful F h,exact_fibres_imply_covers F h⟩
  · rintro ⟨hf,hh,he⟩
    exact full_faithful_covers_imply_exact F hf hh he

theorem fibre_same_source_components (F : C ⥤ D) (x : C) (y : D)
    (θ ψ : F.obj x ⟶ y) :
    (∃ r : x ⟶ x, Compatible F (⟨x,θ⟩ : FibreObj F y) ⟨x,ψ⟩ r) ↔
      ∃ r : x ⟶ x, F.map r = θ ≫ inv ψ := by
  constructor <;> rintro ⟨r,hr⟩
  · exact ⟨r,(compatible_target_iff F (⟨x,θ⟩ : FibreObj F y) ⟨x,ψ⟩ r).mp hr⟩
  · exact ⟨r,(compatible_target_iff F (⟨x,θ⟩ : FibreObj F y) ⟨x,ψ⟩ r).mpr hr⟩

theorem fibre_change_representative (F : C ⥤ D) {y : D} (a : FibreObj F y)
    (x : C) (r : x ⟶ a.1) :
    Compatible F (⟨x,F.map r ≫ a.2⟩ : FibreObj F y) a r := by
  rfl

theorem fibre_nontrivial_kernel_obstructs (F : C ⥤ D) {y : D} (a : FibreObj F y)
    (r : a.1 ⟶ a.1) (hr : r ≠ 𝟙 a.1)
    (hk : F.map r = 𝟙 (F.obj a.1)) :
    ¬ ExactGroupoidFibre F y := by
  intro h
  obtain ⟨g,_,hu⟩ := h.2 a a
  exact hr ((hu r ((fibre_automorphism_kernel F a r).mpr hk)).trans
    (hu (𝟙 a.1) (compatible_id F a)).symm)

theorem fibre_missing_transport_obstructs (F : C ⥤ D) (x : C) (y : D)
    (θ ψ : F.obj x ⟶ y)
    (h : ¬ ∃ r : x ⟶ x, F.map r = θ ≫ inv ψ) :
    ¬ ExactGroupoidFibre F y := by
  intro he
  obtain ⟨r,hr,_⟩ := he.2 ⟨x,θ⟩ ⟨x,ψ⟩
  exact h ⟨r,(compatible_target_iff F _ _ r).mp hr⟩

end GroupoidFibre

section Orthogonality
variable {C : Type u} [Category.{v} C] {X Y : C}

structure Fact (f : X ⟶ Y) where
  mid : C
  e : X ⟶ mid
  m : mid ⟶ Y
  fac : e ≫ m = f

def Dia {f : X ⟶ Y} (a b : Fact f) (d : a.mid ⟶ b.mid) : Prop :=
  a.e ≫ d = b.e ∧ d ≫ b.m = a.m

theorem dia_id {f : X ⟶ Y} (a : Fact f) : Dia a a (𝟙 a.mid) := by
  simp [Dia]

theorem dia_comp {f : X ⟶ Y} (a b c : Fact f)
    (d : a.mid ⟶ b.mid) (e : b.mid ⟶ c.mid) (hd : Dia a b d) (he : Dia b c e) :
    Dia a c (d ≫ e) := by
  constructor
  · rw [←Category.assoc,hd.1,he.1]
  · rw [Category.assoc,he.2,hd.2]

theorem orthogonal_dia_iso {f : X ⟶ Y} (a b : Fact f)
    (hab : ∃! d : a.mid ⟶ b.mid, Dia a b d)
    (hba : ∃! e : b.mid ⟶ a.mid, Dia b a e)
    (haa : ∃! d : a.mid ⟶ a.mid, Dia a a d)
    (hbb : ∃! e : b.mid ⟶ b.mid, Dia b b e) :
    ∃ d : a.mid ≅ b.mid, Dia a b d.hom ∧ Dia b a d.inv := by
  obtain ⟨d,hd,_⟩ := hab
  obtain ⟨e,he,_⟩ := hba
  obtain ⟨r,_,hur⟩ := haa
  obtain ⟨s,_,hus⟩ := hbb
  refine ⟨{hom := d, inv := e, hom_inv_id := ?_, inv_hom_id := ?_},hd,he⟩
  · exact (hur (d≫e) (dia_comp a b a d e hd he)).trans (hur _ (dia_id a)).symm
  · exact (hus (e≫d) (dia_comp b a b e d he hd)).trans (hus _ (dia_id b)).symm

theorem dia_unique_iso {f : X ⟶ Y} (a b : Fact f)
    (h : ∃! d : a.mid ⟶ b.mid, Dia a b d)
    (i j : a.mid ≅ b.mid) (hi : Dia a b i.hom) (hj : Dia a b j.hom) :
    i=j := by
  obtain ⟨d,_,hu⟩ := h
  apply Iso.ext
  exact (hu _ hi).trans (hu _ hj).symm

theorem dia_coherence {f : X ⟶ Y} (a b c : Fact f)
    (h : ∃! d : a.mid ⟶ c.mid, Dia a c d)
    (x : a.mid ⟶ b.mid) (y : b.mid ⟶ c.mid) (z : a.mid ⟶ c.mid)
    (hx : Dia a b x) (hy : Dia b c y) (hz : Dia a c z) :
    x≫y=z := by
  obtain ⟨d,_,hu⟩ := h
  exact (hu _ (dia_comp a b c x y hx hy)).trans (hu _ hz).symm

theorem parallel_cut_coherence {f : X ⟶ Y} (a a' b b' : Fact f)
    (h : ∃! d : a.mid ⟶ b'.mid, Dia a b' d)
    (x : a.mid ⟶ a'.mid) (y : a'.mid ⟶ b'.mid)
    (z : a.mid ⟶ b.mid) (w : b.mid ⟶ b'.mid)
    (hx : Dia a a' x) (hy : Dia a' b' y) (hz : Dia a b z) (hw : Dia b b' w) :
    x≫y=z≫w := by
  exact dia_coherence a a' b' h x y (z≫w) hx hy (dia_comp a b b' z w hz hw)

end Orthogonality

section GroupObstruction
variable {G H : Type*} [Group G] [Group H]

theorem faithful_group_hom_iff_kernel (f : G →* H) :
    Function.Injective f ↔ ∀ g, f g=1 → g=1 := by
  constructor
  · intro h g hg
    apply h
    simpa using hg
  · intro h x y he
    have hx : f (x*y⁻¹)=1 := by simp [he]
    have hy := h _ hx
    exact mul_inv_eq_one.mp hy

theorem full_group_hom_iff_all_cosets (f : G →* H) :
    Function.Surjective f ↔ ∀ θ ψ : H, ∃ g, f g * ψ=θ := by
  constructor
  · intro h θ ψ
    obtain ⟨g,hg⟩ := h (θ*ψ⁻¹)
    exact ⟨g,by rw [hg]; simp⟩
  · intro h θ
    obtain ⟨g,hg⟩ := h θ 1
    exact ⟨g,by simpa using hg⟩

theorem generated_trivial_of_generators (S : Set G) (hS : Subgroup.closure S=⊤)
    (h : ∀ g ∈ S, g=1) : ∀ g : G, g=1 := by
  intro g
  have hle : Subgroup.closure S ≤ (⊥ : Subgroup G) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    simpa using h x hx
  have hmem : g∈Subgroup.closure S := by simp [hS]
  simpa using hle hmem

theorem generator_images_detect_triviality (S : Set G) (hS : Subgroup.closure S=⊤)
    (f : G →* H) (h : ∀ g ∈ S, f g=1) : ∀ g, f g=1 := by
  have hle : Subgroup.closure S ≤ f.ker := by
    apply (Subgroup.closure_le _).mpr
    exact h
  intro g
  apply hle
  simp [hS]

end GroupObstruction

abbrev Interval := ℕ × ℕ

def Supports (I : Interval) (i : ℕ) : Prop := I.1 ≤ i ∧ i ≤ I.2

def AllowedHom (I J : Interval) : Prop := J.1 ≤ I.1 ∧ I.1 ≤ J.2 ∧ J.2 ≤ I.2

theorem allowed_hom_triangular (I J : Interval) (h : AllowedHom I J) :
    J.1+J.2 ≤ I.1+I.2 := by
  exact Nat.add_le_add h.1 h.2.2

theorem mutual_hom_same_interval (I J : Interval) (h : AllowedHom I J) (h' : AllowedHom J I) :
    I=J := by
  exact Prod.ext (le_antisymm h'.1 h.1) (le_antisymm h'.2.2 h.2.2)

theorem allowed_distinct_hom_strict (I J : Interval) (h : AllowedHom I J) (hne : I≠J) :
    J.1+J.2 < I.1+I.2 := by
  by_contra hn
  have hh : I.1+I.2 ≤ J.1+J.2 := le_of_not_gt hn
  obtain ⟨h1,h2,h3⟩ := h
  exact hne (Prod.ext (by omega) (by omega))

theorem no_triangle_cycle_of_distinct_types (I J K : Interval)
    (hij : AllowedHom I J) (hjk : AllowedHom J K) (hki : AllowedHom K I) :
    I=J ∧ J=K := by
  refine ⟨?_,?_⟩
  · by_contra hn
    have h1 := allowed_distinct_hom_strict I J hij hn
    have h2 := allowed_hom_triangular J K hjk
    have h3 := allowed_hom_triangular K I hki
    omega
  · by_contra hn
    have h1 := allowed_hom_triangular I J hij
    have h2 := allowed_distinct_hom_strict J K hjk hn
    have h3 := allowed_hom_triangular K I hki
    omega

def depth (L : List Interval) (i : ℕ) : ℕ :=
  (L.filter (fun I => decide (I.1 ≤ i ∧ i ≤ I.2))).length

theorem depth_append (L M : List Interval) (i : ℕ) :
    depth (L++M) i = depth L i + depth M i := by
  simp [depth,List.filter_append]

theorem depth_single (I : Interval) (i : ℕ) :
    depth [I] i = if I.1 ≤ i ∧ i ≤ I.2 then 1 else 0 := by
  by_cases h : I.1 ≤ i ∧ i ≤ I.2 <;> simp [depth,h]

theorem depth_positive_of_interval {L : List Interval} {I : Interval} (h : I∈L)
    {i : ℕ} (hi : Supports I i) : 0<depth L i := by
  have hm : I ∈ L.filter (fun I => decide (I.1 ≤ i ∧ i ≤ I.2)) := by
    exact List.mem_filter.mpr ⟨h,by simpa [Supports] using hi⟩
  exact List.length_pos_of_mem hm

theorem interval_positive_adjacent {L : List Interval} {I : Interval} (h : I∈L)
    (hi : I.1<I.2) : 0<depth L I.1 ∧ 0<depth L (I.1+1) := by
  exact ⟨depth_positive_of_interval h ⟨le_rfl,hi.le⟩,
    depth_positive_of_interval h ⟨Nat.le_succ _,hi⟩⟩

theorem no_adjacent_forces_singletons (L : List Interval)
    (valid : ∀ I∈L,I.1≤I.2)
    (h : ∀ i, ¬ (0<depth L i ∧ 0<depth L (i+1))) :
    ∀ I∈L,I.1=I.2 := by
  intro I hi
  by_contra hn
  have hlt : I.1<I.2 := lt_of_le_of_ne (valid I hi) hn
  exact h I.1 (interval_positive_adjacent hi hlt)

theorem singleton_pair_merge_depth (i j : ℕ) :
    depth [(i,i),(i+1,i+1)] j = depth [(i,i+1)] j := by
  have he : [(i,i),(i+1,i+1)] = [(i,i)]++[(i+1,i+1)] := rfl
  rw [he,depth_append,depth_single,depth_single,depth_single]
  split_ifs <;> omega

theorem replacing_pair_preserves_dimensions (L M : List Interval) (i j : ℕ) :
    depth (L++[(i,i),(i+1,i+1)]++M) j = depth (L++[(i,i+1)]++M) j := by
  simp only [depth_append,singleton_pair_merge_depth]

theorem pair_merge_changes_count (L M : List Interval) (i : ℕ) :
    (L++[(i,i),(i+1,i+1)]++M).length ≠ (L++[(i,i+1)]++M).length := by
  simp

def rankCut (L : List Interval) (i j : ℕ) : ℕ :=
  (L.filter (fun I => decide (I.1 < i ∧ j ≤ I.2))).length

def multiplicity (L : List Interval) (a b : ℕ) : ℕ :=
  (L.filter (fun I => decide (I.1=a ∧ I.2=b))).length

theorem rankCut_cons (I : Interval) (L : List Interval) (i j : ℕ) :
    rankCut (I::L) i j = rankCut L i j + (if I.1 < i ∧ j ≤ I.2 then 1 else 0) := by
  by_cases h : I.1 < i ∧ j ≤ I.2 <;> simp [rankCut,h]

theorem multiplicity_cons (I : Interval) (L : List Interval) (a b : ℕ) :
    multiplicity (I::L) a b = multiplicity L a b + (if I.1 = a ∧ I.2 = b then 1 else 0) := by
  by_cases h : I.1 = a ∧ I.2 = b <;> simp [multiplicity,h]

theorem rank_multiplicity_identity (L : List Interval) (a b : ℕ) :
    rankCut L (a+1) b + rankCut L a (b+1) =
      rankCut L a b + rankCut L (a+1) (b+1) + multiplicity L a b := by
  induction L with
  | nil => simp [rankCut,multiplicity]
  | cons I L ih =>
    simp only [rankCut_cons,multiplicity_cons]
    split_ifs <;> omega

theorem all_ranks_determine_multiplicity (L M : List Interval)
    (h : ∀ i j, rankCut L i j = rankCut M i j) :
    ∀ a b, multiplicity L a b = multiplicity M a b := by
  intro a b
  have h1 := rank_multiplicity_identity L a b
  have h2 := rank_multiplicity_identity M a b
  rw [h,h,h,h] at h1
  omega

theorem fixed_cut_dimension_rank {r m : ℕ} (h : r ≤ m) :
    r + (m-r) = m := by omega

theorem all_singleton_bars_unique_counts (L M : List Interval)
    (hL : ∀ I∈L, I.1=I.2) (hM : ∀ I∈M,I.1=I.2)
    (h : ∀ i, depth L i=depth M i) :
    ∀ a b, multiplicity L a b = multiplicity M a b := by
  intro a b
  have eqdiag (N : List Interval) (hn : ∀ I∈N,I.1=I.2) (i : ℕ) :
      depth N i = multiplicity N i i := by
    unfold depth multiplicity
    congr 1
    apply List.filter_congr
    intro I hi
    have he := hn I hi
    simp only [decide_eq_decide]
    omega
  by_cases hab : a=b
  · subst b
    rw [←eqdiag L hL,←eqdiag M hM,h]
  · have zero (N : List Interval) (hn : ∀ I∈N,I.1=I.2) : multiplicity N a b=0 := by
      unfold multiplicity
      have hh : N.filter (fun I => decide (I.1=a ∧ I.2=b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro I hi
        have he := hn I hi
        simp only [Bool.not_eq_true,decide_eq_false_iff_not]
        omega
      rw [hh]
      rfl
    rw [zero L hL,zero M hM]

section RelativeSquare
universe w z w' z'
variable {D : Type u} {B : Type u'} {D' : Type w} {B' : Type w'}
  [Category.{v} D] [Category.{v'} B] [Category.{z} D'] [Category.{z'} B']
  (p : D ⥤ B) (q : D' ⥤ B') (j : D' ⥤ D) (k : B' ⥤ B)

structure RelativeFact (d : D) (b : B') where
  mid : D'
  left : d ⟶ j.obj mid
  right : q.obj mid ⟶ b

def RelativeBoundary {d : D} {b : B'} (η : j ⋙ p ⟶ q ⋙ k)
    (x : RelativeFact q j d b) : p.obj d ⟶ k.obj b :=
  p.map x.left ≫ η.app x.mid ≫ k.map x.right

def RelativeArrow {d : D} {b : B'} (x y : RelativeFact q j d b)
    (r : x.mid ⟶ y.mid) : Prop :=
  x.left ≫ j.map r = y.left ∧ q.map r ≫ y.right = x.right

theorem relative_arrow_id {d : D} {b : B'} (x : RelativeFact q j d b) :
    RelativeArrow q j x x (𝟙 x.mid) := by simp [RelativeArrow]

theorem relative_arrow_comp {d : D} {b : B'} (x y z : RelativeFact q j d b)
    (r : x.mid ⟶ y.mid) (s : y.mid ⟶ z.mid)
    (hr : RelativeArrow q j x y r) (hs : RelativeArrow q j y z s) :
    RelativeArrow q j x z (r≫s) := by
  constructor
  · rw [j.map_comp,←Category.assoc,hr.1,hs.1]
  · rw [q.map_comp,Category.assoc,hs.2,hr.2]

theorem relative_arrow_preserves_boundary {d : D} {b : B'} (η : j ⋙ p ⟶ q ⋙ k)
    (x y : RelativeFact q j d b) (r : x.mid ⟶ y.mid)
    (h : RelativeArrow q j x y r) :
    RelativeBoundary p q j k η x = RelativeBoundary p q j k η y := by
  have hn : p.map (j.map r) ≫ η.app y.mid = η.app x.mid ≫ k.map (q.map r) :=
    η.naturality r
  unfold RelativeBoundary
  calc
    p.map x.left ≫ η.app x.mid ≫ k.map x.right
        = p.map x.left ≫ η.app x.mid ≫ k.map (q.map r) ≫ k.map y.right := by
          rw [←h.2,k.map_comp]
    _ = p.map x.left ≫ p.map (j.map r) ≫ η.app y.mid ≫ k.map y.right := by
          rw [←Category.assoc (η.app x.mid),←hn,Category.assoc]
    _ = p.map y.left ≫ η.app y.mid ≫ k.map y.right := by
          rw [←Category.assoc,←p.map_comp,h.1]

structure RawFact (d : D) (b : B) where
  mid : D
  left : d ⟶ mid
  right : p.obj mid ⟶ b

def RawBoundary {d : D} {b : B} (x : RawFact p d b) : p.obj d ⟶ b :=
  p.map x.left ≫ x.right

def RawArrow {d : D} {b : B} (x y : RawFact p d b) (r : x.mid ⟶ y.mid) : Prop :=
  x.left ≫ r = y.left ∧ p.map r ≫ y.right = x.right

def initialRaw {d : D} {b : B} (a : p.obj d ⟶ b) : RawFact p d b :=
  ⟨d,𝟙 d,a⟩

theorem initial_raw_boundary {d : D} {b : B} (a : p.obj d ⟶ b) :
    RawBoundary p (initialRaw p a)=a := by simp [RawBoundary,initialRaw]

theorem raw_factor_initial {d : D} {b : B} (a : p.obj d ⟶ b) (x : RawFact p d b)
    (h : RawBoundary p x = a) :
    ∃! r : d ⟶ x.mid, RawArrow p (initialRaw p a) x r := by
  refine ⟨x.left,?_,?_⟩
  · exact ⟨by simp [initialRaw],h⟩
  · intro r hr
    simpa [initialRaw] using hr.1

theorem relative_to_raw_preserves_boundary {d : D} {b : B'} (η : j ⋙ p ⟶ q ⋙ k)
    (x : RelativeFact q j d b) :
    RawBoundary p (⟨j.obj x.mid,x.left,η.app x.mid ≫ k.map x.right⟩ : RawFact p d (k.obj b)) =
      RelativeBoundary p q j k η x := by rfl

end RelativeSquare

end ProofRelevantFlattening
