import Mathlib

namespace FinitePorts
section Duality
variable {R X T E : Type*} [Semiring R] [AddCommMonoid T] [Module R T]
  [AddCommMonoid E] [Module R E]
variable (p : X → T →ₗ[R] E)

def polar (B : Set T) : Set X := {x | ∀ t ∈ B, p x t = 0}

def ann (H : Set X) : Submodule R T where
  carrier := {t | ∀ x ∈ H, p x t = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb x hx; simp [ha x hx, hb x hx]
  smul_mem' := by intro a b hb x hx; simp [hb x hx]

theorem polar_anti {B C : Set T} (h : B ⊆ C) : polar p C ⊆ polar p B :=
  fun _ hx t ht => hx t (h ht)

theorem ann_anti {H G : Set X} (h : H ⊆ G) : ann p G ≤ ann p H :=
  fun _ ht x hx => ht x (h hx)

theorem polar_galois {H : Set X} {B : Set T} :
    H ⊆ polar p B ↔ B ⊆ (ann p H : Set T) := by
  constructor
  · intro h t ht x hx; exact h hx t ht
  · intro h x hx t ht; exact h ht x hx

theorem polar_span (B : Set T) :
    polar p (Submodule.span R B : Set T) = polar p B := by
  apply Set.Subset.antisymm (polar_anti p Submodule.subset_span)
  intro x hx t ht
  have h : Submodule.span R B ≤ LinearMap.ker (p x) :=
    Submodule.span_le.mpr (fun y hy => hx y hy)
  exact h ht

theorem subset_double (H : Set X) : H ⊆ polar p (ann p H : Set T) :=
  fun x hx _ ht => ht x hx

theorem ann_polar_ann (H : Set X) : ann p (polar p (ann p H : Set T)) = ann p H := by
  exact le_antisymm (ann_anti p (subset_double p H)) (fun _ ht x hx => hx _ ht)

theorem polar_ann_polar (B : Set T) : polar p (ann p (polar p B) : Set T) = polar p B := by
  apply Set.Subset.antisymm _ (subset_double p _)
  intro x hx t
  exact fun ht => hx t (fun y hy => hy t ht)

def LocalRows (H : Set X) (ok : T → Prop) : Set T := {t | t ∈ ann p H ∧ ok t}

theorem local_span_le (H : Set X) (ok : T → Prop) :
    Submodule.span R (LocalRows p H ok) ≤ ann p H :=
  Submodule.span_le.mpr (fun _ ht => ht.1)

theorem local_envelope (H : Set X) (ok : T → Prop) :
    H ⊆ polar p (LocalRows p H ok) := fun x hx _ ht => ht.1 x hx

theorem strongest_local (H : Set X) (ok : T → Prop) {B : Set T}
    (valid : H ⊆ polar p B) (locality : ∀ t ∈ B, ok t) :
    polar p (LocalRows p H ok) ⊆ polar p B :=
  polar_anti p (fun t ht => ⟨(polar_galois p).mp valid ht, locality t ht⟩)

theorem sparse_exact_iff (sep : ∀ N : Submodule R T, ann p (polar p (N : Set T)) = N)
    (H : Set X) (closedH : polar p (ann p H : Set T) = H) (ok : T → Prop) :
    polar p (LocalRows p H ok) = H ↔ Submodule.span R (LocalRows p H ok) = ann p H := by
  constructor
  · intro h
    rw [← sep (Submodule.span R (LocalRows p H ok)), polar_span, h]
  · intro h
    rw [← polar_span p (LocalRows p H ok), h, closedH]

theorem missing_law_witness (sep : ∀ N : Submodule R T, ann p (polar p (N : Set T)) = N)
    (B : Set T) {t : T} (ht : t ∉ Submodule.span R B) :
    ∃ x ∈ polar p B, p x t ≠ 0 := by
  classical
  by_contra! h
  apply ht
  rw [← sep (Submodule.span R B), polar_span]
  exact h

end Duality
section NaturalJoins
variable {X I : Type*} {Y : I → Type*} (q : (i : I) → X → Y i)

def joinCharts (S : Set X) : Set X := {x | ∀ i, q i x ∈ q i '' S}

theorem join_extensive (S : Set X) : S ⊆ joinCharts q S :=
  fun x hx _ => ⟨x, hx, rfl⟩

theorem join_monotone {S S' : Set X} (h : S ⊆ S') : joinCharts q S ⊆ joinCharts q S' :=
  fun _ hx i => Set.image_mono h (hx i)

theorem chart_same (S : Set X) (i : I) : q i '' joinCharts q S = q i '' S := by
  apply Set.Subset.antisymm _ (Set.image_mono (join_extensive q S))
  rintro _ ⟨x,hx,rfl⟩; exact hx i

theorem join_idempotent (S : Set X) : joinCharts q (joinCharts q S) = joinCharts q S := by
  ext x
  change (∀ i, q i x ∈ q i '' joinCharts q S) ↔ _
  simp only [chart_same]; rfl

theorem choose_witness_per_chart (S : Set X) (x : X) :
    x ∈ joinCharts q S ↔ ∃ w : I → X, ∀ i, w i ∈ S ∧ q i (w i) = q i x := by
  classical
  constructor
  · intro h; choose w hw using h; exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩ i; exact ⟨w i,(hw i).1,(hw i).2⟩

theorem loose_implies_tight {S : Set X} {B : (i : I) → Set (Y i)}
    (exactS : ∀ x, x ∈ S ↔ ∀ i, q i x ∈ B i) : joinCharts q S = S := by
  apply Set.Subset.antisymm _ (join_extensive q S)
  intro x hx
  apply (exactS x).2
  intro i
  obtain ⟨y,hy,he⟩ := hx i
  rw [← he]
  exact (exactS y).1 hy i

end NaturalJoins
section Fields
variable {F : Type*} [Field F] (K : Subfield F)
theorem slope_direction (a : F) :
    (∃ x ∈ K, x ≠ (0:F) ∧ a*x ∈ K) ↔ a ∈ K := by
  constructor
  · rintro ⟨x,hx,hn,hax⟩
    have he : (a*x)/x = a := by field_simp
    rw [← he]; exact K.div_mem hax hx
  · intro h; exact ⟨1,K.one_mem,one_ne_zero,by simpa using h⟩

def demands (V : Set F) : Subfield F := Subfield.closure ((K : Set F) ∪ V)

theorem demands_iff (V : Set F) (L : Subfield F) :
    demands K V ≤ L ↔ K ≤ L ∧ V ⊆ L := by
  change Subfield.closure _ ≤ L ↔ _
  rw [Subfield.closure_le, Set.union_subset_iff]; rfl

theorem demands_min (V : Set F) : K ≤ demands K V ∧ V ⊆ demands K V :=
  (demands_iff K V _).mp le_rfl

theorem common_demands_iff {J : Type*} (rows : J → Set F) (L : Subfield F) :
    demands K (⋃ i, rows i) ≤ L ↔ K ≤ L ∧ ∀ i, rows i ⊆ L := by
  rw [demands_iff, Set.iUnion_subset_iff]

theorem slope_disguised {a b u : F} (hb : b ∈ K) (hu : u ∈ K) (hn : u ≠ 0) :
    b + u*a ∈ K ↔ a ∈ K := by
  constructor
  · intro h
    have h' : u*a ∈ K := by simpa using K.sub_mem h hb
    rw [mul_comm] at h'
    exact (slope_direction K a).1 ⟨u,hu,hn,h'⟩
  · intro h; exact K.add_mem hb (K.mul_mem hu h)
end Fields
section Precision
variable {R : Type*} [CommRing R] (J : ℕ → Ideal R)

def graphApproximant (a : ℕ → R) (n : ℕ) (x y : R) : Prop := y-a n*x ∈ J n

theorem change_approximant (a b x y : R) (n : ℕ) (hab : a-b ∈ J n) :
    y-a*x ∈ J n ↔ y-b*x ∈ J n := by
  have hd : (a-b)*x ∈ J n := by simpa [mul_comm] using (J n).mul_mem_left x hab
  constructor
  · intro h
    convert (J n).add_mem h hd using 1; ring
  · intro h
    convert (J n).sub_mem h hd using 1; ring

theorem limit_graph (separated : ∀ z : R, (∀ n, z ∈ J n) → z = 0)
    (a : ℕ → R) (b : R) (congruent : ∀ n, a n-b ∈ J n) (x y : R) :
    (∀ n, graphApproximant J a n x y) ↔ y = b*x := by
  constructor
  · intro h
    have hz := separated (y-b*x) (fun n => (change_approximant J _ _ _ _ n (congruent n)).mp (h n))
    exact sub_eq_zero.mp hz
  · rintro rfl n
    apply (change_approximant J _ _ _ _ n (congruent n)).mpr
    simp

end Precision
section SparseCountermodel
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]

def hyperplane (c : ι → R) (x : ι → R) : Prop := ∑ i, c i * x i = 0

theorem repair_by_one_coordinate (c x : ι → R) (j : ι) (hj : c j ≠ 0) :
    ∃ y : ι → R, hyperplane c y ∧ ∀ i, i ≠ j → y i = x i := by
  let d := (∑ i, c i * x i) / c j
  let y := fun i => x i - if j = i then d else 0
  refine ⟨y, ?_, ?_⟩
  · have h : (∑ i, c i * (if j = i then d else 0)) = c j * d := by simp
    change (∑ i, c i * (x i - if j = i then d else 0)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, h]
    dsimp [d]; field_simp; simp
  · intro i hi; simp [y, Ne.symm hi]

theorem proper_scope_all (c : ι → R) (hc : ∀ i, c i ≠ 0) (s : Set ι)
    (proper : ∃ j, j ∉ s) (x : ι → R) :
    ∃ y, hyperplane c y ∧ ∀ i ∈ s, y i = x i := by
  obtain ⟨j,hj⟩ := proper
  obtain ⟨y,hy,he⟩ := repair_by_one_coordinate c x j (hc j)
  exact ⟨y,hy,fun i hi => he i (fun h => hj (h ▸ hi))⟩

end SparseCountermodel
section PrecisionFilters
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
theorem ambient_ambiguity (H W P : Submodule R M) (hw : H ≤ W) :
    W ⊓ (H ⊔ P) = H ⊔ (W ⊓ P) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h,hh,z,hz,hx'⟩ := Submodule.mem_sup.mp hx.2
    apply Submodule.mem_sup.mpr
    refine ⟨h,hh,z,⟨?_,hz⟩,hx'⟩
    have hsum : h + z ∈ W := hx' ▸ hx.1
    simpa using W.sub_mem hsum (hw hh)
  · exact sup_le (le_inf hw le_sup_left) (le_inf inf_le_left (le_trans inf_le_right le_sup_right))

theorem ambient_depth_exact (H W P : Submodule R M) (hw : H ≤ W) :
    W ⊓ (H ⊔ P) = H ↔ W ⊓ P ≤ H := by
  rw [ambient_ambiguity H W P hw, sup_eq_left]

theorem depth_monotone (H W P Q : Submodule R M) (hq : Q ≤ P)
    (h : W ⊓ P ≤ H) : W ⊓ Q ≤ H := le_trans (inf_le_inf_left _ hq) h

end PrecisionFilters
end FinitePorts
