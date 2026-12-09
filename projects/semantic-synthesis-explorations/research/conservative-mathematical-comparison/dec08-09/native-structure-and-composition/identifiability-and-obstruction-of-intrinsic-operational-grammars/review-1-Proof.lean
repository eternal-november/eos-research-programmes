import Mathlib
namespace ZeroCoverAudit
variable {J K : Type*}
def GlobalSep (f : (J → Bool) → Bool) : Prop :=
  ∃ j, ∀ x, f x = false → x j = false
noncomputable def SampleExtend (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (x : J → Bool) : Bool := by
  classical
  exact if ∃ r, rows r = x then f x else true

theorem sample_extend_agrees (f : (J → Bool) → Bool) (rows : K → J → Bool) (r : K) :
    SampleExtend f rows (rows r) = f (rows r) := by
  classical
  simp [SampleExtend, show ∃ s, rows s = rows r from ⟨r,rfl⟩]

theorem sample_extend_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (j : J)
    (hj : ∀ r, f (rows r) = false → rows r j = false) :
    GlobalSep (SampleExtend f rows) := by
  classical
  refine ⟨j, ?_⟩
  intro x hx
  by_cases hr : ∃ r, rows r = x
  · obtain ⟨r,rfl⟩ := hr
    exact hj r ((sample_extend_agrees f rows r) ▸ hx)
  · simp [SampleExtend,hr] at hx

theorem sample_interpolation_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∃ j, ∀ r, f (rows r) = false → rows r j = false := by
  constructor
  · rintro ⟨g,⟨j,hj⟩,heq⟩
    refine ⟨j, ?_⟩
    intro r hr
    exact hj (rows r) ((heq r).trans hr)
  · rintro ⟨j,hj⟩
    exact ⟨SampleExtend f rows, sample_extend_separated f rows j hj,
      sample_extend_agrees f rows⟩

theorem sample_obstruction_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (¬ ∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∀ j, ∃ r, f (rows r) = false ∧ rows r j = true := by
  classical
  rw [sample_interpolation_iff]
  push_neg
  simp only [Bool.not_eq_false]

noncomputable def Basis (r : K) : K → Bool := by
  classical
  exact fun s => decide (s=r)
noncomputable def ColumnOr (rows : K → J → Bool) (j : J) (y : K → Bool) : Bool := by
  classical
  exact decide (∃ r, rows r j = true ∧ y r = true)

theorem basis_self (r : K) : Basis r r = true := by
  classical
  simp [Basis]

theorem column_or_basis (rows : K → J → Bool) (j : J) (r : K) :
    ColumnOr rows j (Basis r) = rows r j := by
  classical
  simp [ColumnOr,Basis]

theorem column_or_separated (rows : K → J → Bool) (j : J)
    (hc : ∃ r, rows r j = true) : GlobalSep (ColumnOr rows j) := by
  classical
  obtain ⟨r,hr⟩ := hc
  refine ⟨r, ?_⟩
  intro y hy
  have hn : ¬ ∃ s, rows s j = true ∧ y s = true := by
    simpa [ColumnOr] using hy
  have : y r ≠ true := fun h => hn ⟨r,hr,h⟩
  exact Bool.eq_false_iff.mpr this

noncomputable def Compressed (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (y : K → Bool) : Bool :=
  f (fun j => ColumnOr rows j y)

theorem compressed_at_basis (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (r : K) :
    Compressed f rows (Basis r) = f (rows r) := by
  unfold Compressed
  congr 1
  funext j
  exact column_or_basis rows j r

theorem compressed_not_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (hz : ∀ r, f (rows r) = false) :
    ¬ GlobalSep (Compressed f rows) := by
  rintro ⟨r,hr⟩
  have h := hr (Basis r) ((compressed_at_basis f rows r).trans (hz r))
  rw [basis_self] at h
  contradiction

theorem zero_cover_compression (f : (J → Bool) → Bool)
    (rows : K → J → Bool)
    (hz : ∀ r, f (rows r) = false)
    (hc : ∀ j, ∃ r, rows r j = true) :
    (∀ j, GlobalSep (ColumnOr rows j)) ∧
      ¬ GlobalSep (Compressed f rows) :=
  ⟨fun j => column_or_separated rows j (hc j), compressed_not_separated f rows hz⟩
end ZeroCoverAudit
