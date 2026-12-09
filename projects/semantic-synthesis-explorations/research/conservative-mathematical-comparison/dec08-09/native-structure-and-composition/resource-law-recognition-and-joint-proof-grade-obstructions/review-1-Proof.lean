import Mathlib
namespace ConditionalFrechet
def FourCells (a b t : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ a-t ∧ 0 ≤ b-t ∧ 0 ≤ 1-a-b+t
theorem four_cells_iff (a b t : ℝ) :
    FourCells a b t ↔ max 0 (a+b-1) ≤ t ∧ t ≤ min a b := by
  simp only [FourCells,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨⟨h0,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h0,h3⟩,h1,h2⟩
    exact ⟨h0,by linarith,by linarith,by linarith⟩
theorem product_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (a*b) := by
  refine ⟨mul_nonneg ha0 hb0,?_,?_,?_⟩
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hb1)]
  · nlinarith [mul_nonneg hb0 (sub_nonneg.mpr ha1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
theorem lower_le_upper {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : max 0 (a+b-1) ≤ min a b :=
  le_trans ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).1
    ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).2
theorem lower_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (max 0 (a+b-1)) :=
  (four_cells_iff _ _ _).2 ⟨le_rfl,lower_le_upper ha0 ha1 hb0 hb1⟩
theorem upper_cells {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : FourCells a b (min a b) :=
  (four_cells_iff _ _ _).2 ⟨lower_le_upper ha0 ha1 hb0 hb1,le_rfl⟩
theorem upper_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a*b < min a b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨h1,h2⟩
    have ha : 0 < a := lt_of_le_of_ne ha0 (by intro h; rw [←h] at h1; norm_num at h1)
    have hb : 0 < b := lt_of_le_of_ne hb0 (by intro h; rw [←h] at h2; norm_num at h2)
    exact ⟨ha,by nlinarith,hb,by nlinarith⟩
  · rintro ⟨ha,ha',hb,hb'⟩
    exact ⟨by nlinarith [mul_pos ha (sub_pos.mpr hb')],
      by nlinarith [mul_pos hb (sub_pos.mpr ha')]⟩
theorem lower_strict {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) < a*b ↔ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨h0,h1⟩
    have ha : 0 < a := lt_of_le_of_ne ha0 (by intro h; rw [←h] at h0; norm_num at h0)
    have hb : 0 < b := lt_of_le_of_ne hb0 (by intro h; rw [←h] at h0; norm_num at h0)
    refine ⟨ha,lt_of_le_of_ne ha1 ?_,hb,lt_of_le_of_ne hb1 ?_⟩
    · intro h; rw [h] at h1; linarith
    · intro h; rw [h] at h1; linarith
  · rintro ⟨ha,ha',hb,hb'⟩
    exact ⟨mul_pos ha hb,by nlinarith [mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb')]⟩
theorem collapsed_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max 0 (a+b-1) = min a b ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  constructor
  · intro he
    by_contra hn
    push_neg at hn
    have hint := (upper_strict ha0 ha1 hb0 hb1).2
      ⟨lt_of_le_of_ne ha0 (Ne.symm hn.1),
       lt_of_le_of_ne ha1 hn.2.1,
       lt_of_le_of_ne hb0 (Ne.symm hn.2.2.1),
       lt_of_le_of_ne hb1 hn.2.2.2⟩
    have hl := ((four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)).1
    rw [he] at hl
    linarith
  · rintro (rfl|rfl|rfl|rfl) <;> simp_all
theorem unique_cells_iff_boundary {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∀ t, FourCells a b t → t=a*b) ↔ a=0 ∨ a=1 ∨ b=0 ∨ b=1 := by
  constructor
  · intro h
    apply (collapsed_iff_boundary ha0 ha1 hb0 hb1).1
    rw [h _ (lower_cells ha0 ha1 hb0 hb1),h _ (upper_cells ha0 ha1 hb0 hb1)]
  · intro h t ht
    have he := (collapsed_iff_boundary ha0 ha1 hb0 hb1).2 h
    have hp := (four_cells_iff a b (a*b)).1 (product_cells ha0 ha1 hb0 hb1)
    have ht' := (four_cells_iff a b t).1 ht
    linarith
end ConditionalFrechet
