import Mathlib
namespace CutCustody

theorem exact_partial_decoder {H T Y : Type*} (trace : H → T) (old : H → Y) :
    (∀ a b, trace a = trace b → old a = old b) ↔
    ∃ d : T → Option Y, ∀ a, d (trace a) = some (old a) := by
  classical
  constructor
  · intro h
    let d : T → Option Y := fun t =>
      if q : ∃ a, trace a = t then some (old (Classical.choose q)) else none
    refine ⟨d, ?_⟩
    intro a
    have q : ∃ b, trace b = trace a := ⟨a, rfl⟩
    have he := h (Classical.choose q) a (Classical.choose_spec q)
    simp [d, q, he]
  · rintro ⟨d,h⟩ a b hab
    exact Option.some.inj ((h a).symm.trans ((congrArg d hab).trans (h b)))

theorem visible_mask_bit_separation {W : Type*}
    (live : W → Prop) [DecidablePred live] (a b : W → Bool) :
    (fun i => if live i then some (a i) else none) ≠
      (fun i => if live i then some (b i) else none) ↔
    ∃ i, live i ∧ a i ≠ b i := by
  classical
  constructor
  · intro z
    by_contra n
    apply z
    funext i
    by_cases p : live i
    · have q : a i = b i := by
        by_contra h
        exact n ⟨i, p, h⟩
      simp [p, q]
    · simp [p]
  · rintro ⟨i, h₁, h₂⟩ e
    apply h₂
    simpa [h₁] using congrFun e i

#print axioms exact_partial_decoder
#print axioms visible_mask_bit_separation
end CutCustody
