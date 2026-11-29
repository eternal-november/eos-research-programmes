import Mathlib
namespace TerminalObservation

def tailTrace {S A E O : Type*}
    (step : S → A → E → S) (view : S → O) (policy : List O → A) :
    List E → S → List O → List O
  | [], _, hs => hs
  | e :: es, s, hs =>
    let t := step s (policy hs) e
    tailTrace step view policy es t (hs ++ [view t])

theorem indistinguishable_tail {S A E O : Type*}
    (step : S → A → E → S) (view : S → O) (policy : List O → A)
    (R : S → S → Prop)
    (hview : ∀ s t, R s t → view s = view t)
    (hstep : ∀ s t a e, R s t → R (step s a e) (step t a e))
    (es : List E) (s t : S) (hs : List O) (h : R s t) :
    tailTrace step view policy es s hs = tailTrace step view policy es t hs := by
  induction es generalizing s t hs with
  | nil => rfl
  | cons e es ih =>
    have h' := hstep s t (policy hs) e h
    simpa [tailTrace, hview _ _ h'] using
      ih (step s (policy hs) e) (step t (policy hs) e)
        (hs ++ [view (step t (policy hs) e)]) h'

theorem old_result_obstruction {O V : Type*}
    (tr₁ tr₂ : List O) (old₁ old₂ : V)
    (same : tr₁ = tr₂) (different : old₁ ≠ old₂) :
    ¬ ∃ decode : List O → V, decode tr₁ = old₁ ∧ decode tr₂ = old₂ := by
  rintro ⟨d,x,y⟩
  exact different (x.symm.trans (congrArg d same |>.trans y))

#print axioms indistinguishable_tail
#print axioms old_result_obstruction
end TerminalObservation
