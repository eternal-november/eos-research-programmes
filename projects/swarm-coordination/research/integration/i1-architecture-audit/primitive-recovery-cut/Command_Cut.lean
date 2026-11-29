import Mathlib

def clearTurn (northClosed turnLeft : Bool) : Prop := turnLeft = !northClosed

theorem qualified_side (northClosed : Bool) :
    clearTurn northClosed (!northClosed) := rfl

theorem identical_view_blocks (choose : Bool → Bool) (v : Bool)
    (north : clearTurn true (choose v))
    (south : clearTurn false (choose v)) : False := by
  simp [clearTurn] at north south
  rw [north] at south
  cases south

theorem every_successor_counts {H : Type} (initial : H) (step : H → Finset H)
    (good : H → Prop) (closed : ∀ s ∈ step initial, good s) (s : H)
    (replayed : s ∈ step initial) : good s := closed s replayed
