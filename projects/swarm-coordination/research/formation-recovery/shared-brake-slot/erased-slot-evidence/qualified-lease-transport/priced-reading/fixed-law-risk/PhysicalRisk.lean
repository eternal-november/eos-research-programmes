import Mathlib
namespace PhysicalRisk

-- Given initial displacement in the band, only the moving side's
-- endpoint inequality is new. The other end of the band cannot worsen.
theorem drift_right (g G d : ℚ) (hd : 0 ≤ d) (hg : -G ≤ g) :
    (-G ≤ g + (1+2*d) ∧ g + (1+2*d) ≤ G) ↔ d ≤ (G-1-g)/2 := by
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

theorem drift_left (g G d : ℚ) (hd : 0 ≤ d) (hg : g ≤ G) :
    (-G ≤ g - (1+2*d) ∧ g - (1+2*d) ≤ G) ↔ d ≤ (G-1+g)/2 := by
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith

end PhysicalRisk
