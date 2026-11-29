import Std
namespace Renewal

def exactlyOne (l r : Bool) : Prop := (l = true ∧ r = false) ∨ (l = false ∧ r = true)

theorem bad_overlap (l r : Bool → Bool)
    (left : l true = true) (right : r true = true) :
    ¬ exactlyOne (l true) (r true) := by
  rw [left,right]
  simp [exactlyOne]

theorem broad_view_obstruction (l : Bool → Bool)
    (leftService : l true = true) (mustDefer : l true = false) : False := by
  rw [leftService] at mustDefer
  cases mustDefer

theorem fixed_owner_impossible (leftOwns : Bool)
    (leftWorld : leftOwns = true)
    (rightWorld : leftOwns = false) : False := by
  rw [leftWorld] at rightWorld
  cases rightWorld

theorem scoped_role_on_complementary_views (side : Bool) :
    exactlyOne side (!side) := by cases side <;> simp [exactlyOne]

#print axioms bad_overlap
#print axioms broad_view_obstruction
#print axioms fixed_owner_impossible
#print axioms scoped_role_on_complementary_views
end Renewal

