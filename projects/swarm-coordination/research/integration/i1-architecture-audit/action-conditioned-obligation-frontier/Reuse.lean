
namespace SourceReuse

/-- Initial/post named submit and next update snapshots. This interpretation
keeps the common old settlement and newly announced duty fixed; the second
coordinate of state says whether the native update was already taken. -/
abbrev S := Bool × Bool
abbrev Export := Bool × Bool × Bool × Bool

def nextCut : Residual.Port S Unit Export where
  label := fun (withdraw, updated) =>
    (true, updated, !(withdraw && updated), !(withdraw && updated))
  step := fun (withdraw, _) _ => some (withdraw, true)

def retainNow : S → Export := nextCut.label

theorem pre_update_profiles_equal :
    retainNow (false,false) = retainNow (true,false) := by decide

theorem next_update_separates :
    Residual.eval nextCut (false,false) [()] ≠
      Residual.eval nextCut (true,false) [()] := by decide

theorem existing_rule_requires_context (m : S → Q)
    (correct : Residual.Decodes nextCut m) :
    m (false,false) ≠ m (true,false) :=
  Residual.no_merge_of_distinguishing_test nextCut m correct next_update_separates

theorem current_label_not_enough : ¬ Residual.Decodes nextCut retainNow :=
  fun ok => existing_rule_requires_context retainNow ok pre_update_profiles_equal

end SourceReuse
#print axioms SourceReuse.current_label_not_enough
