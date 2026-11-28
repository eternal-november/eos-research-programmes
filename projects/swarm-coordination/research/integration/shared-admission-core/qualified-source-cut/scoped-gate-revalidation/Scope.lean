import Mathlib
namespace Scope
structure Port where
  era : Nat
  start : Nat
  span : Nat

structure Mark where
  era : Nat
  start : Nat
  span : Nat
  clear : Bool

def qualifies (p : Port) (m : Mark) : Prop :=
  p.era = m.era ∧ p.start = m.start ∧ p.span = m.span ∧ m.clear = true

def canApply (p : Port) (m : Mark) (holder caller : Nat) : Prop :=
  qualifies p m ∧ holder = caller

theorem source_change_invalidates (p q : Port) (m : Mark)
    (h : qualifies p m) (different : p.era ≠ q.era) :
    ¬ qualifies q m := by
  intro hq
  exact different (h.1.trans hq.1.symm)

theorem transported_source_is_not_authority (p : Port) (m : Mark) (h : qualifies p m)
    (holder old : Nat) (neq : holder ≠ old) :
    canApply p m holder holder ∧ ¬ canApply p m holder old := by
  exact ⟨⟨h,rfl⟩,fun k => neq k.2⟩

theorem unchanged_local_port (p q : Port) (m : Mark) (u v : Nat)
    (same : p=q) (hold : u=v) :
    (∀ caller, canApply p m u caller ↔ canApply q m v caller) := by
  subst q
  subst v
  simp
end Scope
