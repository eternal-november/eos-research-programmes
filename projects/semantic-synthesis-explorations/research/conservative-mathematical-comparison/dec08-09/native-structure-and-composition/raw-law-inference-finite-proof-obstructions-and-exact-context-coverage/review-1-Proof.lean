import Mathlib
namespace CommonLawAudit
universe u v w
variable {Law : Type u} {V : Type v} (D : Law → V → Type w)
abbrev Uniform := Σ l : Law, ∀ v : V, D l v
abbrev Tagged :=
  { p : Law × (∀ v : V, Σ l : Law, D l v) // ∀ v, (p.2 v).1 = p.1 }
def tag (p : Uniform D) : Tagged D :=
  ⟨(p.1,fun v => ⟨p.1,p.2 v⟩), fun _ => rfl⟩
def untag (p : Tagged D) : Uniform D :=
  ⟨p.1.1,fun v => cast (congrArg (fun l => D l v) (p.property v)) (p.1.2 v).2⟩
theorem tag_law (p : Uniform D) : (tag D p).1.1 = p.1 := by rfl
theorem untag_law (p : Tagged D) : (untag D p).1 = p.1.1 := by rfl
theorem untag_tag (p : Uniform D) : untag D (tag D p) = p := by
  cases p
  rfl
theorem tag_untag (p : Tagged D) : tag D (untag D p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext v
    have h := p.property v
    generalize hq : p.val.2 v = q at h ⊢
    obtain ⟨l,x⟩ := q
    simp [tag,untag] at h ⊢
    subst l
    exact ⟨rfl,(Sigma.ext_iff.mp hq).2⟩

def exactTagged : Uniform D ≃ Tagged D where
  toFun := tag D
  invFun := untag D
  left_inv := untag_tag D
  right_inv := tag_untag D

theorem tag_injective : Function.Injective (tag D) :=
  (exactTagged D).injective

theorem tag_surjective : Function.Surjective (tag D) :=
  (exactTagged D).surjective
end CommonLawAudit

namespace OptionalLawTransport

def targetSetoid (collapse : Bool) : Setoid Bool where
  r a b := collapse = true ∨ a = b
  iseqv :=
    ⟨fun _ => Or.inr rfl,
     fun h => h.elim Or.inl (fun e => Or.inr e.symm),
     fun h k => h.elim Or.inl (fun e => k.elim Or.inl (fun f => Or.inr (e.trans f)))⟩

def sourceRel (collapse : Bool) : Option Bool → Option Bool → Prop
  | none, none => True
  | some a, some b => (targetSetoid collapse).r a b
  | _, _ => False

def sourceSetoid (collapse : Bool) : Setoid (Option Bool) where
  r := sourceRel collapse
  iseqv := by
    constructor
    · intro a; cases a <;> simp [sourceRel,targetSetoid]
    · intro a b h
      cases a <;> cases b
      · trivial
      · exact h.elim
      · exact h.elim
      · exact (targetSetoid collapse).iseqv.symm h
    · intro a b c h₁ h₂
      cases a <;> cases b <;> cases c
      all_goals first | trivial | exact h₁.elim | exact h₂.elim | exact (targetSetoid collapse).iseqv.trans h₁ h₂

def mapChoice (collapse value : Bool) :
    Quotient (sourceSetoid collapse) → Quotient (targetSetoid collapse) :=
  Quotient.lift (fun t => Quotient.mk _ (t.getD value)) (by
    intro a b h
    apply Quotient.sound
    cases a <;> cases b
    · exact Or.inr rfl
    · exact h.elim
    · exact h.elim
    · exact h)

theorem on_constants (collapse value c : Bool) :
    mapChoice collapse value (Quotient.mk _ (some c)) = Quotient.mk _ c := by rfl

theorem on_generator (collapse value : Bool) :
    mapChoice collapse value (Quotient.mk _ none) = Quotient.mk _ value := by rfl

theorem pair_equality (collapse : Bool) :
    (Quotient.mk (targetSetoid collapse) false =
      Quotient.mk (targetSetoid collapse) true) ↔ collapse = true := by
  constructor
  · intro he
    have h := Quotient.exact he
    change collapse = true ∨ false = true at h
    exact h.elim id (fun e => Bool.noConfusion e)
  · intro h; exact Quotient.sound (Or.inl h)

theorem actual_map_equality (collapse : Bool) :
    mapChoice collapse false = mapChoice collapse true ↔ collapse = true := by
  constructor
  · intro h
    have e := congrFun h (Quotient.mk _ none)
    exact (pair_equality collapse).mp e
  · intro h; funext q
    induction q using Quotient.inductionOn with
    | _ t =>
      cases t
      · exact (pair_equality collapse).mpr h
      · rfl

theorem optional_law_forces_transport :
    mapChoice true false = mapChoice true true ∧ mapChoice false false ≠ mapChoice false true := by
  exact ⟨(actual_map_equality true).mpr rfl, fun h => Bool.noConfusion ((actual_map_equality false).mp h)⟩
end OptionalLawTransport
