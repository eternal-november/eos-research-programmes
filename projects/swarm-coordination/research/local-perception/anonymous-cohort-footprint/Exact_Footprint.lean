import Mathlib
namespace AnonymousTracks

def LocalAgreement {Id Track : Type*} (H : (Track → Id) → Prop) (D : Id → Prop) :=
  ∀ f g, H f → H g → ∀ t, D (f t) ↔ D (g t)

theorem exact_footprint {Id Track : Type*}
    (H : (Track → Id) → Prop) (D : Id → Prop)
    (f₀ : Track → Id) (h₀ : H f₀) :
    LocalAgreement H D ↔
      ∃ footprint : Track → Prop, ∀ f, H f → ∀ t, footprint t ↔ D (f t) := by
  constructor
  · intro h
    exact ⟨fun t => D (f₀ t), fun f hf t => h f₀ f h₀ hf t⟩
  · rintro ⟨S,hS⟩ f g hf hg t
    exact (hS f hf t).symm.trans (hS g hg t)

theorem restriction {Id Track : Type*}
    {H J : (Track → Id) → Prop} {D : Id → Prop}
    (h : LocalAgreement H D) (hsub : ∀ f, J f → H f) :
    LocalAgreement J D := by
  intro f g hf hg t
  exact h f g (hsub f hf) (hsub g hg) t

#print axioms exact_footprint
#print axioms restriction
end AnonymousTracks
