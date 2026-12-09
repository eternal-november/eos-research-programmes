import Mathlib
namespace QuotientFrames
variable {G Q : Type*} [Group G]

def coeff (b : Q → G) (f : Q → Q) (x : Q) : G := (b x)⁻¹ * b (f x)
def tracker (b : Q → G) (f : Q → Q) (p : G × Q) : G × Q :=
  (p.1 * coeff b f p.2, f p.2)

theorem frame_identity (b : Q → G) (x : Q) : coeff b id x = 1 := by
  simp [coeff]

theorem frame_cocycle (b : Q → G) (f g : Q → Q) (x : Q) :
    coeff b (g ∘ f) x = coeff b f x * coeff b g (f x) := by
  simp [coeff,Function.comp_apply,mul_assoc]

theorem tracker_descends (b : Q → G) (f : Q → Q) (p : G × Q) :
    (tracker b f p).2 = f p.2 := rfl

theorem tracker_equivariant (b : Q → G) (f : Q → Q) (k : G) (p : G × Q) :
    tracker b f (k*p.1,p.2) =
      (k*(tracker b f p).1,(tracker b f p).2) := by
  simp [tracker,mul_assoc]

theorem tracker_identity (b : Q → G) : tracker b id = id := by
  funext p
  simp [tracker,frame_identity]

theorem tracker_composition (b : Q → G) (f g : Q → Q) :
    tracker b (g ∘ f) = tracker b g ∘ tracker b f := by
  funext p
  simp [tracker,frame_cocycle,Function.comp_apply,mul_assoc]

theorem cocycle_coboundary (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) (f : Q → Q) (x : Q) :
    a f x = (a (fun _ => x) q0)⁻¹ * a (fun _ => f x) q0 := by
  have h := ha (fun _ => x) f q0
  change a (fun _ => f x) q0 = a (fun _ => x) q0 * a f x at h
  rw [h,←mul_assoc,inv_mul_cancel,one_mul]

theorem constant_base_normalized (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) : a (fun _ => q0) q0 = 1 := by
  have h := ha (fun _ => q0) (fun _ => q0) q0
  change a (fun _ => q0) q0 = a (fun _ => q0) q0 * a (fun _ => q0) q0 at h
  apply mul_left_cancel (a := a (fun _ => q0) q0)
  simpa using h.symm

theorem normalized_frame_unique (b c : Q → G) (q0 : Q)
    (hb : b q0 = 1) (hc : c q0 = 1)
    (he : ∀ f x, coeff b f x = coeff c f x) : b = c := by
  funext x
  have h := he (fun _ => x) q0
  simpa [coeff,hb,hc] using h

theorem common_left_frame_change (b : Q → G) (k : G) (f : Q → Q) (x : Q) :
    coeff (fun x => k * b x) f x = coeff b f x := by
  simp [coeff,mul_assoc]
end QuotientFrames
