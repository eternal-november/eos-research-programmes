import Mathlib
namespace EvidenceJoin
variable {H V I A : Type}

def mapped (p : H → V) (e : I → Set H) (v : V) :=
  ∀ i, ∃ h, p h = v ∧ h ∈ e i

def joined (p : H → V) (e : I → Set H) (v : V) :=
  ∃ h, p h = v ∧ ∀ i, h ∈ e i

theorem forgetJoin {p : H → V} {e : I → Set H} {v : V}
    (w : joined p e v) : mapped p e v := by
  rcases w with ⟨h, hv, hx⟩
  exact fun i => ⟨h, hv, hx i⟩

theorem projectedWitnessesNeedNotJoin :
    mapped (fun _ : Bool => ()) (fun i : Bool => ({i} : Set Bool)) () ∧
    ¬ joined (fun _ : Bool => ()) (fun i : Bool => ({i} : Set Bool)) () := by
  refine ⟨fun i => ⟨i, rfl, by simp⟩, ?_⟩
  rintro ⟨h, _, he⟩
  cases h
  · simpa using he true
  · simpa using he false

theorem exactDecoderOnFiber {v : H → V} {a : H → A} {d : V → A}
    (correct : ∀ h, d (v h) = a h) {x y : H}
    (same : v x = v y) : a x = a y := by
  calc
    a x = d (v x) := (correct x).symm
    _ = d (v y) := congrArg d same
    _ = a y := correct y

theorem completeSupport {W : Type} {S : Set W} {matchW : W → Set H} {E : I → Set H} :
    (∀ w ∈ S, (∃ h ∈ matchW w, ∀ i, h ∈ E i)) →
    (∀ w ∈ S, (∀ i, (E i ∩ matchW w).Nonempty)) := by
  intro all w hw i
  rcases all w hw with ⟨h, hx, he⟩
  exact ⟨h, he i, hx⟩

#print axioms forgetJoin
#print axioms projectedWitnessesNeedNotJoin
#print axioms exactDecoderOnFiber
#print axioms completeSupport
end EvidenceJoin
