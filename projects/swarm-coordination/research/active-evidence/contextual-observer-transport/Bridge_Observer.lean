import Mathlib

namespace BridgeObserver
abbrev Domain := Set ℚ

def joint (old current delta : Domain) : Set (ℚ × ℚ) :=
  {p | p.1 ∈ old ∧ p.2 ∈ current ∧ p.2-p.1 ∈ delta}

def active (old current delta : Domain) : Domain :=
  Prod.snd '' joint old current delta

def translate (d : ℚ) (old : Domain) : Domain := {x | x-d ∈ old}

theorem past_update (old current delta samples : Domain) :
    joint (old ∩ samples) current delta =
      joint old current delta ∩ {p : ℚ × ℚ | p.1 ∈ samples} := by
  ext p
  simp [joint,and_assoc,and_left_comm,and_comm]

theorem live_update (old current delta samples : Domain) :
    joint old (current ∩ samples) delta =
      joint old current delta ∩ {p : ℚ × ℚ | p.2 ∈ samples} := by
  ext p
  simp [joint,and_assoc,and_left_comm,and_comm]

theorem bridge_update (old current delta samples : Domain) :
    joint old current (delta ∩ samples) =
      joint old current delta ∩ {p : ℚ × ℚ | p.2-p.1 ∈ samples} := by
  ext p
  simp [joint,and_assoc]

theorem exact_bridge (old current : Domain) (d : ℚ) :
    active old current {d} = current ∩ translate d old := by
  ext x
  simp only [active, joint, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_singleton_iff,Set.mem_inter_iff,translate]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,hδ⟩,rfl⟩
    simp only at *
    have : b-d=a := by linarith
    exact ⟨hb, this ▸ ha⟩
  · rintro ⟨hcur,hold⟩
    refine ⟨(x-d,x),⟨hold,hcur,?_⟩,rfl⟩
    ring

theorem projected_update_with_exact_fixed_bridge (old current samples : Domain) (d : ℚ) :
    active (old ∩ samples) current {d} =
      active old current {d} ∩ translate d samples := by
  repeat rw [exact_bridge]
  ext x
  simp [translate,and_assoc]


-- Under the declared future vocabulary, hiding the old coordinate is
-- safe under active-only observations, but not under arbitrary old probes.
theorem active_only (old current delta samples : Domain) :
    active old (current ∩ samples) delta = active old current delta ∩ samples := by
  ext y
  simp only [active, joint, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨ho, ⟨hc, hs⟩, hd⟩, rfl⟩
    exact ⟨⟨p, ⟨ho,hc,hd⟩, rfl⟩, hs⟩
  · rintro ⟨⟨p, ⟨ho,hc,hd⟩, rfl⟩, hs⟩
    exact ⟨p, ⟨ho,⟨hc,hs⟩,hd⟩,rfl⟩

theorem singleton_old_reconstruct (x y : ℚ) (old current delta : Domain) :
    y ∈ active (old ∩ {x}) current delta ↔ (x,y) ∈ joint old current delta := by
  simp only [active, joint, Set.mem_image, Set.mem_inter_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨ho,hs⟩,hc,hd⟩,hy⟩
    dsimp at *
    subst a
    subst b
    exact ⟨ho,hc,hd⟩
  · rintro ⟨ho,hc,hd⟩
    exact ⟨(x,y),⟨⟨ho,rfl⟩,hc,hd⟩,rfl⟩

theorem all_old_tests_iff_joint (old₁ live₁ d₁ old₂ live₂ d₂ : Domain) :
    (∀ x, active (old₁ ∩ {x}) live₁ d₁ = active (old₂ ∩ {x}) live₂ d₂) ↔
    joint old₁ live₁ d₁ = joint old₂ live₂ d₂ := by
  constructor
  · intro h
    ext p
    obtain ⟨x,y⟩ := p
    rw [← singleton_old_reconstruct, ← singleton_old_reconstruct, h]
  · intro h x
    ext y
    rw [singleton_old_reconstruct, singleton_old_reconstruct, h]

def band (lo hi : ℚ) : Domain := {x | lo ≤ x ∧ x ≤ hi}

theorem sum_interval_projection
    (a b c e d f : ℚ) (hab : a ≤ b) (hdf : d ≤ f) :
    active (band a b) (band c e) (band d f) =
      band (max c (a+d)) (min e (b+f)) := by
  ext y
  simp only [active, joint, band, Set.mem_image, Set.mem_ofPred_eq, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨x,z⟩,⟨⟨ha,hb⟩,⟨hc,he⟩,⟨hd,hf⟩⟩,hy⟩
    dsimp at *
    subst z
    exact ⟨⟨hc,by linarith⟩,⟨he,by linarith⟩⟩
  · rintro ⟨⟨hc,hlo⟩,⟨he,hhi⟩⟩
    let x := max a (y-f)
    have hx : a ≤ x ∧ y-f ≤ x := ⟨le_max_left ..,le_max_right ..⟩
    have hx' : x ≤ b ∧ x ≤ y-d := by
      dsimp [x]
      constructor <;> apply max_le <;> linarith
    exact ⟨(x,y),⟨⟨hx.1,hx'.1⟩,⟨hc,he⟩,⟨by linarith [hx'.2],by linarith [hx.2]⟩⟩,rfl⟩
end BridgeObserver
