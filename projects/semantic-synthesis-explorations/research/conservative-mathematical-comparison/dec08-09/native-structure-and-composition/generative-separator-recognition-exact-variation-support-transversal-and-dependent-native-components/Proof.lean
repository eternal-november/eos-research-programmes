import Mathlib
namespace BoundaryGeneration
open Set
variable {I : Type*} {X : I → Type*}
abbrev Rec (X : I → Type*) := (i : I) → X i
def Agree (B : Set I) (a b : Rec X) := ∀ i ∈ B, a i = b i
def Fibre (D : Set (Rec X)) (B : Set I) (v : Rec X) :=
  {x ∈ D | Agree B x v}
def Vary (K : Set (Rec X)) : Set I := {i | ∃ a ∈ K, ∃ b ∈ K, a i ≠ b i}
def Hits (B : Set I) (A : Set I) := ∃ i ∈ B, i ∈ A
theorem agree_of_not_hit {B : Set I} {K : Set (Rec X)}
    (h : ¬ Hits B (Vary K)) :
    ∀ a ∈ K, ∀ b ∈ K, Agree B a b := by
  intro a ha b hb i hi
  by_contra hn
  exact h ⟨i,hi,a,ha,b,hb,hn⟩
theorem hit_excludes_fibre {D K : Set (Rec X)} {B : Set I} {v : Rec X}
    (hh : Hits B (Vary K)) : ¬ K ⊆ Fibre D B v := by
  rintro hsub
  obtain ⟨i,hi,a,ha,b,hb,hn⟩ := hh
  apply hn
  exact ((hsub ha).2 i hi).trans ((hsub hb).2 i hi).symm
theorem fibre_or_hit {D K : Set (Rec X)} {B : Set I}
    (hs : K ⊆ D) (hn : K.Nonempty) :
    (∃ v ∈ D, K ⊆ Fibre D B v) ↔ ¬ Hits B (Vary K) := by
  constructor
  · rintro ⟨v,_,h⟩ hh
    exact hit_excludes_fibre hh h
  · intro h
    obtain ⟨v,hv⟩ := hn
    exact ⟨v,hs hv,fun a ha => ⟨hs ha,agree_of_not_hit h a ha v hv⟩⟩
theorem all_fibres_avoid_iff_transversal (D : Set (Rec X)) (B : Set I)
    (bad : Set (Set (Rec X))) (hs : ∀ K ∈ bad, K ⊆ D)
    (hn : ∀ K ∈ bad, K.Nonempty) :
    (∀ v ∈ D, ∀ K ∈ bad, ¬ K ⊆ Fibre D B v) ↔
      ∀ K ∈ bad, Hits B (Vary K) := by
  classical
  constructor
  · intro h K hK
    by_contra hh
    obtain ⟨v,hv,hsub⟩ := (fibre_or_hit (hs K hK) (hn K hK)).mpr hh
    exact h v hv K hK hsub
  · intro h v hv K hK
    exact hit_excludes_fibre (h K hK)
noncomputable def Mix (S : Set I) (a b : Rec X) : Rec X := by
  classical
  exact fun i => if i ∈ S then a i else b i
theorem mix_erase_boundary (S B : Set I) (a b : Rec X)
    (h : Agree B a b) : Mix (S \ B) a b = Mix S a b := by
  classical
  funext i
  by_cases hb : i ∈ B
  · by_cases hs : i ∈ S
    · simp [Mix,hb,hs,h i hb]
    · simp [Mix,hb,hs]
  · by_cases hs : i ∈ S <;> simp [Mix,hb,hs]
theorem mix_agrees_boundary (S B : Set I) (a b v : Rec X)
    (ha : Agree B a v) (hb : Agree B b v) : Agree B (Mix S a b) v := by
  classical
  intro i hi
  by_cases hs : i ∈ S
  · simp [Mix,hs,ha i hi]
  · simp [Mix,hs,hb i hi]
theorem agree_erase_boundary (S B : Set I) (a b : Rec X)
    (h : Agree B a b) : Agree (S \ B) a b ↔ Agree S a b := by
  constructor
  · intro ha i hi
    by_cases hb : i ∈ B
    · exact h i hb
    · exact ha i ⟨hi,hb⟩
  · intro ha i hi
    exact ha i hi.1
theorem agree_compl_erase_boundary (S B : Set I) (a b : Rec X)
    (h : Agree B a b) : Agree (S \ B)ᶜ a b ↔ Agree Sᶜ a b := by
  constructor
  · intro ha i hi
    exact ha i (fun hsb => hi hsb.1)
  · intro ha i hi
    by_cases hb : i ∈ B
    · exact h i hb
    · have hs : i ∉ S := fun hs => hi ⟨hs,hb⟩
      exact ha i hs
end BoundaryGeneration
