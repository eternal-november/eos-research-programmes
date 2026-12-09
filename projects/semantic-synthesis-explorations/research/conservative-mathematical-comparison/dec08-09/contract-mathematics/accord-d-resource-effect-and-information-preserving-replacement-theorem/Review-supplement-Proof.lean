import Mathlib
open Set
namespace AccordChoiceAudit
variable {Ω : Type*}
def LegalBinary (m : MeasurableSpace Ω) (D₀ D₁ : Set Ω) : Set (Set Ω) :=
  {B | @MeasurableSet Ω m B ∧ B⊆D₁ ∧ Bᶜ⊆D₀}
def Trace (m : MeasurableSpace Ω) (F : Set Ω) : Set (Set Ω) :=
  {U | ∃B : Set Ω,@MeasurableSet Ω m B ∧ U=B∩F}

theorem legal_binary_shape (D₀ D₁ B : Set Ω)
    (hc : D₀∪D₁=univ) :
    (B⊆D₁∧ Bᶜ⊆D₀) ↔
      ∃U : Set Ω, U⊆D₀∩D₁ ∧ B=D₀ᶜ∪U := by
  constructor
  · rintro ⟨h₁,h₀⟩
    refine ⟨B∩(D₀∩D₁),inter_subset_right,?_⟩
    ext x
    simp only [mem_union,mem_compl_iff,mem_inter_iff]
    constructor
    · intro hx
      by_cases hd : x∈D₀
      · exact Or.inr ⟨hx,hd,h₁ hx⟩
      · exact Or.inl hd
    · rintro (h|h)
      · by_contra hn
        exact h (h₀ hn)
      · exact h.1
  · rintro ⟨U,hu,rfl⟩
    constructor
    · rintro x (hx|hx)
      · have h : x∈D₀∪D₁ := by rw [hc]; trivial
        exact h.resolve_left hx
      · exact (hu hx).2
    · intro x hx
      by_contra hn
      exact hx (Or.inl hn)

theorem binary_trace_representation (m : MeasurableSpace Ω)
    (D₀ D₁ B : Set Ω) (hc : D₀∪D₁=univ)
    (h₀ : @MeasurableSet Ω m D₀) (h₁ : @MeasurableSet Ω m D₁) :
    B∈LegalBinary m D₀ D₁ ↔
      ∃U∈Trace m (D₀∩D₁), B=D₀ᶜ∪U := by
  letI := m
  constructor
  · rintro ⟨hB,hf₁,hf₀⟩
    refine ⟨B∩(D₀∩D₁),⟨B,hB,rfl⟩,?_⟩
    ext x
    simp only [mem_union,mem_inter_iff,mem_compl_iff]
    constructor
    · intro hx
      by_cases hd : x∈D₀
      · exact Or.inr ⟨hx,hd,hf₁ hx⟩
      · exact Or.inl hd
    · rintro (hx|hx)
      · by_contra hn
        exact hx (hf₀ hn)
      · exact hx.1
  · rintro ⟨U,⟨A,hA,rfl⟩,rfl⟩
    refine ⟨h₀.compl.union (hA.inter (h₀.inter h₁)),?_⟩
    exact (legal_binary_shape D₀ D₁ _ hc).mpr ⟨_,inter_subset_right,rfl⟩

theorem binary_trace_extensional (m m' : MeasurableSpace Ω)
    (D₀ D₁ : Set Ω) (hc : D₀∪D₁=univ)
    (h₀ : @MeasurableSet Ω m D₀) (h₁ : @MeasurableSet Ω m D₁)
    (h₀' : @MeasurableSet Ω m' D₀) (h₁' : @MeasurableSet Ω m' D₁) :
    LegalBinary m D₀ D₁=LegalBinary m' D₀ D₁ ↔
    Trace m (D₀∩D₁)=Trace m' (D₀∩D₁) := by
  constructor
  · intro h
    ext U
    constructor
    · intro hu
      have hb := (binary_trace_representation m D₀ D₁ (D₀ᶜ∪U) hc h₀ h₁).mpr ⟨U,hu,rfl⟩
      rw [h] at hb
      obtain ⟨V,hv,he⟩ := (binary_trace_representation m' D₀ D₁ _ hc h₀' h₁').mp hb
      have huF : U⊆D₀∩D₁ := by
        obtain ⟨A,_,rfl⟩ := hu
        exact inter_subset_right
      have hvF : V⊆D₀∩D₁ := by
        obtain ⟨A,_,rfl⟩ := hv
        exact inter_subset_right
      have hUV : U=V := by
        ext x
        constructor
        · intro hx
          have hd : x∈D₀ := (huF hx).1
          have hx' : x∈D₀ᶜ∪V := he ▸ Or.inr hx
          exact hx'.resolve_left (by simpa using hd)
        · intro hx
          have hd : x∈D₀ := (hvF hx).1
          have hx' : x∈D₀ᶜ∪U := he.symm ▸ Or.inr hx
          exact hx'.resolve_left (by simpa using hd)
      simpa only [hUV] using hv
    · intro hu
      have hb := (binary_trace_representation m' D₀ D₁ (D₀ᶜ∪U) hc h₀' h₁').mpr ⟨U,hu,rfl⟩
      rw [← h] at hb
      obtain ⟨V,hv,he⟩ := (binary_trace_representation m D₀ D₁ _ hc h₀ h₁).mp hb
      have huF : U⊆D₀∩D₁ := by
        obtain ⟨A,_,rfl⟩ := hu
        exact inter_subset_right
      have hvF : V⊆D₀∩D₁ := by
        obtain ⟨A,_,rfl⟩ := hv
        exact inter_subset_right
      have hUV : U=V := by
        ext x
        constructor
        · intro hx
          have hd : x∈D₀ := (huF hx).1
          have hx' : x∈D₀ᶜ∪V := he ▸ Or.inr hx
          exact hx'.resolve_left (by simpa using hd)
        · intro hx
          have hd : x∈D₀ := (hvF hx).1
          have hx' : x∈D₀ᶜ∪U := he.symm ▸ Or.inr hx
          exact hx'.resolve_left (by simpa using hd)
      simpa only [hUV] using hv
  · intro h
    ext B
    rw [binary_trace_representation m D₀ D₁ B hc h₀ h₁,
        binary_trace_representation m' D₀ D₁ B hc h₀' h₁',h]

end AccordChoiceAudit

namespace AccordChoiceAudit
open Set
variable {Ω I : Type*}
def ChoiceRules (m : MeasurableSpace Ω) (D : I→Set Ω) : Set (Ω→I) :=
  {f | (∀a, @MeasurableSet Ω m (f⁻¹' {a})) ∧ ∀x,x∈D (f x)}

theorem trace_measurable_subset (m m' : MeasurableSpace Ω) (F U : Set Ω)
    (hf : @MeasurableSet Ω m' F)
    (hu : @MeasurableSet Ω m U) (hs : U⊆F)
    (ht : Trace m F⊆Trace m' F) : @MeasurableSet Ω m' U := by
  letI := m'
  have hm : U∈Trace m F := ⟨U,hu,(inter_eq_left.mpr hs).symm⟩
  obtain ⟨A,hA,rfl⟩:=ht hm
  exact hA.inter hf

theorem legal_rule_trace_transfer (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m' (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D) (hb' : b∈ChoiceRules m' D)
    (ht : ∀a c, a≠c→Trace m (D a∩D c)⊆Trace m' (D a∩D c)) :
    ChoiceRules m D⊆ChoiceRules m' D := by
  letI := m'
  intro f hf
  refine ⟨?_,hf.2⟩
  have hd : ∀a c, a≠c→ @MeasurableSet Ω m' ((f⁻¹' {a})∩(b⁻¹' {c})) := by
    intro a c hn
    apply trace_measurable_subset m m' (D a∩D c) _ ((hD a).inter (hD c)) _
      _ (ht a c hn)
    · exact @MeasurableSet.inter Ω m _ _ (hf.1 a) (hb.1 c)
    · intro x hx
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff] at hx
      exact ⟨hx.1 ▸ hf.2 x,hx.2 ▸ hb.2 x⟩
  intro a
  have hsame : @MeasurableSet Ω m' ((f⁻¹' {a})∩(b⁻¹' {a})) := by
    have hEq : ((f⁻¹' {a})∩(b⁻¹' {a})) =
        (b⁻¹' {a}) \ ⋃ c : {c : I // c≠a}, ((f⁻¹' {c.val})∩(b⁻¹' {a})) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_diff,mem_iUnion]
      constructor
      · rintro ⟨hx,hy⟩
        refine ⟨hy,?_⟩
        rintro ⟨c,hc,_⟩
        exact c.property (hc.symm.trans hx)
      · rintro ⟨hy,hn⟩
        refine ⟨?_,hy⟩
        by_contra hx
        exact hn ⟨⟨f x,hx⟩,rfl,hy⟩
    rw [hEq]
    exact (hb'.1 a).diff (MeasurableSet.iUnion (fun c=>hd c.val a c.property))
  have hEq : f⁻¹' {a} = ⋃ c : I, (f⁻¹' {a})∩(b⁻¹' {c}) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff]
    constructor
    · intro hx
      exact ⟨b x,hx,rfl⟩
    · rintro ⟨_,hx,_⟩
      exact hx
  rw [hEq]
  apply MeasurableSet.iUnion
  intro c
  by_cases h : a=c
  · subst c; exact hsame
  · exact hd a c h

theorem choice_rule_switch (m : MeasurableSpace Ω) (D : I→Set Ω)
    (b : Ω→I) (hb : b∈ChoiceRules m D)
    (a c : I) (O U : Set Ω)
    (hO : @MeasurableSet Ω m O) (hU : @MeasurableSet Ω m U)
    (hsub : U⊆O) (hdom : O⊆D a∩D c) :
    ∃f∈ChoiceRules m D, (∀x∈U,f x=a) ∧
      (∀x∈O\U,f x=c) ∧ (∀x∉O,f x=b x) := by
  classical
  letI := m
  let f : Ω→I := fun x=>if x∈O then (if x∈U then a else c) else b x
  refine ⟨f,⟨?_,?_⟩,?_,?_,?_⟩
  · intro z
    have hEq : (f⁻¹' {z})=
        ({x | a=z}∩U) ∪ ({x | c=z}∩(O\U)) ∪ ((b⁻¹' {z})\O) := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,
        mem_setOf_eq,mem_diff,f]
      by_cases hx : x∈O <;> by_cases hy : x∈U
      · simp [hx,hy]
      · simp [hx,hy]
      · exact False.elim (hx (hsub hy))
      · simp [hx,hy]
    rw [hEq]
    have hconst : ∀z z' : I,@MeasurableSet Ω m {x | z=z'} := by
      intro v w
      by_cases h:v=w <;> simp [h]
    exact (((hconst a z).inter hU).union ((hconst c z).inter (hO.diff hU))).union
      ((hb.1 z).diff hO)
  · intro x
    by_cases hx:x∈O
    · by_cases hy:x∈U
      · simpa [f,hx,hy] using (hdom hx).1
      · simpa [f,hx,hy] using (hdom hx).2
    · simpa [f,hx] using hb.2 x
  · intro x hx
    simp [f,hx,hsub hx]
  · intro x hx
    simp [f,hx.1,hx.2]
  · intro x hx
    simp [f,hx]

theorem legal_rule_trace_necessity (m m' : MeasurableSpace Ω)
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D)
    (h : ChoiceRules m D⊆ChoiceRules m' D) :
    ∀a c, a≠c→Trace m (D a∩D c)⊆Trace m' (D a∩D c) := by
  intro a c hn U hu
  obtain ⟨B,hB,rfl⟩ := hu
  obtain ⟨f,hf,h1,h2,_⟩ := choice_rule_switch m D b hb a c (D a∩D c)
    (B∩(D a∩D c)) ((hD a).inter (hD c)) (hB.inter ((hD a).inter (hD c)))
    inter_subset_right (Subset.rfl)
  have hmeas := (h hf).1 a
  refine ⟨f⁻¹' {a},hmeas,?_⟩
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨h1 x ⟨hx,hy⟩,hy⟩
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hy⟩
    by_contra hnB
    have hfc := h2 x ⟨hy,fun hu=>hnB hu.1⟩
    exact hn (hx.symm.trans hfc)

theorem legal_rule_trace_iff (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D) (hb' : b∈ChoiceRules m' D) :
    ChoiceRules m D=ChoiceRules m' D ↔
    ∀a c,a≠c→Trace m (D a∩D c)=Trace m' (D a∩D c) := by
  constructor
  · intro h a c hn
    exact Subset.antisymm (legal_rule_trace_necessity m m' D hD b hb h.le a c hn)
      (legal_rule_trace_necessity m' m D hD' b hb' h.ge a c hn)
  · intro h
    exact Subset.antisymm
      (legal_rule_trace_transfer m m' D hD' b hb hb' (fun a c hn=>(h a c hn).le))
      (legal_rule_trace_transfer m' m D hD b hb' hb (fun a c hn=>(h a c hn).ge))

theorem common_legal_baseline (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (hc : ∀x,∃a,x∈D a) :
    ∃b : Ω→I,b∈ChoiceRules m D ∧ b∈ChoiceRules m' D := by
  classical
  obtain ⟨e,he⟩:=exists_injective_nat I
  have hmin : ∀x : Ω, ∃ a, x∈D a ∧ ∀c,x∈D c→e a≤e c := by
    intro x
    have hex : ∃n : ℕ,∃ a : I,x∈D a∧e a=n := by
      obtain ⟨a,ha⟩:=hc x
      exact ⟨e a,a,ha,rfl⟩
    obtain ⟨a,ha,heq⟩:=Nat.find_spec hex
    refine ⟨a,ha,fun c hcx=>?_⟩
    rw [heq]
    exact Nat.find_min' hex ⟨c,hcx,rfl⟩
  choose b hb using hmin
  have hEq : ∀a, b⁻¹' {a} = D a \ ⋃ c : {c : I // e c<e a},D c.val := by
    intro a
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_iUnion]
    constructor
    · intro h
      have hbx : x∈D a := h ▸ (hb x).1
      refine ⟨hbx,?_⟩
      rintro ⟨c,hcx⟩
      have hle := (hb x).2 c.val hcx
      rw [h] at hle
      exact (not_lt_of_ge hle) c.property
    · rintro ⟨ha,hn⟩
      have hle := (hb x).2 a ha
      by_contra hneq
      have hlt : e (b x)<e a := lt_of_le_of_ne hle (fun h=>hneq (he h))
      exact hn ⟨⟨b x,hlt⟩,(hb x).1⟩
  refine ⟨b,⟨fun a=>?_,fun x=>(hb x).1⟩,⟨fun a=>?_,fun x=>(hb x).1⟩⟩
  · letI := m
    rw [hEq]
    exact (hD a).diff (MeasurableSet.iUnion (fun c=>hD c.val))
  · letI := m'
    rw [hEq]
    exact (hD' a).diff (MeasurableSet.iUnion (fun c=>hD' c.val))

theorem legal_countable_choice_trace_iff (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (hc : ∀x,∃a,x∈D a) :
    ChoiceRules m D=ChoiceRules m' D ↔
    ∀a c,a≠c→Trace m (D a∩D c)=Trace m' (D a∩D c) := by
  obtain ⟨b,hb,hb'⟩:=common_legal_baseline m m' D hD hD' hc
  exact legal_rule_trace_iff m m' D hD hD' b hb hb'

end AccordChoiceAudit
