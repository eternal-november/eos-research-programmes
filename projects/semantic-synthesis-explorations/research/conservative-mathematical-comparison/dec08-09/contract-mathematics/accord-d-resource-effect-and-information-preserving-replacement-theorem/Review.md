# Independent written audit and extra information theorem

Reviewed all four TeX source fragments of Accord resource/effect and information, pure abstract mathematics. Independent proof-line audit:

- The elementary section/domain test construction is closed under all finite Boolean operations, and inverse section tests at a finite next stage. In the all-actual-section scope, sequential argument substitution proves strong partial congruence. The opposite direction is saturation of every generated test; the largest kernel follows. The relational shared-identity exception is correctly explicit. Directed positive simulation preserves admission and positive outcomes, not ties.

- Strong partial associativity establishes the exact frame-profile update (3). Restricting frames matters. Release of a cancellatively added frame is defined on its actual image, so saturation of that image and output reflection are independent. The truncated 0..5 example indeed has classes {0},{1},{2},{3},{4,5}, with saturated image of adding 2 but distinct released classes. Resource equality is independent of noncommuting effect tags.

- Visible-facet sufficiency follows from equal visible slacks and already satisfied invisible facets. Necessity uses relative interior of the chosen facet, paired equal-L interior points with distinct slack, and a small literal V-shift between slacks. Both points remain inside all other facets for small displacement. Thus the rank lower bound is genuinely global linear, does not contradict two-endpoint nonlinear summaries, and local V profiles fail in the shared-slack example even for two successive shifts. Reversing order of partial displacement is properly checked at both prefixes, with effect words separately compared.

- For monotone direct-image-intertwined operators, least fixed-point preservation follows by arbitrary unions and transfinite iteration. Nested meets of images are exact with finite fibres by finite intersection property; the infinite-fibre actual shift furnishes a counterexample to unrestricted greatest-fixed-point preservation. This is not inferred merely from a finite term quotient.

- Measured section closure and canonical evaluation quotient pullback sigma-field identity hold; it neither assumes a standard Borel quotient nor a measurable representative. The information proof (9) is exact for unrestricted binary information probes. A wording patch was requested and accepted to distinguish that from restricted feasible choices. The latter need only enough information on actual alternative regions (sharper theorem below). Kernel event evaluations factor uniquely by literal surjectivity, so no selected native law or independence is inferred.

- Conditional marginal sufficiency follows from admissible local opposite four-corner moves on positive support. All zero mixed differences imply additive form; Boolean additivity forces unary dependence because one nonzero row difference fixes both rows at opposite constants. General law moment span sufficiency is exact against all full-support feasible signed directions, not restricted couplings. For threshold scores N+1 is sum-law dimension and their intersection with additive marginals is exactly two-dimensional by unit mixed difference at every base sum 0..N-2. Thus N-1 additional linear statistics are truly necessary/sufficient for that query grade, not all changed-context tests. The finite counterexamples preserve actual choice restrictions; different dependence can flip value/optimizer.

- Strategic connector holds by a bijection of actual feasible choice profiles, preserving literal equality of nondeviating owners' choices, and exact scores. This is a transport argument, not a common-planner rationalization; the companion strategic manuscript addresses those stronger conditions separately. No material mathematical correction found aside from the (9) wording pin. All stronger scope qualifications and unresolved obligations maintained.

# Sharper theorem: exact feasible-choice information, rather than full sigma-field equality

Let Ω be a set. Let G,H be information sigma fields on Ω, and A a countable discrete choice carrier. For each a∈A let D_a⊂Ω be its actual pointwise legal domain. Assume D_a belongs to both G and H and that the domains cover Ω. A legal rule f:Ω→A obeys x∈D_{f(x)}; for measurability it suffices that each singleton inverse image belongs to the named field. Define F=∪_{a≠b}(D_a∩D_b), precisely the set with at least two actual options. Then:

(i) all actual G-measurable legal rules are H-measurable iff G|_{D_a∩D_b}⊂H|_{D_a∩D_b} for every distinct a,b;

(ii) actual legal rule classes agree iff their information trace sigma fields agree on F, equivalently on every D_a∩D_b. No full information equality on forced-choice regions is necessary.

Proof. Choose an injection e:A→N. The least-e legal option b(x) exists, and each of its singleton fibres equals D_a minus the countable union of all D_c with e(c)<e(a); these are measurable in both fields. Thus b is a common actual baseline. For necessity, fix distinct a,c and O=D_a∩D_c. Any G-trace event U⊂O is G-measurable (as O is common measurable). Define a legal rule identically a on U, c on O\U, and the actual b outside O. Its singleton fibres are G-measurable. If G-rules transport to H, U=O∩f^{-1}{a} is H-measurable, proving trace inclusion. For sufficiency, take legal G-measurable f. For distinct a,c, the cell f^{-1}{a}∩b^{-1}{c} lies inside O and is G-measurable; trace inclusion and H-measurability of O show it H-measurable. For equal a=c, the cell is b^{-1}{a} minus all distinct-choice cells in that baseline fibre, a countable H-measurable difference. Each f^{-1}{a} is the countable union of these cells. Thus f is H-measurable. Bidirectional inclusion yields (ii). Trace equality on every pair overlap is equivalent to trace equality on F: take countable union of intersections with pair overlaps (each is common measurable), and conversely restrict traces from F. This proves the theorem without measurable selection of arbitrary quotient representatives.

For binary options, F=D_0∩D_1 and the actual legal measurable 1_B profiles have exactly B=D_0^c∪U with U in the trace σ-field on F; this is a literal bijection, not only equality of optimal values. No support-separating probe exists in the forced regions even when G,H differ there.

A canonical minimal information field among subfields of G that keep all D_a measurable and preserve every G-legal rule is σ({D_a:a∈A}∪{B∩F:B∈G}). It is a subfield of G, has the same trace on F, and is contained in every such sufficient subfield by necessity and the common domain assumption. Thus the material choice-sensitive information may have a canonical proper reduction, not just an unrelated choice encoding. For a surjective native comparison q, take H as the pullback of the target information field, with literal legal domains certified as measurable in both. Exact preservation of legal *rule* classes now replaces the stronger unrestricted-probe equality (9). Where the resource/effect evaluation and actual outcome law also transport, the strategic proof preserving actual deviations applies to the complete legal rule menus. This does not imply a planner objective or erase the law families.

If some D_a fails common measurability, the fallback and trace-to-full-set implications need not hold. For uncountably many alternatives, neither the least-e selector nor countable decomposition is automatic. The theorem concerns countably many abstract mathematical alternatives and actual pointwise/legal rule measurability, not operational control. It complements Doob–Dynkin and Blackwell value-comparison baselines because it is equality of restricted actual rules with an explicit domain-sensitive trace classification. No novelty claim about the basic measurable-piecewise proof alone.

The following ten strict Lean declarations check the binary representation, exact trace equivalence and complete countable-action overlap iff including actual common baseline existence. The union-of-overlaps and canonical least field conclusions are written set/sigma algebra arguments. Strict request [historical check receipt omitted], uncached no errors, warnings or failed declarations, strict axioms/sorries disabled.

# Supplemental proof source

```lean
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

```

# Supplemental exact skeleton

```lean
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
      ∃U : Set Ω, U⊆D₀∩D₁ ∧ B=D₀ᶜ∪U := sorry
theorem binary_trace_representation (m : MeasurableSpace Ω)
    (D₀ D₁ B : Set Ω) (hc : D₀∪D₁=univ)
    (h₀ : @MeasurableSet Ω m D₀) (h₁ : @MeasurableSet Ω m D₁) :
    B∈LegalBinary m D₀ D₁ ↔
      ∃U∈Trace m (D₀∩D₁), B=D₀ᶜ∪U := sorry
theorem binary_trace_extensional (m m' : MeasurableSpace Ω)
    (D₀ D₁ : Set Ω) (hc : D₀∪D₁=univ)
    (h₀ : @MeasurableSet Ω m D₀) (h₁ : @MeasurableSet Ω m D₁)
    (h₀' : @MeasurableSet Ω m' D₀) (h₁' : @MeasurableSet Ω m' D₁) :
    LegalBinary m D₀ D₁=LegalBinary m' D₀ D₁ ↔
    Trace m (D₀∩D₁)=Trace m' (D₀∩D₁) := sorry

end AccordChoiceAudit

namespace AccordChoiceAudit
open Set
variable {Ω I : Type*}
def ChoiceRules (m : MeasurableSpace Ω) (D : I→Set Ω) : Set (Ω→I) :=
  {f | (∀a, @MeasurableSet Ω m (f⁻¹' {a})) ∧ ∀x,x∈D (f x)}

theorem trace_measurable_subset (m m' : MeasurableSpace Ω) (F U : Set Ω)
    (hf : @MeasurableSet Ω m' F)
    (hu : @MeasurableSet Ω m U) (hs : U⊆F)
    (ht : Trace m F⊆Trace m' F) : @MeasurableSet Ω m' U := sorry
theorem legal_rule_trace_transfer (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m' (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D) (hb' : b∈ChoiceRules m' D)
    (ht : ∀a c, a≠c→Trace m (D a∩D c)⊆Trace m' (D a∩D c)) :
    ChoiceRules m D⊆ChoiceRules m' D := sorry
theorem choice_rule_switch (m : MeasurableSpace Ω) (D : I→Set Ω)
    (b : Ω→I) (hb : b∈ChoiceRules m D)
    (a c : I) (O U : Set Ω)
    (hO : @MeasurableSet Ω m O) (hU : @MeasurableSet Ω m U)
    (hsub : U⊆O) (hdom : O⊆D a∩D c) :
    ∃f∈ChoiceRules m D, (∀x∈U,f x=a) ∧
      (∀x∈O\U,f x=c) ∧ (∀x∉O,f x=b x) := sorry
theorem legal_rule_trace_necessity (m m' : MeasurableSpace Ω)
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D)
    (h : ChoiceRules m D⊆ChoiceRules m' D) :
    ∀a c, a≠c→Trace m (D a∩D c)⊆Trace m' (D a∩D c) := sorry
theorem legal_rule_trace_iff (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (b : Ω→I) (hb : b∈ChoiceRules m D) (hb' : b∈ChoiceRules m' D) :
    ChoiceRules m D=ChoiceRules m' D ↔
    ∀a c,a≠c→Trace m (D a∩D c)=Trace m' (D a∩D c) := sorry
theorem common_legal_baseline (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (hc : ∀x,∃a,x∈D a) :
    ∃b : Ω→I,b∈ChoiceRules m D ∧ b∈ChoiceRules m' D := sorry
theorem legal_countable_choice_trace_iff (m m' : MeasurableSpace Ω) [Countable I]
    (D : I→Set Ω) (hD : ∀a,@MeasurableSet Ω m (D a))
    (hD' : ∀a,@MeasurableSet Ω m' (D a))
    (hc : ∀x,∃a,x∈D a) :
    ChoiceRules m D=ChoiceRules m' D ↔
    ∀a c,a≠c→Trace m (D a∩D c)=Trace m' (D a∩D c) := sorry

end AccordChoiceAudit

```

# Completed reciprocal formal review

Resource/effect formal artifact sequence 6: all 66 theorem declarations replayed independently from the six complete proof and six exact skeleton groups, joined by two LF. Uncached strict AXLE lean-4.28.0 request [historical check receipt omitted] success, zero warnings/errors/failed declarations, no permitted sorries, no statement axioms, no bv_decide axioms, imports exact, no definitional-equality relaxation. Includes actual visible-facet iff, finite-fibre universal greatest-fixed-point iff, measurable operation/choice/kernel/integral transport, Boolean compatibility and aggregate affine lemma. Full manuscript's higher-dimensional threshold rank, general recursive iteration and prior comparisons retain the scope of the written proof; strict formal proof applies to the actual declared Lean statements. The resource manuscript sequence 4 wording patch to (9) was read back and confirmed: binary information probes are unrestricted, both values permitted, before pointwise feasible restriction. No outstanding material correction.
