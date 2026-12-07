import Mathlib
set_option autoImplicit false
namespace O8RelaxedEvidence
section Cost
def Budget (S : Set ℝ) (d : ℝ) : Prop := ∃ s∈S, s≤d
structure InfRec (S : Set ℝ) (a : ℝ) : Prop where
  lower : ∀ s∈S, a≤s
  near : ∀ e>0, ∃ s∈S, s<a+e
def Surcharge (A E : Set ℝ) (r : ℝ) : Prop :=
  ∀ d, Budget A d → Budget E (d+r)
theorem budget_mono (S : Set ℝ) {a b : ℝ} (h : a≤b) :
    Budget S a → Budget S b := by
  rintro ⟨s,hs,hsa⟩
  exact ⟨s,hs,hsa.trans h⟩
theorem own_budget (S : Set ℝ) {s : ℝ} (h : s∈S) : Budget S s :=
  ⟨s,h,le_rfl⟩
theorem inf_nonempty {S : Set ℝ} {a : ℝ} (h : InfRec S a) : S.Nonempty := by
  obtain ⟨s,hs,_⟩ := h.near 1 (by norm_num)
  exact ⟨s,hs⟩
theorem inf_le_budget {S : Set ℝ} {a d : ℝ} (h : InfRec S a)
    (hb : Budget S d) : a≤d := by
  obtain ⟨s,hs,hle⟩ := hb
  exact (h.lower s hs).trans hle
theorem strict_above_inf_budget {S : Set ℝ} {a d : ℝ} (h : InfRec S a)
    (hd : a<d) : Budget S d := by
  obtain ⟨s,hs,hlt⟩ := h.near (d-a) (sub_pos.mpr hd)
  exact ⟨s,hs,by linarith⟩
theorem endpoint_budget_iff {S : Set ℝ} {a : ℝ} (h : InfRec S a) :
    Budget S a ↔ a∈S := by
  constructor
  · rintro ⟨s,hs,hle⟩
    have he : s=a := le_antisymm hle (h.lower s hs)
    simpa [he] using hs
  · exact own_budget S
theorem inf_unique {S : Set ℝ} {a b : ℝ} (ha : InfRec S a) (hb : InfRec S b) : a=b := by
  apply le_antisymm
  · by_contra hn
    obtain ⟨s,hs,hh⟩ := hb.near ((a-b)/2) (by linarith)
    have := ha.lower s hs
    linarith
  · by_contra hn
    obtain ⟨s,hs,hh⟩ := ha.near ((b-a)/2) (by linarith)
    have := hb.lower s hs
    linarith
theorem surcharge_necessity {A E : Set ℝ} {a e r : ℝ}
    (ha : InfRec A a) (he : InfRec E e) (h : Surcharge A E r) :
    e≤a+r := by
  by_contra hn
  obtain ⟨s,hs,hnear⟩ := ha.near ((e-a-r)/2) (by linarith)
  have hh := inf_le_budget he (h s (own_budget A hs))
  linarith
theorem surcharge_endpoint_necessity {A E : Set ℝ} {a e r : ℝ}
    (he : InfRec E e) (h : Surcharge A E r) (hh : e=a+r) (hA : a∈A) :
    e∈E := by
  apply (endpoint_budget_iff he).mp
  rw [hh]
  exact h a (own_budget A hA)
theorem surcharge_exact {A E : Set ℝ} {a e r : ℝ}
    (ha : InfRec A a) (he : InfRec E e) :
    Surcharge A E r ↔ e≤a+r ∧ (e=a+r → a∈A → e∈E) := by
  constructor
  · intro h
    exact ⟨surcharge_necessity ha he h,surcharge_endpoint_necessity he h⟩
  · rintro ⟨hgap,hend⟩ d hd
    have hlow := inf_le_budget ha hd
    have hle : e≤d+r := by linarith
    rcases lt_or_eq_of_le hle with hl | heq
    · exact strict_above_inf_budget he hl
    · have hd_eq : d=a := by linarith
      have hh : e=a+r := by linarith
      have hmem : a∈A := (endpoint_budget_iff ha).mp (hd_eq ▸ hd)
      rw [←heq]
      exact own_budget E (hend hh hmem)
theorem surcharge_above_gap {A E : Set ℝ} {a e r : ℝ}
    (ha : InfRec A a) (he : InfRec E e) (h : e-a<r) :
    Surcharge A E r :=
  (surcharge_exact ha he).mpr ⟨by linarith,fun h' => (by linarith : False).elim⟩
theorem surcharge_below_gap {A E : Set ℝ} {a e r : ℝ}
    (ha : InfRec A a) (he : InfRec E e) (h : r<e-a) :
    ¬Surcharge A E r := by
  intro hs
  have := surcharge_necessity ha he hs
  linarith
theorem endpoint_surcharge_iff {A E : Set ℝ} {a e : ℝ}
    (ha : InfRec A a) (he : InfRec E e) :
    Surcharge A E (e-a) ↔ (a∈A → e∈E) := by
  rw [surcharge_exact ha he]
  have heq : e=a+(e-a) := by ring
  constructor
  · intro h
    exact h.2 heq
  · intro h
    exact ⟨by linarith,fun _ => h⟩
theorem endpoint_failure {A E : Set ℝ} {a e : ℝ}
    (ha : InfRec A a) (he : InfRec E e) (hA : a∈A) (hE : e∉E) :
    ¬ Surcharge A E (e-a) := by
  intro h
  exact hE ((endpoint_surcharge_iff ha he).mp h hA)
theorem surcharge_increases {A E : Set ℝ} {r s : ℝ}
    (h : Surcharge A E r) (hle : r≤s) : Surcharge A E s := by
  intro d hd
  exact budget_mono E (by linarith) (h d hd)
theorem surcharge_composes {A E K : Set ℝ} {r s : ℝ}
    (h : Surcharge A E r) (k : Surcharge E K s) :
    Surcharge A K (r+s) := by
  intro d hd
  simpa only [add_assoc] using k (d+r) (h d hd)
theorem surcharge_inclusion {A E : Set ℝ} (h : A⊆E) : Surcharge A E 0 := by
  intro d hd
  obtain ⟨s,hs,hle⟩ := hd
  exact ⟨s,h hs,by simpa using hle⟩
def Shift (S : Set ℝ) (k : ℝ) : Set ℝ := {z | ∃ s∈S,z=k+s}
theorem shift_budget (S : Set ℝ) (k d : ℝ) :
    Budget (Shift S k) (k+d) ↔ Budget S d := by
  constructor
  · rintro ⟨z,⟨s,hs,rfl⟩,hh⟩
    exact ⟨s,hs,by linarith⟩
  · rintro ⟨s,hs,hle⟩
    exact ⟨k+s,⟨s,hs,rfl⟩,by linarith⟩
theorem shift_inf {S : Set ℝ} {a : ℝ} (k : ℝ) (h : InfRec S a) :
    InfRec (Shift S k) (k+a) := by
  constructor
  · rintro z ⟨s,hs,rfl⟩
    have := h.lower s hs
    linarith
  · intro e he
    obtain ⟨s,hs,hlt⟩ := h.near e he
    exact ⟨k+s,⟨s,hs,rfl⟩,by linarith⟩
theorem shift_surcharge_iff (A E : Set ℝ) (k r : ℝ) :
    Surcharge (Shift A k) (Shift E k) r ↔ Surcharge A E r := by
  constructor
  · intro h d hd
    apply (shift_budget E k (d+r)).mp
    rw [←add_assoc]
    exact h (k+d) ((shift_budget A k d).mpr hd)
  · intro h d hd
    have hd' : d=k+(d-k) := by ring
    rw [hd'] at hd ⊢
    rw [add_assoc]
    exact (shift_budget E k (d-k+r)).mpr
      (h (d-k) ((shift_budget A k (d-k)).mp hd))
variable {I : Type*} (A E : I → Set ℝ) (a e : I → ℝ)
theorem family_surcharge_iff (r : ℝ)
    (ha : ∀ i, InfRec (A i) (a i)) (he : ∀ i, InfRec (E i) (e i)) :
    (∀ i, Surcharge (A i) (E i) r) ↔
      (∀ i, e i-a i≤r) ∧
      (∀ i, e i-a i=r → a i∈A i → e i∈E i) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      have := surcharge_necessity (ha i) (he i) (h i)
      linarith
    · intro i hh hm
      exact surcharge_endpoint_necessity (he i) (h i) (by linarith) hm
  · intro h i
    apply (surcharge_exact (ha i) (he i)).mpr
    refine ⟨?_,?_⟩
    · have := h.1 i; linarith
    · intro heq hm
      exact h.2 i (by linarith) hm
end Cost

section SemanticSaturation
variable {B M P : Type*}
def RelaxedLabel (R : B → B → Prop) (S : Set B) : Set B :=
  {b | ∃ a∈S, R a b}
def ExactMatch (S T : Set B) : Prop := ∃ b, b∈S ∧ b∈T
def LooseMatch (R : B → B → Prop) (S T : Set B) : Prop :=
  ∃ a∈S, ∃ b∈T, R a b
def Saturated (R : B → B → Prop) (S : Set B) : Prop :=
  ∀ a∈S, ∀ b, R a b → b∈S
theorem relaxed_contains (R : B → B → Prop) (hrefl : Reflexive R) (S : Set B) :
    S⊆RelaxedLabel R S := fun a ha => ⟨a,ha,hrefl a⟩
theorem saturation_iff (R : B → B → Prop) (S : Set B) :
    Saturated R S ↔ RelaxedLabel R S ⊆ S := by
  constructor
  · rintro h b ⟨a,ha,hr⟩
    exact h a ha b hr
  · intro h a ha b hr
    exact h ⟨a,ha,hr⟩
theorem saturated_eq_relaxed (R : B → B → Prop) (hrefl : Reflexive R) (S : Set B) :
    Saturated R S ↔ RelaxedLabel R S = S := by
  rw [saturation_iff]
  constructor
  · intro h
    exact Set.Subset.antisymm h (relaxed_contains R hrefl S)
  · intro he x hx
    simpa [he] using hx
theorem loose_match_eq_relaxed (R : B → B → Prop) (S T : Set B) :
    LooseMatch R S T ↔ ExactMatch (RelaxedLabel R S) T := by
  constructor
  · rintro ⟨a,ha,b,hb,hr⟩
    exact ⟨b,⟨a,ha,hr⟩,hb⟩
  · rintro ⟨b,⟨a,ha,hr⟩,hb⟩
    exact ⟨a,ha,b,hb,hr⟩
theorem exact_to_loose (R : B → B → Prop) (hrefl : Reflexive R) (S T : Set B)
    (h : ExactMatch S T) : LooseMatch R S T := by
  obtain ⟨b,hb,ht⟩ := h
  exact ⟨b,hb,b,ht,hrefl b⟩
theorem universal_exact_match_iff (R : B → B → Prop) (S : Set B) :
    (∀ T, LooseMatch R S T → ExactMatch S T) ↔ Saturated R S := by
  constructor
  · intro h a ha b hr
    obtain ⟨z,hz,hs⟩ := h {b} ⟨a,ha,b,rfl,hr⟩
    have he : z=b := hs
    simpa [he] using hz
  · rintro h T ⟨a,ha,b,hb,hr⟩
    exact ⟨b,h a ha b hr,hb⟩
theorem missing_label_obstruction (R : B → B → Prop) (S : Set B)
    {a b : B} (ha : a∈S) (hr : R a b) (hb : b∉S) :
    LooseMatch R S {b} ∧ ¬ExactMatch S {b} := by
  refine ⟨⟨a,ha,b,rfl,hr⟩,?_⟩
  rintro ⟨z,hz,hb'⟩
  have he : z=b := hb'
  exact hb (he ▸ hz)
def QuotientSat (q : B → P) (S : Set B) : Prop :=
    ∀ a∈S, ∀ b, q a=q b → b∈S
theorem quotient_relax_image (q : B → P) (S : Set B) :
    RelaxedLabel (fun a b => q a=q b) S = q ⁻¹' (q '' S) := by
  ext b
  rfl
theorem quotient_sat_iff (q : B → P) (S : Set B) :
    QuotientSat q S ↔ q ⁻¹' (q '' S) = S := by
  rw [←quotient_relax_image]
  exact saturated_eq_relaxed (fun a b => q a=q b) (fun _ => rfl) S
def MarkedRelax (R : B → B → Prop) (K : M → Set B) (m : M) : Set B :=
    RelaxedLabel R (K m)
theorem all_marked_exact_iff (R : B → B → Prop) (K : M → Set B) :
    (∀ m T, LooseMatch R (K m) T → ExactMatch (K m) T) ↔
    (∀ m, Saturated R (K m)) := by
  constructor
  · intro h m
    exact (universal_exact_match_iff R (K m)).mp (h m)
  · intro h m
    exact (universal_exact_match_iff R (K m)).mpr (h m)
end SemanticSaturation
section AffordableTop
open scoped BigOperators
variable {R : Type*} [DecidableEq R] {Z : Type*} [TopologicalSpace Z]
def Charge (w : R → ℝ) (U S : Finset R) : ℝ := ∑ r ∈ S \ U, w r
def Affordable (w : R → ℝ) (U : Finset R) (d : ℝ) : Set (Finset R) :=
  {S | Charge w U S≤d}
def Names (w : R → ℝ) (U : Finset R) (d : ℝ) : Set R :=
  {r | r∈U ∨ w r≤d}
def JointImage (D : Set (Finset R)) (K : Finset R → Set Z) : Set Z :=
  ⋃ S∈D, K S
omit [DecidableEq R] [TopologicalSpace Z] in
theorem joint_image_mem (D : Set (Finset R)) (K : Finset R → Set Z) (z : Z) :
    z∈JointImage D K ↔ ∃ S∈D,z∈K S := by
  simp [JointImage]
omit [DecidableEq R] [TopologicalSpace Z] in
theorem joint_image_mono {D D' : Set (Finset R)} (K : Finset R → Set Z)
    (h : D⊆D') : JointImage D K⊆JointImage D' K := by
  intro z hz
  obtain ⟨S,hs,hz'⟩ := (joint_image_mem D K z).mp hz
  exact (joint_image_mem D' K z).mpr ⟨S,h hs,hz'⟩
theorem charge_nonnegative (w : R → ℝ) (hw : ∀ r,0≤w r) (U S : Finset R) :
    0≤Charge w U S := Finset.sum_nonneg (fun _ _ => hw _)
theorem charge_mono (w : R → ℝ) (hw : ∀ r,0≤w r) (U : Finset R)
    {S T : Finset R} (h : S⊆T) : Charge w U S≤Charge w U T := by
  unfold Charge
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨hs,hu⟩ := Finset.mem_sdiff.mp hr
    exact Finset.mem_sdiff.mpr ⟨h hs,hu⟩
  · intro r _ _
    exact hw r
theorem charge_singleton_paid (w : R → ℝ) (U : Finset R) (r : R) (h : r∈U) :
    Charge w U {r}=0 := by
  have hs : ({r}:Finset R) \ U=∅ := by
    ext t; simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.notMem_empty,iff_false]
    rintro ⟨rfl,hn⟩
    exact hn h
  simp [Charge,hs]
theorem charge_singleton_unpaid (w : R → ℝ) (U : Finset R) (r : R) (h : r∉U) :
    Charge w U {r}=w r := by
  have hs : ({r}:Finset R) \ U={r} := by
    ext t; simp only [Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨fun ht => ht.1,fun ht => ⟨ht,ht.symm ▸ h⟩⟩
  simp [Charge,hs]
theorem names_iff_singleton (w : R → ℝ) (U : Finset R) (d : ℝ) (hd : 0≤d) (r : R) :
    r∈Names w U d ↔ ({r}:Finset R)∈Affordable w U d := by
  change (r∈U ∨ w r≤d) ↔ Charge w U {r}≤d
  by_cases hp : r∈U
  · simp [hp,charge_singleton_paid w U r hp,hd]
  · simp [hp,charge_singleton_unpaid w U r hp]
theorem member_affordable_names (w : R → ℝ) (hw : ∀ r,0≤w r) (U : Finset R)
    (d : ℝ) (hd : 0≤d) {S : Finset R} (hs : S∈Affordable w U d) {r : R} (hr : r∈S) :
    r∈Names w U d := by
  apply (names_iff_singleton w U d hd r).mpr
  exact (charge_mono w hw U (Finset.singleton_subset_iff.mpr hr)).trans hs
theorem affordable_supports_finite (w : R → ℝ) (hw : ∀ r,0≤w r)
    (U : Finset R) (d : ℝ) (hd : 0≤d) (hf : (Names w U d).Finite) :
    (Affordable w U d).Finite := by
  classical
  apply (hf.toFinset.powerset).finite_toSet.subset
  intro S hs
  apply Finset.mem_powerset.mpr
  intro r hr
  exact hf.mem_toFinset.mpr (member_affordable_names w hw U d hd hs hr)
omit [DecidableEq R] in
theorem finite_support_closed (D : Set (Finset R)) (K : Finset R → Set Z)
    (hf : D.Finite) (hc : ∀ S∈D,IsClosed (K S)) : IsClosed (JointImage D K) :=
  hf.isClosed_biUnion hc
theorem affordable_closed_if_finite_names (w : R → ℝ) (hw : ∀ r,0≤w r)
    (U : Finset R) (d : ℝ) (hd : 0≤d) (hf : (Names w U d).Finite)
    (K : Finset R → Set Z) (hc : ∀ S, IsClosed (K S)) :
    IsClosed (JointImage (Affordable w U d) K) :=
  finite_support_closed _ K (affordable_supports_finite w hw U d hd hf) (fun S _ => hc S)
end AffordableTop

section Escape
variable {R : Type*} [DecidableEq R]
noncomputable def valueAt (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def EscapeImage (r : ℕ → R) (S : Finset R) : Set ℝ :=
  valueAt '' (r ⁻¹' (↑S : Set R))
theorem value_positive (n : ℕ) : 0<valueAt n := by
  unfold valueAt
  positivity
theorem arbitrarily_small_value (e : ℝ) (he : 0<e) : ∃ n, valueAt n<e := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  refine ⟨n,?_⟩
  unfold valueAt
  have hp : 0<(n:ℝ)+1 := by positivity
  apply (div_lt_iff₀ hp).mpr
  have h' := (div_lt_iff₀ he).mp hn
  nlinarith
omit [DecidableEq R] in
theorem escape_isotone (r : ℕ → R) {S T : Finset R} (h : S⊆T) :
    EscapeImage r S⊆EscapeImage r T := by
  rintro x ⟨n,hn,rfl⟩
  exact ⟨n,h hn,rfl⟩
omit [DecidableEq R] in
theorem escape_finite (r : ℕ → R) (hinj : Function.Injective r) (S : Finset R) :
    (EscapeImage r S).Finite :=
  ((S.finite_toSet).preimage (fun _ _ _ _ h => hinj h)).image valueAt
omit [DecidableEq R] in
theorem escape_closed (r : ℕ → R) (hinj : Function.Injective r) (S : Finset R) :
    IsClosed (EscapeImage r S) := (escape_finite r hinj S).isClosed
omit [DecidableEq R] in
theorem escape_no_zero (r : ℕ → R) (D : Set (Finset R)) :
    0∉JointImage D (EscapeImage r) := by
  intro h
  obtain ⟨S,_,n,_,he⟩ := (joint_image_mem D (EscapeImage r) 0).mp h
  exact (ne_of_gt (value_positive n)) he
omit [DecidableEq R] in
theorem escape_own_value (r : ℕ → R) (D : Set (Finset R)) (n : ℕ)
    (h : ({r n}:Finset R)∈D) : valueAt n∈JointImage D (EscapeImage r) :=
  (joint_image_mem D (EscapeImage r) _).mpr ⟨{r n},h,⟨n,Finset.mem_singleton_self _,rfl⟩⟩
omit [DecidableEq R] in
theorem escape_zero_closure (r : ℕ → R) (D : Set (Finset R))
    (h : ∀ n, ({r n}:Finset R)∈D) : 0∈closure (JointImage D (EscapeImage r)) := by
  apply Metric.mem_closure_iff.mpr
  intro eps he
  obtain ⟨n,hn⟩ := arbitrarily_small_value eps he
  refine ⟨valueAt n,escape_own_value r D n (h n),?_⟩
  simpa [Real.dist_eq,abs_of_pos (value_positive n)] using hn
omit [DecidableEq R] in
theorem escape_not_closed (r : ℕ → R) (D : Set (Finset R))
    (h : ∀ n, ({r n}:Finset R)∈D) :
    ¬IsClosed (JointImage D (EscapeImage r)) := by
  intro hc
  have hm := escape_zero_closure r D h
  rw [hc.closure_eq] at hm
  exact escape_no_zero r D hm
theorem affordable_closed_iff_names
    (w : R → ℝ) (hw : ∀ r,0≤w r) (U : Finset R) (d : ℝ) (hd : 0≤d) :
    (Names w U d).Finite ↔
    (∀ K : Finset R → Set ℝ, (∀ S,IsClosed (K S)) →
      (∀ S T, S⊆T → K S⊆K T) → IsClosed (JointImage (Affordable w U d) K)) := by
  constructor
  · intro h K hc _
    exact affordable_closed_if_finite_names w hw U d hd h K hc
  · intro h
    by_contra hn
    let r0 : ℕ ↪ ↑(Names w U d) := Set.Infinite.natEmbedding (Names w U d) hn
    let r : ℕ → R := fun n => (r0 n).val
    have hinj : Function.Injective r := by
      intro a b he
      exact r0.injective (Subtype.ext he)
    have hs : ∀ n, ({r n}:Finset R)∈Affordable w U d :=
      fun n => (names_iff_singleton w U d hd (r n)).mp (r0 n).property
    exact escape_not_closed r (Affordable w U d) hs
      (h (EscapeImage r) (escape_closed r hinj) (fun _ _ hst => escape_isotone r hst))
end Escape

section Tolerance
variable {Z : Type*} [PseudoMetricSpace Z]
def Approx (S : Set Z) (x : Z) (eps : ℝ) : Prop :=
  ∃ y∈S, dist x y≤eps
theorem approx_mono (S : Set Z) (x : Z) {e f : ℝ} (h : e≤f) :
    Approx S x e → Approx S x f := by
  rintro ⟨y,hy,hd⟩
  exact ⟨y,hy,hd.trans h⟩
theorem exact_approx (S : Set Z) (x : Z) (e : ℝ) (he : 0≤e) (hx : x∈S) :
    Approx S x e := ⟨x,hx,by simpa⟩
theorem closure_iff_all_approx (S : Set Z) (x : Z) :
    x∈closure S ↔ ∀ e>0, Approx S x e := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h e he
    obtain ⟨y,hy,hd⟩ := h e he
    exact ⟨y,hy,le_of_lt hd⟩
  · intro h e he
    obtain ⟨y,hy,hd⟩ := h (e/2) (by linarith)
    exact ⟨y,hy,by linarith⟩
theorem closed_limit_iff_exact (S : Set Z) (h : IsClosed S) (x : Z) :
    (∀ e>0, Approx S x e) ↔ x∈S := by
  rw [←closure_iff_all_approx, h.closure_eq]
theorem missing_closed_small_radius (S : Set Z) (h : IsClosed S) (x : Z) (hx : x∉S) :
    ∃ e>0, ¬Approx S x e := by
  by_contra hn
  have hh : ∀ e>0, Approx S x e := by
    intro e he
    by_contra hno
    exact hn ⟨e,he,hno⟩
  exact hx ((closed_limit_iff_exact S h x).mp hh)
theorem missing_closed_all_smaller (S : Set Z) (h : IsClosed S) (x : Z) (hx : x∉S) :
    ∃ e>0, ∀ t≤e, ¬Approx S x t := by
  obtain ⟨e,he,hno⟩ := missing_closed_small_radius S h x hx
  exact ⟨e,he,fun t ht hb => hno (approx_mono S x ht hb)⟩
variable {M : Type*}
theorem marked_limit_is_fibrewise (F : M → Set Z) (hc : ∀ m, IsClosed (F m))
    (m : M) (x : Z) : (∀ e>0, Approx (F m) x e) ↔ x∈F m :=
  closed_limit_iff_exact _ (hc m) x
theorem forget_marks_loses_exact (F : Bool → Set ℝ) (h0 : F false={0}) (h1 : F true=∅) :
    (0:ℝ) ∈ ⋃ m : Bool, F m ∧ (0:ℝ) ∉ F true := by
  constructor
  · exact Set.mem_iUnion.mpr ⟨false,by simp [h0]⟩
  · simp [h1]
end Tolerance

section SeamCost
variable {B : Type*}
def LocalRelax (R : B → B → Prop) (C : B → Set ℝ) (b : B) : Set ℝ :=
  {d | ∃ a, R a b ∧ d∈C a}
def JointCost (A T : B → Set ℝ) : Set ℝ :=
  {d | ∃ b a c, a∈A b ∧ c∈T b ∧ d=a+c}
def LooseCost (R : B → B → Prop) (A T : B → Set ℝ) : Set ℝ :=
  {d | ∃ a b x y, R a b ∧ x∈A a ∧ y∈T b ∧ d=x+y}
theorem loose_cost_factor (R : B → B → Prop) (A T : B → Set ℝ) :
    LooseCost R A T = JointCost (LocalRelax R A) T := by
  ext d
  constructor
  · rintro ⟨a,b,x,y,hr,hx,hy,rfl⟩
    exact ⟨b,x,y,⟨a,hr,hx⟩,hy,rfl⟩
  · rintro ⟨b,x,y,⟨a,hr,hx⟩,hy,rfl⟩
    exact ⟨a,b,x,y,hr,hx,hy,rfl⟩
theorem local_relax_contains (R : B → B → Prop) (hrefl : Reflexive R)
    (A : B → Set ℝ) (b : B) : A b⊆LocalRelax R A b :=
  fun _ h => ⟨b,hrefl b,h⟩
theorem exact_joint_in_loose (R : B → B → Prop) (hrefl : Reflexive R)
    (A T : B → Set ℝ) : JointCost A T⊆LooseCost R A T := by
  rintro d ⟨b,a,c,ha,hc,rfl⟩
  exact ⟨b,b,a,c,hrefl b,ha,hc,rfl⟩
theorem local_budget_relax_iff (R : B → B → Prop) (A : B → Set ℝ) (b : B) (d : ℝ) :
    Budget (LocalRelax R A b) d ↔ ∃ a, R a b ∧ Budget (A a) d := by
  constructor
  · rintro ⟨x,⟨a,hr,hx⟩,hle⟩
    exact ⟨a,hr,⟨x,hx,hle⟩⟩
  · rintro ⟨a,hr,x,hx,hle⟩
    exact ⟨x,⟨a,hr,hx⟩,hle⟩
theorem joint_surcharge_from_local (R : B → B → Prop) (A T : B → Set ℝ) (r : ℝ)
    (h : ∀ b, Surcharge (LocalRelax R A b) (A b) r) :
    Surcharge (LooseCost R A T) (JointCost A T) r := by
  intro d hd
  obtain ⟨sum,⟨a,b,x,y,hr,hx,hy,rfl⟩,hle⟩ := hd
  obtain ⟨x',hx',hcost⟩ := h b x (own_budget _ ⟨a,hr,hx⟩)
  exact ⟨x'+y,⟨b,x',y,hx',hy,rfl⟩,by linarith⟩
def SingleCounter (b : B) (c : ℝ) (z : B) : Set ℝ :=
    {x | z=b ∧ x=c}
theorem single_counter_joint (A : B → Set ℝ) (b : B) (c : ℝ) :
    JointCost A (SingleCounter b c) = Shift (A b) c := by
  ext d
  constructor
  · rintro ⟨z,x,y,hx,⟨rfl,rfl⟩,rfl⟩
    exact ⟨x,hx,by ring⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨b,x,c,hx,⟨rfl,rfl⟩,by ring⟩
theorem single_counter_loose (R : B → B → Prop) (A : B → Set ℝ) (b : B) (c : ℝ) :
    LooseCost R A (SingleCounter b c) = Shift (LocalRelax R A b) c := by
  rw [loose_cost_factor,single_counter_joint]
theorem universal_seam_surcharge (R : B → B → Prop) (A : B → Set ℝ) (r : ℝ) :
    (∀ T, Surcharge (LooseCost R A T) (JointCost A T) r) ↔
      ∀ b, Surcharge (LocalRelax R A b) (A b) r := by
  constructor
  · intro h b
    have hh := h (SingleCounter b 0)
    rw [single_counter_loose,single_counter_joint] at hh
    exact (shift_surcharge_iff _ _ _ _).mp hh
  · intro h T
    exact joint_surcharge_from_local R A T r h
theorem disjoint_label_no_repair (r : ℝ) :
    ¬Surcharge (LooseCost (fun _ _ : Bool => True)
      (fun b => if b then ∅ else {0}) (SingleCounter true 0))
      (JointCost (fun b => if b then ∅ else {0}) (SingleCounter true 0)) r := by
  intro h
  have hb : Budget (LooseCost (fun _ _ : Bool => True)
      (fun b => if b then ∅ else {0}) (SingleCounter true 0)) 0 := by
    refine ⟨0,⟨false,true,0,0,trivial,by simp,⟨rfl,rfl⟩,by norm_num⟩,le_rfl⟩
  obtain ⟨z,hh,_⟩ := h 0 hb
  obtain ⟨b,a,c,ha,⟨rfl,rfl⟩,_⟩ := hh
  simp at ha
end SeamCost

section ResourcePlateau
variable {R Z : Type*} [DecidableEq R] [PseudoMetricSpace Z]
variable (w : R → ℝ) (U : Finset R) (K : Finset R → Set Z)
omit [PseudoMetricSpace Z] in
theorem min_charge_proper_names (hw : ∀ r,0≤w r)
    (hproper : ∀ d≥0,(Names w U d).Finite) (x : Z)
    (hex : ∃ S, x∈K S) :
    ∃ S, x∈K S ∧ ∀ T, x∈K T → Charge w U S≤Charge w U T := by
  classical
  obtain ⟨S0,h0⟩ := hex
  let D : Set (Finset R) := {S | S∈Affordable w U (Charge w U S0) ∧ x∈K S}
  have hnn := charge_nonnegative w hw U S0
  have hfin : D.Finite :=
    (affordable_supports_finite w hw U _ hnn (hproper _ hnn)).subset (fun _ h => h.1)
  have h0D : S0∈D := by
    constructor
    · show Charge w U S0≤Charge w U S0
      exact le_rfl
    · exact h0
  have hne : hfin.toFinset.Nonempty := ⟨S0,hfin.mem_toFinset.mpr h0D⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image hfin.toFinset (Charge w U) hne
  have hmem := hfin.mem_toFinset.mp hS
  refine ⟨S,hmem.2,?_⟩
  intro T hT
  by_cases hle : Charge w U T≤Charge w U S0
  · have hTD : T∈D := by
      constructor
      · show Charge w U T≤Charge w U S0
        exact hle
      · exact hT
    exact hmin T (hfin.mem_toFinset.mpr hTD)
  · exact (hmin S0 (hfin.mem_toFinset.mpr h0D)).trans (le_of_not_ge hle)
def LessCost (e : ℝ) : Set (Finset R) := {S | Charge w U S<e}
theorem less_cost_finite (hw : ∀ r,0≤w r) (e : ℝ) (he : 0≤e)
    (hfin : (Names w U e).Finite) : (LessCost w U e).Finite := by
  apply (affordable_supports_finite w hw U e he hfin).subset
  intro S hs
  change Charge w U S≤e
  change Charge w U S<e at hs
  exact le_of_lt hs
theorem lower_budget_closed (hw : ∀ r,0≤w r) (e : ℝ) (he : 0≤e)
    (hfin : (Names w U e).Finite) (hc : ∀S,IsClosed (K S)) :
    IsClosed (JointImage (LessCost w U e) K) :=
  finite_support_closed _ K (less_cost_finite w U hw e he hfin) (fun S _ => hc S)
theorem plateau_of_minimal_charge (hw : ∀r,0≤w r) (e : ℝ) (he : 0≤e)
    (hfin : (Names w U e).Finite) (hc : ∀ S,IsClosed (K S)) (x : Z)
    (hmin : ∀ S,x∈K S → e≤Charge w U S)
    (hex : ∃ S, x∈K S ∧ Charge w U S=e) :
    ∃ delta>0, ∀ eps, 0≤eps → eps≤delta →
      (∃ S, Charge w U S=e ∧ Approx (K S) x eps) ∧
      (∀ S, Approx (K S) x eps → e≤Charge w U S) := by
  have hn : x∉JointImage (LessCost w U e) K := by
    intro hx
    obtain ⟨S,hs,hx'⟩ := (joint_image_mem _ K x).mp hx
    exact (not_lt_of_ge (hmin S hx')) hs
  obtain ⟨delta,hdelta,hnone⟩ := missing_closed_all_smaller _
      (lower_budget_closed w U K hw e he hfin hc) x hn
  refine ⟨delta,hdelta,?_⟩
  intro eps hnon hle
  constructor
  · obtain ⟨S,hx,hcst⟩ := hex
    exact ⟨S,hcst,exact_approx (K S) x eps hnon hx⟩
  · intro S h
    by_contra hlt
    obtain ⟨y,hy,hdis⟩ := h
    have hm : y∈JointImage (LessCost w U e) K :=
      (joint_image_mem _ K y).mpr ⟨S,lt_of_not_ge hlt,hy⟩
    exact hnone eps hle ⟨y,hm,hdis⟩
end ResourcePlateau

section GeneralTransfer
def TransferBy (A E : Set ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ d, Budget A d → Budget E (G d)
theorem surcharge_is_transfer (A E : Set ℝ) (r : ℝ) :
    Surcharge A E r ↔ TransferBy A E (fun d => d+r) := Iff.rfl
theorem shifted_transfer_local (A E : Set ℝ) (k : ℝ) (G : ℝ → ℝ) :
    TransferBy (Shift A k) (Shift E k) G ↔
    TransferBy A E (fun d => G (k+d)-k) := by
  constructor
  · intro h d hd
    apply (shift_budget E k (G (k+d)-k)).mp
    have hx := h (k+d) ((shift_budget A k d).mpr hd)
    have he : k+(G (k+d)-k)=G (k+d) := by ring
    rwa [he]
  · intro h d hd
    have hk : k+(d-k)=d := by ring
    have ha := (shift_budget A k (d-k)).mp (hk.symm ▸ hd)
    have hh := (shift_budget E k (G (k+(d-k))-k)).mpr (h (d-k) ha)
    have he : k+(G (k+(d-k))-k)=G d := by rw [hk]; ring
    rwa [he] at hh
theorem transfer_extra_outer {A E : Set ℝ} (G : ℝ → ℝ)
    (hG : ∀ x c, 0≤c → x+c≤G (x+c) ∧ G x+c≤G (x+c))
    (k p : ℝ) (hp : 0≤p)
    (ht : TransferBy (Shift A k) (Shift E k) G) :
    TransferBy (Shift A (k+p)) (Shift E (k+p)) G := by
  rw [shifted_transfer_local] at ht ⊢
  intro d hd
  have h := ht d hd
  have hle := (hG (k+d) p hp).2
  apply budget_mono E _ h
  have he : k+p+d=k+d+p := by ring
  change G (k+d)-k ≤ G (k+p+d)-(k+p)
  rw [he]
  linarith
theorem scale_local_threshold (A E : Set ℝ) (k alpha : ℝ) :
    TransferBy (Shift A k) (Shift E k) (fun b => alpha*b) ↔
    TransferBy A E (fun d => alpha*d+(alpha-1)*k) := by
  rw [shifted_transfer_local]
  have he : (fun d : ℝ => alpha*(k+d)-k)=(fun d : ℝ => alpha*d+(alpha-1)*k) := by
    funext d; ring
  rw [he]
end GeneralTransfer

end O8RelaxedEvidence
