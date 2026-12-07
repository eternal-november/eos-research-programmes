import Mathlib
namespace O8Resources
set_option linter.unusedSectionVars false

variable {X R T : Type*} [DecidableEq R]

structure Rule (X R : Type*) where
  premise : Finset X
  conclusion : X
  tokens : Finset R

inductive Derives (L : Set (Rule X R)) (S : Finset R) (A : Set X) : X → Prop
  | seed {x} : x ∈ A → Derives L S A x
  | infer (r : Rule X R) : r ∈ L → r.tokens ⊆ S →
      (∀ x ∈ r.premise, Derives L S A x) → Derives L S A r.conclusion

theorem derives_mono {L K : Set (Rule X R)} {S U : Finset R}
    {A B : Set X} {x : X} (hL : L ⊆ K) (hS : S ⊆ U)
    (hA : A ⊆ B) (h : Derives L S A x) : Derives K U B x := by
  induction h with
  | seed hx => exact Derives.seed (hA hx)
  | infer r hr hs hp ih =>
    exact Derives.infer r (hL hr) (fun x hx => hS (hs hx)) ih

theorem derives_resource_mono {L : Set (Rule X R)} {S U : Finset R}
    {A : Set X} {x : X} (hS : S ⊆ U) (h : Derives L S A x) :
    Derives L U A x :=
  derives_mono ((fun _ h => h)) hS ((fun _ h => h)) h

theorem derives_cut {L : Set (Rule X R)} {S : Finset R}
    {A B : Set X} {x : X} (hAB : ∀ y ∈ B, Derives L S A y)
    (h : Derives L S B x) : Derives L S A x := by
  induction h with
  | seed hy => exact hAB _ hy
  | infer r hr hs hp ih => exact Derives.infer r hr hs ih

def closure (L : Set (Rule X R)) (S : Finset R) (A : Set X) : Set X :=
  {x | Derives L S A x}

theorem closure_extensive (L : Set (Rule X R)) (S : Finset R) (A : Set X) :
    A ⊆ closure L S A := fun _ h => Derives.seed h

theorem closure_monotone (L : Set (Rule X R)) (S : Finset R) :
    Monotone (closure L S) :=
  fun _ _ h _ hx => derives_mono (fun _ h => h) (fun _ h => h) h hx

theorem closure_idempotent (L : Set (Rule X R)) (S : Finset R) (A : Set X) :
    closure L S (closure L S A) = closure L S A := by
  apply Set.Subset.antisymm
  · intro x hx
    exact derives_cut (fun y hy => hy) hx
  · exact closure_extensive L S (closure L S A)

def Stable (L : Set (Rule X R)) (S : Finset R) (A : Set X) : Prop :=
  ∀ r ∈ L, r.tokens ⊆ S → (∀ x ∈ r.premise, x ∈ A) → r.conclusion ∈ A

theorem stable_of_closure (L : Set (Rule X R)) (S : Finset R) (A : Set X) :
    Stable L S (closure L S A) :=
  fun r hr hs hp => Derives.infer r hr hs hp

theorem closure_least {L : Set (Rule X R)} {S : Finset R} {A B : Set X}
    (hA : A ⊆ B) (hB : Stable L S B) : closure L S A ⊆ B := by
  intro x hx
  change Derives L S A x at hx
  induction hx with
  | seed hy => exact hA hy
  | infer r hr hs hp ih => exact hB r hr hs ih

theorem stable_iff_closed (L : Set (Rule X R)) (S : Finset R) (A : Set X) :
    Stable L S A ↔ closure L S A = A := by
  constructor
  · intro h
    exact Set.Subset.antisymm (closure_least (fun _ h => h) h) (closure_extensive _ _ _)
  · intro h
    rw [← h]
    exact stable_of_closure _ _ _

theorem stable_union_iff (L K : Set (Rule X R)) (S : Finset R) (A : Set X) :
    Stable (L ∪ K) S A ↔ Stable L S A ∧ Stable K S A := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  · rintro ⟨hL,hK⟩ r (hr | hr)
    · exact hL r hr
    · exact hK r hr

theorem joint_closure_least (L K : Set (Rule X R)) (S : Finset R) (A B : Set X)
    (hA : A ⊆ B) (hL : Stable L S B) (hK : Stable K S B) :
    closure (L ∪ K) S A ⊆ B :=
  closure_least hA ((stable_union_iff _ _ _ _).2 ⟨hL,hK⟩)

theorem joint_closure_contains (L K : Set (Rule X R)) (S : Finset R) (A : Set X) :
    closure L S A ∪ closure K S A ⊆ closure (L ∪ K) S A := by
  rintro x (hx | hx)
  · exact derives_mono Set.subset_union_left (fun _ h => h) (fun _ h => h) hx
  · exact derives_mono Set.subset_union_right (fun _ h => h) (fun _ h => h) hx

theorem closure_join_fixed (L K : Set (Rule X R)) (S : Finset R) (A : Set X) :
    (closure L S A = A ∧ closure K S A = A) ↔ closure (L ∪ K) S A = A := by
  exact (and_congr (stable_iff_closed L S A).symm (stable_iff_closed K S A).symm).trans
    ((stable_union_iff L K S A).symm.trans (stable_iff_closed (L ∪ K) S A))

def boundary (L : Set (Rule X R)) (S : Finset R) (B A : Set X) : Set X :=
  B ∩ closure L S (B ∩ A)

theorem boundary_mono (L : Set (Rule X R)) (S : Finset R) (B : Set X) :
    Monotone (boundary L S B) := by
  intro A C h x hx
  have hj : B ∩ A ⊆ B ∩ C := fun y hy => ⟨hy.1, h hy.2⟩
  exact ⟨hx.1, closure_monotone L S hj hx.2⟩

theorem boundary_resource_mono (L : Set (Rule X R)) (S U : Finset R)
    (B A : Set X) (h : S ⊆ U) :
    boundary L S B A ⊆ boundary L U B A := by
  intro x hx
  exact ⟨hx.1, derives_resource_mono h hx.2⟩

theorem boundary_extensive (L : Set (Rule X R)) (S : Finset R) (B A : Set X) :
    B ∩ A ⊆ boundary L S B A := by
  intro x hx
  exact ⟨hx.1, Derives.seed hx⟩

theorem boundary_idempotent (L : Set (Rule X R)) (S : Finset R) (B A : Set X) :
    boundary L S B (boundary L S B A) = boundary L S B A := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hx.1, derives_cut (fun y hy => hy.2.2) hx.2⟩
  · intro x hx
    exact ⟨hx.1, Derives.seed ⟨hx.1,hx⟩⟩

variable [DecidableEq T]

def Joint (G : Finset R → T → Prop) (S : Finset R) (F : Finset T) : Prop :=
  ∀ t ∈ F, G S t

theorem joint_empty (G : Finset R → T → Prop) (S : Finset R) :
    Joint G S ∅ := by simp [Joint]

theorem joint_mono_tests (G : Finset R → T → Prop) (S : Finset R)
    {F K : Finset T} (h : F ⊆ K) (hK : Joint G S K) : Joint G S F :=
  fun t ht => hK t (h ht)

theorem joint_mono_resources (G : Finset R → T → Prop)
    (hG : ∀ {S U}, S ⊆ U → ∀ t, G S t → G U t)
    {S U : Finset R} {F : Finset T} (h : S ⊆ U)
    (hF : Joint G S F) : Joint G U F :=
  fun t ht => hG h t (hF t ht)

theorem joint_union_iff (G : Finset R → T → Prop) (S : Finset R) (F K : Finset T) :
    Joint G S (F ∪ K) ↔ Joint G S F ∧ Joint G S K := by
  constructor
  · intro h
    exact ⟨joint_mono_tests G S Finset.subset_union_left h,
      joint_mono_tests G S Finset.subset_union_right h⟩
  · rintro ⟨hF,hK⟩ t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact hF _ h
    · exact hK _ h

theorem joint_resource_union (G : Finset R → T → Prop)
    (hG : ∀ {S U}, S ⊆ U → ∀ t, G S t → G U t)
    {S U : Finset R} {F K : Finset T}
    (hF : Joint G S F) (hK : Joint G U K) :
    Joint G (S ∪ U) (F ∪ K) :=
  (joint_union_iff _ _ _ _).2
    ⟨joint_mono_resources G hG Finset.subset_union_left hF,
     joint_mono_resources G hG Finset.subset_union_right hK⟩

def cost (w : R → ℕ) (S : Finset R) : ℕ := ∑ r ∈ S, w r

def residual (w : R → ℕ) (S U : Finset R) : ℕ := cost w (S \ U)

theorem cost_mono (w : R → ℕ) {S U : Finset R} (h : S ⊆ U) :
    cost w S ≤ cost w U := by
  unfold cost
  exact Finset.sum_le_sum_of_subset h

theorem residual_zero_of_subset (w : R → ℕ) {S U : Finset R} (h : S ⊆ U) :
    residual w S U = 0 := by
  have he : S \ U = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h
  simp [residual, cost, he]

theorem residual_mono (w : R → ℕ) {S T U : Finset R} (h : S ⊆ T) :
    residual w S U ≤ residual w T U := by
  apply cost_mono
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  exact ⟨h hx.1,hx.2⟩

theorem residual_antitone_credit (w : R → ℕ) {S U V : Finset R} (h : U ⊆ V) :
    residual w S V ≤ residual w S U := by
  apply cost_mono
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1,fun hxu => hx.2 (h hxu)⟩

theorem residual_positive (w : R → ℕ) (hpos : ∀ r, 0 < w r) {S U : Finset R}
    (h : ¬ S ⊆ U) : 0 < residual w S U := by
  have h' : ∃ r ∈ S, r ∉ U := by
    by_contra hn
    apply h
    intro r hr
    by_contra hru
    exact hn ⟨r,hr,hru⟩
  obtain ⟨r,hr,hru⟩ := h'
  have hs : r ∈ S \ U := Finset.mem_sdiff.mpr ⟨hr,hru⟩
  have hj : ({r} : Finset R) ⊆ S \ U := Finset.singleton_subset_iff.mpr hs
  have hh := cost_mono w hj
  simp [cost] at hh
  exact lt_of_lt_of_le (hpos r) hh

theorem residual_zero_iff (w : R → ℕ) (hpos : ∀ r, 0 < w r) (S U : Finset R) :
    residual w S U = 0 ↔ S ⊆ U := by
  constructor
  · intro h
    by_contra hn
    have hh := residual_positive w hpos hn
    omega
  · exact residual_zero_of_subset w

theorem union_cost (w : R → ℕ) (S U : Finset R) :
    cost w (S ∪ U) = cost w U + residual w S U := by
  have he : (S \ U) ∪ U = S ∪ U := by ext x; simp
  have hd : Disjoint (S \ U) U := by
    rw [Finset.disjoint_left]
    exact fun x hx hu => (Finset.mem_sdiff.mp hx).2 hu
  rw [← he, cost, Finset.sum_union hd]
  simp [cost, residual, Nat.add_comm]

theorem residual_union_le (w : R → ℕ) (S V U : Finset R) :
    residual w (S ∪ V) U ≤ residual w S U + residual w V U := by
  have he : (S ∪ V) \ U = (S \ U) ∪ (V \ U) := by ext x; simp; tauto
  rw [residual, he, union_cost]
  have hh : residual w (S \ U) (V \ U) ≤ cost w (S \ U) :=
    cost_mono w Finset.sdiff_subset
  unfold residual
  unfold residual at hh
  omega

def Feasible (G : Finset R → T → Prop) (w : R → ℕ)
    (F : Finset T) (U : Finset R) (b : ℕ) : Prop :=
  ∃ S, Joint G S F ∧ residual w S U ≤ b

theorem feasible_budget_mono (G : Finset R → T → Prop) (w : R → ℕ)
    (F : Finset T) (U : Finset R) {b c : ℕ} (h : b ≤ c)
    (hb : Feasible G w F U b) : Feasible G w F U c := by
  obtain ⟨S,hs,hw⟩ := hb
  exact ⟨S,hs,le_trans hw h⟩

theorem feasible_credit_mono (G : Finset R → T → Prop) (w : R → ℕ)
    (F : Finset T) {U V : Finset R} (b : ℕ) (h : U ⊆ V)
    (hf : Feasible G w F U b) : Feasible G w F V b := by
  obtain ⟨S,hs,hw⟩ := hf
  exact ⟨S,hs,le_trans (residual_antitone_credit w h) hw⟩

theorem feasible_tests_mono (G : Finset R → T → Prop) (w : R → ℕ)
    {F K : Finset T} (U : Finset R) (b : ℕ) (h : F ⊆ K)
    (hf : Feasible G w K U b) : Feasible G w F U b := by
  obtain ⟨S,hs,hw⟩ := hf
  exact ⟨S,joint_mono_tests G S h hs,hw⟩

theorem feasible_zero_iff (G : Finset R → T → Prop)
    (hG : ∀ {S U}, S ⊆ U → ∀ t, G S t → G U t)
    (w : R → ℕ) (hpos : ∀ r, 0 < w r) (F : Finset T) (U : Finset R) :
    Feasible G w F U 0 ↔ Joint G U F := by
  constructor
  · rintro ⟨S,hs,hw⟩
    have hz : residual w S U = 0 := Nat.eq_zero_of_le_zero hw
    exact joint_mono_resources G hG ((residual_zero_iff w hpos S U).mp hz) hs
  · intro h
    exact ⟨U,h,le_of_eq (residual_zero_of_subset _ (fun _ h => h))⟩

theorem zero_context_separates (G H : Finset R → T → Prop)
    (hG : ∀ {S U}, S ⊆ U → ∀ t, G S t → G U t)
    (hH : ∀ {S U}, S ⊆ U → ∀ t, H S t → H U t)
    (w : R → ℕ) (hpos : ∀ r, 0 < w r)
    (h : ∀ F U, Feasible G w F U 0 ↔ Feasible H w F U 0) :
    ∀ U t, G U t ↔ H U t := by
  intro U t
  specialize h {t} U
  rw [feasible_zero_iff G hG w hpos, feasible_zero_iff H hH w hpos] at h
  simpa [Joint] using h

theorem feasible_subadditive (G : Finset R → T → Prop)
    (hG : ∀ {S U}, S ⊆ U → ∀ t, G S t → G U t)
    (w : R → ℕ) (F K : Finset T) (U : Finset R) (a b : ℕ)
    (hf : Feasible G w F U a) (hk : Feasible G w K U b) :
    Feasible G w (F ∪ K) U (a+b) := by
  obtain ⟨S,hs,hw⟩ := hf
  obtain ⟨V,hv,hz⟩ := hk
  exact ⟨S∪V,joint_resource_union G hG hs hv,
    le_trans (residual_union_le w S V U) (Nat.add_le_add hw hz)⟩

def ContextBudget (G : Finset R → T → Prop) (w : R → ℕ)
    (F : Finset T) (U : Finset R) (b : ℕ) : Prop :=
  ∃ S, Joint G S F ∧ cost w (S ∪ U) ≤ b

theorem context_budget_iff (G : Finset R → T → Prop) (w : R → ℕ)
    (F : Finset T) (U : Finset R) (b : ℕ) :
    ContextBudget G w F U b ↔ ∃ d, Feasible G w F U d ∧ cost w U + d ≤ b := by
  constructor
  · rintro ⟨S,hs,hw⟩
    rw [union_cost] at hw
    exact ⟨residual w S U,⟨S,hs,le_rfl⟩,hw⟩
  · rintro ⟨d,⟨S,hs,hw⟩,hd⟩
    refine ⟨S,hs,?_⟩
    rw [union_cost]
    omega

theorem context_equiv_of_signature (G H : Finset R → T → Prop) (w : R → ℕ)
    (h : ∀ F U d, Feasible G w F U d ↔ Feasible H w F U d)
    (F : Finset T) (U : Finset R) (b : ℕ) :
    ContextBudget G w F U b ↔ ContextBudget H w F U b := by
  rw [context_budget_iff, context_budget_iff]
  constructor <;> rintro ⟨d,hd,hb⟩
  · exact ⟨d,(h F U d).mp hd,hb⟩
  · exact ⟨d,(h F U d).mpr hd,hb⟩

theorem signature_of_context_equiv (G H : Finset R → T → Prop) (w : R → ℕ)
    (h : ∀ F U b, ContextBudget G w F U b ↔ ContextBudget H w F U b)
    (F : Finset T) (U : Finset R) (d : ℕ) :
    Feasible G w F U d ↔ Feasible H w F U d := by
  have he (J : Finset R → T → Prop) :
      ContextBudget J w F U (cost w U + d) ↔ Feasible J w F U d := by
    unfold ContextBudget Feasible
    constructor <;> rintro ⟨S,hs,hw⟩
    · rw [union_cost] at hw
      exact ⟨S,hs,by omega⟩
    · refine ⟨S,hs,?_⟩
      rw [union_cost]
      omega
  exact (he G).symm.trans ((h F U (cost w U+d)).trans (he H))

theorem signature_preserves_semantics (G H : Finset R → T → Prop) (w : R → ℕ)
    (h : ∀ F U d, Feasible G w F U d ↔ Feasible H w F U d)
    (F : Finset T) : (∃ S, Joint G S F) ↔ (∃ S, Joint H S F) := by
  constructor <;> rintro ⟨S,hs⟩
  · have hf : Feasible G w F ∅ (cost w S) := ⟨S,hs,by simp [residual]⟩
    obtain ⟨V,hv,_⟩ := (h F ∅ (cost w S)).mp hf
    exact ⟨V,hv⟩
  · have hf : Feasible H w F ∅ (cost w S) := ⟨S,hs,by simp [residual]⟩
    obtain ⟨V,hv,_⟩ := (h F ∅ (cost w S)).mpr hf
    exact ⟨V,hv⟩

def Cover (support : R → Finset T) (S : Finset R) (t : T) : Prop :=
  ∃ r ∈ S, t ∈ support r

theorem cover_mono (support : R → Finset T) {S U : Finset R} (h : S ⊆ U)
    (t : T) (ht : Cover support S t) : Cover support U t := by
  obtain ⟨r,hr,ht⟩ := ht
  exact ⟨r,h hr,ht⟩

theorem cover_iff_biUnion (support : R → Finset T) (S : Finset R) (F : Finset T) :
    Joint (Cover support) S F ↔ F ⊆ S.biUnion support := by
  simp only [Joint, Cover, Finset.subset_iff, Finset.mem_biUnion]

theorem cover_card_bound (support : R → Finset T) (k : ℕ)
    (hsize : ∀ r, (support r).card ≤ k) (S : Finset R) (F : Finset T)
    (h : Joint (Cover support) S F) : F.card ≤ S.card * k := by
  have h1 := Finset.card_le_card ((cover_iff_biUnion support S F).mp h)
  have h2 := Finset.card_biUnion_le (s := S) (t := support)
  have h3 : (∑ r ∈ S, (support r).card) ≤ ∑ r ∈ S, k :=
    Finset.sum_le_sum (fun r _ => hsize r)
  simp at h3
  exact le_trans h1 (le_trans h2 h3)

theorem single_cover_iff (support : R → Finset T) (r : R) (F : Finset T) :
    Joint (Cover support) {r} F ↔ F ⊆ support r := by
  simp [Joint, Cover, Finset.subset_iff]

theorem single_resource_separates (support : R → Finset T) (F : Finset T)
    (h : F.Nonempty) :
    Feasible (Cover support) (fun _ => 1) F ∅ 1 ↔ ∃ r, F ⊆ support r := by
  constructor
  · rintro ⟨S,hs,hw⟩
    have hcard : S.card ≤ 1 := by simpa [residual,cost] using hw
    have hn : S.Nonempty := by
      obtain ⟨t,ht⟩ := h
      obtain ⟨r,hr,_⟩ := hs t ht
      exact ⟨r,hr⟩
    have hco : S.card = 1 := by
      have := Finset.card_pos.mpr hn
      omega
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hco
    subst S
    exact ⟨r,(single_cover_iff support r F).mp hs⟩
  · rintro ⟨r,hr⟩
    exact ⟨{r},(single_cover_iff _ _ _).mpr hr,by simp [residual,cost]⟩

theorem uniform_token_lower (support : R → Finset T) (k : ℕ)
    (hsize : ∀ r, (support r).card ≤ k) (F : Finset T) (b : ℕ)
    (h : Feasible (Cover support) (fun _ => 1) F ∅ b) : F.card ≤ b * k := by
  obtain ⟨S,hs,hw⟩ := h
  have hcard : S.card ≤ b := by simpa [residual,cost] using hw
  exact le_trans (cover_card_bound support k hsize S F hs) (Nat.mul_le_mul_right k hcard)

section Seam
variable {I : Type*}

def Local (L : Set (Rule X R)) (V : Set X) : Prop :=
  ∀ r ∈ L, r.conclusion ∈ V ∧ ∀ x ∈ r.premise, x ∈ V

theorem local_support {L : Set (Rule X R)} {V A : Set X} {S : Finset R}
    (hL : Local L V) (hA : A ⊆ V) : closure L S A ⊆ V := by
  intro x hx
  change Derives L S A x at hx
  induction hx with
  | seed hy => exact hA hy
  | infer r hr hs hp ih => exact (hL r hr).1

def combined (L : I → Set (Rule X R)) : Set (Rule X R) :=
  {r | ∃ i, r ∈ L i}

def assembly (L : I → Set (Rule X R)) (S : Finset R) (D : Set X) : Set X :=
  D ∪ {x | ∃ i, x ∈ closure (L i) S D}

theorem assembly_stable
    (L : I → Set (Rule X R)) (V : I → Set X) (S : Finset R) (B D : Set X)
    (hD : D ⊆ B) (hB : ∀ i, B ⊆ V i) (hL : ∀ i, Local (L i) (V i))
    (hseam : ∀ i j, i ≠ j → V i ∩ V j ⊆ B)
    (hclosed : ∀ i, B ∩ closure (L i) S D ⊆ D) :
    Stable (combined L) S (assembly L S D) := by
  classical
  intro r hr hs hp
  obtain ⟨i,hi⟩ := hr
  have hlocal : ∀ x ∈ r.premise, x ∈ closure (L i) S D := by
    intro x hx
    rcases hp x hx with hd | ⟨j,hj⟩
    · exact closure_extensive _ _ _ hd
    · by_cases he : i = j
      · subst j
        exact hj
      · have hxv : x ∈ V j := local_support (hL j) (fun y hy => hB j (hD hy)) hj
        have hxb : x ∈ B := hseam i j he ⟨(hL i r hi).2 x hx,hxv⟩
        exact closure_extensive _ _ _ (hclosed j ⟨hxb,hj⟩)
  exact Or.inr ⟨i,Derives.infer r hi hs hlocal⟩

theorem assembly_boundary
    (L : I → Set (Rule X R)) (S : Finset R) (B D : Set X)
    (hD : D ⊆ B) (hclosed : ∀ i, B ∩ closure (L i) S D ⊆ D) :
    B ∩ assembly L S D = D := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hd | ⟨i,hi⟩⟩
    · exact hd
    · exact hclosed i ⟨hx,hi⟩
  · exact fun x hx => ⟨hD hx,Or.inl hx⟩

theorem boundary_least_assembly
    (L : I → Set (Rule X R)) (V : I → Set X) (S : Finset R) (B D A : Set X)
    (hA : A ⊆ D) (hD : D ⊆ B) (hB : ∀ i, B ⊆ V i)
    (hL : ∀ i, Local (L i) (V i))
    (hseam : ∀ i j, i ≠ j → V i ∩ V j ⊆ B)
    (hclosed : ∀ i, B ∩ closure (L i) S D ⊆ D) :
    B ∩ closure (combined L) S A ⊆ D := by
  have hc : closure (combined L) S A ⊆ assembly L S D :=
    closure_least (fun x hx => Or.inl (hA hx)) (assembly_stable L V S B D hD hB hL hseam hclosed)
  intro x hx
  have hj : x ∈ B ∩ assembly L S D := ⟨hx.1,hc hx.2⟩
  rw [assembly_boundary L S B D hD hclosed] at hj
  exact hj

theorem boundary_combined_closed (L : I → Set (Rule X R)) (S : Finset R)
    (B A : Set X) (i : I) :
    B ∩ closure (L i) S (B ∩ closure (combined L) S A) ⊆
      B ∩ closure (combined L) S A := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have hl : L i ⊆ combined L := fun r hr => ⟨i,hr⟩
  have hh := derives_mono hl (fun _ h => h) (fun _ h => h) hx.2
  exact derives_cut (fun y hy => hy.2) hh

end Seam

section Private
variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

def JointPQ (G : Finset P → Finset Q → T → Prop)
    (S : Finset P) (V : Finset Q) (F : Finset T) : Prop :=
  ∀ t ∈ F, G S V t

def NativeBudget (G : Finset P → Finset Q → T → Prop)
    (w : P → ℕ) (v : Q → ℕ) (F : Finset T) (U : Finset P) (b : ℕ) : Prop :=
  ∃ S V, JointPQ G S V F ∧ residual w S U + cost v V ≤ b

def FullBudget (G : Finset P → Finset Q → T → Prop)
    (w : P → ℕ) (v : Q → ℕ) (F : Finset T) (U : Finset P) (b : ℕ) : Prop :=
  ∃ S V, JointPQ G S V F ∧ cost w (S ∪ U) + cost v V ≤ b

theorem full_native_budget_iff
    (G : Finset P → Finset Q → T → Prop) (w : P → ℕ) (v : Q → ℕ)
    (F : Finset T) (U : Finset P) (b : ℕ) :
    FullBudget G w v F U b ↔ ∃ d, NativeBudget G w v F U d ∧ cost w U + d ≤ b := by
  constructor
  · rintro ⟨S,V,hs,hw⟩
    rw [union_cost] at hw
    exact ⟨residual w S U + cost v V,⟨S,V,hs,le_rfl⟩,by omega⟩
  · rintro ⟨d,⟨S,V,hs,hw⟩,hd⟩
    exact ⟨S,V,hs,by rw [union_cost]; omega⟩

theorem credit_cancel
    (G : Finset P → Finset Q → T → Prop) (w : P → ℕ) (v : Q → ℕ)
    (F : Finset T) (U : Finset P) (d : ℕ) :
    FullBudget G w v F U (cost w U + d) ↔ NativeBudget G w v F U d := by
  constructor <;> rintro ⟨S,V,hs,hw⟩ <;> refine ⟨S,V,hs,?_⟩
  · rw [union_cost] at hw
    omega
  · rw [union_cost]
    omega

variable {Q' : Type*} [DecidableEq Q']

theorem private_context_equiv
    (G : Finset P → Finset Q → T → Prop) (H : Finset P → Finset Q' → T → Prop)
    (w : P → ℕ) (v : Q → ℕ) (v' : Q' → ℕ)
    (h : ∀ F U d, NativeBudget G w v F U d ↔ NativeBudget H w v' F U d)
    (F : Finset T) (U : Finset P) (b : ℕ) :
    FullBudget G w v F U b ↔ FullBudget H w v' F U b := by
  rw [full_native_budget_iff, full_native_budget_iff]
  constructor <;> rintro ⟨d,hd,hb⟩
  · exact ⟨d,(h F U d).mp hd,hb⟩
  · exact ⟨d,(h F U d).mpr hd,hb⟩

theorem private_signature_exact
    (G : Finset P → Finset Q → T → Prop) (H : Finset P → Finset Q' → T → Prop)
    (w : P → ℕ) (v : Q → ℕ) (v' : Q' → ℕ)
    (h : ∀ F U b, FullBudget G w v F U b ↔ FullBudget H w v' F U b)
    (F : Finset T) (U : Finset P) (d : ℕ) :
    NativeBudget G w v F U d ↔ NativeBudget H w v' F U d :=
  (credit_cancel G w v F U d).symm.trans ((h F U _).trans (credit_cancel H w v' F U d))

end Private

theorem cost_equal_union_congruence_inj
    (w : R → ℕ) (hpos : ∀ r, 0 < w r)
    (S V : Finset R) (_h : cost w S = cost w V)
    (hcong : ∀ U, cost w (S ∪ U) = cost w (V ∪ U)) : S = V := by
  apply Finset.Subset.antisymm
  · have hh := hcong V
    rw [Finset.union_self,union_cost] at hh
    exact (residual_zero_iff w hpos S V).mp (by omega)
  · have hh := hcong S
    rw [Finset.union_self,union_cost] at hh
    exact (residual_zero_iff w hpos V S).mp (by omega)

theorem one_scalar_congruence_iff_injective
    (w : R → ℕ) (hpos : ∀ r, 0 < w r) :
    (∀ S V : Finset R, cost w S = cost w V →
      ∀ U : Finset R, cost w (S ∪ U) = cost w (V ∪ U)) ↔ Function.Injective (cost w) := by
  constructor
  · intro h S V he
    exact cost_equal_union_congruence_inj w hpos S V he (h S V he)
  · intro h S V he U
    rw [h he]


end O8Resources
