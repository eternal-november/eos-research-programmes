import Mathlib
namespace NativeRegularity
universe u v w
section Polarity
variable {A : Type u} {I : Type v}
def Pol (C : I→Set A) (S : Set A) : Set A :=
  {a | ∀ i,S⊆C i → a∈C i}
def Profile (C : I→Set A) (S : Set A) : Set I := {i | S⊆C i}
theorem extensive (C : I→Set A) (S : Set A) : S⊆Pol C S := by
  intro a ha i hi
  exact hi ha
theorem monotone_pol (C : I→Set A) {S T : Set A} (h : S⊆T) :
    Pol C S⊆Pol C T := by
  intro a ha i hi
  exact ha i (h.trans hi)
theorem column_fixed (C : I→Set A) (i : I) : Pol C (C i)=C i :=
  Set.Subset.antisymm (fun _ h=>h i (Set.Subset.refl _)) (extensive C _)
theorem profile_closed (C : I→Set A) (S : Set A) :
    Profile C (Pol C S)=Profile C S := by
  ext i
  change (Pol C S⊆C i) ↔ S⊆C i
  constructor
  · intro h
    exact (extensive C S).trans h
  · intro h a ha
    exact ha i h
theorem idempotent_pol (C : I→Set A) (S : Set A) :
    Pol C (Pol C S)=Pol C S := by
  apply Set.Subset.antisymm _ (extensive C _)
  intro a ha i hi
  exact ha i ((monotone_pol C hi).trans (le_of_eq (column_fixed C i)))
theorem inclusion_iff_profile (C : I→Set A) (S T : Set A) :
    Pol C S⊆Pol C T ↔ Profile C T⊆Profile C S := by
  constructor
  · intro h i hi
    have h1 : Pol C T⊆C i := fun a ha=>ha i hi
    exact (extensive C S).trans (h.trans h1)
  · intro h a ha i hi
    exact ha i (h hi)
theorem equality_iff_profile (C : I→Set A) (S T : Set A) :
    Pol C S=Pol C T ↔ Profile C S=Profile C T := by
  constructor
  · intro h
    rw [← profile_closed C S,← profile_closed C T,h]
  · intro h
    apply Set.Subset.antisymm
    · apply (inclusion_iff_profile C S T).2
      rw [h]
    · apply (inclusion_iff_profile C T S).2
      rw [h]
theorem principal_named (C : I→Set A) (a : A) (L : Set A)
    (i : I) (hi : C i=L) (ha : a∈L)
    (hs : ∀ j,a∈C j→L⊆C j) : Pol C {a}=L := by
  apply Set.Subset.antisymm
  · intro x hx
    have h : {a}⊆C i := by simpa [hi] using ha
    simpa only [hi] using hx i h
  · intro x hx j hj
    exact hs j (hj (by simp)) hx
theorem context_positive (C : I→Set A) (S T : Set A)
    (h : ∀ i,T⊆C i→S⊆C i) : Pol C S⊆Pol C T :=
  (inclusion_iff_profile C S T).2 h
theorem context_negative (C : I→Set A) (S T : Set A) :
    ¬ Pol C S⊆Pol C T ↔ ∃ i,T⊆C i ∧ ¬ S⊆C i := by
  rw [inclusion_iff_profile]
  change (¬ ∀ ⦃i⦄,T⊆C i→S⊆C i) ↔ _
  classical
  push_neg
  rfl
theorem closure_iUnion (C : I→Set A) {K : Type w} (S : K→Set A) :
    Pol C (⋃ i,Pol C (S i))=Pol C (⋃ i,S i) := by
  apply (equality_iff_profile C _ _).2
  ext j
  simp only [Profile,Set.mem_setOf_eq,Set.iUnion_subset_iff]
  constructor
  · intro h k
    exact (extensive C _).trans (h k)
  · intro h k a ha
    exact ha j (h k)
theorem canonical_kernel {B : Type w} (C : I→Set A) (q : Set A→B)
    (D : B→I→Prop) (reflect : ∀ S i, D (q S) i ↔ S⊆C i)
    {S T : Set A} (he : q S=q T) : Pol C S=Pol C T := by
  apply (equality_iff_profile C _ _).2
  ext i
  change S⊆C i ↔ T⊆C i
  rw [← reflect S i,← reflect T i,he]
theorem fixed_profiles_injective (C : I→Set A) :
    Function.Injective (fun S : {S : Set A // Pol C S=S}=>Profile C S.1) := by
  intro S T h
  apply Subtype.ext
  have he := (equality_iff_profile C S.1 T.1).2 h
  simpa only [S.2,T.2] using he
theorem finite_fixed (C : I→Set A) [Finite I] :
    Finite {S : Set A // Pol C S=S} := by
  exact Finite.of_injective _ (fixed_profiles_injective C)
theorem actual_test_join {L : Type w} [CompleteLattice L] (e : A→L)
    (h : I→L) (C : I→Set A) (hc : ∀ i,C i={p | e p≤h i})
    (S T : Set A) (he : (⨆ p : S, e p)=(⨆ p : T,e p)) :
    Pol C S=Pol C T := by
  apply (equality_iff_profile C _ _).2
  ext i
  change S⊆C i ↔ T⊆C i
  rw [hc]
  change (∀ ⦃p⦄,p∈S→e p≤h i) ↔ ∀ ⦃p⦄,p∈T→e p≤h i
  have hS : (∀ ⦃p⦄,p∈S→e p≤h i) ↔ (⨆ p : S,e p)≤h i := by
    simp [iSup_le_iff]
  have hT : (∀ ⦃p⦄,p∈T→e p≤h i) ↔ (⨆ p : T,e p)≤h i := by
    simp [iSup_le_iff]
  rw [hS,hT,he]
end Polarity
section Mixed
variable {P : Type u} {E : Type v} {I : Type w} {J : Type w}
def actSet (a : P→E→E) (S : Set P) (T : Set E) :
    Set E := {z | ∃ p∈S,∃ t∈T,z=a p t}
theorem mixed_sections (C : I→Set P) (D : J→Set E) (a : P→E→E)
    (h1 : ∀ i p,∃ j,D j={t | a p t∈D i})
    (h2 : ∀ i t,∃ j,C j={p | a p t∈D i})
    (S : Set P) (T : Set E) :
    actSet a (Pol C S) (Pol D T)⊆Pol D (actSet a S T) := by
  rintro z ⟨p,hp,t,ht,rfl⟩ i hi
  obtain ⟨j,hj⟩ := h2 i t
  have hs : S⊆C j := by
    intro b hb
    rw [hj]
    obtain ⟨k,hk⟩ := h1 i b
    have hT : T⊆D k := by
      intro s hs
      rw [hk]
      exact hi ⟨b,hb,s,hs,rfl⟩
    simpa only [hk,Set.mem_setOf_eq] using ht k hT
  simpa only [hj,Set.mem_setOf_eq] using hp j hs
theorem mixed_closure (C : I→Set P) (D : J→Set E) (a : P→E→E)
    (h1 : ∀ i p,∃ j,D j={t | a p t∈D i})
    (h2 : ∀ i t,∃ j,C j={p | a p t∈D i})
    (S : Set P) (T : Set E) :
    Pol D (actSet a (Pol C S) (Pol D T))=Pol D (actSet a S T) := by
  apply Set.Subset.antisymm
  · exact (monotone_pol D (mixed_sections C D a h1 h2 S T)).trans (le_of_eq (idempotent_pol D _))
  · apply monotone_pol D
    rintro z ⟨p,hp,t,ht,rfl⟩
    exact ⟨p,extensive C S hp,t,extensive D T ht,rfl⟩
theorem exact_right_slice (D : J→Set E) (a : P→E→E)
    (p : P) (y : E) (L : Set E)
    (h : Pol D {y}=L) {T : Set E}
    (hle : Pol D (actSet a {p} T)⊆Pol D {y}) :
    T⊆{t | a p t∈L} := by
  intro t ht
  have hm : a p t∈Pol D (actSet a {p} T) :=
    extensive D _ ⟨p,by simp,t,ht,rfl⟩
  simpa only [h,Set.mem_setOf_eq] using hle hm
theorem exact_grade_slice (D : J→Set E) (a : P→E→E)
    (x y : E) (L : Set E) (h : Pol D {y}=L) {S : Set P}
    (hle : Pol D (actSet a S {x})⊆Pol D {y}) :
    S⊆{p | a p x∈L} := by
  intro p hp
  have hm : a p x∈Pol D (actSet a S {x}) :=
    extensive D _ ⟨p,hp,x,by simp,rfl⟩
  simpa only [h,Set.mem_setOf_eq] using hle hm
end Mixed
section Monitor
variable {M : Type u} [Monoid M] [PartialOrder M]
variable {Q : Type v} {A : Type w}
variable (δ : Q→A→Q)
inductive Run : Q→Q→Type (max v w)
  | nil (q : Q) : Run q q
  | cons {q r : Q} (a : A) (rest : Run (δ q a) r) : Run q r
def runEval (μ : A→M) {q r : Q} : Run δ q r→M
  | .nil _ => 1
  | .cons a rest => runEval μ rest * μ a
def runAppend {q r s : Q} : Run δ q r→Run δ r s→Run δ q s
  | .nil _, z => z
  | .cons a rest,z => .cons a (runAppend rest z)
theorem run_eval_append (μ : A→M) {q r s : Q} (p : Run δ q r) (z : Run δ r s) :
    runEval δ μ (runAppend δ p z)=runEval δ μ z*runEval δ μ p := by
  induction p with
  | nil => simp [runAppend,runEval]
  | cons a rest ih => simp only [runAppend,runEval,ih,mul_assoc]
theorem bound_paths (μ : A→M) (β : Q→Q→M)
    (hm : ∀ {a b c d : M}, a≤b→c≤d→a*c≤b*d)
    (hd : ∀ q,β q q=1)
    (he : ∀ q a,μ a≤β q (δ q a))
    (hc : ∀ q r s,β r s*β q r≤β q s)
    {q r : Q} (p : Run δ q r) : runEval δ μ p≤β q r := by
  induction p with
  | nil x => simp [runEval,hd]
  | @cons q r a rest ih =>
    exact (hm ih (he q a)).trans (hc q (δ q a) r)
theorem neutral_returns (μ : A→M) (β : Q→Q→M)
    (hm : ∀ {a b c d : M}, a≤b→c≤d→a*c≤b*d)
    (hd : ∀ q,β q q=1) (he : ∀ q a,μ a≤β q (δ q a))
    (hc : ∀ q r s,β r s*β q r≤β q s)
    {q : Q} (p : Run δ q q) : runEval δ μ p≤1 := by
  simpa only [hd] using bound_paths δ μ β hm hd he hc p
theorem deleting_return (μ : A→M)
    (hm : ∀ {a b c d : M}, a≤b→c≤d→a*c≤b*d)
    {q r s : Q} (p : Run δ q r) (e : Run δ r r) (z : Run δ r s)
    (h : runEval δ μ e≤1) :
    runEval δ μ (runAppend δ (runAppend δ p e) z)≤runEval δ μ (runAppend δ p z) := by
  rw [run_eval_append,run_eval_append,run_eval_append]
  have h1 : runEval δ μ e*runEval δ μ p≤runEval δ μ p := by
    simpa using hm h (le_refl (runEval δ μ p))
  exact hm (le_refl _) h1
theorem idempotent_powers (x : M) (h : x*x=x) (n : ℕ) : x^(n+1)=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,h]
theorem inflationary_no_return (x : M) (h : x*x=x) (hn : ¬ x≤1) (n : ℕ) :
    ¬ x^(n+1)≤1 := by rw [idempotent_powers x h n]; exact hn
end Monitor
section Group
variable {G : Type u} [Group G]
theorem charge_product (q r s : G) : (s*r⁻¹)*(r*q⁻¹)=s*q⁻¹ := by group
theorem charge_diagonal (q : G) : q*q⁻¹=1 := by group
theorem charge_return (p q z : G) (h : z*p=q) (he : p=q) : z=1 := by
  rw [← he] at h
  calc z = (z*p)*p⁻¹ := by group
       _ = 1 := by rw [h]; group
theorem inverse_test_distinguishes (g h : G) (hn : g≠h) :
    g*g⁻¹=1 ∧ h*g⁻¹≠1 := by
  constructor
  · group
  · intro he
    apply hn
    calc g = (h*g⁻¹)*g := by rw [he]; simp
         _ = h := by group
theorem identity_recognition_injective {F : Type v} (enc : G→F)
    (τ : F→G→F) (test : F→Prop)
    (hreflect : ∀ g h,test (τ (enc g) h)↔g*h=1) :
    Function.Injective enc := by
  intro g h he
  have ht : test (τ (enc g) g⁻¹) := (hreflect _ _).2 (by group)
  rw [he] at ht
  by_contra hn
  exact (inverse_test_distinguishes g h hn).2 ((hreflect _ _).1 ht)
theorem infinite_group_no_finite_test [Infinite G] {F : Type v} [Finite F]
    (enc : G→F) (τ : F→G→F) (test : F→Prop) :
    ¬ (∀ g h,test (τ (enc g) h)↔g*h=1) := by
  intro hr
  letI : Finite G := Finite.of_injective enc (identity_recognition_injective enc τ test hr)
  exact not_finite G
end Group

section Basis
variable {P : Type u} [Preorder P]
def UpCone (B : Set P) : Set P := {x | ∃ b∈B,b≤x}
theorem upward_cone_mono {B C : Set P} (h : B⊆C) :
    UpCone B⊆UpCone C := by
  rintro x ⟨b,hb,hx⟩
  exact ⟨b,h hb,hx⟩
theorem cone_into_upper {B U : Set P} (h : B⊆U) (hu : IsUpperSet U) :
    UpCone B⊆U := by
  rintro x ⟨b,hb,hx⟩
  exact hu hx (h hb)
theorem candidate_exact_from_basis {B L C : Set P}
    (hupper : IsUpperSet L) (hb : B⊆L) (hc : C=UpCone B) (hmodel : L⊆C) :
    C=L := by
  apply Set.Subset.antisymm _ hmodel
  rw [hc]
  exact cone_into_upper hb hupper
theorem no_strict_upset_chain (wqo : ∀ f : ℕ→P,∃ i j,i<j ∧ f i≤f j)
    (U : ℕ→Set P) (hu : ∀ n,IsUpperSet (U n)) (hm : Monotone U) :
    ¬ (∀ n,U n⊂U (n+1)) := by
  classical
  intro hs
  have hex : ∀ n, ∃ x, x∈U (n+1) ∧ x∉U n := by
    intro n
    by_contra hn
    apply (ne_of_lt (hs n)) _
    apply Set.Subset.antisymm (hm (Nat.le_succ n))
    intro x hx
    by_contra hb
    exact hn ⟨x,hx,hb⟩
  choose x hx hn using hex
  obtain ⟨i,j,hij,hxij⟩ := wqo x
  exact hn j (hu j hxij (hm (Nat.succ_le_of_lt hij) (hx i)))
theorem comparison_preserves_native_tests {L : Type v} [Preorder L]
    (e : P→L) (h : Antitone e) (b : L) : IsUpperSet {p | e p≤b} := by
  intro p q hp hpb
  exact (h hp).trans hpb
end Basis
section FiniteStates
variable {M : Type u} [Monoid M] [PartialOrder M] {F : Type v} [Finite F]
theorem infinite_powers_need_distinct_states (a : M)
    (s : ℕ→F) (h : ∀ i j,i<j→s i=s j→a^(j-i)≤1)
    (hn : ∀ k:ℕ,0<k→¬a^k≤1) : False := by
  have hi : Function.Injective s := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact hn (j-i) (Nat.sub_pos_of_lt hlt) (h i j hlt he)
    · exact hn (i-j) (Nat.sub_pos_of_lt hlt) (h j i hlt he.symm)
  letI : Finite ℕ := Finite.of_injective s hi
  exact not_finite ℕ
end FiniteStates

section Recognizer
variable {A : Type u} {S : Type v}
def readWord (δ : S→A→S) (s : S) (w : List A) : S :=
    w.foldl δ s
theorem read_append (δ : S→A→S) (s : S) (u v : List A) :
    readWord δ s (u++v)=readWord δ (readWord δ s u) v := by
  simp [readWord,List.foldl_append]
def accepts (δ : S→A→S) (s : S) (F : Set S) : Set (List A) :=
    {w | readWord δ s w∈F}
def derivative (L : Set (List A)) (u v : List A) : Set (List A) :=
    {p | u++p++v∈L}
theorem derivative_pair (δ : S→A→S) (s : S) (F : Set S) (u v : List A) :
    derivative (accepts δ s F) u v=
    accepts δ (readWord δ s u) {t | readWord δ t v∈F} := by
  ext p
  simp only [derivative,accepts,Set.mem_setOf_eq,read_append]
theorem finite_derivative_range (δ : S→A→S) (s : S) (F : Set S) [Finite S] :
    (Set.range (fun uv : List A×List A=>derivative (accepts δ s F) uv.1 uv.2)).Finite := by
  have hf : (Set.range (fun p : S×Set S=>accepts δ p.1 p.2)).Finite :=
    Set.finite_range _
  apply hf.subset
  rintro L ⟨⟨u,v⟩,rfl⟩
  exact ⟨⟨readWord δ s u,{t | readWord δ t v∈F}⟩,(derivative_pair δ s F u v).symm⟩
end Recognizer
end NativeRegularity
