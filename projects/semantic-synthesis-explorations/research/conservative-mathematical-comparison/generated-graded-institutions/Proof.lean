import Mathlib
open Set BigOperators
namespace GradedFibreFlattening

def fibImg {A B C : Type*} (p : A → B) (r : A → C) (b : B) : Set C :=
  {c | ∃ a, p a = b ∧ r a = c}

def compSet {A B C : Type*} (m : A → B → C) (S : Set A) (T : Set B) : Set C :=
  {c | ∃ a ∈ S, ∃ b ∈ T, m a b = c}

theorem native_covered {A B C : Type*} (p : A → B) (r : A → C) (a : A) :
    r a ∈ fibImg p r (p a) := by
  exact ⟨a, rfl, rfl⟩

theorem fib_least {A B C : Type*} (p : A → B) (r : A → C) (F : B → Set C) :
    (∀ b, fibImg p r b ⊆ F b) ↔ (∀ a, r a ∈ F (p a)) := by
  constructor
  · intro h a
    exact h _ (native_covered p r a)
  · intro h b c hc
    obtain ⟨a, ha, hc⟩ := hc
    simpa [ha, hc] using h a

theorem fib_nonempty_iff {A B C : Type*} (p : A → B) (r : A → C) (b : B) :
    (fibImg p r b).Nonempty ↔ ∃ a, p a = b := by
  constructor
  · rintro ⟨_, a, h, _⟩
    exact ⟨a, h⟩
  · rintro ⟨a,h⟩
    exact ⟨r a,a,h,rfl⟩

theorem compSet_mono {A B C : Type*} (m : A → B → C) {S S' : Set A} {T T' : Set B}
    (hS : S ⊆ S') (hT : T ⊆ T') : compSet m S T ⊆ compSet m S' T' := by
  rintro c ⟨a, ha, b, hb, rfl⟩
  exact ⟨a,hS ha,b,hT hb,rfl⟩

theorem typed_lax {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃) (mC : C₁ → C₂ → C₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃)
    (r₁ : A₁ → C₁) (r₂ : A₂ → C₂) (r₃ : A₃ → C₃)
    (hp : ∀ x y, p₃ (mA x y) = mB (p₁ x) (p₂ y))
    (hr : ∀ x y, r₃ (mA x y) = mC (r₁ x) (r₂ y)) (u : B₁) (v : B₂) :
    compSet mC (fibImg p₁ r₁ u) (fibImg p₂ r₂ v) ⊆ fibImg p₃ r₃ (mB u v) := by
  rintro z ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨mA a b, by rw [hp,ha,hb],hr a b⟩

def liftsFact {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃) (u : B₁) (v : B₂) : Prop :=
  ∀ a, p₃ a = mB u v → ∃ x y, p₁ x = u ∧ p₂ y = v ∧ mA x y = a

theorem typed_strict_of_lift {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*}
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃) (mC : C₁ → C₂ → C₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃)
    (r₁ : A₁ → C₁) (r₂ : A₂ → C₂) (r₃ : A₃ → C₃)
    (hp : ∀ x y, p₃ (mA x y) = mB (p₁ x) (p₂ y))
    (hr : ∀ x y, r₃ (mA x y) = mC (r₁ x) (r₂ y))
    (u : B₁) (v : B₂) (hl : liftsFact mA mB p₁ p₂ p₃ u v) :
    compSet mC (fibImg p₁ r₁ u) (fibImg p₂ r₂ v) = fibImg p₃ r₃ (mB u v) := by
  apply le_antisymm (typed_lax mA mB mC p₁ p₂ p₃ r₁ r₂ r₃ hp hr u v)
  rintro z ⟨a, ha, rfl⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := hl a ha
  exact ⟨r₁ x,⟨x,hx,rfl⟩,r₂ y,⟨y,hy,rfl⟩,by rw [←hr,hxy]⟩

theorem typed_strict_reflects_lift {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃) (u : B₁) (v : B₂)
    (h : fibImg p₃ id (mB u v) ⊆ compSet mA (fibImg p₁ id u) (fibImg p₂ id v)) :
    liftsFact mA mB p₁ p₂ p₃ u v := by
  intro a ha
  obtain ⟨x,⟨x',hx,hxx⟩,y,⟨y',hy,hyy⟩,hxy⟩ := h ⟨a,ha,rfl⟩
  change x' = x at hxx
  change y' = y at hyy
  subst x
  subst y
  exact ⟨x',y',hx,hy,hxy⟩

theorem typed_strict_iff_lift {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃)
    (hp : ∀ x y, p₃ (mA x y) = mB (p₁ x) (p₂ y)) (u : B₁) (v : B₂) :
    compSet mA (fibImg p₁ id u) (fibImg p₂ id v) = fibImg p₃ id (mB u v) ↔
    liftsFact mA mB p₁ p₂ p₃ u v := by
  constructor
  · intro h
    exact typed_strict_reflects_lift mA mB p₁ p₂ p₃ u v h.ge
  · exact typed_strict_of_lift mA mB mA p₁ p₂ p₃ id id id hp (fun _ _ => rfl) u v

theorem identity_fibre_iff {A B : Type*} [One A] [One B]
    (p : A → B) (hp : p 1 = 1) :
    fibImg p id 1 = {1} ↔ ∀ a, p a = 1 → a = 1 := by
  constructor
  · intro h a ha
    have hh : a ∈ fibImg p id 1 := ⟨a,ha,rfl⟩
    rw [h] at hh
    exact hh
  · intro h
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact h b hb
    · intro ha
      have hh : a = 1 := ha
      subst a
      exact ⟨1,hp,rfl⟩

theorem cap_fibre_iff {A B C : Type*} (p : A → B) (r : A → C)
    (b : B) (K : Set C) :
    fibImg p r b ⊆ K ↔ ∀ a, p a = b → r a ∈ K := by
  constructor
  · intro h a ha
    exact h ⟨a,ha,rfl⟩
  · rintro h c ⟨a,ha,rfl⟩
    exact h a ha

theorem failed_cap_has_native_witness {A B C : Type*} (p : A → B) (r : A → C)
    (b : B) (K : Set C) (bad : ¬ fibImg p r b ⊆ K) :
    ∃ a, p a = b ∧ r a ∉ K := by
  classical
  rw [cap_fibre_iff] at bad
  push_neg at bad
  exact bad

def gradeJoin {A B L : Type*} [CompleteLattice L] (p : A → B) (ρ : A → L) (b : B) : L :=
  sSup (fibImg p ρ b)

theorem gradeJoin_ge_native {A B L : Type*} [CompleteLattice L]
    (p : A → B) (ρ : A → L) (a : A) :
    ρ a ≤ gradeJoin p ρ (p a) := by
  exact le_sSup (native_covered p ρ a)

theorem gradeJoin_least {A B L : Type*} [CompleteLattice L]
    (p : A → B) (ρ : A → L) (F : B → L) :
    (∀ b, gradeJoin p ρ b ≤ F b) ↔ ∀ a, ρ a ≤ F (p a) := by
  constructor
  · intro h a
    exact (gradeJoin_ge_native p ρ a).trans (h _)
  · intro h b
    apply sSup_le
    rintro c ⟨a,ha,rfl⟩
    simpa [ha] using h a

theorem gradeJoin_cap {A B L : Type*} [CompleteLattice L]
    (p : A → B) (ρ : A → L) (b : B) (cap : L) :
    gradeJoin p ρ b ≤ cap ↔ ∀ a, p a = b → ρ a ≤ cap := by
  constructor
  · intro h a ha
    exact (le_sSup (show ρ a ∈ fibImg p ρ b from ⟨a,ha,rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro c ⟨a,ha,rfl⟩
    exact h a ha

theorem gradeJoin_bad_native {A B L : Type*} [CompleteLattice L]
    (p : A → B) (ρ : A → L) (b : B) (cap : L)
    (h : ¬ gradeJoin p ρ b ≤ cap) : ∃ a, p a = b ∧ ¬ ρ a ≤ cap := by
  classical
  rw [gradeJoin_cap] at h
  push_neg at h
  exact h

theorem typed_grade_lax {A₁ A₂ A₃ B₁ B₂ B₃ L₁ L₂ L₃ : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₃]
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃) (mL : L₁ → L₂ → L₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃)
    (r₁ : A₁ → L₁) (r₂ : A₂ → L₂) (r₃ : A₃ → L₃)
    (hp : ∀ x y, p₃ (mA x y) = mB (p₁ x) (p₂ y))
    (hr : ∀ x y, mL (r₁ x) (r₂ y) ≤ r₃ (mA x y))
    (hs : ∀ (S : Set L₁) (T : Set L₂), mL (sSup S) (sSup T) ≤ sSup (compSet mL S T))
    (u : B₁) (v : B₂) :
    mL (gradeJoin p₁ r₁ u) (gradeJoin p₂ r₂ v) ≤ gradeJoin p₃ r₃ (mB u v) := by
  apply (hs _ _).trans
  apply sSup_le
  rintro z ⟨a,⟨x,hx,rfl⟩,b,⟨y,hy,rfl⟩,rfl⟩
  exact (hr x y).trans (le_sSup (show r₃ (mA x y) ∈ fibImg p₃ r₃ (mB u v) from
    ⟨mA x y,by rw [hp,hx,hy],rfl⟩))

theorem typed_grade_strict {A₁ A₂ A₃ B₁ B₂ B₃ L₁ L₂ L₃ : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] [CompleteLattice L₃]
    (mA : A₁ → A₂ → A₃) (mB : B₁ → B₂ → B₃) (mL : L₁ → L₂ → L₃)
    (p₁ : A₁ → B₁) (p₂ : A₂ → B₂) (p₃ : A₃ → B₃)
    (r₁ : A₁ → L₁) (r₂ : A₂ → L₂) (r₃ : A₃ → L₃)
    (hp : ∀ x y, p₃ (mA x y) = mB (p₁ x) (p₂ y))
    (hr : ∀ x y, mL (r₁ x) (r₂ y) = r₃ (mA x y))
    (hs : ∀ (S : Set L₁) (T : Set L₂), mL (sSup S) (sSup T) = sSup (compSet mL S T))
    (u : B₁) (v : B₂) (hl : liftsFact mA mB p₁ p₂ p₃ u v) :
    mL (gradeJoin p₁ r₁ u) (gradeJoin p₂ r₂ v) = gradeJoin p₃ r₃ (mB u v) := by
  unfold gradeJoin
  rw [hs, typed_strict_of_lift mA mB mL p₁ p₂ p₃ r₁ r₂ r₃ hp
    (fun x y => (hr x y).symm) u v hl]

theorem grade_change_exact {A B L K : Type*} [CompleteLattice L] [CompleteLattice K]
    (p : A → B) (r : A → L) (q : L → K) (b : B)
    (h : ∀ S : Set L, q (sSup S) = sSup (q '' S)) :
    q (gradeJoin p r b) = gradeJoin p (q ∘ r) b := by
  unfold gradeJoin
  rw [h]
  congr 1
  ext c
  constructor
  · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨r a,⟨a,ha,rfl⟩,rfl⟩

theorem grade_change_lax {A B L K : Type*} [CompleteLattice L] [CompleteLattice K]
    (p : A → B) (r : A → L) (q : L → K) (b : B) (h : Monotone q) :
    gradeJoin p (q ∘ r) b ≤ q (gradeJoin p r b) := by
  apply sSup_le
  rintro c ⟨a,ha,rfl⟩
  exact h (le_sSup (show r a ∈ fibImg p r b from ⟨a,ha,rfl⟩))

theorem single_value_iff {A B C : Type*} (p : A → B) (r : A → C)
    (b : B) (c : C) :
    fibImg p r b = {c} ↔ (∃ a, p a = b) ∧ ∀ a, p a = b → r a = c := by
  constructor
  · intro h
    have hm : c ∈ fibImg p r b := by rw [h]; exact mem_singleton _
    obtain ⟨a,ha,hac⟩ := hm
    refine ⟨⟨a,ha⟩,?_⟩
    intro x hx
    have hh : r x ∈ fibImg p r b := ⟨x,hx,rfl⟩
    rw [h] at hh
    exact hh
  · rintro ⟨⟨a,ha⟩,h⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact h y hy
    · intro hx
      exact ⟨a,ha,(h a ha).trans hx.symm⟩

theorem fibrewise_factor_unique {A B C : Type*} (p : A → B) (r : A → C)
    (hp : Function.Surjective p) (f g : B → C)
    (hf : ∀ a, f (p a) = r a) (hg : ∀ a, g (p a) = r a) : f = g := by
  funext b
  obtain ⟨a,rfl⟩ := hp b
  rw [hf,hg]

theorem quotient_factor_monoid {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
    (p : A →* B) (r : A →* C) (hp : Function.Surjective p)
    (f : B → C) (hf : ∀ a, f (p a) = r a) :
    ∃ g : B →* C, ∀ b, g b = f b := by
  refine ⟨{toFun := f, map_one' := ?_, map_mul' := ?_}, fun _ => rfl⟩
  · simpa using hf 1
  · intro b c
    obtain ⟨x,rfl⟩ := hp b
    obtain ⟨y,rfl⟩ := hp c
    rw [←map_mul,hf,hf,hf,map_mul]

theorem closure_cap {A : Type*} (H : Set A → Set A)
    (he : ∀ S, S ⊆ H S) (hm : Monotone H)
    {S K : Set A} (hk : H K = K) : H S ⊆ K ↔ S ⊆ K := by
  constructor
  · exact fun h => (he S).trans h
  · intro h
    simpa [hk] using hm h

theorem closure_bad_raw {A : Type*} (H : Set A → Set A)
    (he : ∀ S, S ⊆ H S) (hm : Monotone H)
    {S K : Set A} (hk : H K = K) (h : ¬ H S ⊆ K) : ∃ a ∈ S, a ∉ K := by
  classical
  rw [closure_cap H he hm hk] at h
  by_contra hn
  push_neg at hn
  exact h hn

def boundProfile {A T : Type*} (test : T → A → ℝ) (K : Set A) (t : T) (v : ℝ) : Prop :=
  ∀ x ∈ K, test t x ≤ v

def testHull {A T : Type*} (test : T → A → ℝ) (K : Set A) : Set A :=
  {x | ∀ t v, boundProfile test K t v → test t x ≤ v}

theorem testHull_extensive {A T : Type*} (test : T → A → ℝ) (K : Set A) :
    K ⊆ testHull test K := by
  intro x hx t v h
  exact h x hx

theorem testHull_monotone {A T : Type*} (test : T → A → ℝ) :
    Monotone (testHull test) := by
  intro K L h x hx t v ht
  exact hx t v (fun z hz => ht z (h hz))

theorem testHull_bound_exact {A T : Type*} (test : T → A → ℝ) (K : Set A) (t : T) (v : ℝ) :
    boundProfile test (testHull test K) t v ↔ boundProfile test K t v := by
  constructor
  · intro h x hx
    exact h x (testHull_extensive test K hx)
  · intro h x hx
    exact hx t v h

theorem testHull_idempotent {A T : Type*} (test : T → A → ℝ) (K : Set A) :
    testHull test (testHull test K) = testHull test K := by
  ext x
  constructor
  · intro h t v ht
    exact h t v ((testHull_bound_exact test K t v).mpr ht)
  · intro hx
    exact testHull_extensive test (testHull test K) hx

theorem testHull_same_iff {A T : Type*} (test : T → A → ℝ) (K L : Set A) :
    testHull test K = testHull test L ↔
      ∀ t v, boundProfile test K t v ↔ boundProfile test L t v := by
  constructor
  · intro h t v
    rw [←testHull_bound_exact test K t v,←testHull_bound_exact test L t v,h]
  · intro h
    ext x
    constructor
    · intro hx t v ht
      exact hx t v ((h t v).mpr ht)
    · intro hx t v ht
      exact hx t v ((h t v).mp ht)

theorem testHull_greatest_same {A T : Type*} (test : T → A → ℝ) (K L : Set A)
    (h : ∀ t v, boundProfile test K t v ↔ boundProfile test L t v) :
    L ⊆ testHull test K := by
  rw [(testHull_same_iff test K L).mpr h]
  exact testHull_extensive test L

theorem testHull_bound_union {A T I : Type*} (test : T → A → ℝ)
    (K : I → Set A) (t : T) (v : ℝ) :
    boundProfile test (⋃ i, K i) t v ↔ ∀ i, boundProfile test (K i) t v := by
  constructor
  · intro h i x hx
    exact h x (mem_iUnion.mpr ⟨i,hx⟩)
  · intro h x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact h i x hi

theorem testHull_join_congruence {A T I : Type*} (test : T → A → ℝ)
    (K L : I → Set A) (h : ∀ i, testHull test (K i) = testHull test (L i)) :
    testHull test (⋃ i, K i) = testHull test (⋃ i, L i) := by
  apply (testHull_same_iff test _ _).mpr
  intro t v
  rw [testHull_bound_union,testHull_bound_union]
  exact forall_congr' (fun i => (testHull_same_iff test (K i) (L i)).mp (h i) t v)

theorem testHull_nucleus {A T : Type*} (m : A → A → A) (test : T → A → ℝ)
    (left : ∀ t a, ∃ t', ∀ x, test t' x = test t (m a x))
    (right : ∀ t b, ∃ t', ∀ x, test t' x = test t (m x b))
    (K L : Set A) :
    compSet m (testHull test K) (testHull test L) ⊆ testHull test (compSet m K L) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩ t v hv
  obtain ⟨t₁,ht₁⟩ := left t a
  have hL : boundProfile test L t₁ v := by
    intro y hy
    rw [ht₁]
    obtain ⟨t₂,ht₂⟩ := right t y
    have hK : boundProfile test K t₂ v := by
      intro x hx
      rw [ht₂]
      exact hv _ ⟨x,hx,y,hy,rfl⟩
    simpa only [ht₂] using ha t₂ v hK
  simpa only [ht₁] using hb t₁ v hL

theorem testHull_comp_exact_after_closure {A T : Type*} (m : A → A → A) (test : T → A → ℝ)
    (left : ∀ t a, ∃ t', ∀ x, test t' x = test t (m a x))
    (right : ∀ t b, ∃ t', ∀ x, test t' x = test t (m x b))
    (K L : Set A) :
    testHull test (compSet m (testHull test K) (testHull test L)) =
      testHull test (compSet m K L) := by
  apply le_antisymm
  · have h := testHull_monotone test (testHull_nucleus m test left right K L)
    simpa only [testHull_idempotent] using h
  · exact testHull_monotone test (compSet_mono m (testHull_extensive test K) (testHull_extensive test L))

theorem testHull_comp_congruence {A T : Type*} (m : A → A → A) (test : T → A → ℝ)
    (left : ∀ t a, ∃ t', ∀ x, test t' x = test t (m a x))
    (right : ∀ t b, ∃ t', ∀ x, test t' x = test t (m x b))
    (K K' L L' : Set A) (hK : testHull test K = testHull test K')
    (hL : testHull test L = testHull test L') :
    testHull test (compSet m K L) = testHull test (compSet m K' L') := by
  rw [←testHull_comp_exact_after_closure m test left right K L,
    ←testHull_comp_exact_after_closure m test left right K' L',hK,hL]

def contextTest {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (t : A × T × A) (x : A) : ℝ := test t.2.1 (t.1 * x * t.2.2)

theorem contextTest_left {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (t : A × T × A) (a : A) :
    ∃ t', ∀ x, contextTest test t' x = contextTest test t (a*x) := by
  refine ⟨(t.1*a,t.2.1,t.2.2),?_⟩
  intro x
  simp [contextTest,mul_assoc]

theorem contextTest_right {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (t : A × T × A) (a : A) :
    ∃ t', ∀ x, contextTest test t' x = contextTest test t (x*a) := by
  refine ⟨(t.1,t.2.1,a*t.2.2),?_⟩
  intro x
  simp [contextTest,mul_assoc]

theorem contextTest_refines_original {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (K L : Set A) (h : testHull (contextTest test) K = testHull (contextTest test) L) :
    testHull test K = testHull test L := by
  apply (testHull_same_iff test K L).mpr
  intro t v
  have hh := (testHull_same_iff (contextTest test) K L).mp h (1,t,1) v
  simpa [boundProfile,contextTest] using hh

def sandwich {A : Type*} [Monoid A] (l r : A) (K : Set A) : Set A :=
  (fun x => l*x*r) '' K

theorem contextTest_bound_iff {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (K : Set A) (l : A) (t : T) (r : A) (v : ℝ) :
    boundProfile (contextTest test) K (l,t,r) v ↔ boundProfile test (sandwich l r K) t v := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h y hy
  · intro h x hx
    exact h _ ⟨x,hx,rfl⟩

theorem coarsest_context_congruence {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (E : Set A → Set A → Prop)
    (href : ∀ K L, E K L → testHull test K = testHull test L)
    (hcon : ∀ K L, E K L → ∀ l r, E (sandwich l r K) (sandwich l r L))
    (K L : Set A) (h : E K L) :
    testHull (contextTest test) K = testHull (contextTest test) L := by
  apply (testHull_same_iff (contextTest test) K L).mpr
  rintro ⟨l,t,r⟩ v
  rw [contextTest_bound_iff,contextTest_bound_iff]
  exact (testHull_same_iff test _ _).mp (href _ _ (hcon K L h l r)) t v

theorem testHull_context_congruence {A T : Type*} [Monoid A] (test : T → A → ℝ)
    (K K' L L' : Set A)
    (hK : testHull (contextTest test) K = testHull (contextTest test) K')
    (hL : testHull (contextTest test) L = testHull (contextTest test) L') :
    testHull (contextTest test) (compSet (·*·) K L) =
      testHull (contextTest test) (compSet (·*·) K' L') := by
  exact testHull_comp_congruence _ _ (contextTest_left test) (contextTest_right test) K K' L L' hK hL

def diagonal : Set (ℝ × ℝ) := {p | p.1 = p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1}
def unitSquare : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

theorem diag_subset_square : diagonal ⊆ unitSquare := by
  rintro ⟨x,y⟩ ⟨h,h0,h1⟩
  change x = y at h
  subst y
  exact ⟨h0,h1,h0,h1⟩

theorem same_positive_affine_bounds (a b v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ x ∈ diagonal, a*x.1+b*x.2 ≤ v) ↔
      (∀ x ∈ unitSquare, a*x.1+b*x.2 ≤ v) := by
  constructor
  · intro h x hx
    have hh := h (1,1) (by norm_num [diagonal])
    obtain ⟨h0,h1,h2,h3⟩ := hx
    change a*1+b*1 ≤ v at hh
    nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h3 hb]
  · intro h x hx
    exact h x (diag_subset_square hx)

theorem same_negative_affine_bounds (a b v : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
    (∀ x ∈ diagonal, a*x.1+b*x.2 ≤ v) ↔
      (∀ x ∈ unitSquare, a*x.1+b*x.2 ≤ v) := by
  constructor
  · intro h x hx
    have hh := h (0,0) (by norm_num [diagonal])
    obtain ⟨h0,h1,h2,h3⟩ := hx
    change a*0+b*0 ≤ v at hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha h0,mul_nonpos_of_nonpos_of_nonneg hb h2]
  · intro h x hx
    exact h x (diag_subset_square hx)

theorem tagged_test_separates :
    (∀ x ∈ diagonal, x.1-x.2 ≤ 0) ∧
    ¬ (∀ x ∈ unitSquare, x.1-x.2 ≤ 0) := by
  constructor
  · intro x hx
    exact sub_nonpos.mpr hx.1.le
  · intro h
    have hh := h (1,0) (by norm_num [unitSquare])
    norm_num at hh

theorem rank_one_2row_bounds_same (p f₀ f₁ v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ x ∈ diagonal, p*(x.1*f₀+(1-x.1)*f₁)+(1-p)*(x.2*f₀+(1-x.2)*f₁) ≤ v) ↔
    (∀ x ∈ unitSquare, p*(x.1*f₀+(1-x.1)*f₁)+(1-p)*(x.2*f₀+(1-x.2)*f₁) ≤ v) := by
  have he : ∀ (x : ℝ × ℝ), p*(x.1*f₀+(1-x.1)*f₁)+(1-p)*(x.2*f₀+(1-x.2)*f₁) =
      p*(f₀-f₁)*x.1 + (1-p)*(f₀-f₁)*x.2 + f₁ := by intro x; ring
  simp only [he]
  have hle : ∀ a : ℝ, (a + f₁ ≤ v) ↔ a ≤ v - f₁ := fun a => le_sub_iff_add_le.symm
  simp only [hle]
  by_cases hf : 0 ≤ f₀-f₁
  · exact same_positive_affine_bounds _ _ _ (mul_nonneg hp0 hf) (mul_nonneg (sub_nonneg.mpr hp1) hf)
  · exact same_negative_affine_bounds _ _ _ (mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_not_ge hf))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1) (le_of_not_ge hf))

theorem sum_positive_iff {I : Type*} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 < ∑ i, a i*b i ↔ ∃ i, 0 < a i ∧ 0 < b i := by
  classical
  constructor
  · intro h
    by_contra hh
    push_neg at hh
    have hz : ∀ i, a i*b i = 0 := by
      intro i
      by_cases hia : 0 < a i
      · have hb0 := le_antisymm (hh i hia) (hb i)
        rw [hb0,mul_zero]
      · have ha0 := le_antisymm (le_of_not_gt hia) (ha i)
        rw [ha0,zero_mul]
    simp [hz] at h
  · rintro ⟨i,hia,hib⟩
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => a j*b j)
      (fun j _ => mul_nonneg (ha j) (hb j)) (Finset.mem_univ i)
    exact (mul_pos hia hib).trans_le h

theorem probability_domination_eq {I : Type*} [Fintype I] (a b : I → ℝ)
    (h : ∀ i, a i ≤ b i) (hs : ∑ i,a i = ∑ i,b i) : a = b := by
  classical
  funext i
  apply le_antisymm (h i)
  by_contra hh
  have hp : a i < b i := lt_of_not_ge hh
  have hsum : ∑ i,a i < ∑ i,b i :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i,Finset.mem_univ i,hp⟩
  exact (ne_of_lt hsum) hs

theorem no_common_distinct_probability_upper {I : Type*} [Fintype I] (a b c : I → ℝ)
    (ha : ∑ i,a i = 1) (hb : ∑ i,b i = 1) (hc : ∑ i,c i = 1)
    (hac : ∀ i, a i ≤ c i) (hbc : ∀ i, b i ≤ c i) : a = b := by
  rw [probability_domination_eq a c hac (ha.trans hc.symm),
    probability_domination_eq b c hbc (hb.trans hc.symm)]

theorem exact_evaluation_detects_dirac {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (j : I)
    (h : ∀ f : I → ℝ, (∑ i, a i*f i) = f j) :
    ∀ i, a i = if i=j then 1 else 0 := by
  intro i
  have hh := h (fun k => if k=i then 1 else 0)
  simpa [mul_ite,eq_comm] using hh

theorem row_support_composition {I J K : Type*} [Fintype J]
    (P : I → J → ℝ) (Q : J → K → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hQ : ∀ j k, 0 ≤ Q j k) (i : I) (k : K) :
    0 < ∑ j, P i j*Q j k ↔ ∃ j, 0 < P i j ∧ 0 < Q j k := by
  exact sum_positive_iff (P i) (fun j => Q j k) (hP i) (fun j => hQ j k)

theorem support_union_composition {I J K P Q : Type*} [Fintype J]
    (p : P → I → J → ℝ) (q : Q → J → K → ℝ)
    (hp : ∀ a i j,0 ≤ p a i j) (hq : ∀ b j k,0 ≤ q b j k) (S : Set P) (T : Set Q)
    (i : I) (k : K) :
    (∃ a ∈ S, ∃ b ∈ T, 0 < ∑ j,p a i j*q b j k) ↔
      ∃ j, (∃ a ∈ S,0 < p a i j) ∧ (∃ b ∈ T,0 < q b j k) := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    obtain ⟨j,h1,h2⟩ := (row_support_composition (p a) (q b) (hp a) (hq b) i k).mp h
    exact ⟨j,⟨a,ha,h1⟩,⟨b,hb,h2⟩⟩
  · rintro ⟨j,⟨a,ha,h1⟩,⟨b,hb,h2⟩⟩
    exact ⟨a,ha,b,hb,(row_support_composition (p a) (q b) (hp a) (hq b) i k).mpr ⟨j,h1,h2⟩⟩

def wordEval {A : Type*} {M : Type*} [Monoid M] (ρ : A → M) (w : List A) : M :=
  (w.map ρ).prod

theorem wordEval_append {A M : Type*} [Monoid M] (ρ : A → M) (u v : List A) :
    wordEval ρ (u++v) = wordEval ρ u * wordEval ρ v := by
  simp [wordEval,List.prod_append]

theorem prefix_splice {A B C : Type*} [Monoid B] [Monoid C]
    (p : A → B) (r : A → C) (u v s : List A)
    (hp : wordEval p u = wordEval p (u++v)) (hr : wordEval r u = wordEval r (u++v)) :
    wordEval p (u++s) = wordEval p ((u++v)++s) ∧
    wordEval r (u++s) = wordEval r ((u++v)++s) := by
  simp only [wordEval_append,wordEval_append] at hp hr ⊢
  exact ⟨congrArg (· * wordEval p s) hp, congrArg (· * wordEval r s) hr⟩

theorem exact_word_cap_equiv {A B : Type*} (p : List A → B) (w : List A) (b : B)
    (r : List A → ℝ) (h : ∀ v, 0 < r v ↔ v=w) :
    (∃ v, p v=b ∧ 0 < r v) ↔ p w=b := by
  constructor
  · rintro ⟨v,hv,hr⟩
    simpa [(h v).mp hr] using hv
  · intro hw
    exact ⟨w,hw,(h w).mpr rfl⟩

theorem repair_quotient_forces_collapse {A B : Type*}
    (q : A → B) (factorizable : A → Prop) (f : A) (hf : ¬ factorizable f)
    (repair : ∃ g, factorizable g ∧ q g = q f) :
    ∃ g, g ≠ f ∧ q g = q f := by
  obtain ⟨g,hg,hq⟩ := repair
  refine ⟨g,?_,hq⟩
  intro h
  subst g
  exact hf hg

theorem proof_identity_not_repaired_if_injective {A B : Type*}
    (q : A → B) (factorizable : A → Prop) (f : A) (hf : ¬ factorizable f)
    (hinj : Function.Injective q) : ¬ ∃ g, factorizable g ∧ q g = q f := by
  intro h
  obtain ⟨g,hg,hq⟩ := repair_quotient_forces_collapse q factorizable f hf h
  exact hg (hinj hq)

def consume {A : Type*} [DecidableEq A] (st : Option (List A)) (a : A) : Option (List A) :=
  match st with
  | some (b::bs) => if a=b then some bs else none
  | _ => none

theorem consume_none {A : Type*} [DecidableEq A] (v : List A) :
    v.foldl consume none = none := by
  induction v with
  | nil => rfl
  | cons a v ih => simpa [consume] using ih

theorem consume_exact_suffix {A : Type*} [DecidableEq A] (v w r : List A) :
    v.foldl consume (some w) = some r ↔ w = v ++ r := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih =>
    cases w with
    | nil => simp [consume,consume_none]
    | cons b w =>
      by_cases h : a=b
      · subst b
        simp [consume,ih]
      · simp [consume,h,consume_none,Ne.symm h]

theorem consume_detects_word {A : Type*} [DecidableEq A] (v w : List A) :
    v.foldl consume (some w) = some [] ↔ v = w := by
  rw [consume_exact_suffix]
  simp [eq_comm]

theorem finite_missing_factor_word {A B : Type*} [DecidableEq A] [Monoid B]
    (p : A → B) (w : List A) (u v : B)
    (hw : wordEval p w = u*v)
    (hn : ¬ ∃ x y, x++y=w ∧ wordEval p x=u ∧ wordEval p y=v) :
    (∃ z, wordEval p z=u*v ∧ z.foldl consume (some w)=some []) ∧
      ¬ (∃ x y, wordEval p x=u ∧ wordEval p y=v ∧ (x++y).foldl consume (some w)=some []) := by
  constructor
  · exact ⟨w,hw,(consume_detects_word w w).mpr rfl⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact hn ⟨x,y,(consume_detects_word _ _).mp hxy,hx,hy⟩

theorem normalized_upper_forces_all_values {A : Type*} (K : Set A)
    (val : A → ℝ → ℝ) (U : ℝ → ℝ)
    (hv : ∀ a ∈ K, ∀ f, val a f ≤ U f)
    (hneg : ∀ a ∈ K, ∀ f, val a (-f) = -val a f)
    (huneg : ∀ f, U (-f) = -U f) :
    ∀ a ∈ K, ∀ f, val a f = U f := by
  intro a ha f
  apply le_antisymm (hv a ha f)
  have h := hv a ha (-f)
  rw [hneg a ha,huneg] at h
  exact neg_le_neg_iff.mp h

theorem exact_linear_upper_kernel_unique {I : Type*} [Fintype I] [DecidableEq I]
    (K : Set (I → ℝ)) (U : (I → ℝ) → ℝ)
    (hv : ∀ a ∈ K, ∀ f, ∑ i,a i*f i ≤ U f)
    (hneg : ∀ f, U (fun i => -f i) = -U f) :
    ∀ a ∈ K, ∀ b ∈ K, a=b := by
  intro a ha b hb
  have he : ∀ c ∈ K, ∀ f, ∑ i,c i*f i = U f := by
    intro c hc f
    apply le_antisymm (hv c hc f)
    have h := hv c hc (fun i => -f i)
    simp only [mul_neg,Finset.sum_neg_distrib,hneg] at h
    exact neg_le_neg_iff.mp h
  funext i
  have h := (he a ha (fun j => if j=i then 1 else 0)).trans
    (he b hb (fun j => if j=i then 1 else 0)).symm
  simpa [mul_ite] using h

end GradedFibreFlattening
