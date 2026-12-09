import Mathlib
namespace NativeOptimization
variable {P Q R W V : Type*}
def LB [Preorder P] (A : Set P) : Set P := {p | ∀ a ∈ A, p ≤ a}
def UB [Preorder P] (A : Set P) : Set P := {p | ∀ a ∈ A, a ≤ p}
def UC [Preorder P] (A : Set P) : Set P := UB (LB A)
def Bounds [Preorder Q] (f : P → Q) (A : Set P) : Set Q :=
  {q | ∀ a ∈ A, q ≤ f a}
def Best [Preorder Q] (f : W → Q) (A : Set W) (w : W) : Prop :=
  w ∈ A ∧ ∀ v ∈ A, f w ≤ f v
theorem subset_uc [Preorder P] (A : Set P) : A ⊆ UC A := by
  intro a ha p hp
  exact hp a ha
theorem uc_mono [Preorder P] {A B : Set P} (h : A ⊆ B) : UC A ⊆ UC B := by
  intro p hp q hq
  exact hp q (fun a ha => hq a (h ha))
theorem lb_uc [Preorder P] (A : Set P) : LB (UC A) = LB A := by
  ext p
  constructor
  · intro h a ha
    exact h a (subset_uc A ha)
  · intro h a ha
    exact ha p h
theorem uc_idem [Preorder P] (A : Set P) : UC (UC A) = UC A := by
  change UB (LB (UC A)) = UB (LB A)
  rw [lb_uc]
theorem bounds_eq_lb [Preorder P] (A : Set P) : Bounds id A = LB A := rfl
theorem bounds_antitone [Preorder Q] (f : P → Q) {A B : Set P}
    (h : A ⊆ B) : Bounds f B ⊆ Bounds f A := by
  intro q hq a ha
  exact hq a (h ha)
def Stable [Preorder P] [Preorder Q] (f : P → Q) : Prop :=
  ∀ A, Bounds f (UC A) = Bounds f A
theorem stable_iff_inverse_upper_cut [Preorder P] [Preorder Q] (f : P → Q) :
    Stable f ↔ ∀ q, UC {p | q ≤ f p} = {p | q ≤ f p} := by
  constructor
  · intro h q
    apply Set.Subset.antisymm
    · intro p hp
      have hb : q ∈ Bounds f {p | q ≤ f p} := by
        intro a ha
        exact ha
      rw [← h {p | q ≤ f p}] at hb
      exact hb p hp
    · exact subset_uc _
  · intro h A
    apply Set.Subset.antisymm
    · exact bounds_antitone f (subset_uc A)
    · intro q hq a ha
      have hu : A ⊆ {p | q ≤ f p} := by
        intro p hp
        exact hq p hp
      have hh := uc_mono hu ha
      rw [h q] at hh
      exact hh
theorem stable_factors_bounds [Preorder P] [Preorder Q] {f : P → Q}
    (h : Stable f) {A B : Set P} (e : LB A = LB B) :
    Bounds f A = Bounds f B := by
  have hu : UC A = UC B := by unfold UC; rw [e]
  rw [← h A, ← h B, hu]
theorem bounds_factor_iff_stable [Preorder P] [Preorder Q] (f : P → Q) :
    (∀ A B, LB A = LB B → Bounds f A = Bounds f B) ↔ Stable f := by
  constructor
  · intro h A
    exact h _ _ (lb_uc A)
  · intro h A B e
    exact stable_factors_bounds h e
theorem bounds_image [Preorder Q] [Preorder R] (f : P → Q) (g : Q → R) (A : Set P) :
    Bounds g (f '' A) = Bounds (g ∘ f) A := by
  ext r
  constructor
  · intro h a ha
    exact h (f a) ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha
theorem lb_image [Preorder Q] (f : P → Q) (A : Set P) :
    LB (f '' A) = Bounds f A := by
  ext q
  constructor
  · intro h a ha
    exact h _ ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha
theorem stable_comp [Preorder P] [Preorder Q] [Preorder R]
    {f : P → Q} {g : Q → R} (hf : Stable f) (hg : Stable g) :
    Stable (g ∘ f) := by
  intro A
  rw [← bounds_image, ← bounds_image]
  apply stable_factors_bounds hg
  rw [lb_image, lb_image, hf A]
theorem right_adjoint_stable [Preorder P] [Preorder Q] (f : P → Q) (l : Q → P)
    (adj : ∀ q p, l q ≤ p ↔ q ≤ f p) : Stable f := by
  rw [stable_iff_inverse_upper_cut]
  intro q
  apply Set.Subset.antisymm
  · intro p hp
    apply (adj q p).mp
    apply hp (l q)
    intro a ha
    exact (adj q a).mpr ha
  · exact subset_uc _
theorem best_embedding [Preorder P] [Preorder Q] (e : P → Q)
    (he : ∀ x y, e x ≤ e y ↔ x ≤ y) (f : W → P) (A : Set W) (w : W) :
    Best (e ∘ f) A w ↔ Best f A w := by
  constructor
  · rintro ⟨hw,h⟩
    exact ⟨hw,fun v hv => (he _ _).mp (h v hv)⟩
  · rintro ⟨hw,h⟩
    exact ⟨hw,fun v hv => (he _ _).mpr (h v hv)⟩
theorem best_two_iff [Preorder P] (x y : P) :
    Best id {x,y} x ↔ x ≤ y := by
  simp [Best, Set.mem_insert_iff, Set.mem_singleton_iff]
theorem all_best_iff_embedding [Preorder P] [Preorder Q] (e : P → Q) :
    (∀ A x, Best e A x ↔ Best id A x) ↔
    (∀ x y, e x ≤ e y ↔ x ≤ y) := by
  constructor
  · intro h x y
    have hh := h {x,y} x
    simpa [Best, Set.mem_insert_iff, Set.mem_singleton_iff] using hh
  · intro he A x
    exact best_embedding e he id A x
def PairBest [Preorder R] (F : P → Q → R) (A : Set P) (B : Set Q) (x : P) (y : Q) :=
  x ∈ A ∧ y ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, F x y ≤ F a b
def PairLaw [Preorder P] [Preorder Q] [Preorder R] (F : P → Q → R) :=
  ∀ A B x y, PairBest F A B x y ↔ Best id A x ∧ Best id B y
theorem pair_law_of_sections [Preorder P] [Preorder Q] [Preorder R]
    (F : P → Q → R)
    (hx : ∀ y x a, F x y ≤ F a y ↔ x ≤ a)
    (hy : ∀ x y b, F x y ≤ F x b ↔ y ≤ b) : PairLaw F := by
  intro A B x y
  constructor
  · rintro ⟨hA,hB,h⟩
    exact ⟨⟨hA,fun a ha => (hx y x a).mp (h a ha y hB)⟩,
      ⟨hB,fun b hb => (hy x y b).mp (h x hA b hb)⟩⟩
  · rintro ⟨⟨hA,ha⟩,⟨hB,hb⟩⟩
    refine ⟨hA,hB,?_⟩
    intro a hA' b hB'
    exact le_trans ((hx y x a).mpr (ha a hA')) ((hy a y b).mpr (hb b hB'))
theorem pair_law_iff_sections [Preorder P] [Preorder Q] [Preorder R]
    (F : P → Q → R) :
    PairLaw F ↔ ((∀ y x a, F x y ≤ F a y ↔ x ≤ a) ∧
      (∀ x y b, F x y ≤ F x b ↔ y ≤ b)) := by
  constructor
  · intro h
    constructor
    · intro y x a
      have hh := h {x,a} {y} x y
      simpa [PairBest, Best, Set.mem_insert_iff, Set.mem_singleton_iff] using hh
    · intro x y b
      have hh := h {x} {y,b} x y
      simpa [PairBest, Best, Set.mem_insert_iff, Set.mem_singleton_iff] using hh
  · rintro ⟨hx,hy⟩
    exact pair_law_of_sections F hx hy
def PairBounds [Preorder R] (F : P → Q → R) (A : Set P) (B : Set Q) : Set R :=
  {r | ∀ a ∈ A, ∀ b ∈ B, r ≤ F a b}
theorem pair_bounds_cut_exact [Preorder P] [Preorder Q] [Preorder R]
    (F : P → Q → R) (hx : ∀ b, Stable (fun a => F a b))
    (hy : ∀ a, Stable (F a)) (A : Set P) (B : Set Q) :
    PairBounds F (UC A) (UC B) = PairBounds F A B := by
  ext r
  constructor
  · intro h a ha b hb
    exact h a (subset_uc A ha) b (subset_uc B hb)
  · intro h a ha b hb
    have h1 : r ∈ Bounds (fun a => F a b) A := by
      intro x hx'
      have h2 : r ∈ Bounds (F x) B := h x hx'
      rw [← hy x B] at h2
      exact h2 b hb
    rw [← hx b A] at h1
    exact h1 a ha
theorem bounds_union [Preorder Q] (f : W → Q) (A B : Set W) :
    Bounds f (A ∪ B) = Bounds f A ∩ Bounds f B := by
  ext q
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha),fun b hb => h b (Or.inr hb)⟩
  · rintro ⟨hA,hB⟩ a (ha|hb)
    · exact hA a ha
    · exact hB a hb
theorem best_union_left [Preorder Q] (f : W → Q) (A B : Set W) (w : W) (hw : w ∈ A) :
    Best f (A ∪ B) w ↔ Best f A w ∧ f w ∈ Bounds f B := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨⟨hw,fun a ha => h a (Or.inl ha)⟩,fun b hb => h b (Or.inr hb)⟩
  · rintro ⟨⟨_,hA⟩,hB⟩
    exact ⟨Or.inl hw,fun v hv => hv.elim (hA v) (hB v)⟩
theorem best_surjective_pullback [Preorder Q] (r : W → V) (hr : Function.Surjective r)
    (f : V → Q) (B : Set V) (w : W) :
    Best (f ∘ r) (r ⁻¹' B) w ↔ Best f B (r w) := by
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,?_⟩
    intro v hv
    obtain ⟨u,rfl⟩ := hr v
    exact h u hv
  · rintro ⟨hw,h⟩
    exact ⟨hw,fun u hu => h (r u) hu⟩
theorem best_surjective_image [Preorder Q] (r : W → V) (hr : Function.Surjective r)
    (f : V → Q) (B : Set V) :
    r '' {w | Best (f ∘ r) (r ⁻¹' B) w} = {v | Best f B v} := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (best_surjective_pullback r hr f B w).mp hw
  · intro hv
    obtain ⟨w,rfl⟩ := hr v
    exact ⟨w,(best_surjective_pullback r hr f B w).mpr hv,rfl⟩
theorem max_loses_optimizer_witness :
    PairBest (fun x y : ℕ => max x y) {0,1} {1} 1 1 ∧
      ¬ Best id ({0,1} : Set ℕ) 1 := by
  norm_num [PairBest, Best, Set.mem_insert_iff, Set.mem_singleton_iff]
theorem negative_ints_no_best (n : ℤ) : ¬ Best id {z : ℤ | z < 0} n := by
  rintro ⟨hn,h⟩
  change n < 0 at hn
  have hh := h (n-1) (by dsimp; omega)
  dsimp at hh
  omega
theorem zero_is_best_singleton : Best id ({0} : Set ℤ) 0 := by
  simp [Best]
theorem discarded_nonattainment_creates_false_optimum :
    ¬ Best id ({z : ℤ | z < 0} ∪ {0}) 0 := by
  rintro ⟨_,h⟩
  have hh := h (-1) (by left; norm_num)
  norm_num at hh

def StableNE [Preorder P] [Preorder Q] (f : P → Q) : Prop :=
  ∀ A : Set P, A.Nonempty → Bounds f (UC A) = Bounds f A
theorem stable_ne_iff_inverse_upper_cut [Preorder P] [Preorder Q] (f : P → Q) :
    StableNE f ↔ ∀ q, ({p | q ≤ f p} : Set P).Nonempty →
      UC {p | q ≤ f p} = {p | q ≤ f p} := by
  constructor
  · intro h q hn
    apply Set.Subset.antisymm
    · intro p hp
      have hb : q ∈ Bounds f {p | q ≤ f p} := by intro a ha; exact ha
      rw [← h {p | q ≤ f p} hn] at hb
      exact hb p hp
    · exact subset_uc _
  · intro h A hn
    apply Set.Subset.antisymm
    · exact bounds_antitone f (subset_uc A)
    · intro q hq a ha
      have hu : A ⊆ {p | q ≤ f p} := by intro p hp; exact hq p hp
      obtain ⟨a0,ha0⟩ := hn
      have hh := uc_mono hu ha
      rw [h q ⟨a0,hu ha0⟩] at hh
      exact hh
theorem stable_ne_factors_bounds [Preorder P] [Preorder Q] {f : P → Q}
    (h : StableNE f) {A B : Set P} (ha : A.Nonempty) (hb : B.Nonempty)
    (e : LB A = LB B) : Bounds f A = Bounds f B := by
  have hu : UC A = UC B := by unfold UC; rw [e]
  rw [← h A ha, ← h B hb, hu]
theorem stable_ne_comp [Preorder P] [Preorder Q] [Preorder R]
    {f : P → Q} {g : Q → R} (hf : StableNE f) (hg : StableNE g) :
    StableNE (g ∘ f) := by
  intro A ha
  rw [← bounds_image, ← bounds_image]
  apply stable_ne_factors_bounds hg
  · obtain ⟨a,ha'⟩ := ha
    exact ⟨f a,⟨a,subset_uc A ha',rfl⟩⟩
  · exact ha.image f
  · rw [lb_image, lb_image,hf A ha]
theorem pair_bounds_cut_ne_exact [Preorder P] [Preorder Q] [Preorder R]
    (F : P → Q → R) (hx : ∀ b, StableNE (fun a => F a b))
    (hy : ∀ a, StableNE (F a)) (A : Set P) (B : Set Q)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    PairBounds F (UC A) (UC B) = PairBounds F A B := by
  ext r
  constructor
  · intro h a ha' b hb'
    exact h a (subset_uc A ha') b (subset_uc B hb')
  · intro h a ha' b hb'
    have h1 : r ∈ Bounds (fun a => F a b) A := by
      intro x hx'
      have h2 : r ∈ Bounds (F x) B := h x hx'
      rw [← hy x B hb] at h2
      exact h2 b hb'
    rw [← hx b A ha] at h1
    exact h1 a ha'
theorem feasible_empty_vs_top_same_cut :
    LB (∅ : Set Bool) = LB {true} := by
  ext p
  simp [LB]


def Survive (rel : P → P → Prop) (A : Set P) : Set P :=
  {p | ∀ a ∈ A, rel p a}
def Sat (rel : P → P → Prop) (A : Set P) : Set P :=
  {a | ∀ p ∈ Survive rel A, rel p a}
def Seen (rel : Q → Q → Prop) (f : P → Q) (A : Set P) : Set Q :=
  {q | ∀ a ∈ A, rel q (f a)}
def ChallengeStable (r : P → P → Prop) (t : Q → Q → Prop) (f : P → Q) :=
  ∀ A : Set P, A.Nonempty → Seen t f (Sat r A) = Seen t f A
theorem subset_sat (r : P → P → Prop) (A : Set P) : A ⊆ Sat r A := by
  intro a ha p hp
  exact hp a ha
theorem sat_mono (r : P → P → Prop) {A B : Set P} (h : A ⊆ B) :
    Sat r A ⊆ Sat r B := by
  intro a ha p hp
  exact ha p (fun b hb => hp b (h hb))
theorem survive_sat (r : P → P → Prop) (A : Set P) :
    Survive r (Sat r A) = Survive r A := by
  ext p
  constructor
  · intro h a ha
    exact h a (subset_sat r A ha)
  · intro h a ha
    exact ha p h
theorem sat_idem (r : P → P → Prop) (A : Set P) :
    Sat r (Sat r A) = Sat r A := by
  change {a | ∀ p ∈ Survive r (Sat r A), r p a} = {a | ∀ p ∈ Survive r A, r p a}
  rw [survive_sat]
theorem challenge_stable_iff_tests (r : P → P → Prop) (t : Q → Q → Prop)
    (f : P → Q) :
    ChallengeStable r t f ↔ ∀ q, ({a | t q (f a)} : Set P).Nonempty →
      Sat r {a | t q (f a)} = {a | t q (f a)} := by
  constructor
  · intro h q hn
    apply Set.Subset.antisymm
    · intro a ha
      have hp : q ∈ Seen t f {a | t q (f a)} := by intro b hb; exact hb
      rw [← h {a | t q (f a)} hn] at hp
      exact hp a ha
    · exact subset_sat r _
  · intro h A hn
    apply Set.Subset.antisymm
    · intro q hq a ha
      exact hq a (subset_sat r A ha)
    · intro q hq a ha
      have sub : A ⊆ {a | t q (f a)} := hq
      have hn' : ({a | t q (f a)} : Set P).Nonempty := hn.mono sub
      have hh := sat_mono r sub ha
      rw [h q hn'] at hh
      exact hh
theorem challenge_summary_exact (r : P → P → Prop) (t : Q → Q → Prop)
    (f : P → Q) (h : ChallengeStable r t f)
    {A B : Set P} (ha : A.Nonempty) (hb : B.Nonempty)
    (e : Survive r A = Survive r B) : Seen t f A = Seen t f B := by
  have he : Sat r A = Sat r B := by unfold Sat; rw [e]
  rw [← h A ha, ← h B hb,he]
theorem seen_image (t : Q → Q → Prop) (f : P → Q) (A : Set P) :
    Survive t (f '' A) = Seen t f A := by
  ext q
  constructor
  · intro h a ha
    exact h _ ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha
theorem challenge_stable_comp (r : P → P → Prop) (t : Q → Q → Prop)
    (u : R → R → Prop) (f : P → Q) (g : Q → R)
    (hf : ChallengeStable r t f) (hg : ChallengeStable t u g) :
    ChallengeStable r u (g ∘ f) := by
  intro A ha
  have hx : (f '' Sat r A).Nonempty := by
    obtain ⟨a,ha'⟩ := ha
    exact ⟨f a,⟨a,subset_sat r A ha',rfl⟩⟩
  have he : Survive t (f '' Sat r A) = Survive t (f '' A) := by
    rw [seen_image,seen_image,hf A ha]
  have hh := challenge_summary_exact t u g hg hx (ha.image f) he
  simpa [Seen,Set.forall_mem_image,Function.comp_def] using hh
theorem survive_union (r : P → P → Prop) (A B : Set P) :
    Survive r (A ∪ B) = Survive r A ∩ Survive r B := by
  ext p
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha),fun b hb => h b (Or.inr hb)⟩
  · rintro ⟨hA,hB⟩ a (ha|hb)
    · exact hA a ha
    · exact hB a hb
theorem survives_iff_no_strict_better [Preorder P] (A : Set P) (p : P) :
    p ∈ Survive (fun x y : P => ¬ y < x) A ↔ ¬ ∃ a ∈ A, a < p := by
  simp [Survive]
def Rectangular (r : P → Q → Prop) := ∀ x y x' y', r x y → r x' y' → r x y'
theorem rectangular_iff_projection_product (r : P → Q → Prop) :
    Rectangular r ↔ ∀ x y, r x y ↔ (∃ y',r x y') ∧ (∃ x',r x' y) := by
  constructor
  · intro h x y
    constructor
    · intro hh
      exact ⟨⟨y,hh⟩,⟨x,hh⟩⟩
    · rintro ⟨⟨y',h1⟩,⟨x',h2⟩⟩
      exact h x y' x' y h1 h2
  · intro h x y x' y' h1 h2
    exact (h x y').mpr ⟨⟨y,h1⟩,⟨x',h2⟩⟩


def Winner (r : P → P → Prop) (A : Set P) (p : P) :=
  p ∈ A ∧ p ∈ Survive r A
def PairWinner (r : R → R → Prop) (F : P → Q → R)
    (A : Set P) (B : Set Q) (x : P) (y : Q) :=
  x ∈ A ∧ y ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, r (F x y) (F a b)
theorem general_bellman_suff (r : P → P → Prop) (s : Q → Q → Prop)
    (t : R → R → Prop) (F : P → Q → R)
    (joint : ∀ x y a b, r x a → s y b → t (F x y) (F a b))
    (left : ∀ x y a, t (F x y) (F a y) → r x a)
    (right : ∀ x y b, t (F x y) (F x b) → s y b)
    (A : Set P) (B : Set Q) (x : P) (y : Q) :
    PairWinner t F A B x y ↔ Winner r A x ∧ Winner s B y := by
  constructor
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨ha,fun a hA => left x y a (h a hA y hb)⟩,
      ⟨hb,fun b hB => right x y b (h x ha b hB)⟩⟩
  · rintro ⟨⟨ha,hx⟩,⟨hb,hy⟩⟩
    exact ⟨ha,hb,fun a hA b hB => joint x y a b (hx a hA) (hy b hB)⟩
theorem general_bellman_necessary (r : P → P → Prop) (s : Q → Q → Prop)
    (t : R → R → Prop) (F : P → Q → R)
    (rr : Reflexive r) (ss : Reflexive s) (tt : Reflexive t)
    (law : ∀ A B x y, PairWinner t F A B x y ↔ Winner r A x ∧ Winner s B y) :
    (∀ x y a b, r x a → s y b → t (F x y) (F a b)) ∧
    (∀ x y a, t (F x y) (F a y) → r x a) ∧
    (∀ x y b, t (F x y) (F x b) → s y b) := by
  constructor
  · intro x y a b hxa hyb
    have hx : Winner r {x,a} x := by
      refine ⟨by simp,?_⟩
      intro z hz
      rcases hz with hz|hz
      · simpa [hz] using rr x
      · simpa [Set.mem_singleton_iff.mp hz] using hxa
    have hy : Winner s {y,b} y := by
      refine ⟨by simp,?_⟩
      intro z hz
      rcases hz with hz|hz
      · simpa [hz] using ss y
      · simpa [Set.mem_singleton_iff.mp hz] using hyb
    exact ((law {x,a} {y,b} x y).mpr ⟨hx,hy⟩).2.2 a (by simp) b (by simp)
  · constructor
    · intro x y a hxa
      have h : PairWinner t F {x,a} {y} x y := by
        refine ⟨by simp,by simp,?_⟩
        intro z hz w hw
        have hw' : w = y := hw
        subst w
        rcases hz with hz|hz
        · simpa [hz] using tt (F x y)
        · simpa [Set.mem_singleton_iff.mp hz] using hxa
      exact ((law {x,a} {y} x y).mp h).1.2 a (by simp)
    · intro x y b hyb
      have h : PairWinner t F {x} {y,b} x y := by
        refine ⟨by simp,by simp,?_⟩
        intro z hz w hw
        have hz' : z = x := hz
        subst z
        rcases hw with hw|hw
        · simpa [hw] using tt (F x y)
        · simpa [Set.mem_singleton_iff.mp hw] using hyb
      exact ((law {x} {y,b} x y).mp h).2.2 b (by simp)

end NativeOptimization
