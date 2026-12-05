import Mathlib

/-!
Language-level elaboration morphisms: local relative witness comparison,
its compositional closure, and proof-bearing universal descent.
Mathematical core only. The categories, displays, source qualification,
proof identity, admissible probes, and actual syntax remain supplied.
-/
open CategoryTheory CategoryTheory.Limits

namespace ElaborationRelative
universe u v
variable {C : Type u} [Category.{v} C]

/-- All indicated Hom probes retain the SAME current target record. -/
def WeakLift {P Q X Y : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (d : X ⟶ P) (e : Y ⟶ Q) : Prop :=
  ∀ (D : C) (x : D ⟶ X) (q : D ⟶ Q),
    x ≫ d = q ≫ r → ∃ y : D ⟶ Y, y ≫ t = x ∧ y ≫ e = q

def ExactLift {P Q X Y : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (d : X ⟶ P) (e : Y ⟶ Q) : Prop :=
  ∀ (D : C) (x : D ⟶ X) (q : D ⟶ Q),
    x ≫ d = q ≫ r → ∃! y : D ⟶ Y, y ≫ t = x ∧ y ≫ e = q

theorem exact_weak {P Q X Y : C}
    {r : Q ⟶ P} {t : Y ⟶ X} {d : X ⟶ P} {e : Y ⟶ Q}
    (h : ExactLift r t d e) : WeakLift r t d e := by
  intro D x q hq
  obtain ⟨y, hy, _⟩ := h D x q hq
  exact ⟨y, hy⟩

/-- The canonical compatible residual is the pullback, not a new solution oracle. -/
theorem compatible_factor {P Q X D : C} (r : Q ⟶ P) (d : X ⟶ P)
    [HasPullback d r] (x : D ⟶ X) (q : D ⟶ Q) (h : x ≫ d = q ≫ r) :
    ∃! z : D ⟶ pullback d r,
      z ≫ pullback.fst d r = x ∧ z ≫ pullback.snd d r = q := by
  refine ⟨pullback.lift x q h, by simp, ?_⟩
  intro z hz
  apply pullback.hom_ext
  · simpa using hz.1
  · simpa using hz.2

/-- Over ALL Hom probes, weak lifting is the splitting of the relative map.
    For presheaves restricted to representables the weaker componentwise
    coverage need not be a natural splitting. -/
theorem weak_iff_relative_split {P Q X Y : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (d : X ⟶ P) (e : Y ⟶ Q)
    (h : t ≫ d = e ≫ r) [HasPullback d r] :
    WeakLift r t d e ↔ ∃ s : pullback d r ⟶ Y,
      s ≫ pullback.lift t e h = 𝟙 _ := by
  constructor
  · intro hw
    obtain ⟨s, hst, hse⟩ :=
      hw (pullback d r) (pullback.fst d r) (pullback.snd d r) pullback.condition
    refine ⟨s, ?_⟩
    apply pullback.hom_ext
    · simp [Category.assoc, hst]
    · simp [Category.assoc, hse]
  · rintro ⟨s, hs⟩ D x q hq
    let z := pullback.lift x q hq
    have hz : (z ≫ s) ≫ pullback.lift t e h = z := by
      rw [Category.assoc, hs, Category.comp_id]
    refine ⟨z ≫ s, ?_, ?_⟩
    · have hp := congrArg (fun k => k ≫ pullback.fst d r) hz
      simpa [z, Category.assoc] using hp
    · have hp := congrArg (fun k => k ≫ pullback.snd d r) hz
      simpa [z, Category.assoc] using hp

theorem exact_iff_relative_inverse {P Q X Y : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (d : X ⟶ P) (e : Y ⟶ Q)
    (h : t ≫ d = e ≫ r) [HasPullback d r] :
    ExactLift r t d e ↔ ∃ s : pullback d r ⟶ Y,
      s ≫ pullback.lift t e h = 𝟙 _ ∧
      pullback.lift t e h ≫ s = 𝟙 _ := by
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := (weak_iff_relative_split r t d e h).mp (exact_weak hx)
    refine ⟨s, hs, ?_⟩
    have hst : s ≫ t = pullback.fst d r := by
      have eq := congrArg (fun k => k ≫ pullback.fst d r) hs
      simpa [Category.assoc] using eq
    have hse : s ≫ e = pullback.snd d r := by
      have eq := congrArg (fun k => k ≫ pullback.snd d r) hs
      simpa [Category.assoc] using eq
    obtain ⟨y, hy, hu⟩ := hx Y t e h
    apply (hu _ ?_).trans (hu (𝟙 Y) (by simp)).symm
    constructor
    · simp [Category.assoc, hst]
    · simp [Category.assoc, hse]
  · rintro ⟨s, hs, ht⟩ D x q hq
    obtain ⟨z, hz⟩ := (weak_iff_relative_split r t d e h).mpr ⟨s, hs⟩ D x q hq
    refine ⟨z, hz, ?_⟩
    intro z' hz'
    have eq : z' ≫ pullback.lift t e h = z ≫ pullback.lift t e h := by
      apply pullback.hom_ext
      · simp [Category.assoc, hz.1, hz'.1]
      · simp [Category.assoc, hz.2, hz'.2]
    have hh := congrArg (fun k => k ≫ s) eq
    simpa [Category.assoc, ht] using hh

/-- Generate the actual decoder on one independently interpreted
    local dependent conjunction. The two argument maps are NOT fresh
    independent choices of the prior scope. -/
noncomputable def generatedDecode {B E W B' E' W' : C}
    (p : E ⟶ B) (b : W ⟶ B) (p' : E' ⟶ B') (b' : W' ⟶ B')
    (dB : B' ⟶ B) (dE : E' ⟶ E) (dW : W' ⟶ W)
    (hp : p' ≫ dB = dE ≫ p) (hb : b' ≫ dB = dW ≫ b)
    [HasPullback b p] [HasPullback b' p'] :
    pullback b' p' ⟶ pullback b p :=
  pullback.lift (pullback.fst b' p' ≫ dW) (pullback.snd b' p' ≫ dE) (by
    calc
      (pullback.fst b' p' ≫ dW) ≫ b =
          (pullback.fst b' p' ≫ b') ≫ dB := by simp [Category.assoc, hb]
      _ = (pullback.snd b' p' ≫ p') ≫ dB := by rw [pullback.condition]
      _ = (pullback.snd b' p' ≫ dE) ≫ p := by simp [Category.assoc, hp])

/-- Local weak relative comparison generates the same grade after
    attaching the rule at the actual occurrence. -/
theorem generated_weak {B E W B' E' W' : C}
    (p : E ⟶ B) (b : W ⟶ B) (p' : E' ⟶ B') (b' : W' ⟶ B')
    (dB : B' ⟶ B) (dE : E' ⟶ E) (dW : W' ⟶ W)
    (hp : p' ≫ dB = dE ≫ p) (hb : b' ≫ dB = dW ≫ b)
    [HasPullback b p] [HasPullback b' p'] (hw : WeakLift p p' dB dE) :
    WeakLift (pullback.fst b p) (pullback.fst b' p') dW
      (generatedDecode p b p' b' dB dE dW hp hb) := by
  intro D x q hq
  have hx : (x ≫ b') ≫ dB = (q ≫ pullback.snd b p) ≫ p := by
    calc
      (x ≫ b') ≫ dB = (x ≫ dW) ≫ b := by simp [Category.assoc, hb]
      _ = (q ≫ pullback.fst b p) ≫ b := by rw [hq]
      _ = (q ≫ pullback.snd b p) ≫ p := by simp [Category.assoc, pullback.condition]
  obtain ⟨z, hzp, hze⟩ := hw D (x ≫ b') (q ≫ pullback.snd b p) hx
  let l := pullback.lift x z hzp.symm
  refine ⟨l, by simp [l], ?_⟩
  apply pullback.hom_ext
  · simpa [l, generatedDecode, Category.assoc] using hq
  · simp [l, generatedDecode, Category.assoc, hze]

/-- Exactness as well as existence is inherited from the local rule. -/
theorem generated_exact {B E W B' E' W' : C}
    (p : E ⟶ B) (b : W ⟶ B) (p' : E' ⟶ B') (b' : W' ⟶ B')
    (dB : B' ⟶ B) (dE : E' ⟶ E) (dW : W' ⟶ W)
    (hp : p' ≫ dB = dE ≫ p) (hb : b' ≫ dB = dW ≫ b)
    [HasPullback b p] [HasPullback b' p'] (hw : ExactLift p p' dB dE) :
    ExactLift (pullback.fst b p) (pullback.fst b' p') dW
      (generatedDecode p b p' b' dB dE dW hp hb) := by
  intro D x q hq
  obtain ⟨l, hl⟩ := generated_weak p b p' b' dB dE dW hp hb (exact_weak hw) D x q hq
  refine ⟨l, hl, ?_⟩
  intro k hk
  apply pullback.hom_ext
  · exact hk.1.trans hl.1.symm
  · have slope (a : D ⟶ pullback b' p')
        (ha : a ≫ pullback.fst b' p' = x ∧
          a ≫ generatedDecode p b p' b' dB dE dW hp hb = q) :
        (a ≫ pullback.snd b' p') ≫ p' = x ≫ b' ∧
        (a ≫ pullback.snd b' p') ≫ dE = q ≫ pullback.snd b p := by
      constructor
      · rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha.1]
      · have eq := congrArg (fun m => m ≫ pullback.snd b p) ha.2
        simpa [generatedDecode, Category.assoc] using eq
    have sk := slope k hk
    have sl := slope l hl
    have hx : (x ≫ b') ≫ dB = (q ≫ pullback.snd b p) ≫ p := by
      rw [← sk.1, Category.assoc, hp, ← Category.assoc, sk.2]
    obtain ⟨z, _, hu⟩ := hw D (x ≫ b') (q ≫ pullback.snd b p) hx
    exact (hu _ sk).trans (hu _ sl).symm

/-- Vertical path gluing uses the SAME prescribed source intermediate record. -/
theorem weak_path {P Q R X Y Z : C}
    (r : Q ⟶ P) (s : R ⟶ Q) (r' : Y ⟶ X) (s' : Z ⟶ Y)
    (d : X ⟶ P) (e : Y ⟶ Q) (f : Z ⟶ R)
    (h₁ : WeakLift r r' d e) (h₂ : WeakLift s s' e f) :
    WeakLift (s ≫ r) (s' ≫ r') d f := by
  intro D x z hz
  obtain ⟨y, hyr, hye⟩ := h₁ D x (z ≫ s) (by simpa [Category.assoc] using hz)
  obtain ⟨k, hks, hkf⟩ := h₂ D y z hye
  exact ⟨k, by rw [← Category.assoc, hks, hyr], hkf⟩

theorem exact_path {P Q R X Y Z : C}
    (r : Q ⟶ P) (s : R ⟶ Q) (r' : Y ⟶ X) (s' : Z ⟶ Y)
    (d : X ⟶ P) (e : Y ⟶ Q) (f : Z ⟶ R)
    (hc : s' ≫ e = f ≫ s)
    (h₁ : ExactLift r r' d e) (h₂ : ExactLift s s' e f) :
    ExactLift (s ≫ r) (s' ≫ r') d f := by
  intro D x z hz
  obtain ⟨y, hy, huy⟩ := h₁ D x (z ≫ s) (by simpa [Category.assoc] using hz)
  obtain ⟨k, hk, huk⟩ := h₂ D y z hy.2
  refine ⟨k, ⟨by rw [← Category.assoc, hk.1, hy.1], hk.2⟩, ?_⟩
  intro l hl
  have hly : l ≫ s' = y := huy _ ⟨by simpa [Category.assoc] using hl.1, by
    rw [Category.assoc, hc, ← Category.assoc, hl.2]⟩
  exact huk _ ⟨hly, hl.2⟩

/-- Horizontal language-comorphism composition lifts through the actual
    intermediate witness obtained from the final prior scope. -/
theorem weak_horizontal {P Q X Y U V : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (s : V ⟶ U)
    (d : X ⟶ P) (e : Y ⟶ Q) (a : U ⟶ X) (b : V ⟶ Y)
    (h₁ : WeakLift r t d e) (h₂ : WeakLift t s a b) :
    WeakLift r s (a ≫ d) (b ≫ e) := by
  intro D u q hq
  obtain ⟨y, hy⟩ := h₁ D (u ≫ a) q (by simpa [Category.assoc] using hq)
  obtain ⟨v, hv⟩ := h₂ D u y hy.1.symm
  exact ⟨v, hv.1, by rw [← Category.assoc, hv.2, hy.2]⟩

theorem exact_horizontal {P Q X Y U V : C}
    (r : Q ⟶ P) (t : Y ⟶ X) (s : V ⟶ U)
    (d : X ⟶ P) (e : Y ⟶ Q) (a : U ⟶ X) (b : V ⟶ Y)
    (hc : s ≫ a = b ≫ t)
    (h₁ : ExactLift r t d e) (h₂ : ExactLift t s a b) :
    ExactLift r s (a ≫ d) (b ≫ e) := by
  intro D u q hq
  obtain ⟨y, hy, huy⟩ := h₁ D (u ≫ a) q (by simpa [Category.assoc] using hq)
  obtain ⟨v, hv, huv⟩ := h₂ D u y hy.1.symm
  refine ⟨v, ⟨hv.1, by rw [← Category.assoc, hv.2, hy.2]⟩, ?_⟩
  intro z hz
  have hzy : z ≫ b = y := huy _ ⟨by
      rw [Category.assoc, ← hc, ← Category.assoc, hz.1],
      by simpa [Category.assoc] using hz.2⟩
  exact huv _ ⟨hz.1, hzy⟩


/-- Applying the Hom test in the actual body slice controls the
    dependent-product mate (once its genuine Kan comparison is supplied). -/
theorem precomp_injective_iff_epi {A B : C} (q : A ⟶ B) :
    (∀ E : C, Function.Injective (fun f : B ⟶ E => q ≫ f)) ↔ Epi q := by
  constructor
  · intro h
    constructor
    intro E f g he
    exact h E he
  · intro h E f g he
    letI := h
    exact (cancel_epi q).mp he

theorem precomp_surjective_iff_retraction {A B : C} (q : A ⟶ B) :
    (∀ E : C, Function.Surjective (fun f : B ⟶ E => q ≫ f)) ↔
      ∃ s : B ⟶ A, q ≫ s = 𝟙 A := by
  constructor
  · intro h
    exact h A (𝟙 A)
  · rintro ⟨s, hs⟩ E f
    exact ⟨s ≫ f, by change q ≫ (s ≫ f) = f; rw [← Category.assoc, hs, Category.id_comp]⟩

theorem precomp_bijective_iff_inverse {A B : C} (q : A ⟶ B) :
    (∀ E : C, Function.Bijective (fun f : B ⟶ E => q ≫ f)) ↔
      ∃ s : B ⟶ A, q ≫ s = 𝟙 A ∧ s ≫ q = 𝟙 B := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ :=
      (precomp_surjective_iff_retraction q).mp (fun E => (h E).2)
    refine ⟨s, hs, (h B).1 ?_⟩
    change q ≫ (s ≫ q) = q ≫ 𝟙 B
    rw [← Category.assoc, hs]
    simp
  · rintro ⟨s, hs, ht⟩ E
    refine ⟨?_, (precomp_surjective_iff_retraction q).mpr ⟨s, hs⟩ E⟩
    intro f g he
    have eq := congrArg (fun k => s ≫ k) he
    simpa [← Category.assoc, ht] using eq

/-- Probe-relative coverage, in contrast with the all-Hom split criterion. -/
def WeakAt {P Q X Y : C} (D : C)
    (r : Q ⟶ P) (t : Y ⟶ X) (d : X ⟶ P) (e : Y ⟶ Q) : Prop :=
  ∀ (x : D ⟶ X) (q : D ⟶ Q),
    x ≫ d = q ≫ r → ∃ y : D ⟶ Y, y ≫ t = x ∧ y ≫ e = q

theorem generated_weak_at {B E W B' E' W' : C} (D : C)
    (p : E ⟶ B) (b : W ⟶ B) (p' : E' ⟶ B') (b' : W' ⟶ B')
    (dB : B' ⟶ B) (dE : E' ⟶ E) (dW : W' ⟶ W)
    (hp : p' ≫ dB = dE ≫ p) (hb : b' ≫ dB = dW ≫ b)
    [HasPullback b p] [HasPullback b' p'] (hw : WeakAt D p p' dB dE) :
    WeakAt D (pullback.fst b p) (pullback.fst b' p') dW
      (generatedDecode p b p' b' dB dE dW hp hb) := by
  intro x q hq
  have hx : (x ≫ b') ≫ dB = (q ≫ pullback.snd b p) ≫ p := by
    calc
      (x ≫ b') ≫ dB = (x ≫ dW) ≫ b := by simp [Category.assoc, hb]
      _ = (q ≫ pullback.fst b p) ≫ b := by rw [hq]
      _ = (q ≫ pullback.snd b p) ≫ p := by simp [Category.assoc, pullback.condition]
  obtain ⟨z, hzp, hze⟩ := hw (x ≫ b') (q ≫ pullback.snd b p) hx
  let l := pullback.lift x z hzp.symm
  refine ⟨l, by simp [l], ?_⟩
  apply pullback.hom_ext
  · simpa [l, generatedDecode, Category.assoc] using hq
  · simp [l, generatedDecode, Category.assoc, hze]

/-- The induced refinement literally reconstructs the current scope. -/
theorem generated_square {B E W B' E' W' : C}
    (p : E ⟶ B) (b : W ⟶ B) (p' : E' ⟶ B') (b' : W' ⟶ B')
    (dB : B' ⟶ B) (dE : E' ⟶ E) (dW : W' ⟶ W)
    (hp : p' ≫ dB = dE ≫ p) (hb : b' ≫ dB = dW ≫ b)
    [HasPullback b p] [HasPullback b' p'] :
    generatedDecode p b p' b' dB dE dW hp hb ≫ pullback.fst b p =
      pullback.fst b' p' ≫ dW := by
  simp [generatedDecode]


/-- Actual finite refinement paths; later steps extend the same retained
    partial scope, not a separate completed problem. -/
def pathMap (P : ℕ → C) (r : ∀ i, P (i+1) ⟶ P i) :
    ∀ n, P n ⟶ P 0
  | 0 => 𝟙 _
  | n+1 => r n ≫ pathMap P r n

theorem path_comm (P T : ℕ → C)
    (r : ∀ i, P (i+1) ⟶ P i) (t : ∀ i, T (i+1) ⟶ T i)
    (d : ∀ i, T i ⟶ P i)
    (h : ∀ i, t i ≫ d i = d (i+1) ≫ r i) (n : ℕ) :
    pathMap T t n ≫ d 0 = d n ≫ pathMap P r n := by
  induction n with
  | zero => simp [pathMap]
  | succ n ih => simp [pathMap, Category.assoc, ih, ← Category.assoc (t n) (d n), h n]

theorem path_weak_all (P T : ℕ → C)
    (r : ∀ i, P (i+1) ⟶ P i) (t : ∀ i, T (i+1) ⟶ T i)
    (d : ∀ i, T i ⟶ P i)
    (h : ∀ i, WeakLift (r i) (t i) (d i) (d (i+1))) (n : ℕ) :
    WeakLift (pathMap P r n) (pathMap T t n) (d 0) (d n) := by
  induction n with
  | zero =>
    intro D x q hq
    refine ⟨x, ?_, ?_⟩
    · simp [pathMap]
    · simpa [pathMap] using hq
  | succ n ih =>
    exact weak_path _ _ _ _ _ _ _ ih (h n)

theorem path_exact_all (P T : ℕ → C)
    (r : ∀ i, P (i+1) ⟶ P i) (t : ∀ i, T (i+1) ⟶ T i)
    (d : ∀ i, T i ⟶ P i)
    (hc : ∀ i, t i ≫ d i = d (i+1) ≫ r i)
    (h : ∀ i, ExactLift (r i) (t i) (d i) (d (i+1))) (n : ℕ) :
    ExactLift (pathMap P r n) (pathMap T t n) (d 0) (d n) := by
  induction n with
  | zero =>
    intro D x q hq
    refine ⟨x, ⟨by simp [pathMap], by simpa [pathMap] using hq⟩, ?_⟩
    intro y hy
    simpa [pathMap] using hy.1
  | succ n ih =>
    exact exact_path _ _ _ _ _ _ _ (hc n) ih (h n)

end ElaborationRelative

namespace ElaborationPresheaf
universe u v w
variable {C : Type u} [Category.{v} C]
variable {A Y Z E F H J K : Cᵒᵖ ⥤ Type w}

/-- Actual natural proof records, not merely their truth values. -/
def Cover (g : Y ⟶ A) : Prop :=
  ∀ c, Function.Surjective (g.app c)

def Coherent (g : Y ⟶ A) (f : Y ⟶ E) : Prop :=
  ∀ c (a b : Y.obj c), g.app c a = g.app c b → f.app c a = f.app c b

theorem nat_equal {P Q : Cᵒᵖ ⥤ Type w} {f g : P ⟶ Q}
    (h : ∀ c (x : P.obj c), f.app c x = g.app c x) : f = g := by
  apply NatTrans.ext
  funext c
  ext x
  exact h c x

theorem cover_cancel (g : Y ⟶ A) (hg : Cover g) (s t : A ⟶ E)
    (hst : g ≫ s = g ≫ t) : s = t := by
  apply nat_equal
  intro c a
  obtain ⟨y, rfl⟩ := hg c a
  have hh := congrArg (fun k : Y ⟶ E => k.app c y) hst
  exact hh

theorem cover_comp (q : Z ⟶ Y) (g : Y ⟶ A)
    (hq : Cover q) (hg : Cover g) : Cover (q ≫ g) := by
  intro c a
  obtain ⟨y, hy⟩ := hg c a
  obtain ⟨z, hz⟩ := hq c y
  exact ⟨z, by change g.app c (q.app c z) = a; rw [hz, hy]⟩

/-- Choice of a representative occurs in the mathematics of descent only;
    the kernel-pair equation guarantees that the resulting record does
    not depend on it and is natural. -/
noncomputable def descended (g : Y ⟶ A) (f : Y ⟶ E)
    (hg : Cover g) (hc : Coherent g f) : A ⟶ E where
  app c := fun a => f.app c (Classical.choose (hg c a))
  naturality := by
    intro c c' u
    ext a
    change f.app c' (Classical.choose (hg c' (A.map u a))) =
      E.map u (f.app c (Classical.choose (hg c a)))
    have hn : f.app c' (Y.map u (Classical.choose (hg c a))) =
        E.map u (f.app c (Classical.choose (hg c a))) :=
      f.naturality_apply u _
    rw [← hn]
    apply hc c'
    rw [Classical.choose_spec (hg c' (A.map u a))]
    have hm := g.naturality_apply u (Classical.choose (hg c a))
    change g.app c' (Y.map u (Classical.choose (hg c a))) =
      A.map u (g.app c (Classical.choose (hg c a))) at hm
    rw [hm, Classical.choose_spec (hg c a)]

theorem descended_factor (g : Y ⟶ A) (f : Y ⟶ E)
    (hg : Cover g) (hc : Coherent g f) : g ≫ descended g f hg hc = f := by
  apply nat_equal
  intro c y
  change f.app c (Classical.choose (hg c (g.app c y))) = f.app c y
  exact hc c _ _ (Classical.choose_spec (hg c (g.app c y)))

/-- Effective epi descent proved directly on Mathlib natural transformations. -/
theorem coherent_iff_unique_descent (g : Y ⟶ A) (f : Y ⟶ E)
    (hg : Cover g) : Coherent g f ↔ ∃! s : A ⟶ E, g ≫ s = f := by
  constructor
  · intro hc
    refine ⟨descended g f hg hc, descended_factor g f hg hc, ?_⟩
    intro t ht
    exact cover_cancel g hg t _ (ht.trans (descended_factor g f hg hc).symm)
  · rintro ⟨s, hs, _⟩ c a b hab
    have h₁ := congrArg (fun k : Y ⟶ E => k.app c a) hs
    have h₂ := congrArg (fun k : Y ⟶ E => k.app c b) hs
    change s.app c (g.app c a) = f.app c a at h₁
    change s.app c (g.app c b) = f.app c b at h₂
    exact h₁.symm.trans ((congrArg (s.app c) hab).trans h₂)

/-- A dependent section descends to a section over the original argument,
    not merely to an arbitrary natural map. -/
theorem dependent_descent (g : Y ⟶ A) (p : E ⟶ A) (f : Y ⟶ E)
    (hg : Cover g) (hf : f ≫ p = g) :
    Coherent g f ↔ ∃! s : A ⟶ E, g ≫ s = f ∧ s ≫ p = 𝟙 A := by
  constructor
  · intro hc
    obtain ⟨s, hs, hu⟩ := (coherent_iff_unique_descent g f hg).mp hc
    have hsp : s ≫ p = 𝟙 A := by
      apply cover_cancel g hg
      rw [← Category.assoc, hs, hf, Category.comp_id]
    exact ⟨s, ⟨hs, hsp⟩, fun t ht => hu t ht.1⟩
  · rintro ⟨s, hs, _⟩
    apply (coherent_iff_unique_descent g f hg).mpr
    exact ⟨s, hs.1, fun t ht => cover_cancel g hg t s (ht.trans hs.1.symm)⟩


/-- The all-point weak grade is genuinely just coverage on representable
    contextual probes, not assumed to split as a natural transformation. -/
theorem weak_at_yoneda_iff {P Q X L : Cᵒᵖ ⥤ Type v}
    (c : C) (r : Q ⟶ P) (t : L ⟶ X) (d : X ⟶ P) (e : L ⟶ Q) :
    ElaborationRelative.WeakAt (yoneda.obj c) r t d e ↔
      (∀ (x : X.obj (Opposite.op c)) (q : Q.obj (Opposite.op c)),
        d.app (Opposite.op c) x = r.app (Opposite.op c) q →
        ∃ l : L.obj (Opposite.op c),
          t.app (Opposite.op c) l = x ∧ e.app (Opposite.op c) l = q) := by
  constructor
  · intro h x q he
    let xx : yoneda.obj c ⟶ X := yonedaEquiv.symm x
    let qq : yoneda.obj c ⟶ Q := yonedaEquiv.symm q
    have hq : xx ≫ d = qq ≫ r := by
      apply yonedaEquiv.injective
      simpa [xx, qq, yonedaEquiv_comp] using he
    obtain ⟨l, hlt, hle⟩ := h xx qq hq
    refine ⟨yonedaEquiv l, ?_, ?_⟩
    · have eq := congrArg (fun k => yonedaEquiv (X := c) k) hlt
      simpa [xx, yonedaEquiv_comp] using eq
    · have eq := congrArg (fun k => yonedaEquiv (X := c) k) hle
      simpa [qq, yonedaEquiv_comp] using eq
  · intro h x q hq
    have he : d.app (Opposite.op c) (yonedaEquiv x) =
        r.app (Opposite.op c) (yonedaEquiv q) := by
      have eq := congrArg (fun k => yonedaEquiv (X := c) k) hq
      simpa [yonedaEquiv_comp] using eq
    obtain ⟨l, hlt, hle⟩ := h (yonedaEquiv x) (yonedaEquiv q) he
    refine ⟨yonedaEquiv.symm l, ?_, ?_⟩
    · apply yonedaEquiv.injective
      simpa [yonedaEquiv_comp] using hlt
    · apply yonedaEquiv.injective
      simpa [yonedaEquiv_comp] using hle

end ElaborationPresheaf

namespace ElaborationPresheaf
universe u v w
variable {C : Type u} [Category.{v} C]
variable {A Y Z E F H J K : Cᵒᵖ ⥤ Type w}

/-- A compatible quantified target proof is a natural section whose
    decoded record descends along its actual covered binder. -/
def AcceptedProduct (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) :=
  { k : Y ⟶ F // k ≫ t = 𝟙 Y ∧ Coherent g (k ≫ d) }

def JointProduct (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A) :=
  { z : (Y ⟶ F) × (A ⟶ E) //
    z.1 ≫ t = 𝟙 Y ∧ z.2 ≫ p = 𝟙 A ∧ g ≫ z.2 = z.1 ≫ d }

/-- This is the genuine quantifier comparison at the whole presheaf
    argument object, with naturality on every admitted substitution. -/
noncomputable def decodeProduct (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g) (k : AcceptedProduct g t d) :
    {s : A ⟶ E // s ≫ p = 𝟙 A} := by
  let s := descended g (k.val ≫ d) hg k.property.2
  have hs : g ≫ s = k.val ≫ d := descended_factor _ _ _ _
  refine ⟨s, ?_⟩
  apply cover_cancel g hg
  rw [← Category.assoc, hs, Category.assoc, hd, ← Category.assoc, k.property.1]
  simp

theorem decodeProduct_factor (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g) (k : AcceptedProduct g t d) :
    g ≫ (decodeProduct g t d p hg hd k).val = k.val ≫ d := by
  exact descended_factor g (k.val ≫ d) hg k.property.2

/-- The equalizer-compatible product is the genuine shared-proof
    fiber over the source product, NOT a separately chosen source witness. -/
noncomputable def productJointEquiv (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g) :
    AcceptedProduct g t d ≃ JointProduct g t d p where
  toFun k :=
    ⟨(k.val, (decodeProduct g t d p hg hd k).val), k.property.1,
      (decodeProduct g t d p hg hd k).property, decodeProduct_factor g t d p hg hd k⟩
  invFun z := ⟨z.val.1, z.property.1, by
    intro c a b hab
    have ha := congrArg (fun k : Y ⟶ E => k.app c a) z.property.2.2
    have hb := congrArg (fun k : Y ⟶ E => k.app c b) z.property.2.2
    change z.val.2.app c (g.app c a) = (z.val.1 ≫ d).app c a at ha
    change z.val.2.app c (g.app c b) = (z.val.1 ≫ d).app c b at hb
    exact ha.symm.trans ((congrArg (z.val.2.app c) hab).trans hb)⟩
  left_inv k := by apply Subtype.ext; rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply cover_cancel g hg
      exact (decodeProduct_factor g t d p hg hd _).trans z.property.2.2.symm

/-- A locally split body comparison supplies a GLOBAL section of
    the dependent proof on the actual lifted binder. -/
theorem product_cover_of_local_section (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g)
    [HasPullback g p] (σ : pullback g p ⟶ F)
    (hσ : σ ≫ pullback.lift t d hd.symm = 𝟙 _) :
    Function.Surjective (decodeProduct g t d p hg hd) := by
  intro s
  let m : Y ⟶ pullback g p := pullback.lift (𝟙 Y) (g ≫ s.val) (by simp [s.property])
  let k : Y ⟶ F := m ≫ σ
  have hk : k ≫ pullback.lift t d hd.symm = m := by
    simp [k, Category.assoc, hσ]
  have ht : k ≫ t = 𝟙 Y := by
    have eq := congrArg (fun l => l ≫ pullback.fst g p) hk
    simpa [m, Category.assoc] using eq
  have he : k ≫ d = g ≫ s.val := by
    have eq := congrArg (fun l => l ≫ pullback.snd g p) hk
    simpa [m, Category.assoc] using eq
  let kk := (productJointEquiv g t d p hg hd).symm ⟨(k,s.val), ht,s.property,he.symm⟩
  refine ⟨kk, ?_⟩
  apply Subtype.ext
  apply cover_cancel g hg
  have hh : kk.val = k := by simp [kk, productJointEquiv]
  exact (decodeProduct_factor g t d p hg hd kk).trans (by rw [hh, he])

theorem product_exact_of_local_inverse (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g)
    [HasPullback g p] (σ : pullback g p ⟶ F)
    (hσ : σ ≫ pullback.lift t d hd.symm = 𝟙 _)
    (hι : pullback.lift t d hd.symm ≫ σ = 𝟙 _) :
    Function.Bijective (decodeProduct g t d p hg hd) := by
  refine ⟨?_, product_cover_of_local_section g t d p hg hd σ hσ⟩
  intro k l he
  apply Subtype.ext
  have hdkl : k.val ≫ d = l.val ≫ d := by
    rw [← decodeProduct_factor g t d p hg hd k, ← decodeProduct_factor g t d p hg hd l, he]
  have eq : k.val ≫ pullback.lift t d hd.symm =
      l.val ≫ pullback.lift t d hd.symm := by
    apply pullback.hom_ext
    · simp [Category.assoc, k.property.1, l.property.1]
    · simpa [Category.assoc] using hdkl
  have eq' := congrArg (fun m => m ≫ σ) eq
  simpa [Category.assoc, hι] using eq'

/-- Refining a universal proof must retain the particular previously
    admitted target proof f0, not any compatible target proof. -/
theorem product_relative_same_prior {Eplus Fplus : Cᵒᵖ ⥤ Type w}
    (g : Y ⟶ A) (t : F ⟶ Y) (pplus : Eplus ⟶ A)
    (tplus : Fplus ⟶ Y) (d : F ⟶ E)
    (dplus : Fplus ⟶ Eplus) (r : Eplus ⟶ E) (v : Fplus ⟶ F)
    (hv : v ≫ t = tplus) (f0 : Y ⟶ F) (splus : A ⟶ Eplus)
    (hf0 : f0 ≫ t = 𝟙 Y) (hsplus : splus ≫ pplus = 𝟙 A)
    (hjoint : f0 ≫ d = (g ≫ splus) ≫ r)
    (hlift : ElaborationRelative.WeakAt Y r v d dplus) :
    ∃ fplus : Y ⟶ Fplus, fplus ≫ v = f0 ∧
      fplus ≫ dplus = g ≫ splus ∧
      fplus ≫ tplus = 𝟙 Y ∧
      (fplus ≫ dplus) ≫ pplus = g ∧
      Coherent g (fplus ≫ dplus) := by
  obtain ⟨fplus, hfv, hfd⟩ := hlift f0 (g ≫ splus) hjoint
  refine ⟨fplus, hfv, hfd, ?_, ?_, ?_⟩
  · rw [← hv, ← Category.assoc, hfv, hf0]
  · rw [hfd, Category.assoc, hsplus, Category.comp_id]
  · rw [hfd]
    intro c a b hab
    exact congrArg (splus.app c) hab

/-- Exact staged descent: one same actual intermediate proof and
    one same outer proof, with their original dependent projections. -/
def Staged (q : Z ⟶ Y) (g : Y ⟶ A) (f : Z ⟶ F)
    (pF : F ⟶ Y) (d : F ⟶ E) (pE : E ⟶ A) : Prop :=
  ∃ m : Y ⟶ F, ∃ s : A ⟶ E,
    q ≫ m = f ∧ m ≫ pF = 𝟙 Y ∧
    s ≫ pE = 𝟙 A ∧ m ≫ d = g ≫ s

theorem staged_iff_flat_and_middle (q : Z ⟶ Y) (g : Y ⟶ A) (f : Z ⟶ F)
    (pF : F ⟶ Y) (d : F ⟶ E) (pE : E ⟶ A)
    (hq : Cover q) (hg : Cover g)
    (hf : f ≫ pF = q) (hd : d ≫ pE = pF ≫ g) :
    Staged q g f pF d pE ↔ Coherent (q ≫ g) (f ≫ d) ∧ Coherent q f := by
  constructor
  · rintro ⟨m, s, hm, hmp, hsp, hms⟩
    constructor
    · apply (coherent_iff_unique_descent (q ≫ g) (f ≫ d) (cover_comp q g hq hg)).mpr
      have hh : (q ≫ g) ≫ s = f ≫ d := by
        rw [Category.assoc, ← hms, ← Category.assoc, hm]
      exact ⟨s, hh, fun t ht => cover_cancel _ (cover_comp q g hq hg) _ _ (ht.trans hh.symm)⟩
    · apply (coherent_iff_unique_descent q f hq).mpr
      exact ⟨m, hm, fun t ht => cover_cancel q hq _ _ (ht.trans hm.symm)⟩
  · rintro ⟨hflat,hmid⟩
    obtain ⟨m, hm, _⟩ := (dependent_descent q pF f hq hf).mp hmid
    have he : (f ≫ d) ≫ pE = q ≫ g := by
      rw [Category.assoc, hd, ← Category.assoc, hf]
    obtain ⟨s, hs, _⟩ :=
      (dependent_descent (q ≫ g) pE (f ≫ d) (cover_comp q g hq hg) he).mp hflat
    refine ⟨m,s,hm.1,hm.2,hs.2,?_⟩
    apply cover_cancel q hq
    rw [← Category.assoc, hm.1, ← hs.1, Category.assoc]

theorem staged_unique (q : Z ⟶ Y) (g : Y ⟶ A) (f : Z ⟶ F)
    (d : F ⟶ E) (hq : Cover q) (hg : Cover g)
    (m₁ m₂ : Y ⟶ F) (s₁ s₂ : A ⟶ E)
    (hm₁ : q ≫ m₁ = f) (hm₂ : q ≫ m₂ = f)
    (hs₁ : m₁ ≫ d = g ≫ s₁) (hs₂ : m₂ ≫ d = g ≫ s₂) :
    m₁ = m₂ ∧ s₁ = s₂ := by
  have hm := cover_cancel q hq m₁ m₂ (hm₁.trans hm₂.symm)
  exact ⟨hm,cover_cancel g hg _ _ (by rw [← hs₁, ← hs₂, hm])⟩

/-- Faithfulness of the intermediate body comparison removes the
    extra staged equality. Both projections are needed. -/
theorem flat_implies_middle (q : Z ⟶ Y) (g : Y ⟶ A) (f : Z ⟶ F)
    (pF : F ⟶ Y) (d : F ⟶ E) (hf : f ≫ pF = q)
    (hinj : ∀ c (a b : F.obj c), pF.app c a = pF.app c b →
      d.app c a = d.app c b → a = b)
    (hflat : Coherent (q ≫ g) (f ≫ d)) : Coherent q f := by
  intro c a b hab
  apply hinj c
  · have ha := congrArg (fun k : Z ⟶ Y => k.app c a) hf
    have hb := congrArg (fun k : Z ⟶ Y => k.app c b) hf
    exact ha.trans (hab.trans hb.symm)
  · exact hflat c a b (congrArg (g.app c) hab)

end ElaborationPresheaf

namespace ElaborationPresheaf
universe u v w
variable {C : Type u} [Category.{v} C]
variable {A Y E F J K : Cᵒᵖ ⥤ Type w}

/-- A lawful structural duplicate representation of the same bound
    argument. Use only when the language admits these tagged branches. -/
def Doubled (P : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj c := P.obj c × Bool
  map f := fun x => (P.map f x.1, x.2)
  map_id c := by
    ext x <;> simp
  map_comp f g := by
    ext x <;> simp

def foldDouble (P : Cᵒᵖ ⥤ Type w) : Doubled P ⟶ P where
  app _ := Prod.fst
  naturality := by intros; rfl

def includeDouble (P : Cᵒᵖ ⥤ Type w) (b : Bool) : P ⟶ Doubled P where
  app _ x := (x,b)
  naturality := by intros; rfl

def branchDouble {P R : Cᵒᵖ ⥤ Type w} (f₀ f₁ : P ⟶ R) : Doubled P ⟶ R where
  app c x := if x.2 then f₁.app c x.1 else f₀.app c x.1
  naturality := by
    intro c c' u
    ext x
    cases h : x.2
    · simpa [Doubled, h] using f₀.naturality_apply u x.1
    · simpa [Doubled, h] using f₁.naturality_apply u x.1

theorem coverDouble (P : Cᵒᵖ ⥤ Type w) : Cover (foldDouble P) := by
  intro c a
  exact ⟨(a,false), rfl⟩

theorem branch_same_decoded {P R S : Cᵒᵖ ⥤ Type w}
    (f₀ f₁ : P ⟶ R) (d : R ⟶ S) (h : f₀ ≫ d = f₁ ≫ d) :
    branchDouble f₀ f₁ ≫ d = foldDouble P ≫ f₀ ≫ d := by
  apply nat_equal
  intro c x
  have h' := congrArg (fun t : P ⟶ S => t.app c x.1) h
  change d.app c (f₀.app c x.1) = d.app c (f₁.app c x.1) at h'
  change d.app c (if x.2 then f₁.app c x.1 else f₀.app c x.1) =
    d.app c (f₀.app c x.1)
  cases h'₂ : x.2 <;> simp [h']

/-- Sharp obstruction for permitted duplicate binders and actual distinct
    equally decoded intermediate proof branches. No fictitious hidden probe. -/
theorem flat_not_middle_duplicate {P R S T : Cᵒᵖ ⥤ Type w}
    (f₀ f₁ : P ⟶ R) (d : R ⟶ S) (p : R ⟶ T)
    (heq : f₀ ≫ d = f₁ ≫ d) (hbase : f₀ ≫ p = f₁ ≫ p) (hne : f₀ ≠ f₁) :
    ∃ k : Doubled P ⟶ R,
      k ≫ d = foldDouble P ≫ f₀ ≫ d ∧
      k ≫ p = foldDouble P ≫ f₀ ≫ p ∧
      Coherent (foldDouble P) (k ≫ d) ∧
      ¬ Coherent (foldDouble P) k := by
  refine ⟨branchDouble f₀ f₁, branch_same_decoded f₀ f₁ d heq,
    branch_same_decoded f₀ f₁ p hbase, ?_, ?_⟩
  · rw [branch_same_decoded f₀ f₁ d heq]
    intro c a b hab
    exact congrArg ((f₀ ≫ d).app c) hab
  · intro hc
    obtain ⟨m, hm, _⟩ :=
      (coherent_iff_unique_descent (foldDouble P) (branchDouble f₀ f₁) (coverDouble P)).mp hc
    have h₀ : m = f₀ := by
      have hh := congrArg (fun v => includeDouble P false ≫ v) hm
      exact hh
    have h₁ : m = f₁ := by
      have hh := congrArg (fun v => includeDouble P true ≫ v) hm
      exact hh
    exact hne (h₀.symm.trans h₁)

/-- The required bound-domain projectivity tests coherent NATURAL
    proof lifting, not pointwise existence of witnesses. -/
def ProjectiveProbe (J : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ {R S : Cᵒᵖ ⥤ Type w} (f : J ⟶ S) (e : R ⟶ S),
    Cover e → ∃ k : J ⟶ R, k ≫ e = f

theorem retract_projective {P Q : Cᵒᵖ ⥤ Type w} (s : P ⟶ Q) (r : Q ⟶ P)
    (hs : s ≫ r = 𝟙 P) (hp : ProjectiveProbe Q) : ProjectiveProbe P := by
  intro R S f e he
  obtain ⟨k, hk⟩ := hp (r ≫ f) e he
  exact ⟨s ≫ k, by rw [Category.assoc, hk, ← Category.assoc, hs, Category.id_comp]⟩

theorem yoneda_projective (c : C) :
    ProjectiveProbe (yoneda.obj c : Cᵒᵖ ⥤ Type v) := by
  intro R S f e he
  obtain ⟨a, ha⟩ := he (Opposite.op c) (yonedaEquiv f)
  refine ⟨yonedaEquiv.symm a, yonedaEquiv.injective ?_⟩
  simpa [yonedaEquiv_comp] using ha

theorem coproduct_yoneda_projective {I : Type w} (ι : I → C)
    [HasCoproduct (fun i => yoneda.obj (ι i))] :
    ProjectiveProbe (∐ (fun i => yoneda.obj (ι i))) := by
  intro R S f e he
  classical
  have hi : ∀ i, ∃ a : yoneda.obj (ι i) ⟶ R,
      a ≫ e = Sigma.ι (fun j => yoneda.obj (ι j)) i ≫ f :=
    fun i => yoneda_projective (ι i) _ e he
  choose a ha using hi
  refine ⟨Sigma.desc a, ?_⟩
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, Sigma.ι_desc, ha]

/-- Canonical representable presentation of the actual argument
    presheaf, whose splitting is a reusable structural certificate. -/
noncomputable def canonicalCoverMap (J : Cᵒᵖ ⥤ Type v)
    [HasCoproduct (fun i : Σ c : C, J.obj (Opposite.op c) => yoneda.obj i.1)] :
    (∐ (fun i : Σ c : C, J.obj (Opposite.op c) => yoneda.obj i.1)) ⟶ J :=
  Sigma.desc (fun i => yonedaEquiv.symm i.2)

theorem canonical_cover (J : Cᵒᵖ ⥤ Type v)
    [HasCoproduct (fun i : Σ c : C, J.obj (Opposite.op c) => yoneda.obj i.1)] :
    Cover (canonicalCoverMap J) := by
  intro c a
  let i : Σ c : C, J.obj (Opposite.op c) := ⟨c.unop, a⟩
  let j := Sigma.ι (fun k : Σ c : C, J.obj (Opposite.op c) => yoneda.obj k.1) i
  have hj : j ≫ canonicalCoverMap J = yonedaEquiv.symm i.2 := by
    simp [j, canonicalCoverMap]
  refine ⟨j.app c (𝟙 c.unop), ?_⟩
  have hh := congrArg (fun k => yonedaEquiv (X := i.1) k) hj
  change yonedaEquiv (j ≫ canonicalCoverMap J) = yonedaEquiv (yonedaEquiv.symm i.2) at hh
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_apply] at hh
  exact hh

theorem projective_iff_canonical_split (J : Cᵒᵖ ⥤ Type v)
    [HasCoproduct (fun i : Σ c : C, J.obj (Opposite.op c) => yoneda.obj i.1)] :
    ProjectiveProbe J ↔ ∃ s : J ⟶ (∐ (fun i : Σ c : C, J.obj (Opposite.op c) => yoneda.obj i.1)),
      s ≫ canonicalCoverMap J = 𝟙 J := by
  constructor
  · intro hp
    exact hp (𝟙 J) (canonicalCoverMap J) (canonical_cover J)
  · rintro ⟨s,hs⟩
    exact retract_projective s (canonicalCoverMap J) hs
      (coproduct_yoneda_projective (fun i : Σ c : C, J.obj (Opposite.op c) => i.1))

/-- Exact universal proof coverage on a verified projective argument
    presheaf even when the actual body decoder is only pointwise onto. -/
theorem product_cover_of_projective (g : Y ⟶ A) (t : F ⟶ Y) (d : F ⟶ E) (p : E ⟶ A)
    (hg : Cover g) (hd : d ≫ p = t ≫ g)
    [HasPullback g p] (hY : ProjectiveProbe Y)
    (hcover : Cover (pullback.lift t d hd.symm)) :
    Function.Surjective (decodeProduct g t d p hg hd) := by
  intro s
  let m : Y ⟶ pullback g p := pullback.lift (𝟙 Y) (g ≫ s.val) (by simp [s.property])
  obtain ⟨k,hk⟩ := hY m (pullback.lift t d hd.symm) hcover
  have ht : k ≫ t = 𝟙 Y := by
    have eq := congrArg (fun l => l ≫ pullback.fst g p) hk
    simpa [m, Category.assoc] using eq
  have he : k ≫ d = g ≫ s.val := by
    have eq := congrArg (fun l => l ≫ pullback.snd g p) hk
    simpa [m, Category.assoc] using eq
  let kk := (productJointEquiv g t d p hg hd).symm ⟨(k,s.val), ht,s.property,he.symm⟩
  refine ⟨kk, ?_⟩
  apply Subtype.ext
  apply cover_cancel g hg
  have hh : kk.val = k := by simp [kk, productJointEquiv]
  exact (decodeProduct_factor g t d p hg hd kk).trans (by rw [hh, he])

/-- An independently qualified local proof cover that has no natural
    section cannot be turned into a universal proof by taking its truth
    or by selecting unrelated local records. -/
theorem local_cover_not_uniform {R S : Cᵒᵖ ⥤ Type w}
    (q : R ⟶ S) (h : Cover q) (hn : ¬ ∃ k : S ⟶ R, k ≫ q = 𝟙 S) :
    (∀ c (a : S.obj c), ∃ r : R.obj c, q.app c r = a) ∧
    ¬ Nonempty {k : S ⟶ R // k ≫ q = 𝟙 S} := by
  refine ⟨h, ?_⟩
  rintro ⟨⟨k,hk⟩⟩
  exact hn ⟨k,hk⟩

end ElaborationPresheaf
