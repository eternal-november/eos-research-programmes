import Mathlib

/-!
Scoped proof elaboration: actual record weakening on lawful scope lattice,
relative exit reflection, and finite ordered independently qualified
proposal profiles. No arbitrary dependent typing, search or scoped
operational replay is asserted.
-/

open CategoryTheory

namespace ScopedRecord

universe u v
variable {L : Type u} [Lattice L]

/-- A covariant record functor represents weakening along admitted
    subcontext inclusions (opposite to contextual projections). -/
abbrev Records (L : Type u) [Lattice L] := L ⥤ Type v

def weaken (W : Records L) {a b : L} (h : a ≤ b) (x : W.obj a) : W.obj b :=
  W.map (homOfLE h) x

theorem weaken_self (W : Records L) (a : L) (x : W.obj a) :
    weaken W (le_refl a) x = x := by
  simp [weaken]

theorem weaken_comp (W : Records L) {a b c : L} (h : a ≤ b) (k : b ≤ c) (x : W.obj a) :
    weaken W k (weaken W h x) = weaken W (h.trans k) x := by
  simp [weaken, ← FunctorToTypes.map_comp_apply, homOfLE_comp]

/-- Actual proof-bearing lift, not inhabitation of the underlying judgement. -/
def Supports (W : Records L) {b : L} (w : W.obj b) (a : L) : Prop :=
  ∃ h : a ≤ b, ∃ x : W.obj a, weaken W h x = w

def supportFamily (W : Records L) {b : L} (w : W.obj b) : Set L :=
  {a | Supports W w a}

theorem supports_self (W : Records L) {b : L} (w : W.obj b) :
    Supports W w b := ⟨le_rfl, w, weaken_self W b w⟩

theorem supports_up (W : Records L) {a c b : L} {w : W.obj b}
    (ha : Supports W w a) (hac : a ≤ c) (hcb : c ≤ b) : Supports W w c := by
  obtain ⟨hab, x, hx⟩ := ha
  exact ⟨hcb, weaken W hac x, (weaken_comp W hac hcb x).trans hx⟩

def InjectiveWeakening (W : Records L) : Prop :=
  ∀ {a b : L} (h : a ≤ b), Function.Injective (weaken W h)

def MeetExact (W : Records L) : Prop :=
  ∀ {a c b : L} (w : W.obj b), Supports W w a → Supports W w c →
    Supports W w (a ⊓ c)

def HasLeastScopes (W : Records L) : Prop :=
  ∀ (b : L) (w : W.obj b), ∃ g : L, IsLeast (supportFamily W w) g

/-- Finite meet closure gives ATTAINED least scopes, rather than
    merely a possibly inadmissible intersection. -/
theorem leastScopes_iff_meetExact [Finite L] (W : Records L) :
    HasLeastScopes W ↔ MeetExact W := by
  constructor
  · intro h a c b w ha hc
    obtain ⟨g, hg⟩ := h b w
    have hab : a ≤ b := ha.choose
    exact supports_up W hg.1 (le_inf (hg.2 ha) (hg.2 hc)) (inf_le_left.trans hab)
  · intro h b w
    obtain ⟨g, hg⟩ := (Set.toFinite (supportFamily W w)).exists_minimal
      ⟨b, supports_self W w⟩
    refine ⟨g, hg.1, ?_⟩
    intro a ha
    have hm : g ⊓ a ∈ supportFamily W w := h w hg.1 ha
    exact (hg.le_of_le hm inf_le_left).trans inf_le_right

theorem least_scope_membership (W : Records L) {b g a : L}
    {w : W.obj b} (hg : IsLeast (supportFamily W w) g) :
    Supports W w a ↔ g ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨hg.2 h, h.choose⟩
  · rintro ⟨hga, hab⟩
    exact supports_up W hg.1 hga hab

/-- Actual pullback of records over the same larger context. -/
def MeetMatching (W : Records L) {a c b : L} (h : a ≤ b) (k : c ≤ b) :=
  {p : W.obj a × W.obj c // weaken W h p.1 = weaken W k p.2}

def meetMap (W : Records L) {a c b : L} (h : a ≤ b) (k : c ≤ b)
    (x : W.obj (a ⊓ c)) : MeetMatching W h k :=
  ⟨⟨weaken W inf_le_left x, weaken W inf_le_right x⟩, by
    rw [weaken_comp, weaken_comp]⟩

theorem meet_exact_iff_surjective (W : Records L) (hinj : InjectiveWeakening W) :
    MeetExact W ↔ ∀ {a c b : L} (h : a ≤ b) (k : c ≤ b),
      Function.Surjective (meetMap W h k) := by
  constructor
  · intro he a c b h k p
    obtain ⟨hab, x, hx⟩ := he (weaken W h p.val.1) ⟨h, p.val.1, rfl⟩
      ⟨k, p.val.2, p.property.symm⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply hinj h
      change weaken W h (weaken W inf_le_left x) = _
      rw [weaken_comp]
      exact hx
    · apply hinj k
      change weaken W k (weaken W inf_le_right x) = _
      rw [weaken_comp]
      exact hx.trans p.property
  · intro he a c b w ha hc
    obtain ⟨h, x, hx⟩ := ha
    obtain ⟨k, y, hy⟩ := hc
    let p : MeetMatching W h k := ⟨⟨x, y⟩, hx.trans hy.symm⟩
    obtain ⟨z, hz⟩ := he h k p
    have hzx : weaken W (inf_le_left : a ⊓ c ≤ a) z = x :=
      congrArg (fun t : MeetMatching W h k => t.val.1) hz
    refine ⟨inf_le_left.trans h, z, ?_⟩
    exact (weaken_comp W (inf_le_left : a ⊓ c ≤ a) h z).symm.trans
      (by rw [hzx, hx])

theorem meet_map_injective (W : Records L) (hinj : InjectiveWeakening W)
    {a c b : L} (h : a ≤ b) (k : c ≤ b) :
    Function.Injective (meetMap W h k) := by
  intro x y hxy
  apply hinj (inf_le_left : a ⊓ c ≤ a)
  exact congrArg (fun t : MeetMatching W h k => t.val.1) hxy

/-- Generic exact support/pullback theorem on an actual finite scope lattice. -/
theorem leastScopes_iff_bijective_meets [Finite L] (W : Records L)
    (hinj : InjectiveWeakening W) :
    HasLeastScopes W ↔ ∀ {a c b : L} (h : a ≤ b) (k : c ≤ b),
      Function.Bijective (meetMap W h k) := by
  rw [leastScopes_iff_meetExact, meet_exact_iff_surjective W hinj]
  constructor
  · intro hs a c b h k
    exact ⟨meet_map_injective W hinj h k, hs h k⟩
  · intro hs a c b h k
    exact (hs h k).2

/-- The least scope is stable on actual weakenings, not arbitrary
    specializations. -/
theorem least_grade_stable (W : Records L) (hinj : InjectiveWeakening W)
    (he : MeetExact W) {b c g : L} (h : b ≤ c) (w : W.obj b)
    (hg : IsLeast (supportFamily W w) g) :
    IsLeast (supportFamily W (weaken W h w)) g := by
  constructor
  · obtain ⟨hgb, v, hv⟩ := hg.1
    refine ⟨hgb.trans h, v, ?_⟩
    exact (weaken_comp W hgb h v).symm.trans (by rw [hv])
  · intro a ha
    have hm := he (weaken W h w) ⟨h, w, rfl⟩ ha
    obtain ⟨hmc, v, hv⟩ := hm
    have hmv : weaken W (inf_le_left : b ⊓ a ≤ b) v = w := by
      apply hinj h
      rw [weaken_comp]
      exact hv
    exact (hg.2 (show Supports W w (b ⊓ a) from ⟨inf_le_left, v, hmv⟩)).trans
      inf_le_right

/-- Material distinction when two actual supports do not have
    a common strengthening at their meet. -/
theorem failed_meet_no_least (W : Records L) {a c b : L} (w : W.obj b)
    (ha : Supports W w a) (hc : Supports W w c)
    (hn : ¬ Supports W w (a ⊓ c)) :
    ¬ ∃ g, IsLeast (supportFamily W w) g := by
  rintro ⟨g, hg⟩
  exact hn (supports_up W hg.1 (le_inf (hg.2 ha) (hg.2 hc))
    (inf_le_left.trans ha.choose))

/-- Genuine unique old proof record, at the actual scope. -/
theorem support_unique_lift (W : Records L) (hinj : InjectiveWeakening W)
    {a b : L} (h : a ≤ b) (w : W.obj b) :
    Supports W w a ↔ ∃! x : W.obj a, weaken W h x = w := by
  constructor
  · rintro ⟨_, x, hx⟩
    refine ⟨x, hx, ?_⟩
    intro y hy
    exact hinj h (hy.trans hx.symm)
  · rintro ⟨x, hx, _⟩
    exact ⟨h, x, hx⟩

/-- Exact composition of partial strengthening as actual records.
    The intermediate lift is not independently selected. -/
theorem strengthening_chain (W : Records L) (hinj : InjectiveWeakening W)
    {a b c : L} (h : a ≤ b) (k : b ≤ c) (w : W.obj c) :
    (∃! x : W.obj a, weaken W (h.trans k) x = w) ↔
      ∃! p : W.obj a × W.obj b,
        weaken W h p.1 = p.2 ∧ weaken W k p.2 = w := by
  constructor
  · rintro ⟨x, hx, hu⟩
    refine ⟨(x, weaken W h x), ⟨rfl, (weaken_comp W h k x).trans hx⟩, ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    change weaken W h y = z at hy
    change weaken W k z = w at hz
    have hyy : y = x := hu y ((weaken_comp W h k y).symm.trans (by rw [hy, hz]))
    exact Prod.ext hyy (by simpa [hyy] using hy.symm)
  · rintro ⟨⟨x,z⟩, ⟨hx,hz⟩, hu⟩
    change weaken W h x = z at hx
    change weaken W k z = w at hz
    have hxx : weaken W (h.trans k) x = w :=
      (weaken_comp W h k x).symm.trans (by rw [hx, hz])
    refine ⟨x, hxx, ?_⟩
    intro y hy
    exact hinj (h.trans k) (hy.trans hxx.symm)

end ScopedRecord

namespace ScopedRecord

universe u v u' u''
variable {L : Type u} [Lattice L]
variable {K : Type u'} [Lattice K]
variable {M : Type u''} [Lattice M]

/-- Fixed actual paired records with no additional dependent coupling.
    A true dependent proof bundle must supply its own record functor. -/
def productRecords (W V : Records L) : Records L where
  obj a := W.obj a × V.obj a
  map f := fun p => (W.map f p.1, V.map f p.2)
  map_id a := by funext p; simp
  map_comp f g := by funext p; simp [FunctorToTypes.map_comp_apply]

theorem product_support (W V : Records L) {a b : L}
    (x : W.obj b) (y : V.obj b) :
    Supports (productRecords W V) (b := b) (x,y) a ↔
      Supports W x a ∧ Supports V y a := by
  constructor
  · rintro ⟨h, p, hp⟩
    exact ⟨⟨h, p.1, congrArg Prod.fst hp⟩, ⟨h, p.2, congrArg Prod.snd hp⟩⟩
  · rintro ⟨⟨h, x', hx⟩, ⟨_, y', hy⟩⟩
    exact ⟨h, (x',y'), Prod.ext hx hy⟩

theorem product_grade_join (W V : Records L) {b p q : L}
    (x : W.obj b) (y : V.obj b)
    (hp : IsLeast (supportFamily W x) p) (hq : IsLeast (supportFamily V y) q) :
    IsLeast (supportFamily (productRecords W V) (b := b) (x,y)) (p ⊔ q) := by
  constructor
  · apply (product_support W V x y).mpr
    have hpb : p ≤ b := (show Supports W x p from hp.1).choose
    have hqb : q ≤ b := (show Supports V y q from hq.1).choose
    exact ⟨supports_up W hp.1 le_sup_left (sup_le hpb hqb),
      supports_up V hq.1 le_sup_right (sup_le hpb hqb)⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := (product_support W V x y).mp ha
    exact sup_le (hp.2 hx) (hq.2 hy)

/-- A genuine scope comparison is a natural transformation over
    the actual monotone context inclusion map. -/
theorem compare_weaken (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {a b : L} (h : a ≤ b) (x : W.obj a) :
    θ.app b (weaken W h x) = weaken V (φ.monotone h) (θ.app a x) := by
  exact FunctorToTypes.naturality _ _ θ (homOfLE h) x

theorem support_forward (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {a b : L} {w : W.obj b} (h : Supports W w a) :
    Supports V (θ.app b w) (φ a) := by
  obtain ⟨hab, x, hx⟩ := h
  exact ⟨φ.monotone hab, θ.app a x, (compare_weaken W V φ θ hab x).symm.trans
    (congrArg (θ.app b) hx)⟩

def ReflectsExit (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V) : Prop :=
  ∀ {a b : L}, a ≤ b → ∀ w : W.obj b,
    Supports V (θ.app b w) (φ a) → Supports W w a

def ExitMatching (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {a b : L} (h : a ≤ b) :=
  {p : W.obj b × V.obj (φ a) //
    θ.app b p.1 = weaken V (φ.monotone h) p.2}

def exitMap (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {a b : L} (h : a ≤ b) (x : W.obj a) : ExitMatching W V φ θ h :=
  ⟨⟨weaken W h x, θ.app a x⟩, compare_weaken W V φ θ h x⟩

/-- Exact domain reflection iff a genuine relative matching
    square has a unique lift. The target's weakening injection is
    load-bearing; soundness of proof translation is not enough. -/
theorem reflect_exit_iff_cartesian (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    (hw : InjectiveWeakening W) (hv : InjectiveWeakening V) :
    ReflectsExit W V φ θ ↔ ∀ {a b : L} (h : a ≤ b),
      Function.Bijective (exitMap W V φ θ h) := by
  constructor
  · intro he a b h
    constructor
    · intro x y hxy
      exact hw h (congrArg (fun p : ExitMatching W V φ θ h => p.val.1) hxy)
    · intro p
      have hs : Supports V (θ.app b p.val.1) (φ a) :=
        ⟨φ.monotone h, p.val.2, p.property.symm⟩
      obtain ⟨_,x,hx⟩ := he h p.val.1 hs
      refine ⟨x, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · change θ.app a x = p.val.2
        apply hv (φ.monotone h)
        rw [← compare_weaken W V φ θ h x, hx]
        exact p.property
  · intro he a b h w hp
    obtain ⟨_, z, hz⟩ := hp
    let p : ExitMatching W V φ θ h := ⟨⟨w,z⟩, hz.symm⟩
    obtain ⟨x,hx⟩ := (he h).2 p
    exact ⟨h,x,congrArg (fun t : ExitMatching W V φ θ h => t.val.1) hx⟩

theorem transport_reconstructed (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V) (hv : InjectiveWeakening V)
    {a b : L} (h : a ≤ b) (x : W.obj a) (w : W.obj b) (z : V.obj (φ a))
    (hx : weaken W h x = w) (hz : weaken V (φ.monotone h) z = θ.app b w) :
    z = θ.app a x := by
  apply hv (φ.monotone h)
  rw [hz, ← compare_weaken W V φ θ h x, hx]

theorem grade_forward (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {b g : L} {g' : K} (w : W.obj b)
    (hg : IsLeast (supportFamily W w) g)
    (hg' : IsLeast (supportFamily V (θ.app b w)) g') :
    g' ≤ φ g := hg'.2 (support_forward W V φ θ hg.1)

theorem grade_exact_at_source_tests (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    (hr : ReflectsExit W V φ θ) {a b g : L} {g' : K} (h : a ≤ b) (w : W.obj b)
    (hg : IsLeast (supportFamily W w) g)
    (hg' : IsLeast (supportFamily V (θ.app b w)) g') :
    g' ≤ φ a ↔ g ≤ a := by
  have h₁ := least_scope_membership W (a := a) hg
  have h₂ := least_scope_membership V (a := φ a) hg'
  constructor
  · intro h'
    exact (h₁.mp (hr h w (h₂.mpr ⟨h', φ.monotone h⟩))).1
  · intro h'
    exact (h₂.mp (support_forward W V φ θ (h₁.mpr ⟨h', h⟩))).1

def composedNat (W : Records L) (V : Records K) (U : Records M)
    (φ : L →o K) (ψ : K →o M)
    (θ : W ⟶ φ.toFunctor ⋙ V) (η : V ⟶ ψ.toFunctor ⋙ U) :
    W ⟶ (ψ.comp φ).toFunctor ⋙ U :=
  θ ≫ Functor.whiskerLeft φ.toFunctor η

/-- Exact weakening comparison pastes through the same actual
    intermediate record, rather than a fresh matching witness. -/
theorem reflect_exit_composes (W : Records L) (V : Records K) (U : Records M)
    (φ : L →o K) (ψ : K →o M)
    (θ : W ⟶ φ.toFunctor ⋙ V) (η : V ⟶ ψ.toFunctor ⋙ U)
    (hθ : ReflectsExit W V φ θ) (hη : ReflectsExit V U ψ η) :
    ReflectsExit W U (ψ.comp φ) (composedNat W V U φ ψ θ η) := by
  intro a b h w hw
  exact hθ h w (hη (φ.monotone h) (θ.app b w) hw)

end ScopedRecord

namespace OrderedProposals

open Set
universe u v
variable {A : Type u} {R : Type v}

/-- The proof producer can include its protected occurrence tag
    together with its retained record. Acceptance is the genuine
    closure domain on the admitted test scopes. -/
structure Proposal (A : Type u) (R : Type v) where
  producer : R
  accepts : Set A

def cover : List (Proposal A R) → Set A
  | [] => ∅
  | p :: ps => p.accepts ∪ cover ps

noncomputable def firstAt (a : A) : List (Proposal A R) → Option (Proposal A R)
  | [] => none
  | p :: ps => by
    classical
    exact if a ∈ p.accepts then some p else firstAt a ps

/-- Stateful reduction starts with the already covered scope family,
    not an arbitrary new local winner. -/
noncomputable def redFrom (C : Set A) : List (Proposal A R) → List (Proposal A R)
  | [] => []
  | p :: ps => by
    classical
    exact if p.accepts ⊆ C then redFrom (C ∪ p.accepts) ps
          else p :: redFrom (C ∪ p.accepts) ps

noncomputable def normalize (ps : List (Proposal A R)) : List (Proposal A R) :=
  redFrom ∅ ps

theorem cover_membership (ps : List (Proposal A R)) (a : A) :
    a ∈ cover ps ↔ ∃ p ∈ ps, a ∈ p.accepts := by
  induction ps with
  | nil => simp [cover]
  | cons p ps ih =>
    simp only [cover, Set.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨q, hq, ha⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, ha⟩
    · rintro ⟨q, (rfl | hq), ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨q,hq,ha⟩

theorem first_none_iff (ps : List (Proposal A R)) (a : A) :
    firstAt a ps = none ↔ a ∉ cover ps := by
  classical
  induction ps with
  | nil => simp [firstAt, cover]
  | cons p ps ih =>
    by_cases h : a ∈ p.accepts
    · simp [firstAt, cover, h]
    · simp [firstAt, cover, h, ih]

theorem first_some_mem (ps : List (Proposal A R)) (a : A) (p : Proposal A R)
    (h : firstAt a ps = some p) : p ∈ ps := by
  classical
  induction ps with
  | nil => simp [firstAt] at h
  | cons q ps ih =>
    by_cases ha : a ∈ q.accepts
    · simp [firstAt, ha] at h
      simp [← h]
    · simp [firstAt, ha] at h
      exact List.mem_cons.mpr (Or.inr (ih h))

/-- The reduction preserves all prefix coverage for the corresponding
    accumulator, regardless of deleting covered entries. -/
theorem cover_redFrom (ps : List (Proposal A R)) (C : Set A) :
    C ∪ cover (redFrom C ps) = C ∪ cover ps := by
  classical
  induction ps generalizing C with
  | nil => simp [redFrom, cover]
  | cons p ps ih =>
    by_cases hd : p.accepts ⊆ C
    · have eq : C ∪ p.accepts = C := Set.union_eq_left.mpr hd
      simp only [redFrom, hd, if_true, cover, ← Set.union_assoc]
      rw [eq]
      exact ih C
    · simp only [redFrom, hd, if_false, cover, ← Set.union_assoc]
      exact ih (C ∪ p.accepts)

theorem cover_normalize (ps : List (Proposal A R)) :
    cover (normalize ps) = cover ps := by
  simpa [normalize] using cover_redFrom ps (∅ : Set A)

/-- The genuine first accepted proof is unchanged on any scope
    not already covered by the earlier prefix. -/
theorem first_redFrom (ps : List (Proposal A R)) (C : Set A) (a : A) (h : a ∉ C) :
    firstAt a (redFrom C ps) = firstAt a ps := by
  classical
  induction ps generalizing C with
  | nil => rfl
  | cons p ps ih =>
    by_cases hd : p.accepts ⊆ C
    · have ha : a ∉ p.accepts := fun hm => h (hd hm)
      have hc : a ∉ C ∪ p.accepts := by simp [h, ha]
      simp only [redFrom, hd, if_true, firstAt, ha, if_false]
      exact ih _ hc
    · by_cases ha : a ∈ p.accepts
      · simp [redFrom, hd, firstAt, ha]
      · have hc : a ∉ C ∪ p.accepts := by simp [h, ha]
        simp only [redFrom, hd, if_false, firstAt, ha]
        exact ih _ hc

theorem first_normalize (ps : List (Proposal A R)) (a : A) :
    firstAt a (normalize ps) = firstAt a ps :=
  first_redFrom ps ∅ a (by simp)

/-- Every surviving proposal has an actual admissible scope on
    which it is first; not just a locally consistent producer. -/
theorem surviving_witness (ps : List (Proposal A R)) (C : Set A) (p : Proposal A R)
    (hp : p ∈ redFrom C ps) :
    ∃ a, a ∉ C ∧ firstAt a ps = some p := by
  classical
  induction ps generalizing C with
  | nil => simp [redFrom] at hp
  | cons q ps ih =>
    by_cases hd : q.accepts ⊆ C
    · simp only [redFrom, hd, if_true] at hp
      obtain ⟨a, ha, hf⟩ := ih _ hp
      have hac : a ∉ C := fun hm => ha (Or.inl hm)
      have haq : a ∉ q.accepts := fun hm => ha (Or.inr hm)
      exact ⟨a,hac,by simp [firstAt, haq, hf]⟩
    · simp only [redFrom, hd, if_false, List.mem_cons] at hp
      rcases hp with hq | hp
      · subst p
        obtain ⟨a, ha, hc⟩ := Set.not_subset.mp hd
        exact ⟨a,hc,by simp [firstAt, ha]⟩
      · obtain ⟨a, ha, hf⟩ := ih _ hp
        have hac : a ∉ C := fun hm => ha (Or.inl hm)
        have haq : a ∉ q.accepts := fun hm => ha (Or.inr hm)
        exact ⟨a,hac,by simp [firstAt, haq, hf]⟩

/-- Exact selectability of protected tagged records across the
    whole declared scope family. Unique occurrence tags are
    needed to distinguish equal records at different positions. -/
theorem survives_iff_selectable (ps : List (Proposal A R)) (p : Proposal A R) :
    p ∈ normalize ps ↔ ∃ a, firstAt a ps = some p := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := surviving_witness ps ∅ p h
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact first_some_mem (normalize ps) a p ((first_normalize ps a).trans ha)

/-- Reduction concatenates through the exact common prefix cover. -/
theorem redFrom_append (ps qs : List (Proposal A R)) (C : Set A) :
    redFrom C (ps ++ qs) = redFrom C ps ++ redFrom (C ∪ cover ps) qs := by
  classical
  induction ps generalizing C with
  | nil => simp [redFrom, cover]
  | cons p ps ih =>
    by_cases h : p.accepts ⊆ C
    · simp only [List.cons_append, redFrom, h, if_true, cover, ← Set.union_assoc]
      exact ih (C ∪ p.accepts)
    · simp only [List.cons_append, redFrom, h, if_false, cover, ← Set.union_assoc]
      rw [ih (C ∪ p.accepts)]

/-- Reducing under a weaker prior cover can safely precede
    reducing under the stronger actual prior cover. -/
theorem redFrom_absorb (ps : List (Proposal A R)) (C D : Set A) (hDC : D ⊆ C) :
    redFrom C (redFrom D ps) = redFrom C ps := by
  classical
  induction ps generalizing C D with
  | nil => rfl
  | cons p ps ih =>
    by_cases hd : p.accepts ⊆ D
    · have hc : p.accepts ⊆ C := hd.trans hDC
      have ed : D ∪ p.accepts = D := Set.union_eq_left.mpr hd
      have ec : C ∪ p.accepts = C := Set.union_eq_left.mpr hc
      simp only [redFrom, hd, if_true, hc, ed, ec]
      exact ih C D hDC
    · have hsub : D ∪ p.accepts ⊆ C ∪ p.accepts :=
        Set.union_subset_union_left _ hDC
      by_cases hc : p.accepts ⊆ C
      · simp only [redFrom, hd, if_false, hc, if_true]
        exact ih _ _ hsub
      · simp only [redFrom, hd, if_false, hc]
        rw [ih _ _ hsub]

/-- Actual graded ordered normalization algebra: nested profiles
    can normalize before composition, without committing a local
    winner or forgetting the common real acceptance domain. -/
theorem normalize_append (ps qs : List (Proposal A R)) :
    normalize (normalize ps ++ normalize qs) = normalize (ps ++ qs) := by
  unfold normalize
  rw [redFrom_append, redFrom_append]
  have ep : cover (redFrom ∅ ps) = cover ps := by
    simpa using cover_normalize ps
  rw [ep, redFrom_absorb ps ∅ ∅ (Set.Subset.rfl), redFrom_absorb qs _ ∅ (Set.empty_subset _)]

theorem normalize_idempotent (ps : List (Proposal A R)) :
    normalize (normalize ps) = normalize ps :=
  redFrom_absorb ps ∅ ∅ (Set.Subset.rfl)

theorem normalized_product_associative (ps qs rs : List (Proposal A R)) :
    normalize (normalize (ps ++ qs) ++ rs) =
      normalize (ps ++ normalize (qs ++ rs)) := by
  have l : normalize (normalize (ps ++ qs) ++ rs) = normalize ((ps ++ qs) ++ rs) := by
    apply Eq.trans (b := normalize (normalize (normalize (ps ++ qs)) ++ normalize rs))
    · exact (normalize_append (normalize (ps ++ qs)) rs).symm
    · rw [normalize_idempotent, normalize_append]
  have r : normalize (ps ++ normalize (qs ++ rs)) = normalize (ps ++ (qs ++ rs)) := by
    apply Eq.trans (b := normalize (normalize ps ++ normalize (normalize (qs ++ rs))))
    · exact (normalize_append ps (normalize (qs ++ rs))).symm
    · rw [normalize_idempotent, normalize_append]
  rw [l, r, List.append_assoc]

/-- A destructive early commit to the first eligible candidate is
    adequate at every future tested closing scope exactly when
    the candidate covers the whole remaining successful domain. -/
theorem singleton_commit_iff (p : Proposal A R) (ps : List (Proposal A R)) :
    (∀ a, firstAt a (p :: ps) = firstAt a [p]) ↔ cover ps ⊆ p.accepts := by
  classical
  constructor
  · intro h a ha
    by_contra hn
    have hf := h a
    simp only [firstAt, hn, if_false] at hf
    exact ((first_none_iff ps a).mp hf) ha
  · intro h a
    by_cases ha : a ∈ p.accepts
    · simp [firstAt, ha]
    · have hn : a ∉ cover ps := fun he => ha (h he)
      simp [firstAt, ha, (first_none_iff ps a).mpr hn]

end OrderedProposals

namespace OrderedProposals

open ScopedRecord
universe u v u' v'
variable {A : Type u} {R : Type v} {A' : Type u'} {R' : Type v'}

theorem first_some_accepted (a : A) (ps : List (Proposal A R)) (p : Proposal A R)
    (hf : firstAt a ps = some p) : a ∈ p.accepts := by
  classical
  induction ps with
  | nil => simp [firstAt] at hf
  | cons q ps ih =>
    by_cases hq : a ∈ q.accepts
    · simp [firstAt,hq] at hf
      exact hf ▸ hq
    · simp [firstAt,hq] at hf
      exact ih hf

/-- Compare the actual same ordered family at genuine source test
    scopes; adding untested target probes is a separate operation. -/
theorem first_transport_exact (ps : List (Proposal A R))
    (f : Proposal A R → Proposal A' R') (a : A) (a' : A')
    (h : ∀ p ∈ ps, a ∈ p.accepts ↔ a' ∈ (f p).accepts) :
    firstAt a' (ps.map f) = (firstAt a ps).map f := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps : ∀ q ∈ ps, a ∈ q.accepts ↔ a' ∈ (f q).accepts :=
      fun q hq => h q (by simp [hq])
    by_cases ha : a ∈ p.accepts
    · simp [firstAt, ha, hp.mp ha]
    · have ha' : a' ∉ (f p).accepts := fun hd => ha (hp.mpr hd)
      simp [firstAt, ha, ha', ih hps]

/-- Purely forward acceptance can change selected producer. The
    source has a real later selection, but the early candidate
    becomes newly accepted on the same compared scope. -/
theorem earlier_new_acceptance_changes_choice
    (p : Proposal A R) (ps : List (Proposal A R))
    (f : Proposal A R → Proposal A' R') (a : A) (a' : A')
    (hp : a ∉ p.accepts) (hp' : a' ∈ (f p).accepts)
    (q : Proposal A R) (hq : firstAt a ps = some q) (hne : f p ≠ f q) :
    firstAt a' ((p::ps).map f) ≠ (firstAt a (p::ps)).map f := by
  classical
  simp [firstAt, hp, hp', hq, hne]

end OrderedProposals

namespace ScopeProposal

open ScopedRecord OrderedProposals

universe u v
variable {L : Type u} [Lattice L]

/-- The grade includes its real record and least-scope certificate,
    not merely an externally given set-valued annotation. -/
structure GradedRecord (W : Records L) (b : L) where
  record : W.obj b
  grade : L
  least : IsLeast (supportFamily W record) grade

def asProposal (W : Records L) {b : L} (admitted : Set L) (p : GradedRecord W b) :
    Proposal L (GradedRecord W b) :=
  ⟨p, admitted ∩ supportFamily W p.record⟩

theorem proposal_membership (W : Records L) {b : L} (admitted : Set L)
    (p : GradedRecord W b) (a : L) :
    a ∈ (asProposal W admitted p).accepts ↔
      a ∈ admitted ∧ p.grade ≤ a ∧ a ≤ b := by
  change a ∈ admitted ∧ Supports W p.record a ↔ _
  rw [least_scope_membership W p.least]

/-- Dominance is exact precisely with the actually admitted test
    at the candidate's own least support. -/
theorem principal_dominance (W : Records L) {b : L} (admitted : Set L)
    (p : GradedRecord W b) (prior : List (GradedRecord W b))
    (test : p.grade ∈ admitted) :
    (asProposal W admitted p).accepts ⊆ cover (prior.map (asProposal W admitted)) ↔
      ∃ q ∈ prior, q.grade ≤ p.grade := by
  constructor
  · intro h
    have hm : p.grade ∈ (asProposal W admitted p).accepts := ⟨test,p.least.1⟩
    obtain ⟨r,hr,ha⟩ := (cover_membership _ _).mp (h hm)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact ⟨q,hq,((proposal_membership W admitted q _).mp ha).2.1⟩
  · rintro ⟨q,hq,hqp⟩ a ha
    obtain ⟨hadm,hpa,hab⟩ := (proposal_membership W admitted p a).mp ha
    apply (cover_membership _ _).mpr
    exact ⟨asProposal W admitted q, List.mem_map.mpr ⟨q,hq,rfl⟩,
      (proposal_membership W admitted q a).mpr ⟨hadm,hqp.trans hpa,hab⟩⟩

/-- A genuinely selected proposal has a unique original
    strengthening witness at the selected scope. -/
theorem selected_record_lifts (W : Records L) (hinj : InjectiveWeakening W)
    {a b : L} (h : a ≤ b) (admitted : Set L) (ps : List (GradedRecord W b))
    (p : Proposal L (GradedRecord W b))
    (hp : firstAt a (ps.map (asProposal W admitted)) = some p) :
    (∃ q ∈ ps, p = asProposal W admitted q) ∧
    ∃! x : W.obj a, weaken W h x = p.producer.record := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (first_some_mem _ _ _ hp)
  have ha := first_some_accepted _ _ _ hp
  exact ⟨⟨q,hq,rfl⟩, (support_unique_lift W hinj h q.record).mp ha.2⟩

/-- One early certificate suffices across every genuinely tested
    lower scope iff its dependency grade dominates every later
    admissible proposal (the latter's grade is a real test). -/
theorem singleton_scoped_commit_iff (W : Records L) {b : L} (admitted : Set L)
    (p : GradedRecord W b) (ps : List (GradedRecord W b))
    (tests : ∀ q ∈ ps, q.grade ∈ admitted) :
    (∀ a, firstAt a ((p::ps).map (asProposal W admitted)) =
      firstAt a [asProposal W admitted p]) ↔
    ∀ q ∈ ps, p.grade ≤ q.grade := by
  rw [List.map_cons, singleton_commit_iff]
  constructor
  · intro h q hq
    have he : q.grade ∈ cover (ps.map (asProposal W admitted)) :=
      (cover_membership _ _).mpr ⟨asProposal W admitted q,
        List.mem_map.mpr ⟨q,hq,rfl⟩, ⟨tests q hq,q.least.1⟩⟩
    exact (proposal_membership W admitted p _).mp (h he) |>.2.1
  · intro h a ha
    obtain ⟨r,hr,hra⟩ := (cover_membership _ _).mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hadm,hqa,hab⟩ := (proposal_membership W admitted q a).mp hra
    exact (proposal_membership W admitted p a).mpr ⟨hadm,(h q hq).trans hqa,hab⟩

end ScopeProposal

namespace ScopeProposal

open ScopedRecord OrderedProposals
universe u v u' z
variable {L : Type u} [Lattice L] {K : Type u'} [Lattice K]
variable {Tag : Type z}

/-- Retain the actual occurrence identity independently of proof record
    equality, as required by the selected-producer grade. -/
def taggedProposal (W : Records L) {b : L} (admitted : Set L)
    (p : Tag × W.obj b) : Proposal L (Tag × W.obj b) :=
  ⟨p, admitted ∩ supportFamily W p.2⟩

def recodeProposal (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    {b : L} (admitted' : Set K) (p : Proposal L (Tag × W.obj b)) :
    Proposal K (Tag × V.obj (φ b)) :=
  taggedProposal V admitted' (p.producer.1, θ.app b p.producer.2)

/-- The actual relative scope-exit reflection theorem gives the exact
    selected tagged producer on every genuine compared boundary.
    No fresh target alternatives or additional target tests are used. -/
theorem exact_exit_transports_selected_producer (W : Records L) (V : Records K)
    (φ : L →o K) (θ : W ⟶ φ.toFunctor ⋙ V)
    (hr : ReflectsExit W V φ θ)
    {a b : L} (h : a ≤ b) (admitted : Set L) (admitted' : Set K)
    (ha : a ∈ admitted ↔ φ a ∈ admitted')
    (ps : List (Tag × W.obj b)) :
    firstAt (φ a) (ps.map (fun p => taggedProposal V admitted'
      (p.1, θ.app b p.2))) =
      (firstAt a (ps.map (taggedProposal W admitted))).map
        (recodeProposal W V φ θ admitted') := by
  have hm : ps.map (fun p => taggedProposal V admitted' (p.1, θ.app b p.2)) =
      (ps.map (taggedProposal W admitted)).map (recodeProposal W V φ θ admitted') := by
    rw [List.map_map]
    rfl
  rw [hm]
  apply first_transport_exact
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change (a ∈ admitted ∧ Supports W q.2 a) ↔
    (φ a ∈ admitted' ∧ Supports V (θ.app b q.2) (φ a))
  rw [← ha]
  constructor
  · rintro ⟨hadm,hs⟩
    exact ⟨hadm, support_forward W V φ θ hs⟩
  · rintro ⟨hadm,hs⟩
    exact ⟨hadm, hr h q.2 hs⟩

end ScopeProposal
