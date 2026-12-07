import Mathlib

namespace Mosaic.PortFormation

universe u v w x y z

-- A freely chosen port array need only be checked on a spanning relation.
def EdgeAgree {P : Type u} {D : Type v} (E : P → P → Prop) (read : P → D) : Prop :=
  ∀ p q, E p q → read p = read q

theorem agree_of_path {P : Type u} {D : Type v} {E : P → P → Prop}
    {read : P → D} (h : EdgeAgree E read) {p q : P}
    (path : Relation.EqvGen E p q) : read p = read q := by
  induction path with
  | rel a b e => exact h a b e
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sparse_checks_iff_connected {P : Type u} {D : Type v}
    (E : P → P → Prop) (a b : D) (hab : a ≠ b) :
    (∀ read : P → D, EdgeAgree E read → ∀ p q, read p = read q) ↔
    (∀ p q, Relation.EqvGen E p q) := by
  constructor
  · intro universal p q
    classical
    by_contra apart
    let color : P → D := fun t => if Relation.EqvGen E p t then a else b
    have edge : EdgeAgree E color := by
      intro i j e
      have link : Relation.EqvGen E i j := .rel _ _ e
      have same : Relation.EqvGen E p i ↔ Relation.EqvGen E p j :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      simp only [color, same]
    have eq := universal color edge p q
    simp [color, Relation.EqvGen.refl, apart, hab] at eq
  · intro connected read edge p q
    exact agree_of_path edge (connected p q)

-- K contains used keys only: no arbitrary default in an unused or empty sort.
theorem unique_shared_values {K : Type u} {D : K → Type v} {P : K → Type w}
    (used : ∀ k, Nonempty (P k)) (read : ∀ k, P k → D k)
    (edges : ∀ k, P k → P k → Prop)
    (span : ∀ k p q, Relation.EqvGen (edges k) p q) :
    (∃! val : (k : K) → D k, ∀ k p, val k = read k p) ↔
      ∀ k, EdgeAgree (edges k) (read k) := by
  constructor
  · rintro ⟨val, eq, _⟩ k p q _
    exact (eq k p).symm.trans (eq k q)
  · intro good
    classical
    let pick := fun k => Classical.choice (used k)
    refine ⟨fun k => read k (pick k), ?_, ?_⟩
    · intro k p
      exact agree_of_path (good k) (span k (pick k) p)
    · intro val eq
      funext k
      exact eq k (pick k)

-- A tuple retrieves rows only from its own occurrences. All law parameters
-- (including equal-key, provenance, or value tests) live in guard and law.
structure Schema (I : Type u) (Row : I → Type v) where
  Template : Type w
  arity : Template → Nat
  guard : ∀ t (atOcc : Fin (arity t) → I), (∀ j, Row (atOcc j)) → Prop
  law : ∀ t (atOcc : Fin (arity t) → I), (∀ j, Row (atOcc j)) → Prop

namespace Schema

variable {I : Type u} {Row : I → Type v} (S : Schema.{u,v,w} I Row)

def InstanceOK (r : ∀ i, Row i) (t : S.Template) (occ : Fin (S.arity t) → I) : Prop :=
  S.guard t occ (fun j => r (occ j)) → S.law t occ (fun j => r (occ j))

def InPart (side : I → Bool) (b : Bool) (t : S.Template) (occ : Fin (S.arity t) → I) : Prop :=
  ∀ j, side (occ j) = b

def Local (side : I → Bool) (b : Bool) (r : ∀ i, Row i) : Prop :=
  ∀ t occ, S.InPart side b t occ → S.InstanceOK r t occ

def Mixed (side : I → Bool) (r : ∀ i, Row i) : Prop :=
  ∀ t occ, ¬ S.InPart side false t occ → ¬ S.InPart side true t occ → S.InstanceOK r t occ

theorem all_laws_iff_parts (side : I → Bool) (r : ∀ i, Row i) :
    (∀ t occ, S.InstanceOK r t occ) ↔
    S.Local side false r ∧ S.Local side true r ∧ S.Mixed side r := by
  constructor
  · intro all
    exact ⟨fun t occ _ => all t occ, fun t occ _ => all t occ,
      fun t occ _ _ => all t occ⟩
  · rintro ⟨l, rgt, cross⟩ t occ
    by_cases hl : S.InPart side false t occ
    · exact l t occ hl
    by_cases hr : S.InPart side true t occ
    · exact rgt t occ hr
    exact cross t occ hl hr

-- Fixed original witnesses r survive this equivalence literally. The numerical
-- readouts can depend on arbitrary private records of the declared owner.
theorem formation (side : I → Bool) (r : ∀ i, Row i)
    (legal : ∀ i, Row i → Prop) {K : Type x} {D : K → Type y} {P : K → Type z}
    (owner : ∀ k, P k → I) (expose : ∀ k p, Row (owner k p) → D k)
    (used : ∀ k, Nonempty (P k)) (edges : ∀ k, P k → P k → Prop)
    (span : ∀ k p q, Relation.EqvGen (edges k) p q) :
    (∃! val : (k : K) → D k,
      (∀ i, legal i (r i)) ∧ (∀ k p, val k = expose k p (r (owner k p))) ∧
      (∀ t occ, S.InstanceOK r t occ)) ↔
    (∀ i, legal i (r i)) ∧
    (∀ k, EdgeAgree (edges k) (fun p => expose k p (r (owner k p)))) ∧
    S.Local side false r ∧ S.Local side true r ∧ S.Mixed side r := by
  let read := fun k p => expose k p (r (owner k p))
  have shared := unique_shared_values used read edges span
  have split := S.all_laws_iff_parts side r
  constructor
  · rintro ⟨val, ⟨legalRows, agreeVal, laws⟩, uniq⟩
    have alone : ∃! v : (k : K) → D k, ∀ k p, v k = read k p :=
      ⟨val, agreeVal, fun w hw => uniq w ⟨legalRows, hw, laws⟩⟩
    exact ⟨legalRows, shared.mp alone, split.mp laws⟩
  · rintro ⟨legalRows, edgeRows, parts⟩
    obtain ⟨val, agreeVal, uniq⟩ := shared.mpr edgeRows
    exact ⟨val, ⟨legalRows, agreeVal, split.mpr parts⟩, fun w hw => uniq w hw.2.1⟩

end Schema

-- A is the family of joint witness tuples after the internal laws and public
-- equality checks. Test j is its guard implication; keep chooses retained tests.
theorem tests_exact_iff_cover {A : Type u} {J : Type v}
    (base : A → Prop) (ok : J → A → Prop) (keep : J → Prop) :
    (∀ a, base a → ((∀ j, keep j → ok j a) ↔ ∀ j, ok j a)) ↔
    (∀ a, base a → (∃ j, ¬ ok j a) → ∃ j, keep j ∧ ¬ ok j a) := by
  classical
  constructor
  · intro exactTests a ha bad
    by_contra noHit
    have keptOK : ∀ j, keep j → ok j a := by
      intro j hj
      by_contra fail
      exact noHit ⟨j, hj, fail⟩
    obtain ⟨j, hj⟩ := bad
    exact hj ((exactTests a ha).mp keptOK j)
  · intro cover a ha
    constructor
    · intro keptOK j
      by_contra failed
      obtain ⟨k, kept, lost⟩ := cover a ha ⟨j, failed⟩
      exact lost (keptOK k kept)
    · intro all j _
      exact all j

end Mosaic.PortFormation

namespace Mosaic.ConflictArity

universe u v w
variable {Atom : Type u} {Model : Type v}

-- Tagged atoms can carry dependent labels. A hereditary valid mask can impose
-- one label per module or any other hereditary source syntax restriction.
def Feasible (Lift : Atom → Model → Type w) (p : Finset Atom) : Prop :=
  ∃ m : Model, ∀ a ∈ p, Nonempty (Lift a m)

def Hereditary (valid : Finset Atom → Prop) : Prop :=
  ∀ {p q : Finset Atom}, p ⊆ q → valid q → valid p

def MinimalConflict (Lift : Atom → Model → Type w) (c : Finset Atom) : Prop :=
  ¬ Feasible Lift c ∧ ∀ d, d ⊂ c → Feasible Lift d

def ExactPatterns (Lift : Atom → Model → Type w) (valid bad : Finset Atom → Prop) : Prop :=
  ∀ p, valid p → (¬ Feasible Lift p ↔ ∃ c, c ⊆ p ∧ bad c)

theorem feasible_restrict {Lift : Atom → Model → Type w} {p q : Finset Atom}
    (sub : p ⊆ q) (hq : Feasible Lift q) : Feasible Lift p := by
  obtain ⟨m, rows⟩ := hq
  exact ⟨m, fun a ha => rows a (sub ha)⟩

theorem has_minimal_conflict (Lift : Atom → Model → Type w) (p : Finset Atom) :
    ¬ Feasible Lift p → ∃ c, c ⊆ p ∧ MinimalConflict Lift c := by
  induction p using Finset.strongInductionOn with
  | _ p smaller =>
    intro bad
    classical
    by_cases proper : ∃ q, q ⊂ p ∧ ¬ Feasible Lift q
    · obtain ⟨q, hqp, hq⟩ := proper
      obtain ⟨c, hcq, hc⟩ := smaller q hqp hq
      exact ⟨c, hcq.trans (Finset.ssubset_def.mp hqp).1, hc⟩
    · refine ⟨p, Finset.Subset.refl p, bad, ?_⟩
      intro q hqp
      by_contra hq
      exact proper ⟨q, hqp, hq⟩

theorem canonical_patterns (Lift : Atom → Model → Type w) (valid : Finset Atom → Prop) :
    ExactPatterns Lift valid (MinimalConflict Lift) := by
  intro p _
  constructor
  · exact has_minimal_conflict Lift p
  · rintro ⟨c, hc, bad, _⟩ fp
    exact bad (feasible_restrict hc fp)

theorem every_encoding_contains_minimal {Lift : Atom → Model → Type w}
    {valid bad : Finset Atom → Prop} (shrink : Hereditary valid)
    (exactness : ExactPatterns Lift valid bad) {c : Finset Atom}
    (vc : valid c) (mc : MinimalConflict Lift c) : bad c := by
  obtain ⟨b, sub, forbidden⟩ := (exactness c vc).mp mc.1
  have impossible : ¬ Feasible Lift b :=
    (exactness b (shrink sub vc)).mpr ⟨b, Finset.Subset.refl b, forbidden⟩
  have eq : b = c := by
    by_contra ne
    exact impossible (mc.2 b (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩))
  simpa only [eq] using forbidden

theorem arity_iff (Lift : Atom → Model → Type w)
    (valid : Finset Atom → Prop) (shrink : Hereditary valid) (k : Nat) :
    (∃ bad, ExactPatterns Lift valid bad ∧ ∀ c, valid c → bad c → c.card ≤ k) ↔
    ∀ c, valid c → MinimalConflict Lift c → c.card ≤ k := by
  constructor
  · rintro ⟨bad, exactness, small⟩ c vc mc
    exact small c vc (every_encoding_contains_minimal shrink exactness vc mc)
  · intro bound
    exact ⟨MinimalConflict Lift, canonical_patterns Lift valid, bound⟩

-- No single cutoff works when minimal conflict sizes are unbounded.
theorem no_bounded_encoding (Lift : Atom → Model → Type w)
    (valid : Finset Atom → Prop) (shrink : Hereditary valid)
    (unbounded : ∀ k : Nat, ∃ c : Finset Atom, valid c ∧ MinimalConflict Lift c ∧ k < c.card) :
    ¬ ∃ (k : Nat) (bad : Finset Atom → Prop), ExactPatterns Lift valid bad ∧ ∀ c, valid c → bad c → c.card ≤ k := by
  rintro ⟨k, bad, h, small⟩
  obtain ⟨c, vc, mc, large⟩ := unbounded k
  exact Nat.not_lt_of_ge (((arity_iff Lift valid shrink k).mp ⟨bad, h, small⟩) c vc mc) large

-- Model m is one shared finite value. Atom a independently forbids m = a.
def Exclude (n : Nat) (a m : Fin n) : Type := PLift (m ≠ a)

theorem exclusion_minimal (n : Nat) :
    MinimalConflict (Exclude n) (Finset.univ : Finset (Fin n)) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨w⟩ := hm m (Finset.mem_univ m)
    exact w.down rfl
  · intro d smaller
    have missing : ∃ m : Fin n, m ∉ d := by
      classical
      by_contra! full
      exact (Finset.ssubset_def.mp smaller).2 (fun a _ => full a)
    obtain ⟨m, hm⟩ := missing
    refine ⟨m, ?_⟩
    intro a ha
    exact ⟨⟨fun eq => hm (eq ▸ ha)⟩⟩

theorem exclusion_least_arity (n k : Nat) :
    (∃ bad, ExactPatterns (Exclude n) (fun _ => True) bad ∧
      ∀ c, (fun _ : Finset (Fin n) => True) c → bad c → c.card ≤ k) ↔ n ≤ k := by
  have shrink : Hereditary (fun _ : Finset (Fin n) => True) := fun _ _ => trivial
  rw [arity_iff _ _ shrink]
  constructor
  · intro h
    simpa using h Finset.univ trivial (exclusion_minimal n)
  · intro h c _ _
    exact le_trans (by simpa using Finset.card_le_univ c) h

end Mosaic.ConflictArity

namespace Mosaic.VisibleObjective

open scoped BigOperators

variable {I : Type*}

noncomputable def zeta (c : Finset I → ℝ) (s : Finset I) : ℝ :=
  ∑ t ∈ s.powerset, c t

noncomputable def coefficient (v : Finset I → ℝ) (s : Finset I) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * v t

theorem coefficient_insert [DecidableEq I] (v : Finset I → ℝ)
    (a : I) (s : Finset I) (ha : a ∉ s) :
    coefficient v (insert a s) =
      coefficient (fun t => v (insert a t) - v t) s := by
  unfold coefficient
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hat : a ∉ t := fun h => ha (hts h)
  have hcard := Finset.card_le_card hts
  have hexp : s.card + 1 - t.card = (s.card - t.card) + 1 := by omega
  simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hat,
    hexp, Nat.add_sub_add_right, pow_succ]
  ring

theorem recover (v : Finset I → ℝ) (s : Finset I) :
    zeta (coefficient v) s = v s := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp [zeta, coefficient]
  | @insert a s ha ih =>
    unfold zeta
    rw [Finset.sum_powerset_insert ha]
    have h : (∑ t ∈ s.powerset, coefficient v (insert a t)) =
        zeta (coefficient (fun t => v (insert a t) - v t)) s := by
      apply Finset.sum_congr rfl
      intro t ht
      exact coefficient_insert v a t (fun h => ha (Finset.mem_powerset.mp ht h))
    rw [h, ih]
    change zeta (coefficient v) s + _ = _
    rw [ih]
    ring

theorem forced_on_restrictions (v c : Finset I → ℝ) (s : Finset I)
    (h : ∀ t ⊆ s, zeta c t = v t) : coefficient v s = c s := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  have hsum : (∑ t ∈ s.powerset.erase s, coefficient v t) =
      ∑ t ∈ s.powerset.erase s, c t := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp ht
    have hts := Finset.mem_powerset.mp hin
    exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hne⟩)
      (fun u hu => h u (hu.trans hts))
  have h₁ := s.powerset.sum_erase_add (coefficient v) s.mem_powerset_self
  have h₂ := s.powerset.sum_erase_add c s.mem_powerset_self
  change _ + _ = zeta (coefficient v) s at h₁
  change _ + _ = zeta c s at h₂
  rw [recover] at h₁
  rw [h s (by rfl)] at h₂
  linarith

theorem bounded_arity_iff (D : Finset I → Prop)
    (down : ∀ s t, D s → t ⊆ s → D t) (v : Finset I → ℝ) (k : ℕ) :
    (∃ c : Finset I → ℝ,
      (∀ s, D s → zeta c s = v s) ∧
      (∀ s, D s → k < s.card → c s = 0)) ↔
    ∀ s, D s → k < s.card → coefficient v s = 0 := by
  constructor
  · rintro ⟨c, hc, hk⟩ s hs hcard
    rw [forced_on_restrictions v c s (fun t ht => hc t (down s t hs ht))]
    exact hk s hs hcard
  · intro h
    exact ⟨coefficient v, fun s _ => recover v s, h⟩


noncomputable def inactive (s : Finset I) : ℝ := by
  classical
  exact if s = ∅ then 1 else 0

noncomputable def active (s : Finset I) : ℝ := 1 - inactive s

theorem zeta_inactive (s : Finset I) : zeta inactive s = 1 := by
  classical
  simp [zeta, inactive]

theorem coefficient_inactive (s : Finset I) :
    coefficient inactive s = (-1 : ℝ) ^ s.card := by
  classical
  simp [coefficient, inactive, mul_ite]

theorem active_is_least (s : Finset I) :
    IsLeast {z : ℝ | 0 ≤ z ∧ ∀ i ∈ s, 1 ≤ z} (active s) := by
  classical
  by_cases hs : s = ∅
  · subst s
    have ha : active (∅ : Finset I) = 0 := by simp [active, inactive]
    rw [ha]
    exact ⟨⟨le_rfl, by simp⟩, fun _ hz => hz.1⟩
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have ha : active s = 1 := by simp [active, inactive, hs]
    rw [ha]
    exact ⟨⟨by norm_num, fun _ _ => le_rfl⟩, fun z hz => hz.2 i hi⟩

theorem active_coefficient (s : Finset I) (hs : s.Nonempty) :
    coefficient active s = -((-1 : ℝ) ^ s.card) := by
  have hconst : coefficient (fun _ : Finset I => (1 : ℝ)) s = inactive s :=
    forced_on_restrictions _ inactive s (fun t _ => zeta_inactive t)
  have hdiff : coefficient active s =
      coefficient (fun _ : Finset I => (1 : ℝ)) s - coefficient inactive s := by
    simp [coefficient, active, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff, hconst, coefficient_inactive]
  simp [inactive, hs.ne_empty]

theorem active_full_order (s : Finset I) (hs : s.Nonempty)
    (c : Finset I → ℝ) (hmatch : ∀ t ⊆ s, zeta c t = active t) : c s ≠ 0 := by
  rw [← forced_on_restrictions active c s hmatch, active_coefficient s hs]
  exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))

end Mosaic.VisibleObjective

namespace Mosaic.VisibleObjective

open scoped BigOperators

variable {I : Type*}

def part (side : I → Bool) (b : Bool) (s : Finset I) : Finset I :=
  s.filter (fun i => side i = b)

def uniform (side : I → Bool) (b : Bool) (s : Finset I) : Prop :=
  ∀ i ∈ s, side i = b

def mixed (side : I → Bool) (s : Finset I) : Prop :=
  ¬uniform side true s ∧ ¬uniform side false s

noncomputable def purePart (side : I → Bool) (b : Bool)
    (c : Finset I → ℝ) (s : Finset I) : ℝ := by
  classical
  exact if uniform side b s then c s else 0

noncomputable def splitCoefficients (side : I → Bool)
    (c : Finset I → ℝ) (s : Finset I) : ℝ := by
  classical
  exact purePart side true c s + purePart side false c s -
    (if s = ∅ then c ∅ else 0)

theorem zeta_pure_part (side : I → Bool) (b : Bool)
    (c : Finset I → ℝ) (s : Finset I) :
    zeta (purePart side b c) s = zeta c (part side b s) := by
  classical
  unfold zeta purePart
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter, Finset.mem_powerset, part]
  constructor
  · rintro ⟨ht, hu⟩ i hi
    exact Finset.mem_filter.mpr ⟨ht hi, hu i hi⟩
  · intro h
    exact ⟨fun i hi => (Finset.mem_filter.mp (h hi)).1,
      fun i hi => (Finset.mem_filter.mp (h hi)).2⟩

theorem zeta_split (side : I → Bool) (c : Finset I → ℝ) (s : Finset I) :
    zeta (splitCoefficients side c) s =
      zeta c (part side true s) + zeta c (part side false s) - c ∅ := by
  classical
  unfold zeta splitCoefficients
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change zeta (purePart side true c) s + zeta (purePart side false c) s - _ = _
  rw [zeta_pure_part, zeta_pure_part]
  simp [zeta]

theorem split_on_mixed (side : I → Bool) (c : Finset I → ℝ)
    (s : Finset I) (hm : mixed side s) : splitCoefficients side c s = 0 := by
  classical
  have hne : s ≠ ∅ := by
    rintro rfl
    exact hm.1 (by simp [uniform])
  simp [splitCoefficients, purePart, hm.1, hm.2, hne]

theorem split_on_pure (side : I → Bool) (c : Finset I → ℝ)
    (s : Finset I) (hp : ¬ mixed side s) : splitCoefficients side c s = c s := by
  classical
  by_cases ht : uniform side true s <;> by_cases hf : uniform side false s
  · have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have absurd := (ht i hi).symm.trans (hf i hi)
      cases absurd
    subst s
    simp [splitCoefficients, purePart, uniform]
  · have hne : s ≠ ∅ := fun he => hf (by simp [he, uniform])
    simp [splitCoefficients, purePart, ht, hf, hne]
  · have hne : s ≠ ∅ := fun he => ht (by simp [he, uniform])
    simp [splitCoefficients, purePart, ht, hf, hne]
  · exact (hp ⟨ht, hf⟩).elim

theorem two_fragment_iff (D : Finset I → Prop)
    (down : ∀ s t, D s → t ⊆ s → D t) (side : I → Bool) (v : Finset I → ℝ) :
    (∀ s, D s → v s = v (part side true s) + v (part side false s) - v ∅) ↔
    ∀ s, D s → mixed side s → coefficient v s = 0 := by
  classical
  have hzero : coefficient v ∅ = v ∅ := by simp [coefficient]
  have hsplit (s : Finset I) : zeta (splitCoefficients side (coefficient v)) s =
      v (part side true s) + v (part side false s) - v ∅ := by
    rw [zeta_split, recover, recover, hzero]
  constructor
  · intro h s hs hm
    rw [forced_on_restrictions v (splitCoefficients side (coefficient v)) s
      (fun t ht => (hsplit t).trans (h t (down s t hs ht)).symm)]
    exact split_on_mixed side (coefficient v) s hm
  · intro h s hs
    rw [← hsplit, ← recover v s]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hm : mixed side t
    · rw [split_on_mixed side (coefficient v) t hm]
      exact h t (down s t hs (Finset.mem_powerset.mp ht)) hm
    · exact (split_on_pure side (coefficient v) t hm).symm

end Mosaic.VisibleObjective

namespace Mosaic.ProjectionWorlds

universe u v w
variable {J : Type u} {R : Type v} {Q : Type w}

/-- J is the type of full tuples in the compatibility join.
    R indexes demanded local rows, and E gives their completion fibers. -/
def World (E : R → J → Prop) (F : J → Prop) : Prop :=
  ∀ r, ∃ j, F j ∧ E r j

def Occurs (F : J → Prop) (q : J → Q) (o : Q) : Prop :=
  ∃ j, F j ∧ q j = o

theorem some_world_iff (E : R → J → Prop) :
    (∃ F, World E F) ↔ ∀ r, ∃ j, E r j := by
  constructor
  · rintro ⟨F, hF⟩ r
    obtain ⟨j, _, h⟩ := hF r
    exact ⟨j, h⟩
  · intro h
    refine ⟨fun _ => True, ?_⟩
    intro r
    obtain ⟨j, hj⟩ := h r
    exact ⟨j, trivial, hj⟩

theorem world_below_iff (E : R → J → Prop) (P : J → Prop) :
    (∃ F, World E F ∧ ∀ j, F j → P j) ↔
      ∀ r, ∃ j, E r j ∧ P j := by
  constructor
  · rintro ⟨F, hF, hP⟩ r
    obtain ⟨j, hj, he⟩ := hF r
    exact ⟨j, he, hP j hj⟩
  · intro h
    refine ⟨P, ?_, fun _ hp => hp⟩
    intro r
    obtain ⟨j, he, hp⟩ := h r
    exact ⟨j, hp, he⟩

theorem forced_outcome_iff (E : R → J → Prop) (q : J → Q) (o : Q) :
    (∀ F, World E F → Occurs F q o) ↔
      ∃ r, ∀ j, E r j → q j = o := by
  classical
  constructor
  · intro h
    by_contra hmiss
    push_neg at hmiss
    obtain ⟨F, hF, havoid⟩ :=
      (world_below_iff E (fun j => q j ≠ o)).2 hmiss
    obtain ⟨j, hj, ho⟩ := h F hF
    exact havoid j hj ho
  · rintro ⟨r, hr⟩ F hF
    obtain ⟨j, hj, he⟩ := hF r
    exact ⟨j, hj, hr j he⟩

theorem exact_spectrum_iff (E : R → J → Prop) (q : J → Q) (S : Q → Prop) :
    (∃ F, World E F ∧ ∀ o, Occurs F q o ↔ S o) ↔
      (∀ r, ∃ j, E r j ∧ S (q j)) ∧ (∀ o, S o → ∃ j, q j = o) := by
  constructor
  · rintro ⟨F, hF, hS⟩
    constructor
    · intro r
      obtain ⟨j, hj, he⟩ := hF r
      exact ⟨j, he, (hS (q j)).1 ⟨j, hj, rfl⟩⟩
    · intro o ho
      obtain ⟨j, _, hj⟩ := (hS o).2 ho
      exact ⟨j, hj⟩
  · rintro ⟨hcover, himage⟩
    refine ⟨fun j => S (q j), ?_, ?_⟩
    · intro r
      obtain ⟨j, he, hj⟩ := hcover r
      exact ⟨j, hj, he⟩
    · intro o
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro ho
        obtain ⟨j, rfl⟩ := himage o ho
        exact ⟨j, ho, rfl⟩

theorem attainable_threshold_iff [LE Q] (E : R → J → Prop) (c : J → Q) (t : Q) :
    (∃ F, World E F ∧ ∀ j, F j → t ≤ c j) ↔
      ∀ r, ∃ j, E r j ∧ t ≤ c j := by
  exact world_below_iff E (fun j => t ≤ c j)

theorem best_world_value [CompleteLattice Q] (E : R → J → Prop) (c : J → Q)
    (valid : ∀ r, ∃ j, E r j) :
    (⨅ F : J → Prop, ⨅ _ : World E F, ⨅ j : J, ⨅ _ : F j, c j) = ⨅ j, c j := by
  apply le_antisymm
  · have htop : World E (fun _ => True) := by
      intro r
      obtain ⟨j, he⟩ := valid r
      exact ⟨j, trivial, he⟩
    refine le_iInf fun j => ?_
    exact iInf_le_of_le (fun _ => True) (iInf_le_of_le htop
      (iInf_le_of_le j (iInf_le_of_le trivial le_rfl)))
  · refine le_iInf fun F => le_iInf fun _ => le_iInf fun j => le_iInf fun _ => ?_
    exact iInf_le c j

theorem worst_world_by_thresholds [CompleteLattice Q]
    (E : R → J → Prop) (c : J → Q) :
    (⨆ F : J → Prop, ⨆ _ : World E F, ⨅ j : J, ⨅ _ : F j, c j) =
      ⨆ t : Q, ⨆ _ : (∀ r, ∃ j, E r j ∧ t ≤ c j), t := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hF => ?_
    let b := ⨅ j : J, ⨅ _ : F j, c j
    have hb : ∀ r, ∃ j, E r j ∧ b ≤ c j := by
      intro r
      obtain ⟨j, hj, he⟩ := hF r
      exact ⟨j, he, iInf_le_of_le j (iInf_le_of_le hj le_rfl)⟩
    exact le_iSup_of_le b (le_iSup_of_le hb le_rfl)
  · refine iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨F, hF, high⟩ := (attainable_threshold_iff E c t).2 ht
    exact le_iSup_of_le F (le_iSup_of_le hF
      (le_iInf fun j => le_iInf fun hj => high j hj))

theorem worst_world_value [CompleteLinearOrder Q]
    (E : R → J → Prop) (c : J → Q) :
    (⨆ F : J → Prop, ⨆ _ : World E F, ⨅ j : J, ⨅ _ : F j, c j) =
      ⨅ r : R, ⨆ j : J, ⨆ _ : E r j, c j := by
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun hF => le_iInf fun r => ?_
    obtain ⟨j, hj, he⟩ := hF r
    exact (iInf_le_of_le j (iInf_le_of_le hj le_rfl)).trans
      (le_iSup_of_le j (le_iSup_of_le he le_rfl))
  · by_contra! h
    let lo := ⨆ F : J → Prop, ⨆ _ : World E F, ⨅ j : J, ⨅ _ : F j, c j
    let hi := ⨅ r : R, ⨆ j : J, ⨆ _ : E r j, c j
    change lo < hi at h
    have below : ∀ t, t < hi → ∀ r, ∃ j, E r j ∧ t < c j := by
      intro t ht r
      by_contra! miss
      have hcap : (⨆ j : J, ⨆ _ : E r j, c j) ≤ t :=
        iSup_le fun j => iSup_le fun he => miss j he
      exact (not_lt_of_ge hcap) (ht.trans_le (iInf_le _ r))
    have lift : ∀ t, (∀ r, ∃ j, E r j ∧ t ≤ c j) → t ≤ lo := by
      intro t hrow
      obtain ⟨F, hF, high⟩ := (attainable_threshold_iff E c t).2 hrow
      exact le_iSup_of_le F (le_iSup_of_le hF
        (le_iInf fun j => le_iInf fun hj => high j hj))
    by_cases mid : ∃ t, lo < t ∧ t < hi
    · obtain ⟨t, hl, hu⟩ := mid
      apply (not_lt_of_ge (lift t ?_)) hl
      intro r
      obtain ⟨j, he, hj⟩ := below t hu r
      exact ⟨j, he, hj.le⟩
    · apply (not_lt_of_ge (lift hi ?_)) h
      intro r
      obtain ⟨j, he, hj⟩ := below lo h r
      exact ⟨j, he, le_of_not_gt fun hlt => mid ⟨c j, hj, hlt⟩⟩

end Mosaic.ProjectionWorlds

namespace Mosaic.Conservation

universe u v r s t

variable {W : Type u} {N : Type v} {O : Type r} {K : Type s} {V : Type t}

/-- Witnesses may carry any proof-relevant, correlated data. -/
def Attains (S : W → Prop) (q : W → O) (o : O) : Prop :=
  ∃ w, S w ∧ q w = o

/-- A future context may hide auxiliary data before presenting its predicate. -/
def Test (S : W → Prop) (q : W → O) (C : O → Prop) : Prop :=
  ∃ w, S w ∧ C (q w)

theorem all_tests_iff_fibers (S : W → Prop) (T : N → Prop)
    (q : W → O) (p : N → O) :
    (∀ C, Test S q C ↔ Test T p C) ↔
    (∀ o, Attains S q o ↔ Attains T p o) := by
  constructor
  · intro h o
    exact h (fun z => z = o)
  · intro h C
    constructor
    · rintro ⟨w, hw, hc⟩
      obtain ⟨n, hn, he⟩ := (h (q w)).mp ⟨w, hw, rfl⟩
      exact ⟨n, hn, he.symm ▸ hc⟩
    · rintro ⟨n, hn, hc⟩
      obtain ⟨w, hw, he⟩ := (h (p n)).mpr ⟨n, hn, rfl⟩
      exact ⟨w, hw, he.symm ▸ hc⟩

/-- Every admitted new witness must have a well-typed old reduct. -/
theorem reduct_conservative_iff (S : W → Prop) (T : N → Prop)
    (d : N → W) (q : W → O) (sound : ∀ n, T n → S (d n)) :
    (∀ C, Test S q C ↔ Test T (q ∘ d) C) ↔
    (∀ w, S w → ∃ n, T n ∧ q (d n) = q w) := by
  rw [all_tests_iff_fibers]
  constructor
  · intro h w hw
    exact (h (q w)).mp ⟨w, hw, rfl⟩
  · intro h o
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact h w hw
    · rintro ⟨n, hn, rfl⟩
      exact ⟨d n, sound n hn, rfl⟩

/-- Uniform converse, for every restriction of the old source. -/
theorem all_restrictions_lift_iff_injective (S : W → Prop) (q : W → O) :
    (∀ G : W → Prop,
      (∀ C, Test S q C ↔ Test (fun w => S w ∧ G w) q C) →
      ∀ w, S w → G w) ↔
    (∀ a, S a → ∀ b, S b → q a = q b → a = b) := by
  classical
  constructor
  · intro h a ha b hb he
    by_contra hab
    have G := h (fun w => w ≠ a)
    have keep : ∀ C, Test S q C ↔ Test (fun w => S w ∧ w ≠ a) q C := by
      intro C
      constructor
      · rintro ⟨w, hw, hc⟩
        by_cases hw' : w = a
        · subst w
          exact ⟨b, ⟨hb, Ne.symm hab⟩, he ▸ hc⟩
        · exact ⟨w, ⟨hw, hw'⟩, hc⟩
      · rintro ⟨w, ⟨hw, _⟩, hc⟩
        exact ⟨w, hw, hc⟩
    exact (G keep a ha) rfl
  · intro inj G keep w hw
    obtain ⟨z, ⟨hz, hg⟩, he⟩ :=
      (keep (fun o => o = q w)).mp ⟨w, hw, rfl⟩
    exact (inj z hz w hw he) ▸ hg

/-- Local law on the extension side and its independently interpreted key. -/
def Available (T : N → Prop) (p : N → K) (k : K) : Prop :=
  ∃ n, T n ∧ p n = k

/-- A compatibility relation on keys can be supplied by a typed bridge law. -/
def Joined (S : W → Prop) (T : N → Prop) (l : W → K) (p : N → V)
    (B : K → V → Prop) (pair : W × N) : Prop :=
  S pair.1 ∧ T pair.2 ∧ B (l pair.1) (p pair.2)

theorem bridge_coverage_iff (S : W → Prop) (T : N → Prop)
    (l : W → K) (p : N → V) (B : K → V → Prop) (q : W → O) :
    (∀ C, Test S q C ↔ Test (Joined S T l p B) (fun a => q a.1) C) ↔
    (∀ w, S w → ∃ z, S z ∧ q z = q w ∧
        ∃ k, Available T p k ∧ B (l z) k) := by
  change (∀ C, Test S q C ↔ Test (Joined S T l p B) (q ∘ Prod.fst) C) ↔ _
  rw [reduct_conservative_iff S (Joined S T l p B) Prod.fst q (fun _ h => h.1)]
  constructor
  · intro h w hw
    obtain ⟨⟨z, n⟩, ⟨hz, hn, hb⟩, he⟩ := h w hw
    exact ⟨z, hz, he, p n, ⟨n, hn, rfl⟩, hb⟩
  · intro h w hw
    obtain ⟨z, hz, he, k, ⟨n, hn, rfl⟩, hb⟩ := h w hw
    exact ⟨(z, n), ⟨hz, hn, hb⟩, he⟩

theorem bridge_original_iff (S : W → Prop) (T : N → Prop)
    (l : W → K) (p : N → V) (B : K → V → Prop) :
    (∀ w, S w → ∃ a, Joined S T l p B a ∧ a.1 = w) ↔
    (∀ w, S w → ∃ k, Available T p k ∧ B (l w) k) := by
  constructor
  · intro h w hw
    obtain ⟨⟨z, n⟩, ⟨_, hn, hb⟩, he⟩ := h w hw
    change z = w at he
    subst z
    exact ⟨p n, ⟨n, hn, rfl⟩, hb⟩
  · intro h w hw
    obtain ⟨k, ⟨n, hn, rfl⟩, hb⟩ := h w hw
    exact ⟨(w, n), ⟨hw, hn, hb⟩, rfl⟩

/-- Lower-bound certificates of the numerical problem in a public context. -/
def Lower [LE V] (S : W → Prop) (q : W → O) (c : W → V)
    (C : O → Prop) (b : V) : Prop :=
  ∀ w, S w → C (q w) → b ≤ c w

theorem lower_contexts_iff_fiber_cuts [LE V] (S : W → Prop) (T : N → Prop)
    (q : W → O) (p : N → O) (c : W → V) (e : N → V) :
    (∀ C b, Lower S q c C b ↔ Lower T p e C b) ↔
    (∀ o b, Lower S q c (fun z => z = o) b ↔
            Lower T p e (fun z => z = o) b) := by
  constructor
  · intro h o b
    exact h (fun z => z = o) b
  · intro h C b
    constructor
    · intro old n hn hc
      apply (h (p n) b).mp _ n hn rfl
      intro w hw he
      exact old w hw (he.symm ▸ hc)
    · intro new w hw hc
      apply (h (q w) b).mpr _ w hw rfl
      intro n hn he
      exact new n hn (he.symm ▸ hc)

/-- Joint membership at a value records attainment even if an infimum is absent. -/
theorem score_graph_preserves_optimum [LE V] (S : W → Prop) (T : N → Prop)
    (q : W → O) (p : N → O) (c : W → V) (e : N → V)
    (h : ∀ z : O × V, Attains S (fun w => (q w,c w)) z ↔
                        Attains T (fun n => (p n,e n)) z)
    (C : O → Prop) (v : V) :
    ((∃ w, S w ∧ C (q w) ∧ c w = v) ∧ Lower S q c C v) ↔
    ((∃ n, T n ∧ C (p n) ∧ e n = v) ∧ Lower T p e C v) := by
  have tests := (all_tests_iff_fibers S T (fun w => (q w,c w))
    (fun n => (p n,e n))).mpr h
  have ht := tests (fun z => C z.1 ∧ z.2 = v)
  have hl : Lower S q c C v ↔ Lower T p e C v := by
    constructor
    · intro old n hn hc
      obtain ⟨w, hw, he⟩ := (h (p n,e n)).mpr ⟨n, hn, rfl⟩
      have hq : q w = p n := congrArg Prod.fst he
      have hv : c w = e n := congrArg Prod.snd he
      exact hv ▸ old w hw (hq.symm ▸ hc)
    · intro new w hw hc
      obtain ⟨n, hn, he⟩ := (h (q w,c w)).mp ⟨w, hw, rfl⟩
      have hq : p n = q w := congrArg Prod.fst he
      have hv : e n = c w := congrArg Prod.snd he
      exact hv ▸ new n hn (hq.symm ▸ hc)
  exact and_congr ht hl

/-- An optimum reports a selected least score and its attainment in the context. -/
def Minimum [LE V] (S : W → Prop) (q : W → O) (c : W → V)
    (C : O → Prop) (v : V) : Prop :=
  (∃ w, S w ∧ C (q w) ∧ c w = v) ∧ Lower S q c C v

theorem minimum_iff_local_and_lower [LE V] (S : W → Prop)
    (q : W → O) (c : W → V) (C : O → Prop) (v : V) :
    Minimum S q c C v ↔
    Lower S q c C v ∧ ∃ o, C o ∧ Minimum S q c (fun z => z = o) v := by
  constructor
  · rintro ⟨⟨w, hw, hc, he⟩, hl⟩
    refine ⟨hl, q w, hc, ⟨w, hw, rfl, he⟩, ?_⟩
    intro w' hw' hq
    exact hl w' hw' (hq.symm ▸ hc)
  · rintro ⟨hl, o, hc, ⟨w, hw, hq, he⟩, _⟩
    exact ⟨⟨w, hw, hq.symm ▸ hc, he⟩, hl⟩

/-- The weakest exact semantic test for these two grades, over all public contexts. -/
theorem bounds_and_minima_iff_fiberwise [LE V] (S : W → Prop) (T : N → Prop)
    (q : W → O) (p : N → O) (c : W → V) (e : N → V) :
    (∀ C v, (Lower S q c C v ↔ Lower T p e C v) ∧
            (Minimum S q c C v ↔ Minimum T p e C v)) ↔
    (∀ o v, (Lower S q c (fun z => z = o) v ↔ Lower T p e (fun z => z = o) v) ∧
            (Minimum S q c (fun z => z = o) v ↔ Minimum T p e (fun z => z = o) v)) := by
  constructor
  · intro h o v
    exact h (fun z => z = o) v
  · intro h C v
    have hl := (lower_contexts_iff_fiber_cuts S T q p c e).mpr
      (fun o b => (h o b).1) C v
    refine ⟨hl, ?_⟩
    rw [minimum_iff_local_and_lower, minimum_iff_local_and_lower]
    apply and_congr hl
    constructor
    · rintro ⟨o, hc, hm⟩
      exact ⟨o, hc, (h o v).2.mp hm⟩
    · rintro ⟨o, hc, hm⟩
      exact ⟨o, hc, (h o v).2.mpr hm⟩

/-- Every old public feasibility test passes though one particular old witness cannot lift. -/
theorem hidden_witness_loss :
    (∀ C : Unit → Prop, Test (fun _ : Bool => True) (fun _ => ()) C ↔
      Test (fun w : Bool => w = false) (fun _ => ()) C) ∧
    ¬ (∀ w : Bool, True → ∃ z, z = false ∧ z = w) := by
  constructor
  · intro C
    constructor
    · rintro ⟨_, _, hc⟩
      exact ⟨false, rfl, hc⟩
    · rintro ⟨w, _, hc⟩
      exact ⟨w, trivial, hc⟩
  · intro h
    obtain ⟨_, rfl, hf⟩ := h true trivial
    cases hf

theorem separate_coordinates_unsound :
    (∀ i : Bool, ∃ h : Bool, h = i) ∧
    ¬ (∃ h : Bool, ∀ i : Bool, h = i) := by
  refine ⟨fun i => ⟨i, rfl⟩, ?_⟩
  rintro ⟨h, hh⟩
  have bad : false = true := (hh false).symm.trans (hh true)
  cases bad

end Mosaic.Conservation

namespace Mosaic.TestLanguage

universe u v

variable {W : Type u} {I : Type v}

/-- The index names one predicate the consuming language can express. -/
def Hit (tests : I → W → Prop) (S : W → Prop) (i : I) : Prop :=
  ∃ w, S w ∧ tests i w

def Envelope (tests : I → W → Prop) (S : W → Prop) (w : W) : Prop :=
  ∀ i, tests i w → Hit tests S i

theorem same_hits_iff_same_envelope (tests : I → W → Prop) (S T : W → Prop) :
    (∀ i, Hit tests S i ↔ Hit tests T i) ↔
    (∀ w, Envelope tests S w ↔ Envelope tests T w) := by
  constructor
  · intro h w
    exact ⟨fun hs i hi => (h i).mp (hs i hi), fun ht i hi => (h i).mpr (ht i hi)⟩
  · intro h i
    constructor
    · rintro ⟨w, hw, hi⟩
      exact (h w).mp (fun j hj => ⟨w, hw, hj⟩) i hi
    · rintro ⟨w, hw, hi⟩
      exact (h w).mpr (fun j hj => ⟨w, hw, hj⟩) i hi

theorem restricted_context_lifting_iff_isolation (tests : I → W → Prop) (S : W → Prop) :
    (∀ G : W → Prop,
      (∀ i, Hit tests S i ↔ Hit tests (fun z => S z ∧ G z) i) →
      ∀ w, S w → G w) ↔
    (∀ w, S w → ∃ i, tests i w ∧ ∀ z, S z → tests i z → z = w) := by
  classical
  constructor
  · intro lift w hw
    by_contra noIsolation
    have keep : ∀ i, Hit tests S i ↔ Hit tests (fun z => S z ∧ z ≠ w) i := by
      intro i
      constructor
      · rintro ⟨z, hz, hi⟩
        by_cases he : z = w
        · subst z
          by_contra noHit
          apply noIsolation
          refine ⟨i, hi, ?_⟩
          intro a ha hit
          by_contra other
          exact noHit ⟨a, ⟨ha, other⟩, hit⟩
        · exact ⟨z, ⟨hz, he⟩, hi⟩
      · rintro ⟨z, ⟨hz, _⟩, hi⟩
        exact ⟨z, hz, hi⟩
    exact lift (fun z => z ≠ w) keep w hw rfl
  · intro isolate G keep w hw
    obtain ⟨i, hi, only⟩ := isolate w hw
    obtain ⟨z, ⟨hz, hg⟩, hit⟩ := (keep i).mp ⟨w, hw, hi⟩
    exact only z hz hit ▸ hg

/-- The tests can separate every ordered pair; deletion of zero is invisible. -/
theorem pair_separation_without_isolation :
    (∀ a b : ℕ, a ≠ b → ∃ i : ℕ, a ≠ i ∧ ¬ b ≠ i) ∧
    (∀ i : ℕ, Hit (fun k n : ℕ => n ≠ k) (fun _ => True) i ↔
              Hit (fun k n : ℕ => n ≠ k) (fun n => n ≠ 0) i) := by
  constructor
  · intro a b hab
    exact ⟨b, hab, fun h => h rfl⟩
  · intro i
    constructor
    · intro _
      exact ⟨i+1, by omega, by omega⟩
    · rintro ⟨n, _, h⟩
      exact ⟨n, trivial, h⟩

end Mosaic.TestLanguage

namespace Mosaic.Canonical

open CategoryTheory
universe v u w

variable {C : Type u} [Category.{v} C]
variable {I J : Type w} {A : I → C} {B : J → C}

abbrev Records (A : I → C) (D : C) := Σ i, A i ⟶ D

def generic (A : I → C) (i : I) : Records A (A i) := ⟨i, 𝟙 (A i)⟩

def post {D E : C} (g : D ⟶ E) (r : Records A D) : Records A E :=
  ⟨r.1, r.2 ≫ g⟩

theorem generic_spans {D : C} (r : Records A D) :
    post r.2 (generic A r.1) = r := by
  rcases r with ⟨i, h⟩
  simp [post, generic]

theorem post_comp {D E F : C} (g : D ⟶ E) (h : E ⟶ F) (r : Records A D) :
    post h (post g r) = post (g ≫ h) r := by
  simp [post, Category.assoc]

theorem graded_containment_iff {K : C} (p : ∀ i, K ⟶ A i) (q : ∀ j, K ⟶ B j) :
    (∀ (D : C) (i : I) (h : A i ⟶ D),
       ∃ (j : J) (g : B j ⟶ D), q j ≫ g = p i ≫ h) ↔
    (∀ i, ∃ (j : J) (f : B j ⟶ A i), q j ≫ f = p i) := by
  constructor
  · intro H i
    simpa using H (A i) i (𝟙 (A i))
  · intro H D i h
    obtain ⟨j, f, hf⟩ := H i
    exact ⟨j, f ≫ h, by rw [← Category.assoc, hf]⟩

structure Lift (A : I → C) (B : J → C) where
  run : ∀ {D : C}, Records A D → Records B D
  natural : ∀ {D E : C} (g : D ⟶ E) (r : Records A D),
    run (post g r) = post g (run r)

def induced (data : ∀ i, Records B (A i)) : Lift A B where
  run r := post r.2 (data r.1)
  natural g r := (post_comp r.2 g (data r.1)).symm

theorem natural_lift_formula (L : Lift A B) {D : C} (r : Records A D) :
    L.run r = post r.2 (L.run (generic A r.1)) := by
  simpa only [generic_spans] using L.natural r.2 (generic A r.1)

theorem induced_generic (data : ∀ i, Records B (A i)) (i : I) :
    (induced data).run (generic A i) = data i := by
  simp [induced, generic, post]

theorem graded_lift_iff {K : C} (p : ∀ i, K ⟶ A i) (q : ∀ j, K ⟶ B j)
    (L : Lift A B) :
    (∀ (D : C) (r : Records A D), q (L.run r).1 ≫ (L.run r).2 = p r.1 ≫ r.2) ↔
    (∀ i, q (L.run (generic A i)).1 ≫ (L.run (generic A i)).2 = p i) := by
  constructor
  · intro H i
    simpa [generic] using H (A i) (generic A i)
  · intro H D r
    rw [natural_lift_formula L r]
    change q (L.run (generic A r.1)).1 ≫ ((L.run (generic A r.1)).2 ≫ r.2) = _
    rw [← Category.assoc, H]

theorem natural_round_trip_iff (L : Lift A B) (R : Lift B A) :
    (∀ (D : C) (r : Records A D), R.run (L.run r) = r) ↔
    (∀ i, R.run (L.run (generic A i)) = generic A i) := by
  constructor
  · intro H i
    exact H (A i) (generic A i)
  · intro H D r
    rw [natural_lift_formula L r, R.natural, H, generic_spans]

theorem single_branch_split_iff {X Y : C} (lift : Y ⟶ X) (decode : X ⟶ Y) :
    (∀ (D : C) (h : X ⟶ D), decode ≫ (lift ≫ h) = h) ↔ decode ≫ lift = 𝟙 X := by
  constructor
  · intro H
    simpa using H X (𝟙 X)
  · intro H D h
    rw [← Category.assoc, H, Category.id_comp]

theorem doubled_choice_threshold {X : Type u} (c : X → ℝ) (t : ℝ) :
    (∃ x y, c x + c y ≤ t) ↔ (∃ z, 2 * c z ≤ t) := by
  constructor
  · rintro ⟨x, y, ht⟩
    rcases le_total (c x) (c y) with h | h
    · exact ⟨x, by linarith⟩
    · exact ⟨y, by linarith⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, z, by linarith⟩

theorem doubled_choice_misses_score :
    let c : Bool → ℕ := fun b => if b then 2 else 1
    (∃ x y, c x + c y = 3) ∧ ¬ ∃ z, 2 * c z = 3 := by
  dsimp
  constructor
  · exact ⟨false, true, rfl⟩
  · rintro ⟨z, hz⟩
    cases z <;> contradiction

end Mosaic.Canonical

namespace Mosaic.ConvexDomination

open Set
open scoped BigOperators Pointwise

variable {n : ℕ}
abbrev Profile (n : ℕ) := Fin n → ℝ

theorem monotone_of_bounded_below_box (a : Profile n) (f : Profile n →L[ℝ] ℝ)
    (u : ℝ) (hb : ∀ x ∈ Iic a, f x < u) : Monotone f := by
  have ha : f a < u := hb a (Set.mem_Iic.mpr (le_refl a))
  intro x y hxy
  by_contra! hbad
  let z := y - x
  have hz : 0 ≤ z := sub_nonneg.mpr hxy
  have hfz : f z < 0 := by simp [z, hbad]
  let t : ℝ := (u - f a) / (-f z)
  have ht : 0 ≤ t := (div_pos (sub_pos.mpr ha) (neg_pos.mpr hfz)).le
  have he := hb (a - t • z) (sub_le_self a (smul_nonneg ht hz))
  have heq : t * (-f z) = u - f a := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hfz))
  rw [map_sub, f.map_smul, smul_eq_mul] at he
  linarith

noncomputable def price (p : Profile n) : Profile n →ₗ[ℝ] ℝ :=
  ∑ i, p i • (LinearMap.proj i : Profile n →ₗ[ℝ] ℝ)

theorem price_apply (p x : Profile n) : price p x = ∑ i, p i * x i := by
  simp [price, LinearMap.sum_apply, smul_eq_mul]

theorem price_mono {p : Profile n} (hp : 0 ≤ p) : Monotone (price p) := by
  intro x y h
  simp only [price_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

theorem linear_price_coordinates (f : Profile n →L[ℝ] ℝ) (x : Profile n) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have e (i : Fin n) : Pi.single i (x i) = x i • (Pi.single i 1 : Profile n) := by
    funext k
    by_cases h : k = i <;> simp [Pi.single_apply, h]
  calc
    f x = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, f (Pi.single i 1) * x i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [e, f.map_smul, smul_eq_mul, mul_comm]

theorem convex_domination_iff (a : Profile n) (V : Set (Profile n)) (hV : V.Finite) :
    (∃ x ∈ convexHull ℝ V, x ≤ a) ↔
    (∀ p : Profile n, 0 ≤ p → ∃ v ∈ V, (∑ i, p i * v i) ≤ ∑ i, p i * a i) := by
  classical
  constructor
  · rintro ⟨x, hx, hxa⟩ p hp
    by_contra! h
    have hin : V ⊆ {z | price p a < price p z} := fun z hz => by
      simpa only [Set.mem_setOf_eq, price_apply] using h z hz
    have hHull := convexHull_min hin (convex_halfSpace_gt (price p).isLinear (price p a))
    exact (not_lt_of_ge (price_mono hp hxa)) (hHull hx)
  · intro h
    by_contra! hbad
    have disj : Disjoint (Iic a) (convexHull ℝ V) := Set.disjoint_left.mpr
      (fun z hza hz => hbad z hz hza)
    obtain ⟨f, u, v, hb, huv, hf⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic (𝕜 := ℝ) a) isClosed_Iic (convex_convexHull ℝ V) hV.isCompact_convexHull disj
    have hm := monotone_of_bounded_below_box a f u hb
    let p : Profile n := fun i => f (Pi.single i 1)
    have hp : 0 ≤ p := by
      intro i
      change 0 ≤ f (Pi.single i 1)
      rw [← f.map_zero]
      apply hm
      intro k
      by_cases hki : k = i <;> simp [Pi.single_apply, hki]
    obtain ⟨w, hw, hval⟩ := h p hp
    have hworse : f a < f w := (hb a (Set.mem_Iic.mpr (le_refl a))).trans (huv.trans (hf w (subset_convexHull ℝ V hw)))
    rw [linear_price_coordinates f a, linear_price_coordinates f w] at hworse
    exact (not_lt_of_ge hval) hworse

theorem convex_orthant_iff (a : Profile n) (V : Set (Profile n)) (hV : V.Finite) :
    a ∈ convexHull ℝ V + Ici (0 : Profile n) ↔
    ∀ p : Profile n, 0 ≤ p → ∃ v ∈ V, (∑ i, p i * v i) ≤ ∑ i, p i * a i := by
  rw [← convex_domination_iff a V hV, Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, le_add_of_nonneg_right (Set.mem_Ici.mp hy)⟩
  · rintro ⟨x, hx, hxa⟩
    exact ⟨x, hx, a - x, Set.mem_Ici.mpr (sub_nonneg.mpr hxa), by abel⟩

theorem finite_weight_certificate_iff (a : Profile n) (V : Finset (Profile n)) :
    (∃ w : Profile n → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v) = 1 ∧
      (∑ v ∈ V, w v • v) ≤ a) ↔
    ∀ p : Profile n, 0 ≤ p → ∃ v ∈ V, (∑ i, p i * v i) ≤ ∑ i, p i * a i := by
  refine Iff.trans ?_ (convex_domination_iff a (↑V : Set (Profile n)) V.finite_toSet)
  constructor
  · rintro ⟨w, hw, h1, hle⟩
    refine ⟨∑ v ∈ V, w v • v, Finset.mem_convexHull.mpr ⟨w, hw, h1, ?_⟩, hle⟩
    simp [Finset.centerMass, h1]
  · rintro ⟨x, hx, hle⟩
    obtain ⟨w, hw, h1, he⟩ := Finset.mem_convexHull.mp hx
    refine ⟨w, hw, h1, ?_⟩
    simpa [← he, Finset.centerMass, h1] using hle

end Mosaic.ConvexDomination

namespace Mosaic.PriceTests

open Polynomial
open scoped BigOperators

variable {n : ℕ}

noncomputable def signaturePolynomial (v : Fin n → ℝ) : Polynomial ℝ :=
  ∑ i, C (v i) * X ^ (i : ℕ)

theorem signature_coeff (v : Fin n → ℝ) (k : Fin n) :
    (signaturePolynomial v).coeff (k : ℕ) = v k := by
  simp [signaturePolynomial, finset_sum_coeff, Fin.val_inj]

theorem signature_eval (v : Fin n → ℝ) (t : ℝ) :
    (signaturePolynomial v).eval t = ∑ i, v i * t ^ (i : ℕ) := by
  simp [signaturePolynomial, eval_finset_sum]

theorem price_separation {J : Type*} [Finite J]
    (a : Fin n → ℝ) (v : J → Fin n → ℝ) (hn : ∀ j, v j ≠ a) :
    ∃ t : ℝ, 0 < t ∧ ∀ j,
      (∑ i, v j i * t ^ (i : ℕ)) ≠ ∑ i, a i * t ^ (i : ℕ) := by
  classical
  let diff (j : J) := signaturePolynomial (v j) - signaturePolynomial a
  have nz (j : J) : diff j ≠ 0 := by
    intro h
    have e : signaturePolynomial (v j) = signaturePolynomial a := sub_eq_zero.mp h
    apply hn j
    funext k
    simpa only [signature_coeff] using congrArg (fun p : Polynomial ℝ => p.coeff (k : ℕ)) e
  have finite : (⋃ j, {x | (diff j).IsRoot x}).Finite :=
    Set.finite_iUnion (fun j => finite_setOf_isRoot (nz j))
  obtain ⟨t, ht, havoid⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite finite
  refine ⟨t, ht, ?_⟩
  intro j h
  apply havoid
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change (diff j).eval t = 0
  simpa [diff, eval_sub, signature_eval] using sub_eq_zero.mpr h

theorem all_prices_match_iff {J : Type*} [Finite J] (a : Fin n → ℝ) (v : J → Fin n → ℝ) :
    (∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∃ j, (∑ i, v j i * p i) = ∑ i, a i * p i) ↔
    ∃ j, v j = a := by
  classical
  constructor
  · intro H
    by_contra h
    have hn j : v j ≠ a := fun he => h ⟨j, he⟩
    obtain ⟨t, ht, hsep⟩ := price_separation a v hn
    obtain ⟨j, hj⟩ := H (fun i => t ^ (i : ℕ)) (fun i => pow_pos ht _)
    exact hsep j hj
  · rintro ⟨j, hj⟩ p _
    exact ⟨j, by simp [hj]⟩

end Mosaic.PriceTests
