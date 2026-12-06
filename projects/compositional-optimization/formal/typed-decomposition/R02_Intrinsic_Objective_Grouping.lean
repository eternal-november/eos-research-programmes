import Mathlib

namespace ObjectiveFactors
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

section Poset
variable {L G : Type*} [PartialOrder L] [Fintype L] [AddCommGroup G]

def lower (x : L) : Finset L := Finset.univ.filter (· < x)

def below (x : L) : Finset L := Finset.univ.filter (· ≤ x)

theorem mem_lower {x y : L} : y ∈ lower x ↔ y < x := by simp [lower]

theorem mem_below {x y : L} : y ∈ below x ↔ y ≤ x := by simp [below]

theorem below_erase (x : L) : (below x).erase x = lower x := by
  ext y
  simp only [Finset.mem_erase, mem_below, mem_lower]
  exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩

local instance : WellFoundedRelation L := ⟨(· < ·), wellFounded_lt⟩

def coef (f : L → G) (x : L) : G :=
  f x - ∑ y ∈ (lower x).attach, coef f y.val
termination_by x
decreasing_by exact mem_lower.mp y.property

def zeta (a : L → G) (x : L) : G := ∑ y ∈ below x, a y

theorem coef_rec (f : L → G) (x : L) :
    coef f x = f x - ∑ y ∈ lower x, coef f y := by
  rw [coef, Finset.sum_attach]

theorem zeta_split (a : L → G) (x : L) :
    zeta a x = a x + ∑ y ∈ lower x, a y := by
  rw [zeta, ← Finset.add_sum_erase (below x) a (mem_below.mpr (le_refl x)), below_erase]

theorem zeta_coef (f : L → G) (x : L) : zeta (coef f) x = f x := by
  rw [zeta_split, coef_rec]
  abel

theorem coef_zeta (a : L → G) (x : L) : coef (zeta a) x = a x := by
  induction x using (wellFounded_lt (α := L)).induction with
  | h x ih =>
    rw [coef_rec, zeta_split]
    have h : (∑ y ∈ lower x, coef (zeta a) y) = ∑ y ∈ lower x, a y := by
      apply Finset.sum_congr rfl
      exact fun y hy => ih y (mem_lower.mp hy)
    rw [h]
    abel

theorem zeta_injective : Function.Injective (zeta (L := L) (G := G)) := by
  intro a b h
  funext x
  rw [← coef_zeta a x, h, coef_zeta]

structure Interior (L : Type*) [PartialOrder L] where
  act : L → L
  mono : Monotone act
  down : ∀ x, act x ≤ x
  idem : ∀ x, act (act x) = act x

theorem local_iff (e : Interior L) (f : L → G) :
    (∀ x, f (e.act x) = f x) ↔ (∀ r, coef f r ≠ 0 → e.act r = r) := by
  constructor
  · intro hf r
    induction r using (wellFounded_lt (α := L)).induction with
    | h r ih =>
      intro hn
      by_contra hne
      have hlt := lt_of_le_of_ne (e.down r) hne
      have hs : below (e.act r) ⊆ lower r := by
        intro a ha
        exact mem_lower.mpr (lt_of_le_of_lt (mem_below.mp ha) hlt)
      have hide : (∑ a ∈ below (e.act r), coef f a) = ∑ a ∈ lower r, coef f a := by
        apply Finset.sum_subset hs
        intro a ha hmiss
        by_contra hn'
        have hfix := ih a (mem_lower.mp ha) hn'
        exact hmiss (mem_below.mpr (hfix ▸ e.mono (mem_lower.mp ha).le))
      have hd : f (e.act r) = ∑ a ∈ lower r, coef f a :=
        (zeta_coef f (e.act r)).symm.trans hide
      apply hn
      rw [coef_rec, ← hd, hf, sub_self]
  · intro hs x
    rw [← zeta_coef f (e.act x), ← zeta_coef f x]
    apply Finset.sum_subset
    · intro a ha
      exact mem_below.mpr ((mem_below.mp ha).trans (e.down x))
    · intro a ha hm
      by_contra hn
      exact hm (mem_below.mpr (hs a hn ▸ e.mono (mem_below.mp ha)))

theorem fixed_basis (e : Interior L) (a : L → G) :
    (∀ x, zeta a (e.act x) = zeta a x) ↔ ∀ r, a r ≠ 0 → e.act r = r := by
  simpa only [coef_zeta] using local_iff e (zeta a)

def AdditiveOver {K : Type*} [Fintype K] (e : K → Interior L) (f : L → G) : Prop :=
  ∃ g : K → L → G, (∀ k x, g k ((e k).act x) = g k x) ∧ ∀ x, f x = ∑ k, g k x

theorem zeta_sum {K : Type*} [Fintype K] (a : K → L → G) (x : L) :
    zeta (fun r => ∑ k, a k r) x = ∑ k, zeta (a k) x := Finset.sum_comm

theorem coverage {K : Type*} [Fintype K] [Nonempty K] (e : K → Interior L) (f : L → G) :
    AdditiveOver e f ↔ ∀ r, coef f r ≠ 0 → ∃ k, (e k).act r = r := by
  constructor
  · rintro ⟨g, hg, hsum⟩
    have h : zeta (fun r => ∑ k, coef (g k) r) = f := by
      funext x
      rw [zeta_sum]
      simpa only [zeta_coef] using (hsum x).symm
    intro r hr
    by_contra hex
    push_neg at hex
    apply hr
    rw [← h, coef_zeta]
    apply Finset.sum_eq_zero
    intro k _
    by_contra h'
    exact hex k ((local_iff (e k) (g k)).1 (hg k) r h')
  · intro cover
    let owner : L → K := fun r => if h : coef f r ≠ 0 then (cover r h).choose else Classical.arbitrary K
    have own (r : L) (h : coef f r ≠ 0) : (e (owner r)).act r = r := by
      simpa only [owner, dif_pos h] using (cover r h).choose_spec
    let a (k : K) (r : L) : G := if k = owner r then coef f r else 0
    refine ⟨fun k => zeta (a k), ?_, ?_⟩
    · intro k
      apply (fixed_basis (e k) (a k)).2
      intro r hr
      by_cases hk : k = owner r
      · subst k
        exact own r (by simpa [a] using hr)
      · simp [a, hk] at hr
    · intro x
      rw [← zeta_sum, ← zeta_coef f x]
      congr 1
      funext r
      simp [a]

end Poset

section Lattice
variable {L : Type*} [SemilatticeSup L] [OrderBot L]

def retract (B : Finset L) (x : L) : L := (B.filter (· ≤ x)).sup id

theorem retract_down (B : Finset L) (x : L) : retract B x ≤ x :=
  Finset.sup_le (fun _ hy => (Finset.mem_filter.mp hy).2)

theorem probe_retained {B : Finset L} {j x : L} (hj : j ∈ B) :
    j ≤ retract B x ↔ j ≤ x := by
  refine ⟨fun h => h.trans (retract_down B x), fun h => ?_⟩
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hj, h⟩)

theorem retract_mono (B : Finset L) : Monotone (retract B) := by
  intro a b h
  apply Finset.sup_le
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hm, hl⟩
  exact (probe_retained hm).mpr (hl.trans h)

theorem retract_idem (B : Finset L) (x : L) : retract B (retract B x) = retract B x := by
  apply le_antisymm (retract_down _ _)
  apply Finset.sup_le
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hm, hl⟩
  exact (probe_retained hm).mpr ((probe_retained hm).mpr hl)

def probeInterior (B : Finset L) : Interior L :=
  ⟨retract B, retract_mono B, retract_down B, retract_idem B⟩

theorem same_report_iff (B : Finset L) (x y : L) :
    (∀ j ∈ B, j ≤ x ↔ j ≤ y) ↔ retract B x = retract B y := by
  constructor
  · intro h
    have he : B.filter (· ≤ x) = B.filter (· ≤ y) := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨m,a⟩ => ⟨m,(h j m).1 a⟩, fun ⟨m,a⟩ => ⟨m,(h j m).2 a⟩⟩
    simp only [retract, he]
  · intro h j hm
    rw [← probe_retained hm (x := x), h, probe_retained hm]

theorem fixed_iff_generated (B : Finset L) (x : L) :
    retract B x = x ↔ ∃ T : Finset L, T ⊆ B ∧ T.sup id = x := by
  constructor
  · intro h
    exact ⟨_, Finset.filter_subset _ _, h⟩
  · rintro ⟨T,hT,rfl⟩
    apply le_antisymm (retract_down _ _)
    apply Finset.sup_le
    intro j hj
    exact (probe_retained (hT hj)).mpr (Finset.le_sup (f := id) hj)

theorem lattice_objective_iff {K G : Type*} [Fintype L] [Fintype K] [Nonempty K] [AddCommGroup G]
    (B : K → Finset L) (f : L → G) :
    AdditiveOver (fun k => probeInterior (B k)) f ↔
      ∀ r, coef f r ≠ 0 → ∃ k, ∃ T : Finset L, T ⊆ B k ∧ T.sup id = r := by
  rw [coverage]
  simp only [probeInterior, fixed_iff_generated]

end Lattice

section Partition
variable {A R : Type*}

def Inside (p : Setoid A) (S : Set A) : Prop := ∀ x ∈ S, ∀ y ∈ S, p x y

def Good (keys : R → Set (Set A)) (live : Set R) (p : Setoid A) : Prop :=
  ∀ r ∈ live, ∃ S ∈ keys r, Inside p S

def Frozen (K : Set A) : Setoid A where
  r x y := x = y ∨ (x ∈ K ∧ y ∈ K)
  iseqv := ⟨fun _ => Or.inl rfl,
    by rintro a b (h | ⟨ha,hb⟩); exact Or.inl h.symm; exact Or.inr ⟨hb,ha⟩,
    by rintro a b c (h | ⟨ha,hb⟩) (h' | ⟨hb',hc⟩); exact Or.inl (h.trans h'); exact Or.inr ⟨h ▸ hb',hc⟩; exact Or.inr ⟨ha,h' ▸ hb⟩; exact Or.inr ⟨ha,hc⟩⟩

theorem inside_frozen (K : Set A) : Inside (Frozen K) K :=
  fun _ hx _ hy => Or.inr ⟨hx,hy⟩

theorem inside_small (p : Setoid A) {S : Set A} (h : S.Subsingleton) : Inside p S := by
  intro x hx y hy
  exact (h hx hy) ▸ p.refl x

theorem inside_weaken {p q : Setoid A} (h : p ≤ q) {S : Set A}
    (hi : Inside p S) : Inside q S := fun x hx y hy => h (hi x hx y hy)

theorem good_weaken {keys : R → Set (Set A)} {live : Set R} {p q : Setoid A}
    (h : p ≤ q) (g : Good keys live p) : Good keys live q := by
  intro r hr
  obtain ⟨S,hS,hi⟩ := g r hr
  exact ⟨S,hS,inside_weaken h hi⟩

theorem forced_inside {S K : Set A} (big : ¬S.Subsingleton)
    (h : Inside (Frozen K) S) : S ⊆ K := by
  intro x hx
  by_contra hxK
  apply big
  intro a ha b hb
  have eqx (u : A) (hu : u ∈ S) : x = u := by
    rcases h x hx u hu with h' | ⟨hh,_⟩
    · exact h'
    · exact False.elim (hxK hh)
  exact (eqx a ha).symm.trans (eqx b hb)

def Principal (keys : R → Set (Set A)) (r : R) : Prop :=
  (∃ S ∈ keys r, S.Subsingleton) ∨ ∃ S, keys r = {S}

def LeastGood (keys : R → Set (Set A)) (live : Set R) : Prop :=
  ∃ p, Good keys live p ∧ ∀ q, Good keys live q → p ≤ q

theorem all_live_least_iff (keys : R → Set (Set A))
    (minimal : ∀ r, ∀ S ∈ keys r, ∀ T ∈ keys r, S ⊆ T → S = T) :
    (∀ live, LeastGood keys live) ↔ ∀ r, Principal keys r := by
  constructor
  · intro hall r
    by_cases small : ∃ S ∈ keys r, S.Subsingleton
    · exact Or.inl small
    right
    obtain ⟨p,hp,hle⟩ := hall {r}
    obtain ⟨S,hS,hi⟩ := hp r (by simp)
    refine ⟨S, Set.eq_singleton_iff_unique_mem.mpr ⟨hS,?_⟩⟩
    intro T hT
    have hg : Good keys {r} (Frozen T) := by
      intro s hs
      obtain rfl : s = r := hs
      exact ⟨T,hT,inside_frozen T⟩
    have incl := forced_inside (fun hh => small ⟨S,hS,hh⟩) (inside_weaken (hle _ hg) hi)
    exact (minimal r S hS T hT incl).symm
  · intro principal live
    let pool : Set (Setoid A) := {p | Good keys live p}
    let p := sInf pool
    refine ⟨p, ?_, fun q hq => sInf_le (show q ∈ pool from hq)⟩
    intro r hr
    rcases principal r with ⟨S,hS,hsmall⟩ | ⟨S,hu⟩
    · exact ⟨S,hS,inside_small p hsmall⟩
    · refine ⟨S, hu ▸ Set.mem_singleton _, ?_⟩
      intro x hx y hy
      change ∀ q ∈ pool, q x y
      intro q hq
      obtain ⟨T,hT,hinside⟩ := hq r hr
      obtain rfl : T = S := by simpa only [hu,Set.mem_singleton_iff] using hT
      exact hinside x hx y hy

theorem nonnegative_chain_obstruction :
    ¬ ∃ a b c d : ℕ, a+c=0 ∧ b+c=1 ∧ b+d=0 := by
  rintro ⟨a,b,c,d,h1,h2,h3⟩
  omega

theorem signed_chain_decomposition :
    ∃ a b c d : ℤ, a+c=0 ∧ b+c=1 ∧ b+d=0 :=
  ⟨0,1,0,-1,by decide,by decide,by decide⟩

end Partition

section Synthesis
variable {L G : Type*} [SemilatticeSup L] [OrderBot L] [Fintype L] [AddCommGroup G]

def Keys (tests : Finset L) (r : L) : Set (Set L) :=
  {S | ∃ T : Finset L, S = ↑T ∧ T ⊆ tests ∧ T.sup id = r ∧
       ∀ U : Finset L, U ⊆ T → U.sup id = r → U = T}

omit [Fintype L] in
theorem keys_antichain (tests : Finset L) (r : L) (S : Set L) (hs : S ∈ Keys tests r)
    (T : Set L) (ht : T ∈ Keys tests r) (hst : S ⊆ T) : S = T := by
  obtain ⟨s,rfl,_,hsup,_⟩ := hs
  obtain ⟨t,rfl,_,_,hmin⟩ := ht
  rw [hmin s hst hsup]

omit [Fintype L] in
theorem extract_key (tests T : Finset L) (hT : T ⊆ tests) :
    ∃ S ∈ Keys tests (T.sup id), S ⊆ (T : Set L) := by
  let F := T.powerset.filter (fun U => U.sup id = T.sup id)
  have ht : T ∈ F := by simp [F]
  obtain ⟨s,hs,hm⟩ := F.exists_min_image Finset.card ⟨_,ht⟩
  obtain ⟨hst : s ⊆ T,he : s.sup id = T.sup id⟩ := by simpa [F] using hs
  refine ⟨↑s,⟨s,rfl,hst.trans hT,he,?_⟩,hst⟩
  intro u hus hu
  apply Finset.eq_of_subset_of_card_le hus
  exact hm u (by simpa [F,hu] using hus.trans hst)

def block (tests : Finset L) (p : Setoid L) (k : L) : Finset L :=
  tests.filter (fun j => p k j)

theorem syntax_semantics (tests : Finset L) (p : Setoid L) (f : L → G) :
    AdditiveOver (fun k => probeInterior (block tests p k)) f ↔
      Good (Keys tests) {r | coef f r ≠ 0} p := by
  rw [lattice_objective_iff]
  constructor
  · intro h r hr
    obtain ⟨k,T,hT,hr'⟩ := h r hr
    obtain ⟨S,hS,hST⟩ := extract_key tests T (hT.trans (Finset.filter_subset _ _))
    refine ⟨S,hr' ▸ hS,?_⟩
    intro i hi j hj
    exact p.trans (p.symm (Finset.mem_filter.mp (hT (hST hi))).2)
      (Finset.mem_filter.mp (hT (hST hj))).2
  · intro hg r hr
    obtain ⟨S,hS,hi⟩ := hg r hr
    obtain ⟨T,rfl,hT,htsup,_⟩ := hS
    by_cases hn : T.Nonempty
    · obtain ⟨k,hk⟩ := hn
      exact ⟨k,T,fun j hj => Finset.mem_filter.mpr ⟨hT hj,hi _ hk _ hj⟩,htsup⟩
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨⊥,T,h0 ▸ Finset.empty_subset _,htsup⟩

def HasLeast (tests : Finset L) (f : L → G) : Prop :=
  ∃ p : Setoid L, AdditiveOver (fun k => probeInterior (block tests p k)) f ∧
    ∀ q : Setoid L, AdditiveOver (fun k => probeInterior (block tests q k)) f → p ≤ q

theorem least_iff (tests : Finset L) (f : L → G) :
    HasLeast tests f ↔ LeastGood (Keys tests) {r | coef f r ≠ 0} := by
  simp only [HasLeast,LeastGood,syntax_semantics]

theorem all_objectives_iff [Nontrivial G] (tests : Finset L) :
    (∀ f : L → G, HasLeast tests f) ↔ ∀ r, Principal (Keys tests) r := by
  rw [← all_live_least_iff _ (keys_antichain tests)]
  constructor
  · intro h live
    obtain ⟨g,hg⟩ := exists_ne (0:G)
    let a (r : L) : G := if r ∈ live then g else 0
    have hs : {r | coef (zeta a) r ≠ 0} = live := by
      ext r
      simp only [Set.mem_setOf_eq,coef_zeta]
      by_cases hr : r ∈ live <;> simp [a,hr,hg]
    exact hs ▸ (least_iff tests (zeta a)).1 (h _)
  · intro hall f
    exact (least_iff tests f).2 (hall _)

def nativeTests (L : Type*) [SemilatticeSup L] [Fintype L] : Finset L :=
  Finset.univ.filter SupIrred

theorem native_unique_iff (r : L) :
    Principal (Keys (nativeTests L)) r ↔ ∃ S, Keys (nativeTests L) r = {S} := by
  refine ⟨?_,Or.inr⟩
  rintro (⟨S,hS,hs⟩ | h)
  · refine ⟨S, Set.eq_singleton_iff_unique_mem.mpr ⟨hS,?_⟩⟩
    intro V hV
    obtain ⟨T,rfl,hT,he,hmin⟩ := hS
    apply Eq.symm
    apply keys_antichain (nativeTests L) r _ ⟨T,rfl,hT,he,hmin⟩ _ hV
    obtain ⟨W,rfl,_,hw,_⟩ := hV
    intro j hj
    have heq : T = {j} := by
      ext v
      simp only [Finset.mem_singleton]
      exact ⟨fun hv => hs hv hj, fun h => h ▸ hj⟩
    have hval : j = r := by simpa [heq] using he
    have hir : SupIrred j := (Finset.mem_filter.mp (hT hj)).2
    obtain ⟨v,hv,hvj⟩ := hir.finset_sup_eq (hw.trans hval.symm)
    exact hvj ▸ hv
  · exact h

theorem intrinsic_all_objectives_iff [Nontrivial G] :
    (∀ f : L → G, HasLeast (nativeTests L) f) ↔
      ∀ r : L, ∃ S, Keys (nativeTests L) r = {S} := by
  rw [all_objectives_iff]
  simp only [native_unique_iff]

end Synthesis

section Boundary
variable {P : Type*} [Preorder P]

def LocalIdeal (B U : Set P) : Prop := U ⊆ B ∧ ∀ ⦃x y⦄, x ∈ B → y ∈ U → x ≤ y → x ∈ U

def leastOutside (B U : Set P) : Set P :=
  {x | x ∉ B ∧ ∃ y ∈ U, x ≤ y}

def greatestOutside (B U : Set P) : Set P :=
  {x | x ∉ B ∧ ∀ j ∈ B, j ≤ x → j ∈ U}

def Fits (U V : Set P) : Prop := IsLowerSet (U ∪ V)

theorem leastOutside_ideal (B U : Set P) : LocalIdeal Bᶜ (leastOutside B U) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x y hx hy hle
  obtain ⟨z,hz,hyz⟩ := hy.2
  exact ⟨hx,z,hz,hle.trans hyz⟩

theorem greatestOutside_ideal (B U : Set P) : LocalIdeal Bᶜ (greatestOutside B U) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x y hx hy hle
  exact ⟨hx,fun j hj hjx => hy.2 j hj (hjx.trans hle)⟩

theorem outside_ordered {B U : Set P} (hu : LocalIdeal B U) :
    leastOutside B U ⊆ greatestOutside B U := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hx.2
  exact ⟨hx.1,fun _ hj hjx => hu.2 hj hy (hjx.trans hxy)⟩

theorem fit_interval {B U V : Set P} (hu : LocalIdeal B U) (hv : LocalIdeal Bᶜ V) :
    Fits U V ↔ leastOutside B U ⊆ V ∧ V ⊆ greatestOutside B U := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := hx.2
      rcases h hxy (Or.inl hy) with hx' | hx'
      · exact (hx.1 (hu.1 hx')).elim
      · exact hx'
    · intro x hx
      refine ⟨hv.1 hx,?_⟩
      intro j hj hjx
      rcases h hjx (Or.inr hx) with h' | h'
      · exact h'
      · exact (hv.1 h' hj).elim
  · rintro ⟨hl,hh⟩ y x hxy (hy | hy)
    · by_cases hx : x ∈ B
      · exact Or.inl (hu.2 hx hy hxy)
      · exact Or.inr (hl ⟨hx,y,hy,hxy⟩)
    · by_cases hx : x ∈ B
      · exact Or.inl ((hh hy).2 x hx hxy)
      · exact Or.inr (hv.2 hx hy hxy)

theorem endpoints_fit {B U : Set P} (hu : LocalIdeal B U) :
    Fits U (leastOutside B U) ∧ Fits U (greatestOutside B U) := by
  exact ⟨(fit_interval hu (leastOutside_ideal _ _)).2 ⟨fun _ h => h,outside_ordered hu⟩,
    (fit_interval hu (greatestOutside_ideal _ _)).2 ⟨outside_ordered hu,fun _ h => h⟩⟩

theorem context_iff_endpoints {B U W : Set P} (hu : LocalIdeal B U) (hw : LocalIdeal B W) :
    (∀ V, LocalIdeal Bᶜ V → (Fits U V ↔ Fits W V)) ↔
      leastOutside B U = leastOutside B W ∧ greatestOutside B U = greatestOutside B W := by
  constructor
  · intro h
    have el := (endpoints_fit hu)
    have er := (endpoints_fit hw)
    constructor
    · exact Set.Subset.antisymm
        ((fit_interval hu (leastOutside_ideal B W)).1 ((h _ (leastOutside_ideal _ _)).2 er.1)).1
        ((fit_interval hw (leastOutside_ideal B U)).1 ((h _ (leastOutside_ideal _ _)).1 el.1)).1
    · exact Set.Subset.antisymm
        ((fit_interval hw (greatestOutside_ideal B U)).1 ((h _ (greatestOutside_ideal _ _)).1 el.2)).2
        ((fit_interval hu (greatestOutside_ideal B W)).1 ((h _ (greatestOutside_ideal _ _)).2 er.2)).2
  · rintro ⟨hl,hh⟩ V hv
    rw [fit_interval hu hv,fit_interval hw hv,hl,hh]

end Boundary

end
end ObjectiveFactors
