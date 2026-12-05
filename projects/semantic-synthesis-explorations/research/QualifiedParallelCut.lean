import Mathlib

/-!
Finite residual order comparison at one fixed binding and original law.
No authentication, host, physical-liveness, or scheduler realizability claim.
-/

set_option autoImplicit false

namespace SemanticSynthesis.ParallelCut

universe u v w

structure Shape (H : Type u) (A : Type v) where
  depth : H → ℕ
  live : H → Prop
  offered : H → A → Prop
  possible : H → A → H → Prop
  offered_live : ∀ {h a}, offered h a → live h
  decreases : ∀ {h a x}, offered h a → possible h a x → depth x < depth h
  survives : ∀ {h a b x}, offered h a → offered h b → a ≠ b →
    possible h a x → live x → offered x b

structure Batch (H : Type u) (A : Type v) (V : Type w) extends Shape H A where
  pull : H → A → (H → V) → V
  local_pull : ∀ {h a} (g k : H → V),
    (∀ x, possible h a x → g x = k x) → pull h a g = pull h a k

variable {H : Type u} {A : Type v} {V : Type w}

noncomputable def Batch.thenPull (B : Batch H A V) (a : A)
    (g : H → V) (h : H) : V := by
  classical
  exact if B.live h then B.pull h a g else g h

def Batch.Reference (B : Batch H A V) (g : H → V) : Prop :=
  ∀ h, B.live h → ∃ a, B.offered h a ∧ B.pull h a g = g h

def Batch.Diamonds (B : Batch H A V) (g : H → V) : Prop :=
  ∀ h a b, B.offered h a → B.offered h b → a ≠ b →
    B.pull h a (B.thenPull b g) = B.pull h b (B.thenPull a g)

theorem all_offers_agree (B : Batch H A V) (g : H → V)
    (href : B.Reference g) (hd : B.Diamonds g) :
    ∀ h a, B.offered h a → B.pull h a g = g h := by
  classical
  have aux : ∀ n (h : H), B.depth h = n →
      ∀ a, B.offered h a → B.pull h a g = g h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h hn a ha
      obtain ⟨b, hb, hbg⟩ := href h (B.offered_live ha)
      by_cases hab : a = b
      · subst a
        exact hbg
      · have oneOrder (c d : A) (hc : B.offered h c) (hd' : B.offered h d)
            (hcd : c ≠ d) : B.pull h c g = B.pull h c (B.thenPull d g) := by
          apply B.local_pull
          intro x hx
          by_cases hl : B.live x
          · have hlo : B.depth x < n := hn ▸ B.decreases hc hx
            have hdo := B.survives hc hd' hcd hx hl
            simpa [Batch.thenPull, hl] using
              (ih (B.depth x) hlo x rfl d hdo).symm
          · simp [Batch.thenPull, hl]
        calc
          B.pull h a g = B.pull h a (B.thenPull b g) := oneOrder a b ha hb hab
          _ = B.pull h b (B.thenPull a g) := hd h a b ha hb hab
          _ = B.pull h b g := (oneOrder b a hb ha (Ne.symm hab)).symm
          _ = g h := hbg
  intro h a ha
  exact aux (B.depth h) h rfl a ha

def Batch.Evaluates (B : Batch H A V) (choose : H → Option A)
    (stop v : H → V) : Prop :=
  ∀ h, match choose h with
  | none => v h = stop h
  | some a => B.offered h a ∧ v h = B.pull h a v

theorem adaptive_agrees (B : Batch H A V) (g forced stop v : H → V)
    (choose : H → Option A)
    (href : B.Reference g) (hd : B.Diamonds g)
    (hforced : ∀ h, ¬ B.live h → g h = forced h)
    (hstopForced : ∀ h, choose h = none → ¬ B.live h → stop h = forced h)
    (hstopLive : ∀ h, choose h = none → B.live h → stop h = g h)
    (hev : B.Evaluates choose stop v) : v = g := by
  classical
  have hconst := all_offers_agree B g href hd
  have aux : ∀ n (h : H), B.depth h = n → v h = g h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h hn
      cases he : choose h with
      | none =>
        have hvh : v h = stop h := by simpa [he] using hev h
        rw [hvh]
        by_cases hl : B.live h
        · exact hstopLive h he hl
        · exact (hstopForced h he hl).trans (hforced h hl).symm
      | some a =>
        obtain ⟨ha, hva⟩ : B.offered h a ∧ v h = B.pull h a v := by
          simpa [he] using hev h
        calc
          v h = B.pull h a v := hva
          _ = B.pull h a g := B.local_pull v g (fun x hx =>
            ih (B.depth x) (hn ▸ B.decreases ha hx) x rfl)
          _ = g h := hconst h a ha
  funext h
  exact aux (B.depth h) h rfl


/-- A history-indexed selector has to take a real offer whenever it continues. -/
def Shape.Legal (S : Shape H A) (choose : H → Option A) : Prop :=
  ∀ h a, choose h = some a → S.offered h a

noncomputable def Batch.run (B : Batch H A V) (choose : H → Option A)
    (legal : B.toShape.Legal choose) (stop : H → V) : H → V := by
  classical
  exact (measure B.depth).wf.fix (fun h recur =>
    match hch : choose h with
    | none => stop h
    | some a => B.pull h a (fun x =>
        if hx : B.possible h a x then
          recur x (B.decreases (legal h a hch) hx)
        else stop x))

theorem run_evaluates (B : Batch H A V) (choose : H → Option A)
    (legal : B.toShape.Legal choose) (stop : H → V) :
    B.Evaluates choose stop (B.run choose legal stop) := by
  classical
  intro h
  have eqrun : B.run choose legal stop h =
      match choose h with
      | none => stop h
      | some a => B.pull h a (fun x =>
          if B.possible h a x then B.run choose legal stop x else stop x) := by
    unfold Batch.run
    conv_lhs => rw [WellFounded.fix_eq]
    split <;> simp_all
  cases he : choose h with
  | none =>
    simpa [he] using eqrun
  | some a =>
    refine ⟨legal h a he, ?_⟩
    have ha : B.run choose legal stop h =
        B.pull h a (fun x =>
          if B.possible h a x then B.run choose legal stop x else stop x) := by
      simpa [he] using eqrun
    rw [ha]
    apply B.local_pull
    intro x hx
    simp [hx]

theorem run_reference (B : Batch H A V) (choose : H → Option A)
    (legal : B.toShape.Legal choose) (forced : H → V)
    (hgo : ∀ h, B.live h → ∃ a, choose h = some a) :
    B.Reference (B.run choose legal forced) := by
  intro h hl
  obtain ⟨a, ha⟩ := hgo h hl
  have hh := run_evaluates B choose legal forced h
  rw [ha] at hh
  exact ⟨a, hh.1, hh.2.symm⟩

theorem run_forced (B : Batch H A V) (choose : H → Option A)
    (legal : B.toShape.Legal choose) (forced : H → V) {h : H}
    (hl : ¬ B.live h) : B.run choose legal forced h = forced h := by
  cases hh : choose h with
  | none =>
    have hv := run_evaluates B choose legal forced h
    simpa [hh] using hv
  | some a =>
    exact False.elim (hl (B.offered_live (legal h a hh)))

theorem actual_vs_reference (B : Batch H A V)
    (reference actual : H → Option A)
    (hr : B.toShape.Legal reference) (ha : B.toShape.Legal actual)
    (forced stop : H → V)
    (hgo : ∀ h, B.live h → ∃ a, reference h = some a)
    (hd : B.Diamonds (B.run reference hr forced))
    (hstopForced : ∀ h, actual h = none → ¬ B.live h → stop h = forced h)
    (hstopLive : ∀ h, actual h = none → B.live h → stop h = B.run reference hr forced h) :
    B.run actual ha stop = B.run reference hr forced := by
  exact adaptive_agrees B _ forced stop _ actual
    (run_reference B reference hr forced hgo) hd
    (fun h hl => run_forced B reference hr forced hl)
    hstopForced hstopLive (run_evaluates B actual ha stop)

def supportedPull (R : H → A → H → Prop) (h : H) (a : A)
    (g : H → Prop) : Prop :=
  ∃ x, R h a x ∧ g x

theorem supported_local (R : H → A → H → Prop) {h : H} {a : A}
    (g k : H → Prop) (hlocal : ∀ x, R h a x → g x = k x) :
    supportedPull R h a g = supportedPull R h a k := by
  apply propext
  constructor
  · rintro ⟨x, hx, hg⟩
    exact ⟨x, hx, (hlocal x hx) ▸ hg⟩
  · rintro ⟨x, hx, hk⟩
    exact ⟨x, hx, (hlocal x hx).symm ▸ hk⟩

def positiveStep (K : H → A → H → ℚ) (h : H) (a : A) (x : H) : Prop :=
  0 < K h a x

def weightedPull [Fintype H] (K : H → A → H → ℚ) (h : H) (a : A)
    (g : H → ℚ) : ℚ :=
  ∑ x, K h a x * g x

theorem weighted_local [Fintype H] (R : H → A → H → Prop)
    (K : H → A → H → ℚ) (hK : ∀ h a x, K h a x ≠ 0 → R h a x)
    {h : H} {a : A} (g k : H → ℚ) (hlocal : ∀ x, R h a x → g x = k x) :
    weightedPull K h a g = weightedPull K h a k := by
  classical
  unfold weightedPull
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : K h a x = 0
  · simp [hx]
  · rw [hlocal x (hK h a x hx)]

noncomputable def indicator (g : H → Prop) (x : H) : ℚ := by
  classical
  exact if g x then 1 else 0

theorem positive_iff_weighted_indicator [Fintype H]
    (K : H → A → H → ℚ) (h : H) (a : A)
    (hK : ∀ x, 0 ≤ K h a x) (g : H → Prop) :
    0 < weightedPull K h a (indicator g) ↔ supportedPull (positiveStep K) h a g := by
  classical
  have hn : ∀ x : H, 0 ≤ K h a x * indicator g x := by
    intro x
    by_cases hx : g x
    · simpa [indicator, hx] using hK x
    · simp [indicator, hx]
  unfold weightedPull supportedPull positiveStep
  constructor
  · intro hp
    by_contra! hbad
    have hz : (∑ x : H, K h a x * indicator g x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : g x
      · have hz' : K h a x = 0 :=
          le_antisymm (le_of_not_gt (fun hpos => hbad x hpos hx)) (hK x)
        simp [hz']
      · simp [indicator, hx]
    linarith
  · rintro ⟨x, hp, hx⟩
    exact Finset.sum_pos' (fun y _ => hn y)
      ⟨x, Finset.mem_univ x, by simpa [indicator, hx] using hp⟩


def supportedBatch (S : Shape H A) : Batch H A Prop where
  toShape := S
  pull := supportedPull S.possible
  local_pull := supported_local S.possible

def positiveBatch (S : Shape H A) (K : H → A → H → ℚ)
    (hK : ∀ h a x, 0 < K h a x → S.possible h a x) : Batch H A Prop where
  toShape := S
  pull := supportedPull (positiveStep K)
  local_pull := by
    intro h a g k hlocal
    exact supported_local (positiveStep K) g k (fun x hx => hlocal x (hK h a x hx))

def weightedBatch [Fintype H] (S : Shape H A) (K : H → A → H → ℚ)
    (hK : ∀ h a x, K h a x ≠ 0 → S.possible h a x) : Batch H A ℚ where
  toShape := S
  pull := weightedPull K
  local_pull := weighted_local S.possible K hK

theorem weighted_adaptive_mixture [Fintype A] (B : Batch H A ℚ)
    (g forced v stop stopMass : H → ℚ) (weight : H → A → ℚ)
    (href : B.Reference g) (hd : B.Diamonds g)
    (hgforced : ∀ h, ¬ B.live h → g h = forced h)
    (hvforced : ∀ h, ¬ B.live h → v h = forced h)
    (heligible : ∀ h a, B.live h → weight h a ≠ 0 → B.offered h a)
    (hstop : ∀ h, B.live h → stopMass h ≠ 0 → stop h = g h)
    (htotal : ∀ h, B.live h → stopMass h + (∑ a, weight h a) = 1)
    (hev : ∀ h, B.live h →
      v h = stopMass h * stop h + ∑ a, weight h a * B.pull h a v) :
    v = g := by
  classical
  have hconst := all_offers_agree B g href hd
  have aux : ∀ n (h : H), B.depth h = n → v h = g h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h hn
      by_cases hl : B.live h
      · have hst : stopMass h * stop h = stopMass h * g h := by
          by_cases hs : stopMass h = 0
          · simp [hs]
          · rw [hstop h hl hs]
        have hmix : (∑ a, weight h a * B.pull h a v) =
            (∑ a, weight h a) * g h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          by_cases hw : weight h a = 0
          · simp [hw]
          · have ha := heligible h a hl hw
            rw [B.local_pull v g (fun x hx =>
              ih (B.depth x) (hn ▸ B.decreases ha hx) x rfl), hconst h a ha]
        rw [hev h hl, hst, hmix, ← add_mul, htotal h hl, one_mul]
      · exact (hvforced h hl).trans (hgforced h hl).symm
  funext h
  exact aux (B.depth h) h rfl


section Clock

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem timeGap_nonneg (p first second : X → ℚ) (hp : ∀ x, 0 ≤ p x)
    (horder : ∀ x, 0 < p x → first x ≤ second x) :
    0 ≤ ∑ x, p x * (second x - first x) := by
  classical
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_nonneg (hp x) (sub_nonneg.mpr (horder x (lt_of_le_of_ne (hp x) (Ne.symm hx))))

theorem coincides_of_zero_gap (p first second : X → ℚ) (hp : ∀ x, 0 ≤ p x)
    (horder : ∀ x, 0 < p x → first x ≤ second x)
    (hzero : (∑ x, p x * (second x - first x)) = 0) :
    ∀ x, 0 < p x → first x = second x := by
  classical
  intro x hx
  by_contra hne
  have hlt := lt_of_le_of_ne (horder x hx) hne
  have hterm : ∀ y, 0 ≤ p y * (second y - first y) := by
    intro y
    by_cases hy : p y = 0
    · simp [hy]
    · exact mul_nonneg (hp y)
        (sub_nonneg.mpr (horder y (lt_of_le_of_ne (hp y) (Ne.symm hy))))
  have hpos : 0 < ∑ y, p y * (second y - first y) :=
    Finset.sum_pos' (fun y _ => hterm y)
      ⟨x, Finset.mem_univ x, mul_pos hx (sub_pos.mpr hlt)⟩
  exact (ne_of_gt hpos) hzero

/-- Finite exact weighted version: preserving the two labelled time means across
opposite genuine chronological orders forces ties on each positive atom. -/
theorem reversed_times_coincide
    (p firstP secondP : X → ℚ) (q firstQ secondQ : Y → ℚ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hforward : ∀ x, 0 < p x → firstP x ≤ secondP x)
    (hbackward : ∀ y, 0 < q y → secondQ y ≤ firstQ y)
    (hfirst : (∑ x, p x * firstP x) = ∑ y, q y * firstQ y)
    (hsecond : (∑ x, p x * secondP x) = ∑ y, q y * secondQ y) :
    (∀ x, 0 < p x → firstP x = secondP x) ∧
    (∀ y, 0 < q y → firstQ y = secondQ y) := by
  have hleft := timeGap_nonneg p firstP secondP hp hforward
  have hright := timeGap_nonneg q secondQ firstQ hq hbackward
  have hsum : (∑ x, p x * (secondP x - firstP x)) +
      (∑ y, q y * (firstQ y - secondQ y)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
    ring
  have hl : (∑ x, p x * (secondP x - firstP x)) = 0 := by linarith
  have hr : (∑ y, q y * (firstQ y - secondQ y)) = 0 := by linarith
  exact ⟨coincides_of_zero_gap p firstP secondP hp hforward hl,
    fun y hy => (coincides_of_zero_gap q secondQ firstQ hq hbackward hr y hy).symm⟩

end Clock

theorem reversed_supported_times_coincide
    (forward backward : Set (ℚ × ℚ))
    (hsame : forward = backward)
    (hf : ∀ z ∈ forward, z.1 ≤ z.2)
    (hb : ∀ z ∈ backward, z.2 ≤ z.1) :
    ∀ z ∈ forward, z.1 = z.2 := by
  intro z hz
  exact le_antisymm (hf z hz) (hb z (hsame ▸ hz))

end SemanticSynthesis.ParallelCut
