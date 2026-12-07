import Mathlib

namespace NativeObjectiveIntegration
open scoped BigOperators
universe u v w z z' t
variable {E : Type u} {D : Type v} {S : Type w} {I : Type t}
variable {Q : I → Type z} {B : I → Type z'}

def Pairing {A : Type*} (c : A → ℝ) (m : A →₀ ℝ) : ℝ :=
  m.sum (fun a s => s * c a)

theorem pairing_mapDomain {A B : Type*} (f : A → B) (c : B → ℝ) (m : A →₀ ℝ) :
    Pairing c (Finsupp.mapDomain f m) = Pairing (c ∘ f) m := by
  unfold Pairing
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; ring
  · intro b x y; ring

theorem pairing_zero {A : Type*} (c : A → ℝ) : Pairing c 0 = 0 := by
  simp [Pairing]

theorem mapDomain_comp_explicit {A B C : Type*} (f : A → B) (g : B → C)
    (m : A →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f m) = Finsupp.mapDomain (g ∘ f) m :=
  Finsupp.mapDomain_comp.symm

theorem mapDomain_commute {A B C D : Type*} (f : A → B) (g : B → D)
    (h : A → C) (k : C → D) (comm : ∀ x, g (f x) = k (h x)) (m : A →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f m) =
      Finsupp.mapDomain k (Finsupp.mapDomain h m) := by
  rw [mapDomain_comp_explicit, mapDomain_comp_explicit]
  congr 1
  exact funext comm

def Balanced (q : (i : I) → E → Q i) (H : Set I) (m : E →₀ ℝ) : Prop :=
  ∀ i ∈ H, Finsupp.mapDomain (q i) m = 0

def PositiveMarginal (q : (i : I) → E → Q i) (H : Set I) (m : E →₀ ℝ) : Prop :=
  ∀ i ∈ H, 0 ≤ Finsupp.mapDomain (q i) m

def SourceTrades (p : E → S) (q : (i : I) → E → Q i) (H : Set I) :
    Set (S →₀ ℝ) := {m | ∃ z, Balanced q H z ∧ Finsupp.mapDomain p z = m}

def SourcePositive (p : E → S) (q : (i : I) → E → Q i) (H : Set I) :
    Set (S →₀ ℝ) := {m | ∃ z, PositiveMarginal q H z ∧ Finsupp.mapDomain p z = m}

theorem balanced_map (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (f : (i : I) → Q i → B i)
    (h : ∀ i e, q' i (F e) = f i (q i e)) (z : E →₀ ℝ)
    (hz : Balanced q H z) : Balanced q' H (Finsupp.mapDomain F z) := by
  intro i hi
  rw [mapDomain_commute F (q' i) (q i) (f i) (h i), hz i hi, Finsupp.mapDomain_zero]

theorem positive_map (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (f : (i : I) → Q i → B i)
    (h : ∀ i e, q' i (F e) = f i (q i e)) (z : E →₀ ℝ)
    (hz : PositiveMarginal q H z) : PositiveMarginal q' H (Finsupp.mapDomain F z) := by
  intro i hi
  rw [mapDomain_commute F (q' i) (q i) (f i) (h i)]
  exact Finsupp.mapDomain_nonneg (hz i hi)

theorem source_trade_mono (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (f : (i : I) → Q i → B i)
    (h0 : ∀ e, p' (F e) = p e)
    (h : ∀ i e, q' i (F e) = f i (q i e)) :
    SourceTrades p q H ⊆ SourceTrades p' q' H := by
  rintro m ⟨z,hz,hm⟩
  refine ⟨Finsupp.mapDomain F z,balanced_map q q' H F f h z hz,?_⟩
  rw [mapDomain_comp_explicit, show p' ∘ F = p from funext h0, hm]

theorem source_positive_mono (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (f : (i : I) → Q i → B i)
    (h0 : ∀ e, p' (F e) = p e)
    (h : ∀ i e, q' i (F e) = f i (q i e)) :
    SourcePositive p q H ⊆ SourcePositive p' q' H := by
  rintro m ⟨z,hz,hm⟩
  refine ⟨Finsupp.mapDomain F z,positive_map q q' H F f h z hz,?_⟩
  rw [mapDomain_comp_explicit, show p' ∘ F = p from funext h0, hm]

theorem source_trade_eq (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (G : D → E)
    (f : (i : I) → Q i → B i) (g : (i : I) → B i → Q i)
    (h0 : ∀ e, p' (F e) = p e) (k0 : ∀ e, p (G e) = p' e)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (k : ∀ i e, q i (G e) = g i (q' i e)) :
    SourceTrades p q H = SourceTrades p' q' H :=
  Set.Subset.antisymm (source_trade_mono p p' q q' H F f h0 h)
    (source_trade_mono p' p q' q H G g k0 k)

theorem source_positive_eq (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Set I) (F : E → D) (G : D → E)
    (f : (i : I) → Q i → B i) (g : (i : I) → B i → Q i)
    (h0 : ∀ e, p' (F e) = p e) (k0 : ∀ e, p (G e) = p' e)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (k : ∀ i e, q i (G e) = g i (q' i e)) :
    SourcePositive p q H = SourcePositive p' q' H :=
  Set.Subset.antisymm (source_positive_mono p p' q q' H F f h0 h)
    (source_positive_mono p' p q' q H G g k0 k)

theorem source_trade_reverse_scope (p : E → S) (q : (i : I) → E → Q i)
    {H K : Set I} (h : H ⊆ K) : SourceTrades p q K ⊆ SourceTrades p q H := by
  rintro m ⟨z,hz,hm⟩
  exact ⟨z,fun i hi => hz i (h hi),hm⟩

theorem source_positive_reverse_scope (p : E → S) (q : (i : I) → E → Q i)
    {H K : Set I} (h : H ⊆ K) : SourcePositive p q K ⊆ SourcePositive p q H := by
  rintro m ⟨z,hz,hm⟩
  exact ⟨z,fun i hi => hz i (h hi),hm⟩

def LocalSum (q : (i : I) → E → Q i) (H : Finset I)
    (u : (i : I) → Q i → ℝ) (e : E) : ℝ :=
  ∑ i ∈ H, u i (q i e)

def Rep (p : E → S) (q : (i : I) → E → Q i) (H : Finset I)
    (c : S → ℝ) : Prop :=
  ∃ u : (i : I) → Q i → ℝ, ∀ e, LocalSum q H u e = c (p e)

def BoundedRep (p : E → S) (q : (i : I) → E → Q i) (H : Finset I)
    (c : S → ℝ) (r ε : ℝ) : Prop :=
  ∃ u : (i : I) → Q i → ℝ,
    (∀ i ∈ H, ∀ x, |u i x| ≤ r) ∧
    (∀ e, |LocalSum q H u e - c (p e)| ≤ ε)

def PositiveRep (p : E → S) (q : (i : I) → E → Q i) (H : Finset I)
    (c : S → ℝ) : Prop :=
  ∃ u : (i : I) → Q i → ℝ,
    (∀ i ∈ H, ∀ x, 0 ≤ u i x) ∧ (∀ e, LocalSum q H u e = c (p e))

theorem local_sum_pullback (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (f : (i : I) → Q i → B i)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (u : (i : I) → B i → ℝ) (e : E) :
    LocalSum q H (fun i x => u i (f i x)) e = LocalSum q' H u (F e) := by
  unfold LocalSum
  apply Finset.sum_congr rfl
  intro i _
  rw [h]

theorem rep_pullback (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (f : (i : I) → Q i → B i)
    (h0 : ∀ e, p' (F e) = p e)
    (h : ∀ i e, q' i (F e) = f i (q i e)) (c : S → ℝ)
    (hr : Rep p' q' H c) : Rep p q H c := by
  obtain ⟨u,hu⟩ := hr
  refine ⟨fun i x => u i (f i x),?_⟩
  intro e
  rw [local_sum_pullback q q' H F f h u e, hu, h0]

theorem bounded_rep_pullback (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (f : (i : I) → Q i → B i)
    (h0 : ∀ e, p' (F e) = p e)
    (h : ∀ i e, q' i (F e) = f i (q i e)) (c : S → ℝ)
    (r ε : ℝ) (hr : BoundedRep p' q' H c r ε) : BoundedRep p q H c r ε := by
  obtain ⟨u,hb,he⟩ := hr
  refine ⟨fun i x => u i (f i x),fun i hi x => hb i hi (f i x),?_⟩
  intro e
  rw [local_sum_pullback q q' H F f h u e, ← h0 e]
  exact he (F e)

theorem positive_rep_pullback (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (f : (i : I) → Q i → B i)
    (h0 : ∀ e, p' (F e) = p e)
    (h : ∀ i e, q' i (F e) = f i (q i e)) (c : S → ℝ)
    (hr : PositiveRep p' q' H c) : PositiveRep p q H c := by
  obtain ⟨u,hb,he⟩ := hr
  refine ⟨fun i x => u i (f i x),fun i hi x => hb i hi (f i x),?_⟩
  intro e
  rw [local_sum_pullback q q' H F f h u e, he, h0]

theorem rep_mutual_iff (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (G : D → E)
    (f : (i : I) → Q i → B i) (g : (i : I) → B i → Q i)
    (h0 : ∀ e, p' (F e) = p e) (k0 : ∀ e, p (G e) = p' e)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (k : ∀ i e, q i (G e) = g i (q' i e)) (c : S → ℝ) :
    Rep p q H c ↔ Rep p' q' H c :=
  ⟨rep_pullback p' p q' q H G g k0 k c,
    rep_pullback p p' q q' H F f h0 h c⟩

theorem positive_rep_mutual_iff (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (G : D → E)
    (f : (i : I) → Q i → B i) (g : (i : I) → B i → Q i)
    (h0 : ∀ e, p' (F e) = p e) (k0 : ∀ e, p (G e) = p' e)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (k : ∀ i e, q i (G e) = g i (q' i e)) (c : S → ℝ) :
    PositiveRep p q H c ↔ PositiveRep p' q' H c :=
  ⟨positive_rep_pullback p' p q' q H G g k0 k c,
    positive_rep_pullback p p' q q' H F f h0 h c⟩

theorem bounded_rep_mutual_iff (p : E → S) (p' : D → S)
    (q : (i : I) → E → Q i) (q' : (i : I) → D → B i)
    (H : Finset I) (F : E → D) (G : D → E)
    (f : (i : I) → Q i → B i) (g : (i : I) → B i → Q i)
    (h0 : ∀ e, p' (F e) = p e) (k0 : ∀ e, p (G e) = p' e)
    (h : ∀ i e, q' i (F e) = f i (q i e))
    (k : ∀ i e, q i (G e) = g i (q' i e)) (c : S → ℝ) (r ε : ℝ) :
    BoundedRep p q H c r ε ↔ BoundedRep p' q' H c r ε :=
  ⟨bounded_rep_pullback p' p q' q H G g k0 k c r ε,
    bounded_rep_pullback p p' q q' H F f h0 h c r ε⟩

theorem local_sum_pairing (q : (i : I) → E → Q i) (H : Finset I)
    (u : (i : I) → Q i → ℝ) (m : E →₀ ℝ) :
    Pairing (LocalSum q H u) m =
      ∑ i ∈ H, Pairing (u i) (Finsupp.mapDomain (q i) m) := by
  classical
  unfold Pairing LocalSum
  calc
    (m.sum fun a s => s * ∑ i ∈ H, u i (q i a)) =
        ∑ a ∈ m.support, ∑ i ∈ H, m a * u i (q i a) := by
      unfold Finsupp.sum
      apply Finset.sum_congr rfl
      intro a _
      change m a * (∑ i ∈ H, u i (q i a)) = _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ H, ∑ a ∈ m.support, m a * u i (q i a) := Finset.sum_comm
    _ = ∑ i ∈ H, (Finsupp.mapDomain (q i) m).sum (fun a s => s * u i a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (pairing_mapDomain (q i) (u i) m).symm

theorem rep_annihilates_source_trades (p : E → S) (q : (i : I) → E → Q i)
    (H : Finset I) (c : S → ℝ) (hr : Rep p q H c)
    (z : S →₀ ℝ) (hz : z ∈ SourceTrades p q (↑H : Set I)) :
    Pairing c z = 0 := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨m,hm,rfl⟩ := hz
  rw [pairing_mapDomain]
  have heq : c ∘ p = LocalSum q H u := funext fun e => (hu e).symm
  rw [heq,local_sum_pairing]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hm i hi,pairing_zero]

theorem pairing_nonnegative {A : Type*} (c : A → ℝ) (m : A →₀ ℝ)
    (hc : ∀ x, 0 ≤ c x) (hm : 0 ≤ m) : 0 ≤ Pairing c m := by
  unfold Pairing
  apply Finsupp.sum_nonneg
  intro a _
  exact mul_nonneg (hm a) (hc a)

theorem positive_rep_tests_source (p : E → S) (q : (i : I) → E → Q i)
    (H : Finset I) (c : S → ℝ) (hr : PositiveRep p q H c)
    (z : S →₀ ℝ) (hz : z ∈ SourcePositive p q (↑H : Set I)) :
    0 ≤ Pairing c z := by
  obtain ⟨u,hpos,hu⟩ := hr
  obtain ⟨m,hm,rfl⟩ := hz
  rw [pairing_mapDomain]
  have heq : c ∘ p = LocalSum q H u := funext fun e => (hu e).symm
  rw [heq,local_sum_pairing]
  apply Finset.sum_nonneg
  intro i hi
  exact pairing_nonnegative (u i) _ (hpos i hi) (hm i hi)

theorem source_trade_lift_surjective (F : E → D) (hF : Function.Surjective F) :
    Function.Surjective (Finsupp.mapDomain F : (E →₀ ℝ) → (D →₀ ℝ)) :=
  Finsupp.mapDomain_surjective hF

theorem source_trade_surj_reverse (p : E → S) (p' : D → S)
    (q : (i : I) → D → Q i) (H : Set I) (F : E → D)
    (hF : Function.Surjective F) (hp : ∀ e, p' (F e) = p e) :
    SourceTrades p (fun i e => q i (F e)) H = SourceTrades p' q H := by
  apply Set.Subset.antisymm
  · exact source_trade_mono p p' (fun i e => q i (F e)) q H F (fun _ => id) hp
      (fun _ _ => rfl)
  · rintro z ⟨m,hm,hz⟩
    obtain ⟨m',hmm⟩ := source_trade_lift_surjective F hF m
    refine ⟨m',?_ ,?_⟩
    · intro i hi
      change Finsupp.mapDomain (q i ∘ F) m' = 0
      rw [Finsupp.mapDomain_comp,hmm,hm i hi]
    · calc
        Finsupp.mapDomain p m' = Finsupp.mapDomain (p' ∘ F) m' := by
          rw [show p' ∘ F = p from funext hp]
        _ = z := by rw [Finsupp.mapDomain_comp,hmm,hz]


def Annihilates (T : Set (S →₀ ℝ)) (c : S → ℝ) : Prop :=
  ∀ z ∈ T, Pairing c z = 0

def TradeSum (T U : Set (S →₀ ℝ)) : Set (S →₀ ℝ) :=
  {z | ∃ x ∈ T, ∃ y ∈ U, z = x + y}

theorem pairing_add (c : S → ℝ) (m n : S →₀ ℝ) :
    Pairing c (m + n) = Pairing c m + Pairing c n := by
  classical
  unfold Pairing
  apply Finsupp.sum_add_index
  · intro a _; ring
  · intro a _ b d; ring

theorem annihilate_sum_iff (T U : Set (S →₀ ℝ))
    (hT : 0 ∈ T) (hU : 0 ∈ U) (c : S → ℝ) :
    Annihilates (TradeSum T U) c ↔ Annihilates T c ∧ Annihilates U c := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact h x ⟨x,hx,0,hU,(add_zero x).symm⟩
    · intro y hy
      exact h y ⟨0,hT,y,hy,(zero_add y).symm⟩
  · rintro ⟨hT',hU'⟩ z ⟨x,hx,y,hy,rfl⟩
    rw [pairing_add,hT' x hx,hU' y hy,add_zero]

theorem meet_split_objectives (T U V : Set (S →₀ ℝ))
    (hT : 0 ∈ T) (hU : 0 ∈ U) (h : V = TradeSum T U) (c : S → ℝ) :
    Annihilates V c ↔ Annihilates T c ∧ Annihilates U c := by
  rw [h]
  exact annihilate_sum_iff T U hT hU c

section Isolate
variable {C : I → Type z}

theorem finite_tuple_isolation (T : Finset ((i : I) → C i))
    (a : (i : I) → C i) (ha : a ∈ T) :
    ∃ J : Finset I, J.card ≤ T.card - 1 ∧
      ∀ b ∈ T, (∀ i ∈ J, b i = a i) → b = a := by
  classical
  have hd : ∀ b : ↥(T.erase a), ∃ i, b.val i ≠ a i := by
    intro b
    by_contra! h
    exact (Finset.mem_erase.mp b.property).1 (funext h)
  choose pick hp using hd
  let J : Finset I := Finset.univ.image pick
  have hJ : J.card ≤ T.card - 1 := by
    calc
      J.card ≤ (Finset.univ : Finset ↥(T.erase a)).card := Finset.card_image_le
      _ = (T.erase a).card := by simp
      _ = T.card - 1 := Finset.card_erase_of_mem ha
  refine ⟨J,hJ,?_⟩
  intro b hb hmatch
  by_contra hne
  let b' : ↥(T.erase a) := ⟨b,Finset.mem_erase.mpr ⟨hne,hb⟩⟩
  exact hp b' (hmatch (pick b') (Finset.mem_image.mpr ⟨b',Finset.mem_univ _,rfl⟩))


def Restrict (J : Finset I) (a : (i : I) → C i) :
    (i : {i : I // i ∈ J}) → C i.val := fun i => a i.val

theorem isolated_marginal_value (J : Finset I)
    (m : ((i : I) → C i) →₀ ℝ) (a : (i : I) → C i)
    (h : ∀ b ∈ m.support, (∀ i ∈ J, b i = a i) → b = a) :
    Finsupp.mapDomain (Restrict J) m (Restrict J a) = m a := by
  classical
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single a]
  · simp
  · intro b hb hba
    have hdiff : Restrict J b ≠ Restrict J a := by
      intro he
      exact hba (h b (Finsupp.mem_support_iff.mpr hb)
        (fun i hi => congrFun he ⟨i,hi⟩))
    simp [hdiff]
  · intro ha
    simp

theorem negative_marginal_detection
    (m : ((i : I) → C i) →₀ ℝ) (a : (i : I) → C i) (hn : m a < 0) :
    ∃ J : Finset I, J.card ≤ m.support.card - 1 ∧
      Finsupp.mapDomain (Restrict J) m (Restrict J a) < 0 := by
  classical
  obtain ⟨J,hJ,h⟩ := finite_tuple_isolation m.support a
    (Finsupp.mem_support_iff.mpr (ne_of_lt hn))
  exact ⟨J,hJ,by rw [isolated_marginal_value J m a h]; exact hn⟩

end Isolate
end NativeObjectiveIntegration
