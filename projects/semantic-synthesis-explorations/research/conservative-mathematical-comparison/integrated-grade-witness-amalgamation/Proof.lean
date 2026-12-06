import Mathlib
open CategoryTheory
namespace IntegratedSeams
universe u v w z
section BooleanBridge
variable {O : Type u} {A : Type v} [Preorder A]
variable (R : O → O → Prop) (i : A → O)
def Incoming (x : O) : Prop := ∃ a : A, ∀ b : A, R (i b) x ↔ b ≤ a
def Outgoing (x : O) : Prop := ∃ a : A, ∀ b : A, R x (i b) ↔ a ≤ b
def WeakProfiles : Prop := (∀ x, Incoming R i x) ∧ ∀ x, Outgoing R i x
def Upper (x : O) (a : A) : Prop := ∀ b : A, a ≤ b → R x (i b)
def Lower (a : A) (y : O) : Prop := ∀ b : A, b ≤ a → R (i b) y
def Seam : Prop := ∀ x y a, Upper R i x a → Lower R i a y → R x y
def LocalTrans : Prop := ∀ x y a, R x (i a) → R (i a) y → R x y
theorem upper_to_actual {x : O} {a : A} (h : Upper R i x a) : R x (i a) :=
  h a le_rfl
theorem lower_to_actual {y : O} {a : A} (h : Lower R i a y) : R (i a) y :=
  h a le_rfl
theorem outgoing_upper_iff {x : O} {a : A} (h : Outgoing R i x) :
    Upper R i x a ↔ R x (i a) := by
  constructor
  · exact upper_to_actual R i
  · intro hxa b hab
    obtain ⟨c,hc⟩ := h
    exact (hc b).2 (le_trans ((hc a).1 hxa) hab)
theorem incoming_lower_iff {y : O} {a : A} (h : Incoming R i y) :
    Lower R i a y ↔ R (i a) y := by
  constructor
  · exact lower_to_actual R i
  · intro hay b hba
    obtain ⟨c,hc⟩ := h
    exact (hc b).2 (le_trans hba ((hc a).1 hay))
theorem local_trans_implies_seam (h : LocalTrans R i) : Seam R i := by
  intro x y a hu hl
  exact h x y a (upper_to_actual R i hu) (lower_to_actual R i hl)
theorem seam_implies_local_trans (hw : WeakProfiles R i) (hs : Seam R i) :
    LocalTrans R i := by
  intro x y a hx hy
  exact hs x y a ((outgoing_upper_iff R i (hw.2 x)).2 hx)
    ((incoming_lower_iff R i (hw.1 y)).2 hy)
theorem seam_iff_trans_under_weak (hw : WeakProfiles R i) :
    Seam R i ↔ LocalTrans R i :=
  ⟨seam_implies_local_trans R i hw,local_trans_implies_seam R i⟩
theorem right_supplied_equiv
    {x : O} {a b : A} (ha : ∀ c, R (i c) x ↔ c ≤ a)
    (hb : ∀ c, R (i c) x ↔ c ≤ b) : a ≤ b ∧ b ≤ a := by
  constructor
  · exact (hb a).1 ((ha a).2 le_rfl)
  · exact (ha b).1 ((hb b).2 le_rfl)
end BooleanBridge

section CompleteProfile
variable {O : Type u} {A : Type v} [CompleteLattice A]
variable (R : O → O → Prop) (i : A → O)
def IncomingClosed (x : O) : Prop :=
  ∀ S : Set A, (∀ a ∈ S, R (i a) x) → R (i (sSup S)) x
def OutgoingClosed (x : O) : Prop :=
  ∀ S : Set A, (∀ a ∈ S, R x (i a)) → R x (i (sInf S))
theorem incoming_represented_iff_closed {x : O}
    (hd : ∀ {a b : A}, a ≤ b → R (i b) x → R (i a) x) :
    Incoming R i x ↔ IncomingClosed R i x := by
  constructor
  · rintro ⟨c,hc⟩ S hS
    apply (hc _).2
    exact sSup_le (fun a ha => (hc a).1 (hS a ha))
  · intro h
    let S : Set A := {a | R (i a) x}
    have hs : R (i (sSup S)) x := h S (fun _ ha => ha)
    refine ⟨sSup S,?_⟩
    intro a
    constructor
    · exact fun ha => le_sSup (show a ∈ S from ha)
    · exact fun ha => hd ha hs
theorem outgoing_represented_iff_closed {x : O}
    (hu : ∀ {a b : A}, a ≤ b → R x (i a) → R x (i b)) :
    Outgoing R i x ↔ OutgoingClosed R i x := by
  constructor
  · rintro ⟨c,hc⟩ S hS
    apply (hc _).2
    exact le_sInf (fun a ha => (hc a).1 (hS a ha))
  · intro h
    let S : Set A := {a | R x (i a)}
    have hs : R x (i (sInf S)) := h S (fun _ ha => ha)
    refine ⟨sInf S,?_⟩
    intro a
    constructor
    · exact fun ha => sInf_le (show a ∈ S from ha)
    · exact fun ha => hu ha hs
theorem common_rep_join_forces {S : Set A} {x : O}
    (h : IncomingClosed R i x) (hs : ∀ a ∈ S, R (i a) x) : R (i (sSup S)) x :=
  h S hs
end CompleteProfile

section CliqueOperations
variable {O : Type u} {I : Type v} (chart : I → Set O)
def Adj (x y : O) : Prop := ∃ k, x ∈ chart k ∧ y ∈ chart k
def Clique (K : Set O) : Prop := ∀ x ∈ K, ∀ y ∈ K, Adj chart x y
def MaxClique (K : Set O) : Prop :=
  Clique chart K ∧ ∀ z, (∀ y ∈ K, Adj chart z y) → z ∈ K
def TripleCover : Prop :=
  ∀ x y z, Adj chart x y → Adj chart x z → Adj chart y z →
    ∃ k, x ∈ chart k ∧ y ∈ chart k ∧ z ∈ chart k
variable (combine : O → O → O)
theorem clique_binary_op {K : Set O} (hK : MaxClique chart K)
    (hT : TripleCover chart)
    (hC : ∀ k a b, a ∈ chart k → b ∈ chart k → combine a b ∈ chart k)
    {a b : O} (ha : a ∈ K) (hb : b ∈ K) : combine a b ∈ K := by
  apply hK.2
  intro y hy
  obtain ⟨k,hak,hbk,hyk⟩ := hT a b y (hK.1 a ha b hb) (hK.1 a ha y hy) (hK.1 b hb y hy)
  exact ⟨k,hC k a b hak hbk,hyk⟩
theorem clique_unary_op {K : Set O} (hK : MaxClique chart K)
    (op : O → O) (hC : ∀ k a, a ∈ chart k → op a ∈ chart k)
    {a : O} (ha : a ∈ K) : op a ∈ K := by
  apply hK.2
  intro y hy
  obtain ⟨k,hak,hyk⟩ := hK.1 a ha y hy
  exact ⟨k,hC k a hak,hyk⟩
theorem common_constant_in_clique {K : Set O} (hK : MaxClique chart K)
    (hCov : ∀ y, ∃ k, y ∈ chart k) {a : O} (ha : ∀ k, a ∈ chart k) : a ∈ K := by
  apply hK.2
  intro y _
  obtain ⟨k,hyk⟩ := hCov y
  exact ⟨k,ha k,hyk⟩
theorem binary_op_intersection {K L : Set O} (hK : MaxClique chart K)
    (hL : MaxClique chart L) (hT : TripleCover chart)
    (hC : ∀ k a b, a ∈ chart k → b ∈ chart k → combine a b ∈ chart k)
    {a b : O} (ha : a ∈ K ∩ L) (hb : b ∈ K ∩ L) : combine a b ∈ K ∩ L :=
  ⟨clique_binary_op chart combine hK hT hC ha.1 hb.1,
   clique_binary_op chart combine hL hT hC ha.2 hb.2⟩
end CliqueOperations

section PrimeGrade
variable {V : Type u} [CompleteLattice V]
def CompletelyPrime (p : V) : Prop :=
  p ≠ ⊥ ∧ ∀ S : Set V, p ≤ sSup S → ∃ q ∈ S, p ≤ q
def PrimesBelow (r : V) : Set V := {p | CompletelyPrime p ∧ p ≤ r}
def PrimeGenerated : Prop := ∀ r : V, sSup (PrimesBelow r) = r
theorem prime_below_aggregate_has_witness {X : Type v} (w : X → V) {p r : V}
    (hp : CompletelyPrime p) (hr : p ≤ r) (ha : r ≤ sSup (Set.range w)) :
    ∃ x : X, p ≤ w x := by
  obtain ⟨q,⟨x,rfl⟩,hq⟩ := hp.2 _ (le_trans hr ha)
  exact ⟨x,hq⟩
theorem prime_generators_cover (h : PrimeGenerated (V := V)) (r : V) :
    sSup (PrimesBelow r) = r := h r
theorem prime_generators_monotone {r s : V} (hrs : r ≤ s) :
    PrimesBelow r ⊆ PrimesBelow s := by
  intro p hp
  exact ⟨hp.1,le_trans hp.2 hrs⟩
theorem prime_generators_subordinate {r : V} {p : V} (hp : p ∈ PrimesBelow r) : p ≤ r := hp.2
theorem no_prime_bottom : PrimesBelow (⊥ : V) = ∅ := by
  ext p
  constructor
  · intro hp
    exact False.elim (hp.1.1 (le_antisymm hp.2 bot_le))
  · exact False.elim
theorem truncated_cover_of_frame (hFrame : ∀ a (S : Set V), a ⊓ sSup S = sSup ((fun x => a ⊓ x) '' S))
    (S : Set V) {r : V} (hr : r ≤ sSup S) :
    sSup ((fun x => r ⊓ x) '' S) = r := by
  rw [← hFrame,inf_eq_left.mpr hr]
end PrimeGrade

section Envelope
variable {V : Type u} [CompleteLattice V]
variable {W : Type v} (E : W → W → Prop) (w : W → V)
def Envelope (a : W) : V := sSup {q | ∃ b, E b a ∧ w b = q}
theorem word_le_envelope (hr : ∀ a, E a a) (a : W) : w a ≤ Envelope E w a :=
  le_sSup ⟨a,hr a,rfl⟩
theorem envelope_le_of_bound {a : W} {r : V} (h : ∀ b, E b a → w b ≤ r) :
    Envelope E w a ≤ r := by
  apply sSup_le
  rintro q ⟨b,hb,rfl⟩
  exact h b hb
theorem envelope_eq_of_native (hr : ∀ a, E a a) (a : W)
    (h : ∀ b, E b a → w b ≤ w a) : Envelope E w a = w a :=
  le_antisymm (envelope_le_of_bound E w h) (word_le_envelope E w hr a)
theorem envelope_congr (ht : ∀ {a b c}, E a b → E b c → E a c)
    (hs : ∀ {a b}, E a b → E b a) {a b : W} (h : E a b) :
    Envelope E w a = Envelope E w b := by
  unfold Envelope
  congr 1
  ext q
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,ht hc h,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,ht hc (hs h),rfl⟩
theorem envelope_product (mul : V → V → V) (comp : W → W → W)
    (hL : ∀ (S : Set V) b, mul (sSup S) b = sSup ((fun a => mul a b) '' S))
    (hR : ∀ a (S : Set V), mul a (sSup S) = sSup ((fun b => mul a b) '' S))
    (hc : ∀ {a a' b b'}, E a' a → E b' b → E (comp a' b') (comp a b))
    (hw : ∀ a b, mul (w a) (w b) ≤ w (comp a b))
    (a b : W) : mul (Envelope E w a) (Envelope E w b) ≤ Envelope E w (comp a b) := by
  unfold Envelope
  rw [hL]
  apply sSup_le
  rintro _ ⟨q,⟨a',ha,rfl⟩,rfl⟩
  dsimp only
  rw [hR]
  apply sSup_le
  rintro _ ⟨q,⟨b',hb,rfl⟩,rfl⟩
  apply le_trans (hw a' b')
  exact le_sSup ⟨comp a' b',hc ha hb,rfl⟩
end Envelope

section WeightedPath
variable {O : Type u} {V : Type v} [Preorder V]
variable (R : O → O → V) (mul : V → V → V) (unit : V)
variable (hMon : ∀ {a b c d : V}, a ≤ b → c ≤ d → mul a c ≤ mul b d)
variable (hRef : ∀ x, unit ≤ R x x)
variable (hTrans : ∀ x y z, mul (R x y) (R y z) ≤ R x z)
inductive Path (O : Type u) (V : Type v) : O → O → Type (max u v)
| nil (x : O) : Path O V x x
| cons {x y z : O} (q : V) (p : Path O V y z) : Path O V x z
def Path.valid {x y : O} : Path O V x y → Prop
| .nil _ => True
| .cons (x := x) (y := y) q p => q ≤ R x y ∧ Path.valid p
def Path.weight {x y : O} : Path O V x y → V
| .nil _ => unit
| .cons q p => mul q (Path.weight p)
include hMon hRef hTrans in
theorem path_weight_bound {x y : O} (p : Path O V x y) (h : Path.valid R p) :
    Path.weight mul unit p ≤ R x y := by
  induction p with
  | nil x => exact hRef x
  | @cons a b c q p ih =>
    exact le_trans (hMon h.1 (ih h.2)) (hTrans a b c)
end WeightedPath

section MixedWitness
variable {C : Type u} [Category.{v} C]
theorem fixed_composite {a b c : C} (g : a ⟶ b) (h : b ⟶ c) (t : c ⟶ c)
    (hf : h ≫ t = h) : (g ≫ h) ≫ t = g ≫ h := by rw [Category.assoc,hf]
theorem no_new_comparison {a b c : C} (h : b ⟶ c) (t : c ⟶ c)
    (hf : h ≫ t = h) (hmove : ∀ k : a ⟶ c, k ≫ t ≠ k) : IsEmpty (a ⟶ b) :=
  ⟨fun g => hmove (g ≫ h) (fixed_composite g h t hf)⟩
theorem two_old_choices_conflict {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (p q : a ⟶ c) (hp : f ≫ g = p) (hq : f ≫ g = q) (hne : p ≠ q) : False :=
  hne (hp.symm.trans hq)
end MixedWitness

section QuotientGrade
variable {V : Type u} [CompleteLattice V]
variable {W : Type v} {H : Type w} (S : Setoid W)
variable (w : W → V) (j : H → W) (grade : H → V)
def GradeQ : Quotient S → V :=
  Quotient.lift (Envelope S.r w) (fun _ _ h =>
    envelope_congr S.r w S.iseqv.trans S.iseqv.symm h)
theorem gradeQ_word (p : W) : GradeQ S w (Quotient.mk S p) = Envelope S.r w p := rfl
def oldQ (a : H) : Quotient S := Quotient.mk S (j a)
theorem oldQ_injective (h : ∀ a b, S.r (j a) (j b) → a = b) :
    Function.Injective (oldQ S j) := by
  intro a b he
  exact h a b (Quotient.exact he)
theorem oldQ_surjective (s : W → H) (hs : ∀ p, S.r p (j (s p))) :
    Function.Surjective (oldQ S j) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  exact ⟨s p,Quotient.sound (S.iseqv.symm (hs p))⟩
theorem oldQ_bijective (s : W → H) (hs : ∀ p, S.r p (j (s p)))
    (h : ∀ a b, S.r (j a) (j b) → a = b) :
    Function.Bijective (oldQ S j) :=
  ⟨oldQ_injective S j h,oldQ_surjective S j s hs⟩
theorem return_assignment_forced (s : W → H) (hs : ∀ p, S.r p (j (s p)))
    (h : ∀ a b, S.r (j a) (j b) → a = b) {p : W} {a : H}
    (he : S.r p (j a)) : s p = a :=
  h (s p) a (S.iseqv.trans (S.iseqv.symm (hs p)) he)
theorem exact_old_grade (s : W → H) (hs : ∀ p, S.r p (j (s p)))
    (hf : ∀ a b, S.r (j a) (j b) → a = b)
    (hw : ∀ p, w p ≤ grade (s p)) (hj : ∀ a, w (j a) = grade a) (a : H) :
    GradeQ S w (oldQ S j a) = grade a := by
  change Envelope S.r w (j a) = grade a
  rw [← hj a]
  apply envelope_eq_of_native S.r w S.iseqv.refl
  intro p hp
  rw [hj]
  rw [← return_assignment_forced S j s hs hf hp]
  exact hw p
theorem quotient_aggregate_eq : sSup (Set.range (GradeQ S w)) = sSup (Set.range w) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨q,rfl⟩
    refine Quotient.inductionOn q ?_
    intro p
    change Envelope S.r w p ≤ _
    apply envelope_le_of_bound
    intro b _
    exact le_sSup (Set.mem_range_self b)
  · apply sSup_le
    rintro _ ⟨p,rfl⟩
    exact le_trans (word_le_envelope S.r w S.iseqv.refl p)
      (le_sSup (Set.mem_range_self (Quotient.mk S p)))
theorem every_grade_bounded {r : V} (hb : ∀ p, w p ≤ r) :
    ∀ q, GradeQ S w q ≤ r := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  change Envelope S.r w p ≤ r
  exact envelope_le_of_bound S.r w (fun b _ => hb b)
theorem protected_aggregate_exact {r : V}
    (hb : ∀ p, w p ≤ r)
    (hc : ∀ p : V, p ∈ PrimesBelow r → ∃ a : W, p ≤ w a)
    (hpg : PrimeGenerated (V := V)) :
    sSup (Set.range (GradeQ S w)) = r := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨q,rfl⟩
    exact every_grade_bounded S w hb q
  · rw [← hpg r]
    apply sSup_le
    intro p hp
    obtain ⟨a,ha⟩ := hc p hp
    exact le_trans ha (le_trans (word_le_envelope S.r w S.iseqv.refl a)
      (le_sSup (Set.mem_range_self (Quotient.mk S a))))
end QuotientGrade

section BridgeCoend
variable {V : Type u} [CompleteLattice V]
variable {A : Type v} {B : Type w} {C : Type z}
variable (HB : B → B → V) (HC : C → C → V)
variable (i : A → B) (j : A → C) (mul : V → V → V) (unit : V)
def Cross (x : B) (y : C) : V :=
  sSup (Set.range (fun a : A => mul (HB x (i a)) (HC (j a) y)))
theorem cross_right_projection {x : B} {y : C} (r : A)
    (hRep : ∀ a, HC (j a) y = HB (i a) (i r))
    (hB : ∀ a b c, mul (HB a b) (HB b c) ≤ HB a c)
    (hRef : unit ≤ HB (i r) (i r))
    (hMon : ∀ a {b c}, b ≤ c → mul a b ≤ mul a c)
    (hUnit : ∀ a, mul a unit = a) :
    Cross HB HC i j mul x y = HB x (i r) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [hRep]
    exact hB _ _ _
  · calc
      HB x (i r) = mul (HB x (i r)) unit := (hUnit _).symm
      _ ≤ mul (HB x (i r)) (HB (i r) (i r)) := hMon _ hRef
      _ = mul (HB x (i r)) (HC (j r) y) := by rw [hRep]
      _ ≤ Cross HB HC i j mul x y := le_sSup (Set.mem_range_self r)
theorem cross_left_projection {x : B} {y : C} (l : A)
    (hRep : ∀ a, HB x (i a) = HC (j l) (j a))
    (hC : ∀ a b c, mul (HC a b) (HC b c) ≤ HC a c)
    (hRef : unit ≤ HC (j l) (j l))
    (hMon : ∀ {a b} c, a ≤ b → mul a c ≤ mul b c)
    (hUnit : ∀ a, mul unit a = a) :
    Cross HB HC i j mul x y = HC (j l) y := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [hRep]
    exact hC _ _ _
  · calc
      HC (j l) y = mul unit (HC (j l) y) := (hUnit _).symm
      _ ≤ mul (HC (j l) (j l)) (HC (j l) y) := hMon _ hRef
      _ = mul (HB x (i l)) (HC (j l) y) := by rw [hRep]
      _ ≤ Cross HB HC i j mul x y := le_sSup (Set.mem_range_self l)
end BridgeCoend
end IntegratedSeams
