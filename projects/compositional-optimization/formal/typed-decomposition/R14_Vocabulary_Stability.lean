import Mathlib

namespace VocabularyStabilityCore

section Partitions

variable {R : Type*} [Ring R] [DecidableEq R]

def Idem (p : R) : Prop := p*p=p

def Orth (p q : R) : Prop := p*q=0 ∧ q*p=0

def Part (P : Finset R) : Prop :=
  (∑ p ∈ P, p) = 1 ∧
  (∀ p ∈ P, p ≠ 0 ∧ Idem p) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Orth p q)

def Span (P : Finset R) (x : R) : Prop :=
  ∃ S : Finset R, S ⊆ P ∧ (∑ p ∈ S, p)=x

def Refines (P Q : Finset R) : Prop :=
  ∀ q ∈ Q, Span P q

theorem left_mul_subset_sum {P S : Finset R} (hp : Part P)
    (hs : S ⊆ P) {p : R} (hpm : p∈P) :
    p*(∑ q ∈ S,q) = if p∈S then p else 0 := by
  rw [Finset.mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single p]
    · exact (hp.2.1 p hpm).2
    · intro b hb hbp
      exact (hp.2.2 p hpm b (hs hb) (Ne.symm hbp)).1
    · exact fun h' => False.elim (h' h)
  · apply Finset.sum_eq_zero
    intro b hb
    exact (hp.2.2 p hpm b (hs hb) (fun he => h (he.symm ▸ hb))).1

theorem right_mul_subset_sum {P S : Finset R} (hp : Part P)
    (hs : S ⊆ P) {p : R} (hpm : p∈P) :
    (∑ q ∈ S,q)*p = if p∈S then p else 0 := by
  rw [Finset.sum_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single p]
    · exact (hp.2.1 p hpm).2
    · intro b hb hbp
      exact (hp.2.2 p hpm b (hs hb) (Ne.symm hbp)).2
    · exact fun h' => False.elim (h' h)
  · apply Finset.sum_eq_zero
    intro b hb
    exact (hp.2.2 p hpm b (hs hb) (fun he => h (he.symm ▸ hb))).2

theorem span_action {P : Finset R} (hp : Part P) {x : R} (hx : Span P x) :
    ∀ p∈P, x*p=0 ∨ x*p=p := by
  obtain ⟨S,hs,rfl⟩ := hx
  intro p hm
  rw [right_mul_subset_sum hp hs hm]
  split_ifs <;> simp

theorem span_commutes_with_atoms {P : Finset R} (hp : Part P) {x : R}
    (hx : Span P x) {p : R} (hm : p∈P) : x*p=p*x := by
  obtain ⟨S,hs,rfl⟩ := hx
  rw [right_mul_subset_sum hp hs hm,left_mul_subset_sum hp hs hm]

theorem action_implies_span {P : Finset R} (hp : Part P) {x : R}
    (hx : ∀ p∈P, x*p=0 ∨ x*p=p) : Span P x := by
  let S := P.filter fun p => x*p=p
  refine ⟨S,Finset.filter_subset _ _,?_⟩
  calc
    (∑ p ∈ S,p) = ∑ p ∈ P, if x*p=p then p else 0 := by
      simp [S,Finset.sum_filter]
    _ = ∑ p ∈ P, x*p := by
      apply Finset.sum_congr rfl
      intro p hm
      obtain h|h := hx p hm
      · rw [h]
        simp [(hp.2.1 p hm).1, Ne.symm (hp.2.1 p hm).1]
      · rw [h,if_pos rfl]
    _ = x := by rw [← Finset.mul_sum,hp.1,mul_one]

theorem span_iff_action {P : Finset R} (hp : Part P) (x : R) :
    Span P x ↔ ∀ p∈P, x*p=0 ∨ x*p=p :=
  ⟨span_action hp,action_implies_span hp⟩

theorem span_idem {P : Finset R} (hp : Part P) {x : R} (hx : Span P x) :
    Idem x := by
  obtain ⟨S,hs,rfl⟩ := hx
  unfold Idem
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hm
  rw [left_mul_subset_sum hp hs (hs hm),if_pos hm]

theorem span_commute {P : Finset R} (hp : Part P) {x y : R}
    (hx : Span P x) (hy : Span P y) : x*y=y*x := by
  obtain ⟨S,hs,rfl⟩ := hy
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hm
  exact span_commutes_with_atoms hp hx (hs hm)

theorem span_zero (P : Finset R) : Span P (0:R) :=
  ⟨∅,Finset.empty_subset _,by simp⟩

theorem span_one {P : Finset R} (hp : Part P) : Span P (1:R) :=
  ⟨P,Finset.Subset.rfl,hp.1⟩

theorem span_atom {P : Finset R} {p : R} (hm : p∈P) : Span P p :=
  ⟨{p},Finset.singleton_subset_iff.mpr hm,by simp⟩

theorem span_complement {P : Finset R} (hp : Part P) {x : R}
    (hx : Span P x) : Span P (1-x) := by
  apply action_implies_span hp
  intro p hm
  obtain h|h := span_action hp hx p hm
  · right
    rw [sub_mul,one_mul,h,sub_zero]
  · left
    rw [sub_mul,one_mul,h,sub_self]

theorem span_mul {P : Finset R} (hp : Part P) {x y : R}
    (hx : Span P x) (hy : Span P y) : Span P (x*y) := by
  apply action_implies_span hp
  intro p hm
  rw [mul_assoc]
  obtain h|h := span_action hp hy p hm
  · left
    rw [h,mul_zero]
  · rw [h]
    exact span_action hp hx p hm

theorem span_sum_orth {P : Finset R} (hp : Part P) {x y : R}
    (hx : Span P x) (hy : Span P y) (hxy : Orth x y) : Span P (x+y) := by
  apply action_implies_span hp
  intro p hm
  obtain h1|h1 := span_action hp hx p hm <;>
    obtain h2|h2 := span_action hp hy p hm
  · left; rw [add_mul,h1,h2,add_zero]
  · right; rw [add_mul,h1,h2,zero_add]
  · right; rw [add_mul,h1,h2,add_zero]
  · have hh : p=0 := by
      calc
        p = x*(y*p) := by rw [h2,h1]
        _ = (x*y)*p := by rw [mul_assoc]
        _ = 0 := by rw [hxy.1,zero_mul]
    exact False.elim ((hp.2.1 p hm).1 hh)

theorem span_unique_subset {P S T : Finset R} (hp : Part P)
    (hs : S ⊆ P) (ht : T ⊆ P)
    (he : (∑ p ∈ S,p)=(∑ p ∈ T,p)) : S=T := by
  ext p
  constructor
  · intro hm
    have h := congrArg (fun x => x*p) he
    change (∑ q∈S,q)*p=(∑ q∈T,q)*p at h
    rw [right_mul_subset_sum hp hs (hs hm),right_mul_subset_sum hp ht (hs hm),if_pos hm] at h
    by_contra hn
    rw [if_neg hn] at h
    exact (hp.2.1 p (hs hm)).1 h
  · intro hm
    have h := congrArg (fun x => x*p) he.symm
    change (∑ q∈T,q)*p=(∑ q∈S,q)*p at h
    rw [right_mul_subset_sum hp ht (ht hm),right_mul_subset_sum hp hs (ht hm),if_pos hm] at h
    by_contra hn
    rw [if_neg hn] at h
    exact (hp.2.1 p (ht hm)).1 h

theorem span_closed_subset_sum {P Q S : Finset R} (hp : Part P)
    (hq : Part Q) (href : Refines P Q) (hs : S⊆Q) :
    Span P (∑ q ∈ S,q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [span_zero]
  | insert a S ha ih =>
    have ham : a∈Q := hs (Finset.mem_insert_self _ _)
    have hs' : S⊆Q := fun b hb => hs (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha]
    apply span_sum_orth hp (href a ham) (ih hs')
    constructor
    · rw [left_mul_subset_sum hq hs' ham,if_neg ha]
    · rw [right_mul_subset_sum hq hs' ham,if_neg ha]

theorem span_refinement_mono {P Q : Finset R} (hp : Part P) (hq : Part Q)
    (href : Refines P Q) {x : R} (hx : Span Q x) : Span P x := by
  obtain ⟨S,hs,rfl⟩ := hx
  exact span_closed_subset_sum hp hq href hs

theorem refinement_transitive {P Q S : Finset R} (hp : Part P) (hq : Part Q)
    (hpq : Refines P Q) (hqs : Refines Q S) : Refines P S :=
  fun x hx => span_refinement_mono hp hq hpq (hqs x hx)

theorem noncommuting_no_common_refinement {P Q S : Finset R}
    (hp : Part P) (hpq : Refines P Q) (hps : Refines P S)
    {x y : R} (hx : x∈Q) (hy : y∈S) (hn : x*y≠y*x) : False :=
  hn (span_commute hp (hpq x hx) (hps y hy))

theorem subset_atom_projection {P S : Finset R} (hp : Part P) (hs : S⊆P)
    {p : R} (hm : p∈S) :
    (∑ q∈S,q)*p=p ∧ p*(∑ q∈S,q)=p := by
  rw [right_mul_subset_sum hp hs (hs hm),left_mul_subset_sum hp hs (hs hm),if_pos hm]
  exact ⟨rfl,rfl⟩

theorem orthogonal_to_sum_orthogonal_to_subatoms {P S : Finset R} (hp : Part P)
    (hs : S⊆P) (x : R) (hx : Orth x (∑ q∈S,q)) {p : R} (hm : p∈S) :
    Orth x p := by
  have h := subset_atom_projection hp hs hm
  constructor
  · calc
      x*p = x*((∑ q∈S,q)*p) := by rw [h.1]
      _ = (x*(∑ q∈S,q))*p := by rw [mul_assoc]
      _ = 0 := by rw [hx.1,zero_mul]
  · calc
      p*x = (p*(∑ q∈S,q))*x := by rw [h.2]
      _ = p*((∑ q∈S,q)*x) := by rw [mul_assoc]
      _ = 0 := by rw [hx.2,mul_zero]

end Partitions
end VocabularyStabilityCore

namespace VocabularyStabilityCore

section Palette

variable {R : Type*} [Ring R] [DecidableEq R]

def Legal (T : Set R) (P : Finset R) : Prop :=
  Part P ∧ ∀ p∈P, p∈T

def Participant (T : Set R) (p : R) : Prop :=
  ∃ P : Finset R, Legal T P ∧ p∈P

def Principal (T : Set R) (P : Finset R) : Prop :=
  Legal T P ∧ ∀ Q, Legal T Q → Refines P Q

theorem participant_span {T : Set R} {P : Finset R} (h : Principal T P)
    {x : R} (hx : Participant T x) : Span P x := by
  obtain ⟨Q,hQ,hx⟩ := hx
  exact h.2 Q hQ x hx

theorem all_participants_commute {T : Set R} {P : Finset R} (h : Principal T P)
    {x y : R} (hx : Participant T x) (hy : Participant T y) : x*y=y*x :=
  span_commute h.1.1 (participant_span h hx) (participant_span h hy)

theorem principal_from_span {T : Set R} {P : Finset R} (h : Legal T P)
    (hs : ∀x, Participant T x → Span P x) : Principal T P :=
  ⟨h,fun Q hQ x hx => hs x ⟨Q,hQ,hx⟩⟩

theorem stable_principal_iff {T U : Set R} (hTU : T⊆U) {P : Finset R}
    (h : Principal T P) :
    Principal U P ↔ ∀ x, Participant U x → Span P x := by
  constructor
  · intro hd x hx
    exact participant_span hd hx
  · intro hs
    exact principal_from_span ⟨h.1.1,fun p hp => hTU (h.1.2 p hp)⟩ hs

theorem replacement_disjoint {P Q S : Finset R} (hp : Part P) (hq : Part Q)
    {q : R} (hqm : q∈P) (hs : S⊆Q) (hss : (∑ x∈S,x)=q) :
    Disjoint (P.erase q) S := by
  apply Finset.disjoint_left.mpr
  intro x hx hxs
  have hxP := Finset.mem_of_mem_erase hx
  have hxne := Finset.ne_of_mem_erase hx
  have ho := hp.2.2 x hxP q hqm hxne
  rw [← hss] at ho
  have hh := (orthogonal_to_sum_orthogonal_to_subatoms hq hs x ho hxs).1
  rw [(hq.2.1 x (hs hxs)).2] at hh
  exact (hq.2.1 x (hs hxs)).1 hh

theorem replacement_is_partition {P Q S : Finset R} (hp : Part P) (hq : Part Q)
    {q : R} (hqm : q∈P) (hs : S⊆Q) (hss : (∑ x∈S,x)=q) :
    Part ((P.erase q) ∪ S) := by
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_union (replacement_disjoint hp hq hqm hs hss),hss,
      Finset.sum_erase_add _ _ hqm,hp.1]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hp.2.1 x (Finset.mem_of_mem_erase hx)
    · exact hq.2.1 x (hs hx)
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx|hx <;>
      rcases Finset.mem_union.mp hy with hy|hy
    · exact hp.2.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
    · have ho := hp.2.2 x (Finset.mem_of_mem_erase hx) q hqm (Finset.ne_of_mem_erase hx)
      rw [← hss] at ho
      exact orthogonal_to_sum_orthogonal_to_subatoms hq hs x ho hy
    · have ho := hp.2.2 y (Finset.mem_of_mem_erase hy) q hqm (Finset.ne_of_mem_erase hy)
      rw [← hss] at ho
      have h := orthogonal_to_sum_orthogonal_to_subatoms hq hs y ho hx
      exact ⟨h.2,h.1⟩
    · exact hq.2.2 x (hs hx) y (hs hy) hne

theorem replacement_retains_others {P S : Finset R} {x q : R}
    (hx : x∈P) (hne : x≠q) : x∈((P.erase q)∪S) :=
  Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hx⟩)

theorem all_missing_factors_replaced {U : Set R} {P Q : Finset R}
    (hp : Part P) (hq : Legal U Q)
    (hsp : ∀ p∈P, p∈U ∨ Span Q p)
    {x : R} (hx : x∈P) (hxu : x∈U) : Participant U x := by
  classical
  let bad (T : Finset R) := T.filter fun y => y∉U
  have helper (n : ℕ) : ∀ T : Finset R, Part T →
      (∀ p∈T, p∈U ∨ Span Q p) → x∈T → (bad T).card=n →
      Participant U x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T ht hs hxT hcard
      by_cases he : (bad T).Nonempty
      · obtain ⟨q,hqbad⟩ := he
        obtain ⟨hqm,hqn⟩ := Finset.mem_filter.mp hqbad
        obtain ⟨S,hS,hSum⟩ := (hs q hqm).resolve_left hqn
        let T' := (T.erase q) ∪ S
        have ht' : Part T' := replacement_is_partition ht hq.1 hqm hS hSum
        have hx' : x∈T' := replacement_retains_others hxT (fun e => hqn (e ▸ hxu))
        have hs' : ∀ p∈T',p∈U ∨ Span Q p := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp|hp
          · exact hs p (Finset.mem_of_mem_erase hp)
          · exact Or.inl (hq.2 p (hS hp))
        have heq : bad T' = (bad T).erase q := by
          ext p
          simp only [bad,T',Finset.mem_filter,Finset.mem_union,Finset.mem_erase]
          constructor
          · rintro ⟨(⟨hneq,hpm⟩|hpS),hpn⟩
            · exact ⟨hneq,hpm,hpn⟩
            · exact False.elim (hpn (hq.2 p (hS hpS)))
          · rintro ⟨hneq,hpm,hpn⟩
            exact ⟨Or.inl ⟨hneq,hpm⟩,hpn⟩
        have hlt : (bad T').card<n := by
          rw [heq,← hcard]
          exact Finset.card_erase_lt_of_mem hqbad
        exact ih _ hlt T' ht' hs' hx' rfl
      · have hu : ∀ p∈T,p∈U := by
          intro p hp
          by_contra! hpn
          exact he ⟨p,Finset.mem_filter.mpr ⟨hp,hpn⟩⟩
        exact ⟨T,⟨ht,hu⟩,hxT⟩
  exact helper _ P hp hsp hx rfl

theorem forced_completion_participants {T U V : Set R} {Q : Finset R}
    (hTU : T⊆U) (hQ : Principal U Q)
    (hV : ∀ p∈V, p∈T ∨ Span Q p) {x : R}
    (hx : Participant V x) : Span Q x := by
  obtain ⟨P,hP,hxm⟩ := hx
  obtain ht|hspan := hV x (hP.2 x hxm)
  · have hs : ∀ p∈P,p∈U ∨ Span Q p := by
      intro p hp
      exact (hV p (hP.2 p hp)).imp (fun hm => hTU hm) id
    exact participant_span hQ
      (all_missing_factors_replaced hP.1 hQ.1 hs hxm (hTU ht))
  · exact hspan

/-- The Boolean operations that are forced by actual common refinement. -/
inductive Generated (S : R → Prop) : R → Prop
  | base {x} : S x → Generated S x
  | zero : Generated S 0
  | one : Generated S 1
  | compl {x} : Generated S x → Generated S (1-x)
  | mul {x y} : Generated S x → Generated S y → Generated S (x*y)
  | orthSum {x y} : Generated S x → Generated S y → Orth x y → Generated S (x+y)

theorem generated_forced_span {P : Finset R} (hp : Part P) {S : R → Prop}
    (hs : ∀ x,S x → Span P x) {x : R} (hx : Generated S x) : Span P x := by
  induction hx with
  | base h => exact hs _ h
  | zero => exact span_zero _
  | one => exact span_one hp
  | compl h ih => exact span_complement hp ih
  | mul h k ih1 ih2 => exact span_mul hp ih1 ih2
  | orthSum h k orth ih1 ih2 => exact span_sum_orth hp ih1 ih2 orth

def Completion (T : Set R) : ℕ → Set R
  | 0 => T
  | n+1 => Completion T n ∪ {x | Generated (Participant (Completion T n)) x}

theorem completion_contains_original (T : Set R) (n : ℕ) : T⊆Completion T n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact ih.trans Set.subset_union_left

theorem completion_forced_by_any_principal {T U : Set R}
    (hTU : T⊆U) {Q : Finset R} (hQ : Principal U Q) (n : ℕ) :
    ∀ p∈Completion T n, p∈T ∨ Span Q p := by
  induction n with
  | zero =>
    intro p hp
    exact Or.inl hp
  | succ n ih =>
    intro p hp
    rcases hp with hp|hp
    · exact ih p hp
    · right
      exact generated_forced_span hQ.1.1
        (fun x hx => forced_completion_participants hTU hQ ih hx) hp

theorem crossing_at_any_completion_stage_impossible {T U : Set R}
    (hTU : T⊆U) {Q : Finset R} (hQ : Principal U Q) (n : ℕ) {x y : R}
    (hx : Participant (Completion T n) x) (hy : Participant (Completion T n) y)
    (hne : x*y≠y*x) : False := by
  have hinv := completion_forced_by_any_principal hTU hQ n
  exact hne (span_commute hQ.1.1
    (forced_completion_participants hTU hQ hinv hx)
    (forced_completion_participants hTU hQ hinv hy))

theorem any_completed_principal_refines_forced_atoms {T U : Set R}
    (hTU : T⊆U) {Q : Finset R} (hQ : Principal U Q) (n : ℕ) {P : Finset R}
    (hp : Legal (Completion T n) P) : Refines Q P := by
  have hinv := completion_forced_by_any_principal hTU hQ n
  intro x hx
  exact forced_completion_participants hTU hQ hinv ⟨P,hp,hx⟩

end Palette
end VocabularyStabilityCore

namespace VocabularyStabilityCore

section IdempotentAlgebra

variable {R : Type*} [Ring R]

theorem idem_complement {e : R} (he : Idem e) : Idem (1-e) := by
  unfold Idem at *
  calc
    (1-e)*(1-e) = 1-e-e+e*e := by noncomm_ring
    _ = 1-e := by rw [he]; abel

theorem idem_mul_complement_zero {e : R} (he : Idem e) :
    Orth e (1-e) := by
  unfold Idem at he
  constructor
  · rw [mul_sub,mul_one,he,sub_self]
  · rw [sub_mul,one_mul,he,sub_self]

theorem commute_complement {e f : R} (h : e*f=f*e) :
    e*(1-f)=(1-f)*e := by
  rw [mul_sub,sub_mul,mul_one,one_mul,h]

theorem idem_commuting_product {e f : R} (he : Idem e) (hf : Idem f)
    (h : e*f=f*e) : Idem (e*f) := by
  unfold Idem at *
  calc
    (e*f)*(e*f) = e*(f*e)*f := by simp [mul_assoc]
    _ = e*(e*f)*f := by rw [← h]
    _ = (e*e)*(f*f) := by simp [mul_assoc]
    _ = e*f := by rw [he,hf]

theorem ortho_commuting_products {e f : R} (he : Idem e) (hf : Idem f)
    (h : e*f=f*e) :
    Orth (f*e) ((1-f)*e) ∧ Orth (f*e) (f*(1-e)) ∧
      Orth (f*e) ((1-f)*(1-e)) := by
  unfold Idem at *
  have hec : e*(1-e)=0 := (idem_mul_complement_zero he).1
  have hec' : (1-e)*e=0 := (idem_mul_complement_zero he).2
  have hfc : f*(1-f)=0 := (idem_mul_complement_zero hf).1
  have hfc' : (1-f)*f=0 := (idem_mul_complement_zero hf).2
  have h1 := commute_complement h
  have h2 := commute_complement h.symm
  have h3 := commute_complement h1.symm
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · calc
      (f*e)*((1-f)*e) = f*(e*(1-f))*e := by simp [mul_assoc]
      _ = (f*(1-f))*(e*e) := by rw [h1]; simp [mul_assoc]
      _ = 0 := by rw [hfc,zero_mul]
  · calc
      ((1-f)*e)*(f*e) = (1-f)*(e*f)*e := by simp [mul_assoc]
      _ = ((1-f)*f)*(e*e) := by rw [h]; simp [mul_assoc]
      _ = 0 := by rw [hfc',zero_mul]
  · calc
      (f*e)*(f*(1-e)) = f*(e*f)*(1-e) := by simp [mul_assoc]
      _ = (f*f)*(e*(1-e)) := by rw [h]; simp [mul_assoc]
      _ = 0 := by rw [hec,mul_zero]
  · calc
      (f*(1-e))*(f*e) = f*((1-e)*f)*e := by simp [mul_assoc]
      _ = (f*f)*((1-e)*e) := by rw [← h2]; simp [mul_assoc]
      _ = 0 := by rw [hec',mul_zero]
  · calc
      (f*e)*((1-f)*(1-e)) = f*(e*(1-f))*(1-e) := by simp [mul_assoc]
      _ = (f*(1-f))*(e*(1-e)) := by rw [h1]; simp [mul_assoc]
      _ = 0 := by rw [hfc,zero_mul]
  · calc
      ((1-f)*(1-e))*(f*e) = (1-f)*((1-e)*f)*e := by simp [mul_assoc]
      _ = ((1-f)*f)*((1-e)*e) := by rw [← h2]; simp [mul_assoc]
      _ = 0 := by rw [hfc',zero_mul]

theorem four_projectors_sum (e f : R) :
    f*e+(1-f)*e+f*(1-e)+(1-f)*(1-e)=1 := by noncomm_ring

end IdempotentAlgebra

section Costs

variable {K V G : Type*} [Ring K] [AddCommGroup V] [Module K V]
  [AddCommGroup G]

abbrev Op := Module.End K V

def CostSplit (c : V→G) (e : Op (K:=K) (V:=V)) : Prop :=
  ∀ x, c x = c (e x)+c ((1-e) x)

theorem cost_complement (c : V→G) {e : Op (K:=K) (V:=V)}
    (h : CostSplit c e) : CostSplit c (1-e) := by
  intro x
  have hh : 1-(1-e)=e := by abel
  rw [hh,add_comm]
  exact h x

theorem cost_four_split (c : V→G) {e f : Op (K:=K) (V:=V)}
    (he : CostSplit c e) (hf : CostSplit c f) (x : V) :
    c x = c ((f*e) x)+c (((1-f)*e) x)+
      c ((f*(1-e)) x)+c (((1-f)*(1-e)) x) := by
  have h := he x
  rw [hf (e x),hf ((1-e) x)] at h
  change c x = c (f (e x))+c ((1-f) (e x))+
      (c (f ((1-e) x))+c ((1-f) ((1-e) x))) at h
  simpa only [Module.End.mul_apply,add_assoc] using h

theorem cost_product_split (c : V→G) (h0 : c 0=0)
    {e f : Op (K:=K) (V:=V)} (he : Idem e) (hf : Idem f)
    (hcomm : e*f=f*e) (hce : CostSplit c e) (hcf : CostSplit c f) :
    CostSplit c (f*e) := by
  intro x
  let g := f*e
  let a := (1-f)*e
  let b := f*(1-e)
  let d := (1-f)*(1-e)
  have hg : Idem g := idem_commuting_product hf he hcomm.symm
  have ho := ortho_commuting_products he hf hcomm
  have hg0 : g*(1-g)=0 := (idem_mul_complement_zero hg).1
  have ha : a*(1-g)=a := by
    have ha0 : a*g=0 := ho.1.2
    rw [mul_sub,mul_one,ha0,sub_zero]
  have hb : b*(1-g)=b := by
    have hb0 : b*g=0 := ho.2.1.2
    rw [mul_sub,mul_one,hb0,sub_zero]
  have hd : d*(1-g)=d := by
    have hd0 : d*g=0 := ho.2.2.2
    rw [mul_sub,mul_one,hd0,sub_zero]
  have hx := cost_four_split c hce hcf x
  change c x = c (g x)+c (a x)+c (b x)+c (d x) at hx
  have hy := cost_four_split c hce hcf ((1-g) x)
  change c ((1-g) x) = c (g ((1-g) x))+c (a ((1-g) x))+
    c (b ((1-g) x))+c (d ((1-g) x)) at hy
  simp only [← Module.End.mul_apply] at hy
  rw [hg0,ha,hb,hd,LinearMap.zero_apply,h0,zero_add] at hy
  rw [hx,hy]
  abel

theorem cost_zero_and_one (c : V→G) (h0 : c 0=0) :
    CostSplit c (0 : Op (K:=K) (V:=V)) ∧ CostSplit c (1 : Op (K:=K) (V:=V)) := by
  constructor <;> intro x <;> simp [h0]

/-- An orthogonal sum of compatible projectors is compatible as well. -/
theorem cost_orth_sum (c : V→G) (h0 : c 0=0)
    {e f : Op (K:=K) (V:=V)} (he : Idem e) (hf : Idem f)
    (ho : Orth e f) (hce : CostSplit c e) (hcf : CostSplit c f) :
    CostSplit c (e+f) := by
  have he' := idem_complement he
  have hf' := idem_complement hf
  have hc : (1-e)*(1-f)=(1-f)*(1-e) := by
    calc
      (1-e)*(1-f)=1-e-f+e*f := by noncomm_ring
      _ = 1-f-e+f*e := by rw [ho.1,ho.2]; abel
      _ = (1-f)*(1-e) := by noncomm_ring
  have hh := cost_product_split c h0 he' hf' hc
    (cost_complement c hce) (cost_complement c hcf)
  have hs : 1-(1-f)*(1-e)=e+f := by
    calc
      1-(1-f)*(1-e)= e+f-f*e := by noncomm_ring
      _=e+f := by rw [ho.2,sub_zero]
  have hcomp := cost_complement c hh
  rwa [hs] at hcomp

end Costs

section ActualEvidence

variable {K V E : Type*} [Ring K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

theorem paired_complement_intertwines (π : E→ₗ[K]V)
    (p : Module.End K E) (q : Module.End K V)
    (h : ∀ z, π (p z)=q (π z)) :
    ∀ z, π ((1-p) z)=(1-q) (π z) := by
  intro z
  change π (z-p z)=π z-q (π z)
  rw [map_sub,h]

theorem actual_evidence_binary_reconstruction (π : E→ₗ[K]V)
    (p : Module.End K E) (q : Module.End K V)
    (h : ∀ z, π (p z)=q (π z)) (x : V)
    (a b : E) (ha : p a=a) (hb : p b=0)
    (hax : π a=q x) (hbx : π b=(1-q) x) :
    ∃! z : E, p z=a ∧ (1-p) z=b ∧ π z=x := by
  refine ⟨a+b, ⟨?_,?_,?_⟩,?_⟩
  · rw [map_add,ha,hb,add_zero]
  · change a+b-p (a+b)=b
    rw [map_add,ha,hb,add_zero]
    abel
  · rw [map_add,hax,hbx]
    change q x+(x-q x)=x
    abel
  · rintro z ⟨hz,hz',_⟩
    change z-p z=b at hz'
    rw [hz] at hz'
    exact (sub_eq_iff_eq_add.mp hz').trans (add_comm _ _)

theorem actual_evidence_split_injective (p : Module.End K E) (z w : E)
    (h1 : p z=p w) (h2 : (1-p) z=(1-p) w) : z=w := by
  change z-p z=w-p w at h2
  rw [h1] at h2
  have h := congrArg (fun t => t+p w) h2
  simpa using h

/-- When both a structure map and its declared adjoint are preserved,
    the induced Gram operator is a genuine source-grade constraint. -/
theorem intertwined_grade_gram (π : E→ₗ[K]V) (σ : V→ₗ[K]E)
    (p : Module.End K E) (q : Module.End K V)
    (hp : ∀ z, π (p z)=q (π z)) (hs : ∀ x, p (σ x)=σ (q x))
    (x : V) : q (π (σ x))=π (σ (q x)) := by
  rw [← hp,hs]

end ActualEvidence

section StarCentral

variable {R : Type*} [Ring R] [StarRing R]

theorem selfadjoint_offdiagonal_zero (e x : R)
    (he : Idem e) (hes : star e=e)
    (hc : ∀ s : R, star s=s → e*s=s*e) : e*x*(1-e)=0 := by
  let a := e*x*(1-e)
  have hl : e*a=a := by
    change e*(e*x*(1-e))=e*x*(1-e)
    unfold Idem at he
    calc
      e*(e*x*(1-e)) = (e*e)*x*(1-e) := by simp [mul_assoc]
      _ = e*x*(1-e) := by rw [he]
  have hr : a*e=0 := by
    change (e*x*(1-e))*e=0
    rw [mul_assoc,(idem_mul_complement_zero he).2,mul_zero]
  have hsl : e*star a=0 := by
    calc
      e*star a = star e*star a := by rw [hes]
      _ = star (a*e) := (star_mul a e).symm
      _ = 0 := by rw [hr,star_zero]
  have hsr : star a*e=star a := by
    calc
      star a*e=star a*star e := by rw [hes]
      _=star (e*a) := (star_mul e a).symm
      _=star a := by rw [hl]
  have hh := hc (a+star a) (by rw [star_add,star_star,add_comm])
  rw [mul_add,add_mul,hl,hsl,hr,hsr,add_zero,zero_add] at hh
  change a=0
  calc
    a=e*a := hl.symm
    _=e*star a := by rw [← hh]
    _=0 := hsl

theorem selfadjoint_projection_central (e : R)
    (he : Idem e) (hes : star e=e)
    (hc : ∀ s : R, star s=s → e*s=s*e) :
    ∀ x : R,e*x=x*e := by
  intro x
  have h1 := selfadjoint_offdiagonal_zero e x he hes hc
  have h2 := selfadjoint_offdiagonal_zero (1-e) x (idem_complement he)
    (by rw [star_sub,star_one,hes])
    (fun s hs => by rw [sub_mul,mul_sub,one_mul,mul_one,hc s hs])
  have h2' : (1-e)*x*e=0 := by
    have hh : 1-(1-e)=e := by abel
    rwa [hh] at h2
  calc
    e*x=(e*x)*e+e*x*(1-e) := by noncomm_ring
    _=(e*x)*e := by rw [h1,add_zero]
    _=(e*x)*e+(1-e)*x*e := by rw [h2',add_zero]
    _=x*e := by noncomm_ring

end StarCentral

end VocabularyStabilityCore

namespace VocabularyStabilityCore

namespace DormantExample
open Matrix
abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ
def e1 : Mat := fun i j => if i.val=0 ∧ j.val=0 then 1 else 0
def e2 : Mat := fun i j => if i.val=1 ∧ j.val=1 then 1 else 0
def e3 : Mat := fun i j => if i.val=2 ∧ j.val=2 then 1 else 0
def r : Mat := fun i j => if i.val≠1 ∧ j.val≠1 then 1/2 else 0
def s : Mat := fun i j => if i.val≠1 ∧ j.val≠1 then (if i.val=j.val then 1/2 else -1/2) else 0

theorem fin21 : (2:Fin 3)≠1 := by decide
theorem fin20 : (2:Fin 3)≠0 := by decide
theorem fin12 : (1:Fin 3)≠2 := by decide
theorem fin02 : (0:Fin 3)≠2 := by decide

theorem dormant_r_idem : Idem r := by
  unfold Idem
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [r,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem dormant_s_idem : Idem s := by
  unfold Idem
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [s,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem middle_atom_idem : Idem e2 := by
  unfold Idem
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e2,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem first_atom_idem : Idem e1 := by
  unfold Idem
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e1,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem third_atom_idem : Idem e3 := by
  unfold Idem
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e3,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem old_atoms_orth : Orth e1 e3 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [e1,e3,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem dormant_pair_orth : Orth r s := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [r,s,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem middle_orth_r : Orth e2 r := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [e2,r,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem middle_orth_s : Orth e2 s := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [e2,s,Matrix.mul_apply,Fin.sum_univ_three,fin20,fin21,fin02,fin12]

theorem activated_partition_sum : r+s+e2=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [r,s,e2,Matrix.one_apply]

theorem original_atoms_sum : e1+e2+e3=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e1,e2,e3,Matrix.one_apply]

theorem activated_crossing : e1*r≠r*e1 := by
  intro h
  have he := congrArg (fun M : Mat => M 0 2) h
  change (e1*r) 0 2 = (r*e1) 0 2 at he
  norm_num [e1,r,Matrix.mul_apply,Fin.sum_univ_three,fin21,fin20,fin12,fin02] at he

theorem forced_middle_atom : 1-(e1+e3)=e2 := by
  rw [← original_atoms_sum]
  abel

end DormantExample

end VocabularyStabilityCore
