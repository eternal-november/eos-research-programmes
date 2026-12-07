import Mathlib

namespace NativeArithmetical

universe u v w

def Pixley {A : Type u} (p : A → A → A → A) : Prop :=
  (∀ a b, p a a b = b) ∧ (∀ a b, p a b b = a) ∧ (∀ a b, p a b a = a)

def Majority {A : Type u} (m : A → A → A → A) : Prop :=
  (∀ a b, m a a b = a) ∧ (∀ a b, m a b a = a) ∧ (∀ a b, m b a a = a)

def Maltsev {A : Type u} (p : A → A → A → A) : Prop :=
  (∀ a b, p a a b = b) ∧ (∀ a b, p a b b = a)

theorem pixley_maltsev {A : Type u} {p : A → A → A → A} (h : Pixley p) :
    Maltsev p := ⟨h.1, h.2.1⟩

theorem pixley_majority {A : Type u} {p : A → A → A → A} (h : Pixley p) :
    Majority (fun x y z => p x (p x y z) z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [h.1, h.2.1]
  · intro a b
    simp only [h.2.2]
  · intro a b
    simp only [h.2.1, h.1]

theorem maltsev_majority_pixley {A : Type u} {m q : A → A → A → A}
    (hm : Maltsev m) (hq : Majority q) :
    Pixley (fun x y z => m x (q x y z) z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [hq.1, hm.1]
  · intro a b
    simp only [hq.2.2, hm.2]
  · intro a b
    simp only [hq.2.1, hm.1]

def Rect {A : Type u} {B : Type v} (R : A → B → Prop) : Prop :=
  ∀ a a' b b', R a b → R a b' → R a' b → R a' b'

def Preserve₂ {A : Type u} {B : Type v} (R : A → B → Prop)
    (m : A → A → A → A) (n : B → B → B → B) : Prop :=
  ∀ a a' a'' b b' b'', R a b → R a' b' → R a'' b'' →
    R (m a a' a'') (n b b' b'')

theorem maltsev_rectangular {A : Type u} {B : Type v}
    {R : A → B → Prop} {m : A → A → A → A} {n : B → B → B → B}
    (hm : Maltsev m) (hn : Maltsev n) (hR : Preserve₂ R m n) :
    Rect R := by
  intro a a' b b' h₁ h₂ h₃
  have h := hR a' a a b b b' h₃ h₁ h₂
  simpa only [hm.2, hn.1] using h

theorem rectangular_rows {A : Type u} {B : Type v} {R : A → B → Prop}
    (hR : Rect R) {a a' : A} {b : B} (h : R a b) (h' : R a' b) :
    ∀ v, R a v ↔ R a' v := by
  intro v
  constructor
  · intro hv
    exact hR a a' b v h hv h'
  · intro hv
    exact hR a' a b v h' hv h

theorem rectangular_common_neighbor_iff {A : Type u} {B : Type v}
    {R : A → B → Prop} (hR : Rect R) (a a' : A)
    (ha : ∃ b, R a b) :
    (∃ b, R a b ∧ R a' b) ↔ ∀ b, R a b ↔ R a' b := by
  constructor
  · rintro ⟨b, hb, hb'⟩
    exact rectangular_rows hR hb hb'
  · intro h
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, hb, (h b).mp hb⟩

theorem reflexive_rect_equivalence {A : Type u} {R : A → A → Prop}
    (h : Rect R) (hr : Reflexive R) : Equivalence R := by
  refine ⟨hr, ?_, ?_⟩
  · intro a b hab
    exact h a b b a hab (hr a) (hr b)
  · intro a b c hab hbc
    exact h b a b c (hr b) hbc hab

def Comp {A : Type u} (r s : A → A → Prop) (x y : A) : Prop :=
  ∃ z, r x z ∧ s z y

theorem comp_rect_permute {A : Type u} {r s : A → A → Prop}
    (hr : Equivalence r) (hs : Equivalence s) (h : Rect (Comp r s)) :
    ∀ x y, Comp r s x y ↔ Comp s r x y := by
  have he : Equivalence (Comp r s) :=
    reflexive_rect_equivalence h (fun x => ⟨x, hr.refl x, hs.refl x⟩)
  intro x y
  constructor
  · intro hxy
    obtain ⟨z, hz, hz'⟩ := he.symm hxy
    exact ⟨z, hs.symm hz', hr.symm hz⟩
  · rintro ⟨z, hz, hz'⟩
    exact he.symm ⟨z, hr.symm hz', hs.symm hz⟩

theorem comp_rect_join {A : Type u} {r s : A → A → Prop}
    (hr : Equivalence r) (hs : Equivalence s) (h : Rect (Comp r s)) :
    Equivalence (Comp r s) ∧
      (∀ x y, r x y → Comp r s x y) ∧
      (∀ x y, s x y → Comp r s x y) ∧
      (∀ t : A → A → Prop, Equivalence t →
         (∀ x y, r x y → t x y) → (∀ x y, s x y → t x y) →
         ∀ x y, Comp r s x y → t x y) := by
  refine ⟨reflexive_rect_equivalence h (fun x => ⟨x,hr.refl x,hs.refl x⟩),
    ?_, ?_, ?_⟩
  · intro x y hxy
    exact ⟨y,hxy,hs.refl y⟩
  · intro x y hxy
    exact ⟨x,hr.refl x,hxy⟩
  · intro t ht hrt hst x y hxy
    obtain ⟨z,h₁,h₂⟩ := hxy
    exact ht.trans (hrt x z h₁) (hst z y h₂)

theorem maltsev_equiv_permute {A : Type u} {r s : A → A → Prop}
    {m : A → A → A → A} (hm : Maltsev m)
    (hr : Equivalence r) (hs : Equivalence s)
    (hrm : Preserve₂ r m m) (hsm : Preserve₂ s m m)
    {x y : A} (h : Comp r s x y) :
    Comp s r x y := by
  obtain ⟨z,h₁,h₂⟩ := h
  refine ⟨m x z y, ?_, ?_⟩
  · have h' := hsm x z z x z y (hs.refl x) (hs.refl z) h₂
    simpa only [hm.2] using h'
  · have h' := hrm x z y z z y h₁ (hr.refl z) (hr.refl y)
    simpa only [hm.1] using h'

def Closed₃ {I : Type u} {A : I → Type v} (R : Set (∀ i, A i))
    (m : ∀ i, A i → A i → A i → A i) : Prop :=
  ∀ a b c, a ∈ R → b ∈ R → c ∈ R → (fun i => m i (a i) (b i) (c i)) ∈ R

theorem majority_patch {I : Type u} {A : I → Type v} {R : Set (∀ i, A i)}
    {m : ∀ i, A i → A i → A i → A i}
    (hm : ∀ i, Majority (m i)) (hR : Closed₃ R m)
    {a b c t : ∀ i, A i} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (J : Set I) (h : ∀ i ∈ J,
      (a i = t i ∧ b i = t i) ∨ (a i = t i ∧ c i = t i) ∨
      (b i = t i ∧ c i = t i)) :
    ∃ z ∈ R, ∀ i ∈ J, z i = t i := by
  refine ⟨fun i => m i (a i) (b i) (c i), hR a b c ha hb hc, ?_⟩
  intro i hi
  rcases h i hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂,(hm i).1]
  · simp [h₁,h₂,(hm i).2.1]
  · simp [h₁,h₂,(hm i).2.2]

theorem majority_triple_local {A : Type u} {B : Type v} {C : Type w}
    {R : A → B → C → Prop} {m : A → A → A → A}
    {n : B → B → B → B} {q : C → C → C → C}
    (hm : Majority m) (hn : Majority n) (hq : Majority q)
    (hR : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃,
       R a₁ b₁ c₁ → R a₂ b₂ c₂ → R a₃ b₃ c₃ →
        R (m a₁ a₂ a₃) (n b₁ b₂ b₃) (q c₁ c₂ c₃))
    (a a' : A) (b b' : B) (c c' : C)
    (h₁ : R a b c') (h₂ : R a b' c) (h₃ : R a' b c) :
    R a b c := by
  have h := hR a a a' b b' b c' c c h₁ h₂ h₃
  simpa only [hm.1, hn.2.1, hq.2.2] using h

theorem majority_finite_local {I : Type u} {A : I → Type v}
    [DecidableEq I] {R : Set (∀ i, A i)}
    {m : ∀ i, A i → A i → A i → A i}
    (hm : ∀ i, Majority (m i)) (hR : Closed₃ R m)
    (hn : R.Nonempty) (t : ∀ i, A i) (S : Finset I)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, ∃ z ∈ R, z i = t i ∧ z j = t j) :
    ∃ z ∈ R, ∀ i ∈ S, z i = t i := by
  revert hpair
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro hpair
  by_cases hsmall : S.card ≤ 2
  · by_cases he : S = ∅
    · obtain ⟨z,hz⟩ := hn
      exact ⟨z,hz,by simp [he]⟩
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      by_cases hrest : S.erase i = ∅
      · obtain ⟨z,hz,hzi,_⟩ := hpair i hi i hi
        refine ⟨z,hz,?_⟩
        intro l hl
        have hli : l = i := by
          by_contra hne
          have : l ∈ S.erase i := Finset.mem_erase.mpr ⟨hne,hl⟩
          simp [hrest] at this
        subst l
        exact hzi
      · obtain ⟨j,hj'⟩ := Finset.nonempty_iff_ne_empty.mpr hrest
        have hj := (Finset.mem_erase.mp hj').2
        have hji := (Finset.mem_erase.mp hj').1
        obtain ⟨z,hz,hzi,hzj⟩ := hpair i hi j hj
        refine ⟨z,hz,?_⟩
        intro l hl
        by_cases hli : l = i
        · subst l
          exact hzi
        by_cases hlj : l = j
        · subst l
          exact hzj
        have hs : ({i,j,l} : Finset I) ⊆ S := by
          intro x hx
          simp at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard := Finset.card_le_card hs
        have hthree : ({i,j,l} : Finset I).card = 3 := by
          simp [Ne.symm hji, Ne.symm hli, Ne.symm hlj]
        omega
  · have hs : 2 < S.card := by omega
    obtain ⟨i,hi⟩ : ∃ i, i ∈ S := by
      exact Finset.card_pos.mp (by omega)
    have hs₁ : 1 < (S.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j,hj'⟩ : ∃ j, j ∈ S.erase i :=
      Finset.card_pos.mp (by omega)
    have hj := (Finset.mem_erase.mp hj').2
    have hji := (Finset.mem_erase.mp hj').1
    have hs₂ : 0 < ((S.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem hj']
      omega
    obtain ⟨l,hl'⟩ : ∃ l, l ∈ (S.erase i).erase j :=
      Finset.card_pos.mp hs₂
    have hlj := (Finset.mem_erase.mp hl').1
    have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl').2).1
    have hl := (Finset.mem_erase.mp (Finset.mem_erase.mp hl').2).2
    have get (a : I) (ha : a ∈ S) : ∃ z ∈ R, ∀ x ∈ S.erase a, z x = t x := by
      apply ih _ (Finset.erase_ssubset ha)
      intro x hx y hy
      exact hpair x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
    obtain ⟨a,ha,ha'⟩ := get i hi
    obtain ⟨b,hb,hb'⟩ := get j hj
    obtain ⟨c,hc,hc'⟩ := get l hl
    refine ⟨fun x => m x (a x) (b x) (c x), hR a b c ha hb hc, ?_⟩
    intro x hx
    by_cases hxi : x = i
    · subst x
      simp [hb' i (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩),
        hc' i (Finset.mem_erase.mpr ⟨Ne.symm hli,hi⟩),(hm i).2.2]
    · by_cases hxj : x = j
      · subst x
        simp [ha' j (Finset.mem_erase.mpr ⟨hji,hj⟩),
          hc' j (Finset.mem_erase.mpr ⟨Ne.symm hlj,hj⟩),(hm j).2.1]
      · simp [ha' x (Finset.mem_erase.mpr ⟨hxi,hx⟩),
          hb' x (Finset.mem_erase.mpr ⟨hxj,hx⟩),(hm x).1]

theorem majority_all_local {I : Type u} {A : I → Type v}
    [Fintype I] [DecidableEq I] {R : Set (∀ i, A i)}
    {m : ∀ i, A i → A i → A i → A i}
    (hm : ∀ i, Majority (m i)) (hR : Closed₃ R m)
    (hn : R.Nonempty) (t : ∀ i, A i)
    (hpair : ∀ i j, ∃ z ∈ R, z i = t i ∧ z j = t j) :
    t ∈ R := by
  obtain ⟨z,hz,hzt⟩ := majority_finite_local hm hR hn t Finset.univ
    (fun i _ j _ => hpair i j)
  have he : z = t := funext (fun i => hzt i (Finset.mem_univ i))
  rwa [he] at hz

theorem pixley_indicator_blocks {A : Type u} {B : Type v} {C : Type w}
    {Q : A → B → C → Prop} (a₀ a₁ : A) (b₀ b₁ : B) (c₀ c₁ : C)
    (h₁ : Q a₀ b₁ c₁) (h₂ : Q a₀ b₀ c₀) (h₃ : Q a₁ b₀ c₁)
    (hr : Rect (fun a b => ∃ c, Q a b c))
    (ht : ∀ a b c, (∃ c', Q a b c') → (∃ b', Q a b' c) →
      (∃ a', Q a' b c) → Q a b c) :
    Q a₁ b₁ c₁ := by
  apply ht
  · exact hr a₀ a₁ b₀ b₁ ⟨c₀,h₂⟩ ⟨c₁,h₁⟩ ⟨c₁,h₃⟩
  · exact ⟨b₀,h₃⟩
  · exact ⟨a₀,h₁⟩

theorem near_unanimity_projection_witness {I : Type u} {J : Type v}
    [DecidableEq J] [Fintype J] (bad : I → J) (S : Finset I)
    (hc : S.card < Fintype.card J) :
    ∃ j : J, ∀ i ∈ S, j ≠ bad i := by
  classical
  have H := Finset.card_image_le (s := S) (f := bad)
  have hne : S.image bad ≠ Finset.univ := by
    intro h
    rw [h,Finset.card_univ] at H
    omega
  obtain ⟨j,hj⟩ : ∃ j, j ∉ S.image bad := by
    by_contra hn
    push_neg at hn
    exact hne (Finset.eq_univ_of_forall hn)
  refine ⟨j,?_⟩
  intro i hi h
  exact hj (Finset.mem_image.mpr ⟨i,hi,h.symm⟩)

theorem relational_crt_local {I : Type u} {W : Type v}
    [Fintype I] [DecidableEq I] (r : I → W → W → Prop)
    (he : ∀ i, Equivalence (r i))
    (m : W → W → W → W) (hm : Majority m)
    (hpres : ∀ i, Preserve₂ (r i) m m)
    (x : I → W) (hW : Nonempty W)
    (hpair : ∀ i j, Comp (r i) (r j) (x i) (x j)) :
    ∃ z, ∀ i, r i (x i) z := by
  let R : Set (I → W) := {y | ∃ z, ∀ i, r i (y i) z}
  have hR : Closed₃ R (fun _ => m) := by
    intro a b c ha hb hc
    obtain ⟨z₁,h₁⟩ := ha
    obtain ⟨z₂,h₂⟩ := hb
    obtain ⟨z₃,h₃⟩ := hc
    exact ⟨m z₁ z₂ z₃,fun i => hpres i _ _ _ _ _ _ (h₁ i) (h₂ i) (h₃ i)⟩
  have hn : R.Nonempty := by
    obtain ⟨z⟩ := hW
    exact ⟨fun _ => z,z,fun i => (he i).refl z⟩
  have hp : ∀ i j, ∃ y ∈ R, y i = x i ∧ y j = x j := by
    intro i j
    obtain ⟨z,hi,hj⟩ := hpair i j
    let y : I → W := fun l => if l = i ∨ l = j then x l else z
    refine ⟨y,⟨z,?_⟩, ?_, ?_⟩
    · intro l
      by_cases h : l = i ∨ l = j
      · rcases h with hli | hlj
        · subst l
          simpa [y] using hi
        · subst l
          simpa [y] using (he j).symm hj
      · simpa [y,h] using (he l).refl z
    · simp [y]
    · simp [y]
  exact majority_all_local (fun _ => hm) hR hn x hp

-- A native edge cut forces actual cross-record witnesses.
theorem exact_cut_necessary {I : Type u} {W : Type v}
    (edge : I → I → Prop) (r : I → W → W → Prop)
    (s : I → I → W → W → Prop)
    (hr : ∀ i, Equivalence (r i))
    (hs : ∀ i j, Equivalence (s i j))
    (hex : ∀ x : I → W, (∀ i j, edge i j → s i j (x i) (x j)) →
      ∃ z, ∀ i, r i (x i) z)
    (A : Set I) (i j : I) (hi : i ∈ A) (hj : j ∉ A)
    (x y : W) (hcut : ∀ a b, edge a b →
      (a ∈ A ∧ b ∉ A ∨ a ∉ A ∧ b ∈ A) → s a b x y) :
    Comp (r i) (r j) x y := by
  classical
  let v : I → W := fun a => if a ∈ A then x else y
  have hv : ∀ a b, edge a b → s a b (v a) (v b) := by
    intro a b hab
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ A
      · simpa [v,ha,hb] using (hs a b).refl x
      · simpa [v,ha,hb] using hcut a b hab (Or.inl ⟨ha,hb⟩)
    · by_cases hb : b ∈ A
      · simpa [v,ha,hb] using (hs a b).symm (hcut a b hab (Or.inr ⟨ha,hb⟩))
      · simpa [v,ha,hb] using (hs a b).refl y
  obtain ⟨z,hz⟩ := hex v hv
  have hzi : r i x z := by simpa [v,hi] using hz i
  have hzj : r j y z := by simpa [v,hj] using hz j
  exact ⟨z,hzi,(hr j).symm hzj⟩

inductive Reach {I : Type u} (E : I → I → Prop) : I → I → Prop where
  | refl (x) : Reach E x x
  | step {x y z} : Reach E x y → E y z → Reach E x z

theorem reach_trans {I : Type u} {E : I → I → Prop} {x y z : I}
    (h₁ : Reach E x y) (h₂ : Reach E y z) : Reach E x z := by
  induction h₂ with
  | refl => exact h₁
  | step _ h ih => exact Reach.step ih h

theorem reach_mono {I : Type u} {E F : I → I → Prop}
    (h : ∀ x y, E x y → F x y) {x y : I} (p : Reach E x y) :
    Reach F x y := by
  induction p with
  | refl => exact Reach.refl _
  | step _ he ih => exact Reach.step ih (h _ _ he)

theorem reach_cut {I : Type u} {E : I → I → Prop} {i j : I} :
    Reach E i j ↔ (∀ A : Set I, i ∈ A → j ∉ A →
      ∃ a ∈ A, ∃ b ∉ A, E a b) := by
  constructor
  · intro h A hi hj
    induction h with
    | refl => exact False.elim (hj hi)
    | @step y z p e ih =>
      by_cases hy : y ∈ A
      · exact ⟨y,hy,z,hj,e⟩
      · exact ih hy
  · intro h
    by_contra hn
    let A : Set I := {x | Reach E i x}
    obtain ⟨a,ha,b,hb,hab⟩ := h A (Reach.refl i) hn
    exact hb (Reach.step ha hab)

theorem reach_value {I : Type u} {A : Type v} {E : I → I → Prop}
    (v : I → A) (h : ∀ x y, E x y → v x = v y)
    {i j : I} (p : Reach E i j) : v i = v j := by
  induction p with
  | refl => rfl
  | step _ e ih => exact ih.trans (h _ _ e)

def LabelEq {L : Type u} {W : Type v} {A : L → Type w}
    (v : ∀ l, W → A l) (S : Set L) (x y : W) : Prop :=
  ∀ l ∈ S, v l x = v l y

theorem labelEq_equivalence {L : Type u} {W : Type v} {A : L → Type w}
    (v : ∀ l, W → A l) (S : Set L) : Equivalence (LabelEq v S) := by
  refine ⟨?_,?_,?_⟩
  · intro x l hl
    rfl
  · intro x y h l hl
    exact (h l hl).symm
  · intro x y z h₁ h₂ l hl
    exact (h₁ l hl).trans (h₂ l hl)

theorem labelEq_union {L : Type u} {W : Type v} {A : L → Type w}
    (v : ∀ l, W → A l) (S T : Set L) (x y : W) :
    LabelEq v (S ∪ T) x y ↔ LabelEq v S x y ∧ LabelEq v T x y := by
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl),fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h₁,h₂⟩ l (hl|hl)
    · exact h₁ l hl
    · exact h₂ l hl

theorem labelEq_mono {L : Type u} {W : Type v} {A : L → Type w}
    (v : ∀ l, W → A l) {S T : Set L} (h : S ⊆ T) {x y : W}
    (hxy : LabelEq v T x y) : LabelEq v S x y :=
  fun l hl => hxy l (h hl)

theorem label_connectivity_pair {I : Type u} {L : Type v} {W : Type w}
    {A : L → Type*} (v : ∀ l, W → A l) (C : I → Set L)
    (E : L → I → I → Prop) (x : I → W)
    (hm : ∀ l i j, E l i j → v l (x i) = v l (x j))
    (hc : ∀ l i j, l ∈ C i → l ∈ C j → Reach (E l) i j) :
    ∀ i j, LabelEq v (C i ∩ C j) (x i) (x j) := by
  intro i j l hl
  exact reach_value (fun a => v l (x a)) (hm l) (hc l i j hl.1 hl.2)

theorem label_connected_actual {I : Type u} {L : Type v} {W : Type w}
    {A : L → Type*} (v : ∀ l, W → A l) (C : I → Set L)
    (E : L → I → I → Prop) (x : I → W)
    (hm : ∀ l i j, E l i j → v l (x i) = v l (x j))
    (hc : ∀ l i j, l ∈ C i → l ∈ C j → Reach (E l) i j)
    (hcrt : (∀ i j, LabelEq v (C i ∩ C j) (x i) (x j)) →
       ∃ z, ∀ i, LabelEq v (C i) (x i) z) :
    ∃ z, ∀ i, LabelEq v (C i) (x i) z :=
  hcrt (label_connectivity_pair v C E x hm hc)

theorem label_cut_obstruction {I : Type u} {L : Type v} {W : Type w}
    {A : L → Type*} (v : ∀ l, W → A l) (C : I → Set L)
    (E : L → I → I → Prop) (D : Set I) (i j : I) (l : L)
    (hlᵢ : l ∈ C i) (hlⱼ : l ∈ C j) (hi : i ∈ D) (hj : j ∉ D)
    (x y : W) (hneq : v l x ≠ v l y)
    (hc : ∀ k a b, E k a b →
      (a ∈ D ∧ b ∉ D ∨ a ∉ D ∧ b ∈ D) → v k x = v k y) :
    ∃ q : I → W, (∀ k a b,E k a b → v k (q a) = v k (q b)) ∧
      ¬ (∃ z, ∀ i, LabelEq v (C i) (q i) z) := by
  classical
  let q : I → W := fun a => if a ∈ D then x else y
  refine ⟨q,?_,?_⟩
  · intro k a b he
    by_cases ha : a ∈ D
    · by_cases hb : b ∈ D
      · simp [q,ha,hb]
      · simpa [q,ha,hb] using hc k a b he (Or.inl ⟨ha,hb⟩)
    · by_cases hb : b ∈ D
      · simpa [q,ha,hb] using (hc k a b he (Or.inr ⟨ha,hb⟩)).symm
      · simp [q,ha,hb]
  · rintro ⟨z,hz⟩
    have h₁ := hz i l hlᵢ
    have h₂ := hz j l hlⱼ
    simp [q,hi] at h₁
    simp [q,hj] at h₂
    exact hneq (h₁.trans h₂.symm)

-- Label-order and bridge forcing, at abstract monotone retained-record grade.
def UpClosed {E : Type u} {L : Type v} [Preorder L]
    (U : E → Set L) : Prop :=
  ∀ e l m, l ∈ U e → l ≤ m → m ∈ U e

def Below {E : Type u} {L : Type v} (U V : E → Set L) : Prop :=
  ∀ e, U e ⊆ V e

def Drop {E : Type u} {L : Type v} [DecidableEq E] [Preorder L]
    (U : E → Set L) (e : E) (l : L) : E → Set L :=
  fun f => if f = e then {m | m ∈ U f ∧ ¬m ≤ l} else U f

theorem drop_below {E : Type u} {L : Type v} [DecidableEq E] [Preorder L]
    (U : E → Set L) (e : E) (l : L) :
    Below (Drop U e l) U := by
  intro f m hm
  by_cases h : f = e
  · subst f
    simp [Drop] at hm
    exact hm.1
  · simpa [Drop,h] using hm

theorem drop_omits {E : Type u} {L : Type v} [DecidableEq E] [Preorder L]
    (U : E → Set L) (e : E) (l : L) : l ∉ Drop U e l e := by
  simp [Drop]

theorem drop_upClosed {E : Type u} {L : Type v} [DecidableEq E] [Preorder L]
    {U : E → Set L} (hU : UpClosed U) (e : E) (l : L) :
    UpClosed (Drop U e l) := by
  intro f a b ha hab
  by_cases h : f = e
  · subst f
    simp [Drop] at ha ⊢
    exact ⟨hU e a b ha.1 hab,fun hbl => ha.2 (le_trans hab hbl)⟩
  · simp [Drop,h] at ha ⊢
    exact hU f a b ha hab

theorem drop_greatest_omitting {E : Type u} {L : Type v} [DecidableEq E] [Preorder L]
    {U V : E → Set L} (hVU : Below V U) (hV : UpClosed V)
    (e : E) (l : L) (h : l ∉ V e) :
    Below V (Drop U e l) := by
  intro f a ha
  by_cases hf : f = e
  · subst f
    simp [Drop]
    exact ⟨hVU e ha,fun hal => h (hV e a l ha hal)⟩
  · simpa [Drop,hf] using hVU f ha

theorem omitting_feasible_iff {E : Type u} {L : Type v}
    [DecidableEq E] [Preorder L] (F : (E → Set L) → Prop)
    (hmono : ∀ U V, Below U V → F U → F V)
    (U : E → Set L) (hU : UpClosed U) (e : E) (l : L) :
    (∃ V, UpClosed V ∧ Below V U ∧ F V ∧ l ∉ V e) ↔ F (Drop U e l) := by
  constructor
  · rintro ⟨V,hv,hvu,hfv,hn⟩
    exact hmono _ _ (drop_greatest_omitting hvu hv e l hn) hfv
  · intro h
    exact ⟨Drop U e l,drop_upClosed hU e l,drop_below U e l,h,drop_omits U e l⟩

theorem mandatory_iff_not_drop {E : Type u} {L : Type v}
    [DecidableEq E] [Preorder L] (F : (E → Set L) → Prop)
    (hmono : ∀ U V, Below U V → F U → F V)
    (U : E → Set L) (hU : UpClosed U) (e : E) (l : L) :
    (∀ V, UpClosed V → Below V U → F V → l ∈ V e) ↔ ¬F (Drop U e l) := by
  constructor
  · intro h hdrop
    exact drop_omits U e l
      (h _ (drop_upClosed hU e l) (drop_below U e l) hdrop)
  · intro h V hv hvu hfv
    by_contra hn
    exact h ((omitting_feasible_iff F hmono U hU e l).mp ⟨V,hv,hvu,hfv,hn⟩)

theorem mandatory_forced_upward {E : Type u} {L : Type v} [Preorder L]
    (F : (E → Set L) → Prop) (U : E → Set L)
    {e : E} {l m : L} (hlm : l ≤ m)
    (h : ∀ V, UpClosed V → Below V U → F V → l ∈ V e) :
    ∀ V, UpClosed V → Below V U → F V → m ∈ V e := by
  intro V hu hv hf
  exact hu e l m (h V hu hv hf) hlm

def Mandatory {E : Type u} {L : Type v} [Preorder L]
    (F : (E → Set L) → Prop) (U : E → Set L) : E → Set L :=
  fun e => {l | ∀ V, UpClosed V → Below V U → F V → l ∈ V e}

theorem mandatory_below {E : Type u} {L : Type v} [Preorder L]
    (F : (E → Set L) → Prop) (U : E → Set L)
    (hU : UpClosed U) (hf : F U) :
    Below (Mandatory F U) U := by
  intro e l h
  exact h U hU (fun _ => Set.Subset.rfl) hf

theorem mandatory_upClosed {E : Type u} {L : Type v} [Preorder L]
    (F : (E → Set L) → Prop) (U : E → Set L) :
    UpClosed (Mandatory F U) := by
  intro e l m hl hlm
  exact mandatory_forced_upward F U hlm hl

theorem least_family_iff_mandatory {E : Type u} {L : Type v} [Preorder L]
    (F : (E → Set L) → Prop) (U : E → Set L)
    (hU : UpClosed U) (hf : F U) :
    (∃ V, UpClosed V ∧ Below V U ∧ F V ∧
      ∀ W, UpClosed W → Below W U → F W → Below V W) ↔
       F (Mandatory F U) := by
  constructor
  · rintro ⟨V,hv,hvu,hfv,hmin⟩
    have he : Mandatory F U = V := by
      funext e
      ext l
      constructor
      · intro h
        exact h V hv hvu hfv
      · intro h
        exact fun W hw hwu hfw => hmin W hw hwu hfw e h
    rwa [he]
  · intro h
    exact ⟨Mandatory F U,mandatory_upClosed F U,
      mandatory_below F U hU hf,h,fun W hw hwu hfw e l hl => hl W hw hwu hfw⟩

theorem minimal_family_drop_iff {E : Type u} {L : Type v}
    [DecidableEq E] [Preorder L] (F : (E → Set L) → Prop)
    (hmono : ∀ U V, Below U V → F U → F V)
    (U : E → Set L) (hU : UpClosed U) :
    (∀ V, UpClosed V → Below V U → F V → V = U) ↔
       (∀ e l, l ∈ U e → ¬ F (Drop U e l)) := by
  constructor
  · intro h e l hl hd
    have he := h _ (drop_upClosed hU e l) (drop_below U e l) hd
    apply drop_omits U e l
    rw [he]
    exact hl
  · intro h V hv hvu hfv
    funext e
    ext l
    constructor
    · exact fun hl => hvu e hl
    · intro hl
      by_contra hn
      exact h e l hl (hmono _ _ (drop_greatest_omitting hvu hv e l hn) hfv)

-- Pairwise threshold equality and finite max aggregation.
theorem same_thresholds_eq {L : Type u} [LinearOrder L] {x y : L}
    (h : ∀ t, x ≤ t ↔ y ≤ t) : x = y :=
  le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

theorem finite_max_lower {J : Type u} [Fintype J] [Nonempty J]
    [DecidableEq J] {L : Type v} [LinearOrder L]
    (a : J → L) (r : L) (h : ∀ t, r ≤ t ↔ ∀ j, a j ≤ t) :
    r = Finset.univ.sup' Finset.univ_nonempty a := by
  apply same_thresholds_eq
  intro t
  simpa only [Finset.sup'_le_iff,Finset.mem_univ,true_implies] using h t

theorem threshold_attained {W : Type u} {L : Type v} [Preorder L]
    (c : W → L) (P : W → Prop) (r : L)
    (ha : ∃ x, P x ∧ c x = r) (hmin : ∀ x, P x → r ≤ c x) (t : L) :
    r ≤ t ↔ ∃ x, P x ∧ c x ≤ t := by
  constructor
  · intro h
    obtain ⟨x,hx,hc⟩ := ha
    exact ⟨x,hx,hc ▸ h⟩
  · rintro ⟨x,hx,hc⟩
    exact le_trans (hmin x hx) hc

theorem threshold_joint_max {W : Type u} {J : Type v} [Fintype J] [Nonempty J]
    [DecidableEq J] {L : Type w} [LinearOrder L]
    (c : W → L) (P : W → Prop) (Q : J → W → Prop) (r : L) (a : J → L)
    (hr : ∃ x, P x ∧ c x = r)
    (hmin : ∀ x, P x → r ≤ c x)
    (ha : ∀ j, ∃ x, Q j x ∧ c x = a j)
    (ham : ∀ j x, Q j x → a j ≤ c x)
    (hlocal : ∀ t, (∃ x, P x ∧ c x ≤ t) ↔ ∀ j, ∃ x, Q j x ∧ c x ≤ t) :
    r = Finset.univ.sup' Finset.univ_nonempty a := by
  apply finite_max_lower a r
  intro t
  rw [threshold_attained c P r hr hmin t, hlocal t]
  exact forall_congr' fun j => (threshold_attained c (Q j) (a j) (ha j) (ham j) t).symm

theorem threshold_fibre_exact {W : Type u} {B : Type v} {L : Type w}
    [PartialOrder L] (q : W → B) (c : W → L)
    (r : B → L) (_hmin : ∀ x, r (q x) ≤ c x)
    (ha : ∀ x, ∃ y, q y = q x ∧ c y = r (q x)) :
    (∀ x, r (q x) = c x) ↔ ∀ x y, q x = q y → c x = c y := by
  constructor
  · intro h x y hxy
    rw [← h x,← h y,hxy]
  · intro h x
    obtain ⟨y,hy,hcy⟩ := ha x
    exact hcy.symm.trans (h y x hy)

theorem restricted_comp_mono {W : Type u} (r s : W → W → Prop)
    {P Q : Set W} (h : P ⊆ Q) (x y : W) :
    (∃ z ∈ P,r x z ∧ s z y) → ∃ z ∈ Q,r x z ∧ s z y := by
  rintro ⟨z,hz,h₁,h₂⟩
  exact ⟨z,h hz,h₁,h₂⟩

-- Examples: logical disjunction and local-but-not-joint Boolean parity.
def DisjEq (x y z : Bool) : Prop := x = z ∨ y = z

theorem disjEq_pair_full₁ (x y : Bool) : ∃ z, DisjEq x y z :=
  ⟨x,Or.inl rfl⟩
theorem disjEq_pair_full₂ (x z : Bool) : ∃ y, DisjEq x y z :=
  ⟨z,Or.inr rfl⟩
theorem disjEq_pair_full₃ (y z : Bool) : ∃ x, DisjEq x y z :=
  ⟨z,Or.inl rfl⟩
theorem disjEq_not_triple : ¬DisjEq false false true := by simp [DisjEq]

def Par (x y z : Bool) : Prop := xor x y = z

theorem parity_pair_full₁ (x y : Bool) : ∃ z, Par x y z :=
  ⟨xor x y,rfl⟩
theorem parity_pair_full₂ (x z : Bool) : ∃ y, Par x y z := by
  cases x <;> cases z <;> simp [Par] 
theorem parity_pair_full₃ (y z : Bool) : ∃ x, Par x y z := by
  cases y <;> cases z <;> simp [Par]
theorem parity_not_pair_local :
    (∃ z, Par false false z) ∧ (∃ y, Par false y true) ∧
    (∃ x, Par x false true) ∧ ¬Par false false true := by
  exact ⟨parity_pair_full₁ false false,parity_pair_full₂ false true,
    parity_pair_full₃ false true,by simp [Par]⟩

theorem bool_le_not_rect : ¬Rect (fun x y : Bool => x ≤ y) := by
  intro h
  have h' : true ≤ false := h false true true false (by decide) (by decide) (by decide)
  exact (by decide : ¬true ≤ false) h'

def Disc {A : Type u} [DecidableEq A] (x y z : A) : A :=
  if x = y then z else x

theorem discriminator_pixley {A : Type u} [DecidableEq A] : Pixley (Disc (A := A)) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    simp [Disc]
  · intro a b
    by_cases h : a = b <;> simp [Disc,h]
  · intro a b
    by_cases h : a = b <;> simp [Disc,h]

theorem discriminator_commutes {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (x y z : A) :
    f (Disc x y z) = Disc (f x) (f y) (f z) := by
  by_cases h : x = y
  · subst y
    simp [Disc]
  · have h' : f x ≠ f y := fun e => h (hf e)
    simp [Disc,h,h']

theorem discriminator_label_preserve {L : Type u} {A : L → Type v}
    [∀ l, DecidableEq (A l)] (S : Set L) (x y z x' y' z' : ∀ l, A l)
    (hx : ∀ l ∈ S, x l = x' l)
    (hy : ∀ l ∈ S, y l = y' l)
    (hz : ∀ l ∈ S, z l = z' l) :
    ∀ l ∈ S, Disc (x l) (y l) (z l) = Disc (x' l) (y' l) (z' l) := by
  intro l hl
  rw [hx l hl,hy l hl,hz l hl]


section Bridges

variable {I : Type u} {E : Type v} {L : Type w}
variable (src dst : E → I)

def Adj (U : E → Set L) (l : L) (i j : I) : Prop :=
  ∃ e, l ∈ U e ∧
    ((src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))

def AdjWithout (U : E → Set L) (l : L) (e₀ : E) (i j : I) : Prop :=
  ∃ e, l ∈ U e ∧ e ≠ e₀ ∧
    ((src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i))

def Connected (C : L → Set I) (U : E → Set L) : Prop :=
  ∀ l i j, i ∈ C l → j ∈ C l → Reach (Adj src dst U l) i j

def Bridge (C : L → Set I) (U : E → Set L) (e : E) (l : L) : Prop :=
  ¬ ∀ i j, i ∈ C l → j ∈ C l → Reach (AdjWithout src dst U l e) i j

theorem connected_mono (C : L → Set I) {U V : E → Set L}
    (h : Below U V) (hu : Connected src dst C U) :
    Connected src dst C V := by
  intro l i j hi hj
  apply reach_mono _ (hu l i j hi hj)
  intro a b h'
  obtain ⟨e,he,hends⟩ := h'
  exact ⟨e,h e he,hends⟩

theorem drop_adj_affected [DecidableEq E] [Preorder L]
    (U : E → Set L) (e : E) {l m : L} (hm : m ≤ l) (a b : I) :
    Adj src dst (Drop U e l) m a b ↔ AdjWithout src dst U m e a b := by
  constructor
  · rintro ⟨f,hf,hends⟩
    have hne : f ≠ e := by
      intro h
      subst f
      simp [Drop,hm] at hf
    exact ⟨f,by simpa [Drop,hne] using hf,hne,hends⟩
  · rintro ⟨f,hf,hne,hends⟩
    exact ⟨f,by simpa [Drop,hne] using hf,hends⟩

theorem drop_adj_unaffected [DecidableEq E] [Preorder L]
    (U : E → Set L) (e : E) {l m : L} (hm : ¬m ≤ l) (a b : I) :
    Adj src dst (Drop U e l) m a b ↔ Adj src dst U m a b := by
  constructor
  · rintro ⟨f,hf,hends⟩
    exact ⟨f,drop_below U e l f hf,hends⟩
  · rintro ⟨f,hf,hends⟩
    refine ⟨f,?_,hends⟩
    by_cases hne : f = e
    · subst f
      simp [Drop,hm,hf]
    · simpa [Drop,hne] using hf

theorem connected_drop_iff [DecidableEq E] [Preorder L]
    (C : L → Set I) (U : E → Set L) (e : E) (l : L)
    (hu : Connected src dst C U) :
    Connected src dst C (Drop U e l) ↔
      ∀ m, m ≤ l → ¬ Bridge src dst C U e m := by
  classical
  constructor
  · intro h m hm hb
    apply hb
    intro i j hi hj
    exact reach_mono (fun a b => (drop_adj_affected src dst U e hm a b).mp)
      (h m i j hi hj)
  · intro h m i j hi hj
    by_cases hm : m ≤ l
    · have hw : ∀ i j, i ∈ C m → j ∈ C m →
          Reach (AdjWithout src dst U m e) i j := by
        by_contra hn
        exact h m hm hn
      exact reach_mono (fun a b => (drop_adj_affected src dst U e hm a b).mpr)
        (hw i j hi hj)
    · exact reach_mono (fun a b => (drop_adj_unaffected src dst U e hm a b).mpr)
        (hu m i j hi hj)

theorem mandatory_bridge_iff [DecidableEq E] [Preorder L]
    (C : L → Set I) (U : E → Set L) (e : E) (l : L)
    (hU : UpClosed U) (hu : Connected src dst C U) :
    (∀ V, UpClosed V → Below V U → Connected src dst C V → l ∈ V e) ↔
      ∃ m, m ≤ l ∧ Bridge src dst C U e m := by
  classical
  rw [mandatory_iff_not_drop (Connected src dst C)
    (fun U V h huv => connected_mono src dst C h huv) U hU e l]
  rw [connected_drop_iff src dst C U e l hu]
  push_neg
  rfl

theorem minimal_bridge_iff [DecidableEq E] [Preorder L]
    (C : L → Set I) (U : E → Set L) (hU : UpClosed U)
    (hu : Connected src dst C U) :
    (∀ V, UpClosed V → Below V U → Connected src dst C V → V = U) ↔
      ∀ e l, l ∈ U e → ∃ m, m ≤ l ∧ Bridge src dst C U e m := by
  classical
  rw [minimal_family_drop_iff (Connected src dst C)
    (fun U V h huv => connected_mono src dst C h huv) U hU]
  constructor
  · intro h e l hl
    have h' := h e l hl
    rw [connected_drop_iff src dst C U e l hu] at h'
    push_neg at h'
    exact h'
  · intro h e l hl
    rw [connected_drop_iff src dst C U e l hu]
    rintro h'
    obtain ⟨m,hm,hb⟩ := h e l hl
    exact h' m hm hb

end Bridges

end NativeArithmetical
