import Mathlib

namespace RelativeTheoryCombination

section Compression
variable {X J : Type*}

def crossSafe (h : X → J) (L R : Set X) : Prop :=
  ∀ a ∈ L, ∀ b ∈ R, h a = h b → a = b

def apparentMeet (h : X → J) (A B : Set X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, h a = h b

theorem true_meet_apparent (h : X → J) (A B : Set X) :
    (∃ x, x ∈ A ∧ x ∈ B) → apparentMeet h A B := by
  rintro ⟨x, hx, hy⟩
  exact ⟨x, hx, x, hy, rfl⟩

theorem crossSafe_restrict (h : X → J) (L R A B : Set X)
    (hA : A ⊆ L) (hB : B ⊆ R) (hs : crossSafe h L R) :
    apparentMeet h A B ↔ ∃ x, x ∈ A ∧ x ∈ B := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have e : a = b := hs a (hA ha) b (hB hb) hab
    exact ⟨a, ha, e.symm ▸ hb⟩
  · exact true_meet_apparent h A B

theorem crossSafe_iff_all_restrictions (h : X → J) (L R : Set X) :
    crossSafe h L R ↔
      ∀ A B, A ⊆ L → B ⊆ R →
        (apparentMeet h A B ↔ ∃ x, x ∈ A ∧ x ∈ B) := by
  constructor
  · intro hs A B ha hb
    exact crossSafe_restrict h L R A B ha hb hs
  · intro hs a ha b hb hab
    have ha' : ({a} : Set X) ⊆ L := by simpa using ha
    have hb' : ({b} : Set X) ⊆ R := by simpa using hb
    obtain ⟨x, hx, hy⟩ := (hs {a} {b} ha' hb').mp ⟨a, by simp, b, by simp, hab⟩
    exact (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)

theorem crossSafe_iff_separating_restrictions (h : X → J) (L R : Set X)
    (D : Set (Set X))
    (sep : ∀ a b : X, a ≠ b → ∃ U ∈ D, ∃ V ∈ D,
      a ∈ U ∧ b ∈ V ∧ Disjoint U V) :
    crossSafe h L R ↔
      ∀ U ∈ D, ∀ V ∈ D,
        (apparentMeet h (L ∩ U) (R ∩ V) ↔
          ∃ x, x ∈ L ∩ U ∧ x ∈ R ∩ V) := by
  constructor
  · intro hs U _ V _
    exact crossSafe_restrict h L R _ _ Set.inter_subset_left Set.inter_subset_left hs
  · intro hs a ha b hb hab
    by_contra hn
    obtain ⟨U, hU, V, hV, hau, hbv, hd⟩ := sep a b hn
    obtain ⟨x, hx, hy⟩ :=
      (hs U hU V hV).mp ⟨a, ⟨ha, hau⟩, b, ⟨hb, hbv⟩, hab⟩
    exact Set.disjoint_left.mp hd hx.2 hy.2

theorem shared_live_injective (h : X → J) (L R : Set X)
    (hs : crossSafe h L R) : Set.InjOn h (L ∩ R) := by
  intro a ha b hb hab
  exact hs a ha.1 b hb.2 hab

theorem shared_live_cannot_alias (h : X → J) (L R : Set X)
    (hs : crossSafe h L R) {a b : X} (ha : a ∈ L ∩ R)
    (hb : b ∈ L ∪ R) (hab : h a = h b) : a = b := by
  rcases hb with hbl | hbr
  · exact (hs b hbl a ha.2 hab.symm).symm
  · exact hs a ha.1 b hbr hab

theorem exclusive_fibers_disjoint (h : X → J) (L R : Set X)
    (hs : crossSafe h L R) : Disjoint (h '' (L \ R)) (h '' (R \ L)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
  have e := hs a ha.1 b hb.1 (ha'.trans hb'.symm)
  exact ha.2 (e.symm ▸ hb.1)

theorem crossSafe_identity (L R : Set X) : crossSafe id L R := by
  intro a _ b _ e
  exact e

theorem crossSafe_postcompose (h : X → J) (f : J → X) (L R : Set X)
    (hs : crossSafe h L R) (hf : Function.Injective f) :
    crossSafe (f ∘ h) L R := by
  intro a ha b hb hab
  exact hs a ha b hb (hf hab)

theorem orbit_code_combines_invariant_predicates
    (h : X → J) (A B : Set X)
    (inv : ∀ a b, h a = h b → (b ∈ B ↔ a ∈ B)) :
    apparentMeet h A B ↔ ∃ x, x ∈ A ∧ x ∈ B := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, (inv a b hab).mp hb⟩
  · exact true_meet_apparent h A B
end Compression

section Marks

structure Marks where
  p : Nat → Bool
  q : Nat → Bool

def leftAt (t : Nat) (x : Marks) : Prop :=
  (∀ n, x.q n = false) ∧ ∃ n ≤ t, x.p n = true

def rightAt (t : Nat) (x : Marks) : Prop :=
  (∀ n, x.p n = false) ∧ ∃ n ≤ t, x.q n = true

def sameRead (P Q : Finset Nat) (x y : Marks) : Prop :=
  (∀ n ∈ P, x.p n = y.p n) ∧ (∀ n ∈ Q, x.q n = y.q n)

theorem deadline_disjoint (t : Nat) (x : Marks) :
    leftAt t x → rightAt t x → False := by
  rintro ⟨_, n, _, hp⟩ ⟨hq, _⟩
  rw [hq n] at hp
  contradiction

theorem leftAt_nonempty (t : Nat) : ∃ x, leftAt t x := by
  exact ⟨⟨fun _ => true, fun _ => false⟩, fun _ => rfl, 0, Nat.zero_le _, rfl⟩

theorem rightAt_nonempty (t : Nat) : ∃ x, rightAt t x := by
  exact ⟨⟨fun _ => false, fun _ => true⟩, fun _ => rfl, 0, Nat.zero_le _, rfl⟩

theorem deadline_projection_iff (t : Nat) (P Q : Finset Nat) :
    (∃ x y, leftAt t x ∧ rightAt t y ∧ sameRead P Q x y) ↔
    (∃ i ≤ t, i ∉ P) ∧ (∃ j ≤ t, j ∉ Q) := by
  constructor
  · rintro ⟨x, y, ⟨hxq, i, hit, hip⟩, ⟨hyp, j, hjt, hjq⟩, hp, hq⟩
    constructor
    · refine ⟨i, hit, fun hi => ?_⟩
      have e := hp i hi
      rw [hip, hyp i] at e
      contradiction
    · refine ⟨j, hjt, fun hj => ?_⟩
      have e := hq j hj
      rw [hxq j, hjq] at e
      contradiction
  · rintro ⟨⟨i, hit, hi⟩, ⟨j, hjt, hj⟩⟩
    refine ⟨⟨fun n => decide (n = i), fun _ => false⟩,
      ⟨fun _ => false, fun n => decide (n = j)⟩,
      ⟨fun _ => rfl, i, hit, by simp⟩, ⟨fun _ => rfl, j, hjt, by simp⟩, ?_, ?_⟩
    · intro n hn
      have e : n ≠ i := fun h => hi (h ▸ hn)
      simp [e]
    · intro n hn
      have e : n ≠ j := fun h => hj (h ▸ hn)
      simp [e]

def supported (P Q : Finset Nat) (F : Marks → Prop) : Prop :=
  ∀ x y, sameRead P Q x y → (F x ↔ F y)

theorem any_supported_separator_forces_coverage
    (t : Nat) (P Q : Finset Nat) (F : Marks → Prop)
    (hs : supported P Q F)
    (ha : ∀ x, leftAt t x → F x)
    (hb : ∀ y, rightAt t y → ¬ F y) :
    Finset.range (t + 1) ⊆ P ∨ Finset.range (t + 1) ⊆ Q := by
  classical
  by_contra hn
  push_neg at hn
  have hP : ∃ i ≤ t, i ∉ P := by
    by_contra h
    push_neg at h
    exact hn.1 (fun i hi => h i (by simpa [Finset.mem_range] using hi))
  have hQ : ∃ j ≤ t, j ∉ Q := by
    by_contra h
    push_neg at h
    exact hn.2 (fun j hj => h j (by simpa [Finset.mem_range] using hj))
  obtain ⟨x, y, hx, hy, hxy⟩ := (deadline_projection_iff t P Q).mpr ⟨hP, hQ⟩
  exact hb y hy ((hs x y hxy).mp (ha x hx))

theorem separator_card_bound
    (t : Nat) (P Q : Finset Nat) (F : Marks → Prop)
    (hs : supported P Q F)
    (ha : ∀ x, leftAt t x → F x)
    (hb : ∀ y, rightAt t y → ¬ F y) :
    t + 1 ≤ P.card + Q.card := by
  rcases any_supported_separator_forces_coverage t P Q F hs ha hb with h | h
  · have e := Finset.card_le_card h
    simp only [Finset.card_range] at e
    omega
  · have e := Finset.card_le_card h
    simp only [Finset.card_range] at e
    omega

theorem sharp_separator
    (t : Nat) : ∃ F : Marks → Prop,
      supported (Finset.range (t + 1)) ∅ F ∧
      (∀ x, leftAt t x → F x) ∧ (∀ y, rightAt t y → ¬ F y) := by
  refine ⟨fun x => ∃ n ≤ t, x.p n = true, ?_, ?_, ?_⟩
  · intro x y h
    constructor
    · rintro ⟨n, hn, he⟩
      refine ⟨n, hn, ?_⟩
      rw [← h.1 n (Finset.mem_range.mpr (by omega)), he]
    · rintro ⟨n, hn, he⟩
      refine ⟨n, hn, ?_⟩
      rw [h.1 n (Finset.mem_range.mpr (by omega)), he]
  · intro x hx
    exact hx.2
  · rintro y hy ⟨n, _, hn⟩
    rw [hy.1 n] at hn
    contradiction

def leftLaw (H : Nat → Prop) (x : Marks) : Prop :=
  (∀ n, x.q n = false) ∧ ∀ t, H t → ∃ n ≤ t, x.p n = true

def rightLaw (H : Nat → Prop) (x : Marks) : Prop :=
  (∀ n, x.p n = false) ∧ ∀ t, H t → ∃ n ≤ t, x.q n = true

theorem leftLaw_each_nonempty (H : Nat → Prop) : ∃ x, leftLaw H x := by
  exact ⟨⟨fun _ => true, fun _ => false⟩, fun _ => rfl, fun t _ => ⟨0, Nat.zero_le t, rfl⟩⟩

theorem rightLaw_each_nonempty (H : Nat → Prop) : ∃ x, rightLaw H x := by
  exact ⟨⟨fun _ => false, fun _ => true⟩, fun _ => rfl, fun t _ => ⟨0, Nat.zero_le t, rfl⟩⟩

theorem jointLaw_iff_no_deadline (H : Nat → Prop) :
    (∃ x, leftLaw H x ∧ rightLaw H x) ↔ ∀ t, ¬ H t := by
  constructor
  · rintro ⟨x, hx, hy⟩ t ht
    obtain ⟨n, _, hn⟩ := hx.2 t ht
    rw [hy.1 n] at hn
    contradiction
  · intro h
    exact ⟨⟨fun _ => false, fun _ => false⟩,
      ⟨fun _ => rfl, fun t ht => False.elim (h t ht)⟩,
      ⟨fun _ => rfl, fun t ht => False.elim (h t ht)⟩⟩

theorem local_left_complete_finite_check
    (H : Nat → Prop) (P Q : Finset Nat) (v : Marks) (N : Nat)
    (bound : ∀ n ∈ P, n ≤ N) :
    (∃ x, leftLaw H x ∧ sameRead P Q x v) ↔
      (∀ n ∈ Q, v.q n = false) ∧
      (∀ t ≤ N, H t → ∃ n ≤ t, n ∉ P ∨ v.p n = true) := by
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨?_, ?_⟩
    · intro n hn
      exact (he.2 n hn).symm.trans (hx.1 n)
    · intro t _ ht
      obtain ⟨n, hn, htrue⟩ := hx.2 t ht
      refine ⟨n, hn, ?_⟩
      by_cases h : n ∈ P
      · exact Or.inr ((he.1 n h).symm.trans htrue)
      · exact Or.inl h
  · rintro ⟨hq, hp⟩
    refine ⟨⟨fun n => if n ∈ P then v.p n else true, fun _ => false⟩, ⟨fun _ => rfl, ?_⟩, ?_, ?_⟩
    · intro t ht
      by_cases h : t ≤ N
      · obtain ⟨n, hn, hnot | htrue⟩ := hp t h ht
        · exact ⟨n, hn, by simp [hnot]⟩
        · exact ⟨n, hn, by simp [htrue]⟩
      · have hh : N + 1 ∉ P := fun hN => by have := bound (N + 1) hN; omega
        exact ⟨N + 1, by omega, by simp [hh]⟩
    · intro n hn
      simp [hn]
    · intro n hn
      exact (hq n hn).symm

theorem local_right_complete_finite_check
    (H : Nat → Prop) (P Q : Finset Nat) (v : Marks) (N : Nat)
    (bound : ∀ n ∈ Q, n ≤ N) :
    (∃ x, rightLaw H x ∧ sameRead P Q x v) ↔
      (∀ n ∈ P, v.p n = false) ∧
      (∀ t ≤ N, H t → ∃ n ≤ t, n ∉ Q ∨ v.q n = true) := by
  have h := local_left_complete_finite_check H Q P ⟨v.q, v.p⟩ N bound
  constructor
  · rintro ⟨x, hx, he⟩
    exact h.mp ⟨⟨x.q, x.p⟩, ⟨hx.1, hx.2⟩, ⟨he.2, he.1⟩⟩
  · intro hc
    obtain ⟨x, hx, he⟩ := h.mpr hc
    exact ⟨⟨x.q, x.p⟩, ⟨hx.1, hx.2⟩, ⟨he.2, he.1⟩⟩
end Marks

section Actions
variable {G X A B J : Type*} [Group G] [MulAction G X]
  [MulAction G A] [MulAction G B]

def combinedFiber (f : A → X) (g : B → X) (x : X) :=
  { ab : A × B // f ab.1 = x ∧ g ab.2 = x }

def combinedFiberTransport (f : A → X) (g : B → X)
    (hf : ∀ h : G, ∀ a, f (h • a) = h • f a)
    (hg : ∀ h : G, ∀ b, g (h • b) = h • g b)
    (h : G) (x : X) : combinedFiber f g x ≃ combinedFiber f g (h • x) where
  toFun ab := ⟨(h • ab.val.1, h • ab.val.2), by simp [hf, hg, ab.property.1, ab.property.2]⟩
  invFun ab := ⟨(h⁻¹ • ab.val.1, h⁻¹ • ab.val.2), by
    simp [hf, hg, ab.property.1, ab.property.2]⟩
  left_inv ab := by apply Subtype.ext; simp
  right_inv ab := by apply Subtype.ext; simp

theorem combinedFiber_transport_exists (f : A → X) (g : B → X)
    (hf : ∀ h : G, ∀ a, f (h • a) = h • f a)
    (hg : ∀ h : G, ∀ b, g (h • b) = h • g b)
    (h : G) (x : X) :
    Nonempty (combinedFiber f g x) ↔ Nonempty (combinedFiber f g (h • x)) := by
  let e := combinedFiberTransport f g hf hg h x
  exact ⟨fun ⟨v⟩ => ⟨e v⟩, fun ⟨v⟩ => ⟨e.symm v⟩⟩

theorem fiber_transport_composite (f : A → X) (g : B → X)
    (hf : ∀ h : G, ∀ a, f (h • a) = h • f a)
    (hg : ∀ h : G, ∀ b, g (h • b) = h • g b)
    (h k : G) (x : X) (p : combinedFiber f g x) :
    (combinedFiberTransport f g hf hg k (h • x)
      (combinedFiberTransport f g hf hg h x p)).val =
    (combinedFiberTransport f g hf hg (k * h) x p).val := by
  simp [combinedFiberTransport, mul_smul]

theorem fiber_nonempty_exact_product (f : A → X) (g : B → X) (x : X) :
    Nonempty (combinedFiber f g x) ↔ (∃ a, f a = x) ∧ (∃ b, g b = x) := by
  constructor
  · rintro ⟨ab⟩
    exact ⟨⟨ab.val.1, ab.property.1⟩, ⟨ab.val.2, ab.property.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨(a, b), ha, hb⟩⟩

theorem relative_representative_exact
    (f : A → X) (g : B → X) (r : J → X)
    (hf : ∀ h : G, ∀ a, f (h • a) = h • f a)
    (hg : ∀ h : G, ∀ b, g (h • b) = h • g b)
    (cover : ∀ x : X, ∃ (j : J) (h : G), h • r j = x) :
    (∃ x, Nonempty (combinedFiber f g x)) ↔ ∃ j, Nonempty (combinedFiber f g (r j)) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, h, e⟩ := cover x
    exact ⟨j, (combinedFiber_transport_exists f g hf hg h (r j)).mpr (e.symm ▸ hx)⟩
  · rintro ⟨j, h⟩
    exact ⟨r j, h⟩

end Actions

section RelativeAlignment
variable {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]

def aligned (a : A) (b : B) (h k : G) : Prop :=
  ∃ t : G, t • a = a ∧ t • (h • b) = k • b

theorem double_coset_exact (a : A) (b : B) (h k : G) :
    aligned a b h k ↔ ∃ u v : G, u • a = a ∧ v • b = b ∧ k = u * h * v := by
  constructor
  · rintro ⟨u, hu, hb⟩
    refine ⟨u, (u * h)⁻¹ * k, hu, ?_, ?_⟩
    · rw [mul_smul, ← hb, ← mul_smul u h, inv_smul_smul]
    · group
  · rintro ⟨u, v, hu, hv, hk⟩
    refine ⟨u, hu, ?_⟩
    rw [hk, mul_smul, hv, mul_smul]

theorem relative_pair_rep (a : A) (b : B) (g h : G) :
    ∃ t : G, t • a = g • a ∧ t • ((g⁻¹ * h) • b) = h • b := by
  refine ⟨g, rfl, ?_⟩
  simp [mul_smul]

theorem diagonal_stabilizer (a : A) (b : B) (h t : G) :
    (t • a = a ∧ t • (h • b) = h • b) ↔
    (t • a = a ∧ (h⁻¹ * t * h) • b = b) := by
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨ha, by rw [mul_smul, mul_smul, hb, inv_smul_smul]⟩
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    have h' := congrArg (fun x : B => h • x) hb
    simpa [mul_smul] using h'

theorem separate_orbits_single_alignment_iff (a : A) (b : B) :
    (∀ h : G, aligned a b 1 h) ↔
    ∀ h : G, ∃ u v : G, u • a = a ∧ v • b = b ∧ h = u * v := by
  constructor
  · intro H h
    obtain ⟨u, v, hu, hv, hh⟩ := (double_coset_exact a b 1 h).mp (H h)
    exact ⟨u, v, hu, hv, by simpa using hh⟩
  · intro H h
    obtain ⟨u, v, hu, hv, hh⟩ := H h
    exact (double_coset_exact a b 1 h).mpr ⟨u, v, hu, hv, by simpa using hh⟩

theorem independent_loop_not_diagonal
    (a : A) (b : B) {u : G} (hu : u • a = a) (hn : u ≠ 1) :
    (u • a = a ∧ (1 : G) • b = b) ∧
    ¬ ∃ t : G, t = u ∧ t = 1 := by
  refine ⟨⟨hu, one_smul _ _⟩, ?_⟩
  rintro ⟨t, ht, ht'⟩
  exact hn (ht.symm.trans ht')

end RelativeAlignment


section CoherentChoice

variable {G X A J : Type*} [Group G] [MulAction G X] [MulAction G A]

theorem forall_via_representatives (r : J → X) (P : X → Prop)
    (inv : ∀ (h : G) x, P (h • x) ↔ P x)
    (cover : ∀ x, ∃ (j : J) (h : G), h • r j = x) :
    (∀ x, P x) ↔ ∀ j, P (r j) := by
  constructor
  · intro h j
    exact h (r j)
  · intro h x
    obtain ⟨j, g, hg⟩ := cover x
    rw [← hg]
    exact (inv g (r j)).mpr (h j)

theorem exists_via_representatives (r : J → X) (P : X → Prop)
    (inv : ∀ (h : G) x, P (h • x) ↔ P x)
    (cover : ∀ x, ∃ (j : J) (h : G), h • r j = x) :
    (∃ x, P x) ↔ ∃ j, P (r j) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, g, hg⟩ := cover x
    exact ⟨j, (inv g (r j)).mp (hg.symm ▸ hx)⟩
  · rintro ⟨j, hj⟩
    exact ⟨r j, hj⟩

theorem transport_path_independent_iff (r : X) (p : A) :
    (∀ g h : G, g • r = h • r → g • p = h • p) ↔
    ∀ k : G, k • r = r → k • p = p := by
  constructor
  · intro H k hr
    have e : k • r = (1 : G) • r := by simpa using hr
    simpa using H k 1 e
  · intro H g h e
    have er : (h⁻¹ * g) • r = r := by
      rw [mul_smul, e, inv_smul_smul]
    have ep : (h⁻¹ * g) • p = p := H (h⁻¹ * g) er
    have hh := congrArg (fun v : A => h • v) ep
    simpa [mul_smul] using hh

theorem chosen_orbit_family_iff_fixed (r : X) (p : A) :
    (∃ f : X → A, ∀ g : G, f (g • r) = g • p) ↔
    ∀ k : G, k • r = r → k • p = p := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    apply (transport_path_independent_iff r p).mp
    intro g h e
    rw [← hf g, ← hf h, e]
  · intro hf
    have H := (transport_path_independent_iff r p).mpr hf
    let f : X → A := fun x =>
      if hx : ∃ g : G, g • r = x then Classical.choose hx • p else p
    refine ⟨f, ?_⟩
    intro g
    have hx : ∃ h : G, h • r = g • r := ⟨g, rfl⟩
    simp only [f, dif_pos hx]
    exact H _ _ (Classical.choose_spec hx)

theorem coherent_choice_requires_fixed (r : X) (p : A)
    {k : G} (hr : k • r = r) (hp : k • p ≠ p) :
    ¬ ∃ f : X → A, ∀ g : G, f (g • r) = g • p := by
  intro h
  exact hp ((chosen_orbit_family_iff_fixed r p).mp h k hr)

theorem old_fiber_coherent_selector (f : A → X)
    (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (r : X) (p : A) (hp : f p = r)
    (fixed : ∀ k : G, k • r = r → k • p = p) :
    ∃ s : X → A, (∀ g : G, s (g • r) = g • p) ∧
      (∀ x, (∃ g : G, g • r = x) → f (s x) = x) := by
  obtain ⟨s, hs⟩ := (chosen_orbit_family_iff_fixed r p).mpr fixed
  refine ⟨s, hs, ?_⟩
  rintro x ⟨g, rfl⟩
  rw [hs, hf, hp]

end CoherentChoice

end RelativeTheoryCombination
