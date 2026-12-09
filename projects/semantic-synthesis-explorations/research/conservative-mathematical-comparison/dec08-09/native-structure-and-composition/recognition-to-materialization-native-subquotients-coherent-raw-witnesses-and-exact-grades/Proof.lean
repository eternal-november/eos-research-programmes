import Mathlib
namespace Materialization

section OneEdge
variable {X Y U V : Type*} (q : X → U) (r : Y → V)
variable (M : X → Y → Prop) (N : U → V → Prop)
def Sound : Prop := ∀ x y, M x y → N (q x) (r y)
def Back : Prop := ∀ x v, N (q x) v → ∃ y, r y = v ∧ M x y
def ExactSupport : Prop :=
  ∀ (B : Set V) x, (∃ y, r y ∈ B ∧ M x y) ↔
    ∃ v, v ∈ B ∧ N (q x) v

theorem exact_support_of_sound_back
    (hs : Sound q r M N) (hb : Back q r M N) : ExactSupport q r M N := by
  intro B x
  constructor
  · rintro ⟨y,hy,hm⟩
    exact ⟨r y,hy,hs x y hm⟩
  · rintro ⟨v,hv,hn⟩
    obtain ⟨y,he,hm⟩ := hb x v hn
    exact ⟨y,he ▸ hv,hm⟩

theorem sound_of_exact_support (he : ExactSupport q r M N) : Sound q r M N := by
  intro x y hm
  obtain ⟨v,hv,hn⟩ := (he {r y} x).mp ⟨y,rfl,hm⟩
  have heq : v = r y := hv
  simpa [heq] using hn

theorem back_of_exact_support (he : ExactSupport q r M N) : Back q r M N := by
  intro x v hn
  obtain ⟨y,hy,hm⟩ := (he {v} x).mpr ⟨v,rfl,hn⟩
  exact ⟨y,hy,hm⟩

theorem exact_support_iff :
    ExactSupport q r M N ↔ Sound q r M N ∧ Back q r M N :=
  ⟨fun h => ⟨sound_of_exact_support q r M N h,back_of_exact_support q r M N h⟩,
   fun h => exact_support_of_sound_back q r M N h.1 h.2⟩
end OneEdge

section Networks
universe u v w
variable {I : Type u} {T : I → Type v} {S : I → Type w}
variable (E : I → I → Prop) (M : ∀ i j, T i → T j → Prop)
variable (N : ∀ i j, S i → S j → Prop) (q : ∀ i, T i → S i)
abbrev Tables (T : I → Type v) := ∀ i, Set (T i)
def Pull (A : Tables S) : Tables T := fun i => q i ⁻¹' A i
def Push (B : Tables T) : Tables S := fun i => q i '' B i
def Prune (B : Tables T) : Tables T := fun i =>
  {x | x ∈ B i ∧ ∀ j, E i j → ∃ y, y ∈ B j ∧ M i j x y}
def Supported (B : Tables T) : Prop :=
  ∀ i x, x ∈ B i → ∀ j, E i j → ∃ y, y ∈ B j ∧ M i j x y
def Included (B C : Tables T) : Prop := ∀ i, B i ⊆ C i
def Core (B : Tables T) : Tables T := fun i =>
  {x | ∃ C : Tables T, Included C B ∧ Supported E M C ∧ x ∈ C i}

variable (hs : ∀ i j, E i j → Sound (q i) (q j) (M i j) (N i j))
variable (hb : ∀ i j, E i j → Back (q i) (q j) (M i j) (N i j))

include hs hb in
theorem prune_pull (A : Tables S) :
    Prune E M (Pull q A) = Pull q (Prune E N A) := by
  funext i
  ext x
  constructor
  · rintro ⟨hx,hh⟩
    refine ⟨hx,?_⟩
    intro j he
    obtain ⟨y,hy,hm⟩ := hh j he
    exact ⟨q j y,hy,hs i j he x y hm⟩
  · rintro ⟨hx,hh⟩
    refine ⟨hx,?_⟩
    intro j he
    obtain ⟨v,hv,hn⟩ := hh j he
    obtain ⟨y,heq,hm⟩ := hb i j he x v hn
    exact ⟨y,by simpa [Pull, heq] using hv,hm⟩

include hb in
theorem pull_supported {A : Tables S} (ha : Supported E N A) :
    Supported E M (Pull q A) := by
  intro i x hx j he
  obtain ⟨v,hv,hn⟩ := ha i (q i x) hx j he
  obtain ⟨y,heq,hm⟩ := hb i j he x v hn
  exact ⟨y,by simpa [Pull, heq] using hv,hm⟩

include hs in
theorem push_supported {B : Tables T} (hB : Supported E M B) :
    Supported E N (Push q B) := by
  rintro i _ ⟨x,hx,rfl⟩ j he
  obtain ⟨y,hy,hm⟩ := hB i x hx j he
  exact ⟨q j y,⟨y,hy,rfl⟩,hs i j he x y hm⟩

theorem core_included (B : Tables T) : Included (Core E M B) B := by
  rintro i x ⟨C,hsub,_,hx⟩
  exact hsub i hx

theorem core_supported (B : Tables T) : Supported E M (Core E M B) := by
  rintro i x ⟨C,hsub,hC,hx⟩ j he
  obtain ⟨y,hy,hm⟩ := hC i x hx j he
  exact ⟨y,⟨C,hsub,hC,hy⟩,hm⟩

theorem supported_le_core {B C : Tables T}
    (hsub : Included C B) (hC : Supported E M C) : Included C (Core E M B) := by
  intro i x hx
  exact ⟨C,hsub,hC,hx⟩

include hs hb in
theorem core_pull (A : Tables S) :
    Core E M (Pull q A) = Pull q (Core E N A) := by
  funext i
  ext x
  constructor
  · rintro ⟨B,hsub,hB,hx⟩
    refine ⟨Push q B,?_,push_supported E M N q hs hB,⟨x,hx,rfl⟩⟩
    rintro j _ ⟨y,hy,rfl⟩
    exact hsub j hy
  · intro hx
    have hinc : Included (Pull q (Core E N A)) (Pull q A) := by
      intro j y hy
      exact core_included E N A j hy
    have hstab : Supported E M (Pull q (Core E N A)) :=
      pull_supported E M N q hb (core_supported E N A)
    exact supported_le_core E M hinc hstab i hx

theorem push_pull (hq : ∀ i, Function.Surjective (q i)) (A : Tables S) :
    Push q (Pull q A) = A := by
  funext i
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hv
    obtain ⟨x,rfl⟩ := hq i v
    exact ⟨x,hv,rfl⟩

include hs hb in
theorem projected_core_exact (hq : ∀ i, Function.Surjective (q i)) (A : Tables S) :
    Push q (Core E M (Pull q A)) = Core E N A := by
  rw [core_pull E M N q hs hb A]
  exact push_pull q hq _

theorem pull_iInter {K : Type*} (A : K → Tables S) :
    Pull q (fun i => ⋂ k, A k i) = (fun i => ⋂ k, Pull q (A k) i) := by
  funext i
  ext x
  simp [Pull]

include hs hb in
theorem prune_iter_pull (A : Tables S) (n : ℕ) :
    (Prune E M)^[n] (Pull q A) = Pull q ((Prune E N)^[n] A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact prune_pull E M N q hs hb _

theorem core_fixed (B : Tables T) :
    Prune E M (Core E M B) = Core E M B := by
  funext i
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,core_supported E M B i x h⟩⟩
end Networks

section Fibres
variable {X Y V : Type*} (q : X → Y) (w : X → V)
def FiberGrades (y : Y) : Set V := {v | ∃ x, q x = y ∧ w x = v}

theorem scalar_descent_iff (hq : Function.Surjective q) :
    (∃ d : Y → V, w = d ∘ q) ↔
      ∀ x z, q x = q z → w x = w z := by
  classical
  constructor
  · rintro ⟨d,rfl⟩ x z h
    exact congrArg d h
  · intro h
    let d : Y → V := fun y => w (Classical.choose (hq y))
    refine ⟨d,?_⟩
    funext x
    exact h x (Classical.choose (hq (q x))) (Classical.choose_spec (hq (q x))).symm

theorem fibre_grade_nonempty (hq : Function.Surjective q) (y : Y) :
    (FiberGrades q w y).Nonempty := by
  obtain ⟨x,hx⟩ := hq y
  exact ⟨w x,x,hx,rfl⟩

theorem fibre_grade_singleton_of_descent (d : Y → V) (hd : w = d ∘ q) (y : Y)
    (hy : ∃ x, q x = y) : FiberGrades q w y = {d y} := by
  ext v
  constructor
  · rintro ⟨x,hx,hv⟩
    have : w x = d y := by rw [hd]; simp [Function.comp_apply,hx]
    exact hv.symm.trans this
  · intro hv
    have he : v = d y := hv
    obtain ⟨x,hx⟩ := hy
    refine ⟨x,hx,?_⟩
    rw [hd]
    simp [Function.comp_apply,hx,he]
end Fibres

section Tree
universe u v
variable {I : Type u} (X : I → Type v) (root : I)
  (parent : I → I) (depth : I → ℕ)
  (hp : ∀ i, i ≠ root → depth (parent i) < depth i)
  (step : ∀ i, i ≠ root → X (parent i) → X i) (r : X root)

include depth hp in
noncomputable def treeChoice (i : I) : X i := by
  classical
  have _ := hp
  exact if h : i = root then h.symm ▸ r
    else step i h (treeChoice (parent i))
termination_by depth i
decreasing_by exact hp i h

theorem treeChoice_root :
    treeChoice X root parent depth hp step r root = r := by
  rw [treeChoice]
  simp

theorem treeChoice_step (i : I) (h : i ≠ root) :
    treeChoice X root parent depth hp step r i =
      step i h (treeChoice X root parent depth hp step r (parent i)) := by
  rw [treeChoice]
  simp [h]

include depth hp in
theorem rooted_tree_lift (R : ∀ i, X (parent i) → X i → Prop)
    (extend : ∀ i, i ≠ root → ∀ x : X (parent i), ∃ y, R i x y) :
    ∃ w : ∀ i, X i, w root = r ∧ ∀ i, i ≠ root → R i (w (parent i)) (w i) := by
  classical
  let st : ∀ i, i ≠ root → X (parent i) → X i :=
    fun i hi x => Classical.choose (extend i hi x)
  let w := treeChoice X root parent depth hp st r
  refine ⟨w,treeChoice_root X root parent depth hp st r,?_⟩
  intro i hi
  change R i (w (parent i)) (treeChoice X root parent depth hp st r i)
  rw [treeChoice_step X root parent depth hp st r i hi]
  exact Classical.choose_spec (extend i hi (w (parent i)))

include depth hp in
theorem rooted_quotient_lift {T S : I → Type*} (q : ∀ i, T i → S i)
    (s : ∀ i, S i) (M : ∀ i, T (parent i) → T i → Prop)
    (back : ∀ i, i ≠ root → ∀ x, q (parent i) x = s (parent i) →
      ∃ y, q i y = s i ∧ M i x y)
    (rawroot : T root) (hr : q root rawroot = s root) :
    ∃ w : ∀ i, T i, w root = rawroot ∧
      (∀ i, q i (w i) = s i) ∧ ∀ i, i ≠ root → M i (w (parent i)) (w i) := by
  classical
  let F : I → Type _ := fun i => {x : T i // q i x = s i}
  let R : ∀ i, F (parent i) → F i → Prop := fun i x y => M i x.val y.val
  have ext : ∀ i, i ≠ root → ∀ x : F (parent i), ∃ y : F i, R i x y := by
    intro i hi x
    obtain ⟨y,hy,hm⟩ := back i hi x.val x.property
    exact ⟨⟨y,hy⟩,hm⟩
  obtain ⟨w,hw,hM⟩ := rooted_tree_lift F root parent depth hp
    ⟨rawroot,hr⟩ R ext
  exact ⟨fun i => (w i).val,congrArg Subtype.val hw,
    fun i => (w i).property,fun i hi => hM i hi⟩
end Tree

section QuotientClosure
variable {X Y : Type*} (q : X → Y)
def Sat (A : Set X) : Set X := q ⁻¹' (q '' A)
def QuotClosure (j : Set X → Set X) (B : Set Y) : Set Y := q '' j (q ⁻¹' B)
def LiftClosure (k : Set Y → Set Y) (A : Set X) : Set X := q ⁻¹' k (q '' A)

theorem sat_inflation (A : Set X) : A ⊆ Sat q A := by
  intro x hx
  exact ⟨x,hx,rfl⟩

theorem image_preimage_surj (hq : Function.Surjective q) (B : Set Y) :
    q '' (q ⁻¹' B) = B := Set.image_preimage_eq B hq

theorem lift_quot_roundtrip (j : Set X → Set X)
    (hm : Monotone j)
    (he : ∀ A, j (j A) = j A) (hs : ∀ A, Sat q A ⊆ j A) :
    LiftClosure q (QuotClosure q j) = j := by
  funext A
  change Sat q (j (Sat q A)) = j A
  have h1 : j (Sat q A) = j A := by
    apply Set.Subset.antisymm
    · calc
        j (Sat q A) ⊆ j (j A) := hm (hs A)
        _ = j A := he A
    · exact hm (sat_inflation q A)
  rw [h1]
  apply Set.Subset.antisymm
  · calc
      Sat q (j A) ⊆ j (j A) := hs (j A)
      _ = j A := he A
  · exact sat_inflation q (j A)

theorem quot_lift_roundtrip (hq : Function.Surjective q) (k : Set Y → Set Y) :
    QuotClosure q (LiftClosure q k) = k := by
  funext B
  change q '' (q ⁻¹' k (q '' (q ⁻¹' B))) = k B
  rw [image_preimage_surj q hq B,image_preimage_surj q hq (k B)]

theorem quotient_closed_iff (hq : Function.Surjective q)
    (j : Set X → Set X) (hi : ∀ A, A ⊆ j A)
    (B : Set Y) :
    QuotClosure q j B = B ↔ j (q ⁻¹' B) = q ⁻¹' B := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      change q x ∈ B
      rw [←h]
      exact ⟨x,hx,rfl⟩
    · exact hi _
  · intro h
    change q '' j (q ⁻¹' B) = B
    rw [h,image_preimage_surj q hq B]

theorem saturation_necessary (k : Set Y → Set Y) (hi : ∀ B, B ⊆ k B) :
    ∀ A, Sat q A ⊆ LiftClosure q k A := by
  intro A x hx
  exact hi (q '' A) hx

theorem lift_closure_properties (hq : Function.Surjective q)
    (k : Set Y → Set Y) (hm : Monotone k)
    (hi : ∀ B, B ⊆ k B) (he : ∀ B, k (k B) = k B) :
    Monotone (LiftClosure q k) ∧
      (∀ A, A ⊆ LiftClosure q k A) ∧
      (∀ A, LiftClosure q k (LiftClosure q k A) = LiftClosure q k A) := by
  refine ⟨?_,?_,?_⟩
  · intro A B h x hx
    exact hm (Set.image_mono h) hx
  · intro A x hx
    exact hi (q '' A) ⟨x,hx,rfl⟩
  · intro A
    change q ⁻¹' k (q '' (q ⁻¹' k (q '' A))) = q ⁻¹' k (q '' A)
    rw [image_preimage_surj q hq (k (q '' A)),he]

theorem quotient_closure_properties (hq : Function.Surjective q)
    (j : Set X → Set X) (hm : Monotone j)
    (hi : ∀ A, A ⊆ j A) (he : ∀ A, j (j A) = j A)
    (hs : ∀ A, Sat q A ⊆ j A) :
    Monotone (QuotClosure q j) ∧
      (∀ B, B ⊆ QuotClosure q j B) ∧
      (∀ B, QuotClosure q j (QuotClosure q j B) = QuotClosure q j B) := by
  refine ⟨?_,?_,?_⟩
  · intro A B h
    exact Set.image_mono (hm (Set.preimage_mono h))
  · intro B y hy
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨x,hi _ hy,rfl⟩
  · intro B
    change q '' j (Sat q (j (q ⁻¹' B))) = q '' j (q ⁻¹' B)
    have e : Sat q (j (q ⁻¹' B)) = j (q ⁻¹' B) := by
      apply Set.Subset.antisymm
      · calc
          Sat q (j (q ⁻¹' B)) ⊆ j (j (q ⁻¹' B)) := hs _
          _ = j (q ⁻¹' B) := he _
      · exact sat_inflation q _
    rw [e,he]
end QuotientClosure

end Materialization
