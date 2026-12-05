import Mathlib

namespace Prism.Quantaloidal

universe u v w z

section Cuts
variable {A : Type u} [CompleteLattice A]

def cutClose (C : Set A) (a : A) : A := sInf {t | t ∈ C ∧ a ≤ t}
def MeetClosed (C : Set A) : Prop :=
  ∀ S : Set A, S ⊆ C → sInf S ∈ C

theorem close_extensive (C : Set A) (a : A) : a ≤ cutClose C a :=
  le_sInf fun _ t => t.2

theorem close_mono (C : Set A) : Monotone (cutClose C) := by
  intro a b hab
  apply le_sInf
  intro t ht
  exact sInf_le ⟨ht.1,hab.trans ht.2⟩

theorem close_le_cut (C : Set A) (a t : A) (ht : t ∈ C) :
    cutClose C a ≤ t ↔ a ≤ t := by
  exact ⟨fun h => (close_extensive C a).trans h,fun h => sInf_le ⟨ht,h⟩⟩

theorem close_tests_eq (C : Set A) {a b : A}
    (h : ∀ t ∈ C, a ≤ t ↔ b ≤ t) : cutClose C a = cutClose C b := by
  unfold cutClose
  congr 1
  ext t
  constructor
  · intro ht
    exact ⟨ht.1,(h t ht.1).1 ht.2⟩
  · intro ht
    exact ⟨ht.1,(h t ht.1).2 ht.2⟩

theorem close_eq_iff_tests (C : Set A) {a b : A} :
    cutClose C a = cutClose C b ↔ ∀ t ∈ C, a ≤ t ↔ b ≤ t := by
  constructor
  · intro H t ht
    rw [← close_le_cut C a t ht,← close_le_cut C b t ht,H]
  · exact close_tests_eq C

theorem close_idem (C : Set A) (a : A) :
    cutClose C (cutClose C a) = cutClose C a :=
  close_tests_eq C (fun t ht => close_le_cut C a t ht)

theorem close_mem (C : Set A) (h : MeetClosed C) (a : A) :
    cutClose C a ∈ C := h _ (fun _ t => t.1)

theorem close_fixed_iff (C : Set A) (h : MeetClosed C) (a : A) :
    cutClose C a = a ↔ a ∈ C := by
  constructor
  · intro H
    rw [← H]; exact close_mem C h a
  · intro H
    exact le_antisymm ((close_le_cut C a a H).2 le_rfl) (close_extensive C a)

theorem close_order_iff (C : Set A) {a b : A} :
    cutClose C a ≤ cutClose C b ↔ ∀ t ∈ C, b ≤ t → a ≤ t := by
  constructor
  · intro hab t ht hbt
    exact (close_extensive C a).trans (hab.trans ((close_le_cut C b t ht).2 hbt))
  · intro H
    apply le_sInf
    intro t ht
    exact (close_le_cut C a t ht.1).2 (H t ht.1 ht.2)

theorem close_image_sup (C : Set A) (S : Set A) :
    cutClose C (sSup (cutClose C '' S)) = cutClose C (sSup S) := by
  apply close_tests_eq C
  intro t ht
  simp only [sSup_le_iff,Set.forall_mem_image,close_le_cut C _ _ ht]

theorem close_iSup (C : Set A) {ι : Type v} (a : ι → A) :
    cutClose C (⨆ i, cutClose C (a i)) = cutClose C (⨆ i, a i) := by
  apply close_tests_eq C
  intro t ht
  simp only [iSup_le_iff,close_le_cut C _ _ ht]

end Cuts

section Pull
variable {A : Type u} {B : Type v} [CompleteLattice A] [CompleteLattice B]

def Principal (f : A → B) (t : B) (s : A) : Prop :=
  ∀ a, f a ≤ t ↔ a ≤ s

theorem principal_unique {f : A → B} {t : B} {s r : A}
    (hs : Principal f t s) (hr : Principal f t r) : s = r := by
  exact le_antisymm ((hr s).1 ((hs s).2 le_rfl)) ((hs r).1 ((hr r).2 le_rfl))

theorem principal_top (f : A → B) : Principal f ⊤ ⊤ := by
  intro a; simp

theorem principal_meet (f : A → B) (T : Set B) (R : Set A)
    (ht : ∀ t ∈ T, ∃ r ∈ R, Principal f t r)
    (hr : ∀ r ∈ R, ∃ t ∈ T, Principal f t r) :
    Principal f (sInf T) (sInf R) := by
  intro a
  simp only [le_sInf_iff]
  constructor
  · intro H r hR
    obtain ⟨t,hT,hpr⟩ := hr r hR
    exact (hpr a).1 (H t hT)
  · intro H t hT
    obtain ⟨r,hR,hpr⟩ := ht t hT
    exact (hpr a).2 (H r hR)

def PullClosed (C : Set A) (D : Set B) (f : A → B) : Prop :=
  ∀ t ∈ D, ∃ s ∈ C, Principal f t s

theorem pull_compatible (C : Set A) (D : Set B) (f : A → B)
    (h : PullClosed C D f) (a : A) :
    cutClose D (f (cutClose C a)) = cutClose D (f a) := by
  apply close_tests_eq D
  intro t ht
  obtain ⟨s,hs,hp⟩ := h t ht
  rw [hp _,hp _,close_le_cut C a s hs]

theorem pull_preserves_sup (C : Set A) (D : Set B) (f : A → B)
    (h : PullClosed C D f) (S : Set A) :
    cutClose D (f (sSup S)) = cutClose D (sSup (f '' S)) := by
  apply close_tests_eq D
  intro t ht
  obtain ⟨s,hs,hp⟩ := h t ht
  rw [hp _,sSup_le_iff,sSup_le_iff]
  simp only [Set.forall_mem_image]
  exact forall_congr' (fun x => forall_congr' (fun _ => (hp x).symm))

theorem pull_preserves_order (C : Set A) (D : Set B) (f : A → B)
    (h : PullClosed C D f) {a b : A} (hab : cutClose C a ≤ cutClose C b) :
    cutClose D (f a) ≤ cutClose D (f b) := by
  apply (close_order_iff D).2
  intro t ht hbt
  obtain ⟨s,hs,hp⟩ := h t ht
  exact (hp a).2 ((close_order_iff C).1 hab s hs ((hp b).1 hbt))

theorem pull_necessity (C : Set A) (D : Set B) (f : A → B)
    (hc : MeetClosed C)
    (hcompat : ∀ a, cutClose D (f (cutClose C a)) = cutClose D (f a))
    (hmono : Monotone (cutClose D ∘ f))
    (hsup : ∀ S : Set A,
       cutClose D (f (sSup S)) = cutClose D (sSup (f '' S))) :
    PullClosed C D f := by
  intro t ht
  let S := {a : A | f a ≤ t}
  let s := sSup S
  have hfs : f s ≤ t := by
    apply (close_le_cut D _ _ ht).1
    unfold s
    rw [hsup]
    apply (close_le_cut D _ _ ht).2
    exact sSup_le (by rintro _ ⟨a,ha,rfl⟩; exact ha)
  have hp : Principal f t s := by
    intro a
    constructor
    · intro h; exact le_sSup (show a ∈ S from h)
    · intro h
      apply (close_le_cut D _ _ ht).1
      exact (hmono h).trans ((close_le_cut D _ _ ht).2 hfs)
  have hclose : cutClose C s ≤ s := by
    apply (hp _).1
    apply (close_le_cut D _ _ ht).1
    rw [hcompat]
    exact (close_le_cut D _ _ ht).2 hfs
  have hfix : cutClose C s = s := le_antisymm hclose (close_extensive C s)
  exact ⟨s,(close_fixed_iff C hc s).1 hfix,hp⟩

theorem pull_exact_iff (C : Set A) (D : Set B) (f : A → B)
    (hc : MeetClosed C) :
    PullClosed C D f ↔
      (∀ a, cutClose D (f (cutClose C a)) = cutClose D (f a)) ∧
      Monotone (cutClose D ∘ f) ∧
      (∀ S : Set A, cutClose D (f (sSup S)) =
        cutClose D (sSup (f '' S))) := by
  constructor
  · intro h
    refine ⟨pull_compatible C D f h,?_,pull_preserves_sup C D f h⟩
    intro a b hab
    exact pull_preserves_order C D f h (close_mono C hab)
  · rintro ⟨a,b,c⟩
    exact pull_necessity C D f hc a b c

theorem closed_residual_test (C : Set A) (D : Set B) (f : A → B)
    {s : A} {t : B} (hs : s ∈ C) (ht : t ∈ D) (hp : Principal f t s) (a : A) :
    cutClose D (f (cutClose C a)) ≤ t ↔ a ≤ s := by
  rw [close_le_cut D _ _ ht,hp _,close_le_cut C _ _ hs]

end Pull

section Product
variable {A : Type u} {B : Type v} {C : Type w}
variable [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]

theorem mixed_product_close (CA : Set A) (CB : Set B) (CC : Set C)
    (m : A → B → C)
    (hA : ∀ b, PullClosed CA CC (fun a => m a b))
    (hB : ∀ a, PullClosed CB CC (m a)) (a : A) (b : B) :
    cutClose CC (m (cutClose CA a) (cutClose CB b)) = cutClose CC (m a b) := by
  rw [pull_compatible CA CC (fun x => m x (cutClose CB b)) (hA _) a,
    pull_compatible CB CC (m a) (hB _) b]

theorem mixed_product_nucleus (CA : Set A) (CB : Set B) (CC : Set C)
    (m : A → B → C)
    (hA : ∀ b, PullClosed CA CC (fun a => m a b))
    (hB : ∀ a, PullClosed CB CC (m a)) (a : A) (b : B) :
    m (cutClose CA a) (cutClose CB b) ≤ cutClose CC (m a b) := by
  rw [← mixed_product_close CA CB CC m hA hB a b]
  exact close_extensive CC _

end Product

section Coherence
variable {A : Type u} {I : Type v} [CompleteLattice A]

def EqCuts (L R : I → A) : Set A :=
  {t | ∀ i, L i ≤ t ↔ R i ≤ t}

def DirCuts (L R : I → A) : Set A :=
  {t | ∀ i, R i ≤ t → L i ≤ t}

theorem eqCuts_meetClosed (L R : I → A) : MeetClosed (EqCuts L R) := by
  intro T hs i
  simp only [le_sInf_iff]
  constructor
  · intro H t ht
    exact (hs ht i).1 (H t ht)
  · intro H t ht
    exact (hs ht i).2 (H t ht)

theorem dirCuts_meetClosed (L R : I → A) : MeetClosed (DirCuts L R) := by
  intro T hs i H
  apply le_sInf
  intro t ht
  exact hs ht i (sInf_le ht |>.trans' H)

theorem equality_protected_iff (C : Set A) (L R : I → A) :
    (∀ i, cutClose C (L i) = cutClose C (R i)) ↔ C ⊆ EqCuts L R := by
  constructor
  · intro H t ht i
    exact (close_eq_iff_tests C).1 (H i) t ht
  · intro H i
    exact (close_eq_iff_tests C).2 (fun t ht => H ht i)

theorem direction_protected_iff (C : Set A) (L R : I → A) :
    (∀ i, cutClose C (L i) ≤ cutClose C (R i)) ↔ C ⊆ DirCuts L R := by
  constructor
  · intro H t ht i
    exact (close_order_iff C).1 (H i) t ht
  · intro H i
    exact (close_order_iff C).2 (fun t ht => H ht i)

end Coherence

-- A typed graph of actual hom spaces and actual unary contexts. Backward maps are not assumed total.
section Safe
variable {S : Type u} (V : S → Type v) [∀ i, CompleteLattice (V i)]
variable (E : S → S → Type w)
variable (run : ∀ {i j}, E i j → V i → V j)
variable (Local : ∀ i, Set (V i))

def Good : ℕ → ∀ i, Set (V i)
  | 0, i => Local i
  | n+1, i => {t | t ∈ Local i ∧
      ∀ j (e : E j i), ∃ s ∈ Good n j, Principal (run e) t s}

def SafeCut (i : S) : Set (V i) := {t | ∀ n, t ∈ Good V E run Local n i}

theorem good_meetClosed (h : ∀ i, MeetClosed (Local i)) (n : ℕ) (i : S) :
    MeetClosed (Good V E run Local n i) := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    intro T hT
    refine ⟨h i T (fun t ht => (hT ht).1),?_⟩
    intro j e
    let R := {s : V j | ∃ t ∈ T, Principal (run e) t s}
    have hR : R ⊆ Good V E run Local n j := by
      rintro s ⟨t,ht,hp⟩
      obtain ⟨s',hs',hp'⟩ := (hT ht).2 j e
      rwa [principal_unique hp hp']
    refine ⟨sInf R,ih j R hR,?_⟩
    apply principal_meet (run e) T R
    · intro t ht
      obtain ⟨s,hs,hp⟩ := (hT ht).2 j e
      exact ⟨s,⟨t,ht,hp⟩,hp⟩
    · intro s hs; exact hs

theorem safe_meetClosed (h : ∀ i, MeetClosed (Local i)) (i : S) :
    MeetClosed (SafeCut V E run Local i) := by
  intro T ht n
  exact good_meetClosed V E run Local h n i T (fun _ hx => ht hx n)

theorem safe_local (i : S) {t : V i} (ht : t ∈ SafeCut V E run Local i) :
    t ∈ Local i := ht 0

theorem safe_pullback {i j : S} (e : E j i) {t : V i}
    (ht : t ∈ SafeCut V E run Local i) :
    ∃ s ∈ SafeCut V E run Local j, Principal (run e) t s := by
  obtain ⟨s,hs,hp⟩ := (ht 1).2 j e
  refine ⟨s,?_,hp⟩
  intro n
  obtain ⟨s',hs',hp'⟩ := (ht (n+1)).2 j e
  rwa [principal_unique hp hp']

def Lawful (F : ∀ i, Set (V i)) : Prop :=
  (∀ i, MeetClosed (F i)) ∧
  (∀ i, F i ⊆ Local i) ∧
  (∀ i j (e : E j i), PullClosed (F j) (F i) (run e))

theorem safe_lawful (h : ∀ i, MeetClosed (Local i)) :
    Lawful V E run Local (SafeCut V E run Local) :=
  ⟨safe_meetClosed V E run Local h,
    fun i _ ht => safe_local V E run Local i ht,
    fun _ _ e _ ht => safe_pullback V E run Local e ht⟩

theorem lawful_good (F : ∀ i, Set (V i))
    (h : Lawful V E run Local F) (n : ℕ) (i : S) :
    F i ⊆ Good V E run Local n i := by
  induction n generalizing i with
  | zero => exact h.2.1 i
  | succ n ih =>
    intro t ht
    refine ⟨h.2.1 i ht,?_⟩
    intro j e
    obtain ⟨s,hs,hp⟩ := h.2.2 i j e t ht
    exact ⟨s,ih j hs,hp⟩

theorem lawful_inside_safe (F : ∀ i, Set (V i))
    (h : Lawful V E run Local F) (i : S) :
    F i ⊆ SafeCut V E run Local i :=
  fun _ ht n => lawful_good V E run Local F h n i ht

theorem safe_seed_iff (h : ∀ i, MeetClosed (Local i)) (Seed : ∀ i, Set (V i)) :
    (∃ F : ∀ i, Set (V i), Lawful V E run Local F ∧ ∀ i, Seed i ⊆ F i) ↔
      ∀ i, Seed i ⊆ SafeCut V E run Local i := by
  constructor
  · rintro ⟨F,hF,hs⟩ i t ht
    exact lawful_inside_safe V E run Local F hF i (hs i ht)
  · intro hs
    exact ⟨SafeCut V E run Local,safe_lawful V E run Local h,hs⟩

def Least (Seed : ∀ i, Set (V i)) (i : S) : Set (V i) :=
  {t | ∀ F : ∀ i, Set (V i), Lawful V E run Local F →
         (∀ j, Seed j ⊆ F j) → t ∈ F i}

theorem least_contains_seed (Seed : ∀ i, Set (V i)) (i : S) :
    Seed i ⊆ Least V E run Local Seed i :=
  fun _ ht _ _ hF => hF i ht

theorem least_meetClosed (Seed : ∀ i, Set (V i)) (i : S) :
    MeetClosed (Least V E run Local Seed i) := by
  intro T hT F hF hs
  exact hF.1 i T (fun _ ht => hT ht F hF hs)

theorem least_lawful (Seed : ∀ i, Set (V i)) (h : ∀ i, MeetClosed (Local i))
    (hs : ∀ i, Seed i ⊆ SafeCut V E run Local i) :
    Lawful V E run Local (Least V E run Local Seed) := by
  have hg := safe_lawful V E run Local h
  refine ⟨least_meetClosed V E run Local Seed,?_,?_⟩
  · intro i t ht
    exact hg.2.1 i (ht _ hg hs)
  · intro i j e t ht
    obtain ⟨s,hs',hp⟩ := hg.2.2 i j e t (ht _ hg hs)
    refine ⟨s,?_,hp⟩
    intro F hF hseed
    obtain ⟨s',hs'',hp'⟩ := hF.2.2 i j e t (ht F hF hseed)
    rwa [principal_unique hp hp']

theorem least_universal (Seed F : ∀ i, Set (V i))
    (hF : Lawful V E run Local F) (hs : ∀ i, Seed i ⊆ F i) (i : S) :
    Least V E run Local Seed i ⊆ F i :=
  fun _ ht => ht F hF hs

theorem bad_seed_finite_depth (Seed : ∀ i, Set (V i)) {i : S} {t : V i}
    (ht : t ∈ Seed i) (hn : t ∉ SafeCut V E run Local i) :
    (∃ n, t ∉ Good V E run Local n i) ∧
    ¬ ∃ F : ∀ i, Set (V i), Lawful V E run Local F ∧ ∀ j, Seed j ⊆ F j := by
  classical
  refine ⟨?_,?_⟩
  · by_contra h
    apply hn
    intro n
    by_contra hn'; exact h ⟨n,hn'⟩
  · rintro ⟨F,hF,hs⟩
    exact hn (lawful_inside_safe V E run Local F hF i (hs i ht))

-- Constructive description of the least family: finite actual backward paths, then arbitrary meets.
inductive Reached (Seed : ∀ i, Set (V i)) : (i : S) → V i → Prop
  | seed {i t} : t ∈ Seed i → Reached Seed i t
  | pull {i j t s} (e : E j i) : Reached Seed i t →
      Principal (run e) t s → Reached Seed j s

def ReachedSet (Seed : ∀ i, Set (V i)) (i : S) : Set (V i) :=
  {t | Reached V E run Seed i t}

theorem reached_inside_lawful (Seed F : ∀ i, Set (V i))
    (hF : Lawful V E run Local F) (hs : ∀ i, Seed i ⊆ F i)
    {i : S} {t : V i} (hr : Reached V E run Seed i t) : t ∈ F i := by
  induction hr with
  | seed h => exact hs _ h
  | pull e _ hp ih =>
    obtain ⟨s,hs,hp'⟩ := hF.2.2 _ _ e _ ih
    rwa [principal_unique hp hp']

def MeetHull (Seed : ∀ i, Set (V i)) (i : S) : Set (V i) :=
  {t | cutClose (ReachedSet V E run Seed i) t = t}

theorem meetHull_closed (Seed : ∀ i, Set (V i)) (i : S) :
    MeetClosed (MeetHull V E run Seed i) := by
  intro T hT
  change cutClose (ReachedSet V E run Seed i) (sInf T) = sInf T
  apply le_antisymm _ (close_extensive _ _)
  apply le_sInf
  intro t ht
  have eq : cutClose (ReachedSet V E run Seed i) t = t := hT ht
  rw [← eq]
  exact close_mono _ (sInf_le ht)

theorem reached_in_hull (Seed : ∀ i, Set (V i)) (i : S) :
    ReachedSet V E run Seed i ⊆ MeetHull V E run Seed i := by
  intro t ht
  exact le_antisymm ((close_le_cut _ _ _ ht).2 le_rfl) (close_extensive _ _)

theorem meetHull_lawful (Seed : ∀ i, Set (V i))
    (h : ∀ i, MeetClosed (Local i)) (hs : ∀ i, Seed i ⊆ SafeCut V E run Local i) :
    Lawful V E run Local (MeetHull V E run Seed) := by
  have hl := safe_lawful V E run Local h
  have hr (i : S) : ReachedSet V E run Seed i ⊆ SafeCut V E run Local i :=
    fun _ ht => reached_inside_lawful V E run Local Seed _ hl hs ht
  refine ⟨meetHull_closed V E run Seed,?_,?_⟩
  · intro i t ht
    have eq : cutClose (ReachedSet V E run Seed i) t = t := ht
    rw [← eq]
    exact h i _ (fun _ hx => safe_local V E run Local i (hr i hx.1))
  · intro i j e t ht
    let U : Set (V i) := {u | u ∈ ReachedSet V E run Seed i ∧ t ≤ u}
    let R : Set (V j) := {s | ∃ u ∈ U, Principal (run e) u s}
    have hR : R ⊆ ReachedSet V E run Seed j := by
      rintro s ⟨u,hu,hp⟩
      exact Reached.pull e hu.1 hp
    have eq : sInf U = t := ht
    refine ⟨sInf R,?_,?_⟩
    · change cutClose (ReachedSet V E run Seed j) (sInf R) = sInf R
      apply le_antisymm _ (close_extensive _ _)
      exact le_sInf fun r hmem => (close_le_cut _ _ _ (hR hmem)).2 (sInf_le hmem)
    · rw [← eq]
      apply principal_meet (run e) U R
      · intro u hu
        obtain ⟨s,hS,hp⟩ := safe_pullback V E run Local e (hr i hu.1)
        exact ⟨s,⟨u,hu,hp⟩,hp⟩
      · intro s hs
        exact hs

theorem least_eq_meetHull (Seed : ∀ i, Set (V i))
    (h : ∀ i, MeetClosed (Local i)) (hs : ∀ i, Seed i ⊆ SafeCut V E run Local i)
    (i : S) :
    Least V E run Local Seed i = MeetHull V E run Seed i := by
  apply Set.Subset.antisymm
  · exact least_universal V E run Local Seed _ (meetHull_lawful V E run Local Seed h hs)
      (fun j t ht => reached_in_hull V E run Seed j (Reached.seed ht)) i
  · intro t ht F hF hsF
    have eq : cutClose (ReachedSet V E run Seed i) t = t := ht
    rw [← eq]
    exact hF.1 i _ (fun _ hmem => reached_inside_lawful V E run Local Seed F hF hsF hmem.1)

theorem good_decreasing (n : ℕ) (i : S) :
    Good V E run Local (n+1) i ⊆ Good V E run Local n i := by
  induction n generalizing i with
  | zero => exact fun _ ht => ht.1
  | succ n ih =>
    intro t ht
    refine ⟨ht.1,?_⟩
    intro j e
    obtain ⟨s,hs,hp⟩ := ht.2 j e
    exact ⟨s,ih j hs,hp⟩

end Safe

-- Explicit typed residuals for a product of target hom spaces with an actual family of left actions.
section Residuals
variable {P : Type u} {Q : Type v}
variable (X : Q → Type w) (Z : Q → P → Type z)
variable [∀ q, CompleteLattice (X q)] [∀ q p, CompleteLattice (Z q p)]

theorem path_residual (T : ∀ q p, X q → Z q p)
    (R : ∀ q p, Z q p → X q)
    (hadj : ∀ q p a b, T q p a ≤ b ↔ a ≤ R q p b)
    (B : ∀ q p, Z q p) (a : ∀ q, X q) :
    (∀ q p, T q p (a q) ≤ B q p) ↔
      ∀ q, a q ≤ ⨅ p, R q p (B q p) := by
  constructor
  · intro h q
    exact le_iInf fun p => (hadj q p _ _).1 (h q p)
  · intro h q p
    exact (hadj q p _ _).2 ((h q).trans (iInf_le _ p))

theorem path_residual_greatest (T : ∀ q p, X q → Z q p)
    (R : ∀ q p, Z q p → X q)
    (hadj : ∀ q p a b, T q p a ≤ b ↔ a ≤ R q p b)
    (B : ∀ q p, Z q p) :
    (∀ q p, T q p (⨅ p', R q p' (B q p')) ≤ B q p) ∧
      ∀ a : ∀ q, X q, (∀ q p, T q p (a q) ≤ B q p) →
        ∀ q, a q ≤ ⨅ p, R q p (B q p) :=
  ⟨(path_residual X Z T R hadj B _).2 (fun _ => le_rfl),
    fun a h => (path_residual X Z T R hadj B a).1 h⟩

theorem composed_principal {A : Type u} {B : Type v} {C : Type w}
    [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]
    (f : A → B) (g : B → C) {a : A} {b : B} {c : C}
    (hf : Principal f b a) (hg : Principal g c b) :
    Principal (g ∘ f) c a := by
  intro x
  exact (hg (f x)).trans (hf x)

end Residuals

section TypedComposition

variable {O : Type u} (H : O → O → Type v)
variable [∀ x y, CompleteLattice (H x y)]

structure QuantaloidData where
  ident : ∀ x, H x x
  comp : ∀ {x y z}, H x y → H y z → H x z
  idL : ∀ {x y} (a : H x y), comp (ident x) a = a
  idR : ∀ {x y} (a : H x y), comp a (ident y) = a
  assoc : ∀ {x y z w} (a : H x y) (b : H y z) (c : H z w),
    comp (comp a b) c = comp a (comp b c)

namespace QuantaloidData
variable {H} (Q : QuantaloidData H)
variable (C : ∀ x y, Set (H x y))

def Stable : Prop :=
  (∀ {x y z} (b : H y z), PullClosed (C x y) (C x z) (fun a => Q.comp a b)) ∧
  (∀ {x y z} (a : H x y), PullClosed (C y z) (C x z) (Q.comp a))

def qcomp {x y z} (a : H x y) (b : H y z) := cutClose (C x z) (Q.comp a b)
def qid (x : O) := cutClose (C x x) (Q.ident x)

theorem qcomp_stable (hs : Q.Stable C) {x y z} (a : H x y) (b : H y z) :
    Q.qcomp C (cutClose (C x y) a) (cutClose (C y z) b) = Q.qcomp C a b :=
  mixed_product_close _ _ _ Q.comp hs.1 hs.2 a b

theorem qcomp_assoc (hs : Q.Stable C) {x y z w}
    (a : H x y) (b : H y z) (c : H z w) :
    Q.qcomp C (Q.qcomp C a b) c = Q.qcomp C a (Q.qcomp C b c) := by
  unfold qcomp
  rw [pull_compatible (C x z) (C x w) (fun a => Q.comp a c) (hs.1 c),
    pull_compatible (C y w) (C x w) (Q.comp a) (hs.2 a),Q.assoc]

theorem qid_left (hs : Q.Stable C) {x y} (a : H x y) :
    Q.qcomp C (Q.qid C x) a = cutClose (C x y) a := by
  unfold qcomp qid
  rw [pull_compatible (C x x) (C x y) (fun z => Q.comp z a) (hs.1 a),Q.idL]

theorem qid_right (hs : Q.Stable C) {x y} (a : H x y) :
    Q.qcomp C a (Q.qid C y) = cutClose (C x y) a := by
  unfold qcomp qid
  rw [pull_compatible (C y y) (C x y) (Q.comp a) (hs.2 a),Q.idR]

theorem qcomp_left_join (hs : Q.Stable C) {x y z}
    (A : Set (H x y)) (b : H y z) :
    Q.qcomp C (cutClose (C x y) (sSup A)) b =
      cutClose (C x z) (sSup ((fun a => Q.qcomp C a b) '' A)) := by
  unfold qcomp
  rw [pull_compatible (C x y) (C x z) (fun a => Q.comp a b) (hs.1 b),
    pull_preserves_sup (C x y) (C x z) (fun a => Q.comp a b) (hs.1 b)]
  rw [← close_image_sup (C x z) ((fun a => Q.comp a b) '' A)]
  simp [Set.image_image]

theorem qcomp_right_join (hs : Q.Stable C) {x y z}
    (a : H x y) (B : Set (H y z)) :
    Q.qcomp C a (cutClose (C y z) (sSup B)) =
      cutClose (C x z) (sSup (Q.qcomp C a '' B)) := by
  unfold qcomp
  rw [pull_compatible (C y z) (C x z) (Q.comp a) (hs.2 a),
    pull_preserves_sup (C y z) (C x z) (Q.comp a) (hs.2 a)]
  rw [← close_image_sup (C x z) (Q.comp a '' B)]
  simp [Set.image_image]

theorem residual_is_protected_left (hs : Q.Stable C) {x y z} (b : H y z)
    {t : H x z} {a : H x y} (ht : t ∈ C x z)
    (hp : Principal (fun r => Q.comp r b) t a) : a ∈ C x y := by
  obtain ⟨a',ha',hp'⟩ := hs.1 b t ht
  rwa [principal_unique hp hp']

theorem residual_is_protected_right (hs : Q.Stable C) {x y z} (a : H x y)
    {t : H x z} {b : H y z} (ht : t ∈ C x z)
    (hp : Principal (Q.comp a) t b) : b ∈ C y z := by
  obtain ⟨b',hb',hp'⟩ := hs.2 a t ht
  rwa [principal_unique hp hp']

end QuantaloidData
end TypedComposition

section QuotientRepresentation
variable {A : Type u} {B : Type v} [CompleteLattice A] [CompleteLattice B]

theorem adjoint_mono (q : A → B) (r : B → A)
    (h : ∀ a b, q a ≤ b ↔ a ≤ r b) : Monotone r := by
  intro a b hab
  exact (h _ _).1 (((h _ _).2 le_rfl).trans hab)

theorem adjoint_image_meet (q : A → B) (r : B → A)
    (h : ∀ a b, q a ≤ b ↔ a ≤ r b) : MeetClosed (Set.range r) := by
  intro T ht
  let Bset := {b : B | r b ∈ T}
  have hp : Principal q (sInf Bset) (sInf T) := by
    apply principal_meet q Bset T
    · intro b hb
      exact ⟨r b,hb,fun a => h a b⟩
    · intro a ha
      obtain ⟨b,rfl⟩ := ht ha
      exact ⟨b,ha,fun x => h x b⟩
  exact ⟨sInf Bset,principal_unique (fun a => h a (sInf Bset)) hp⟩

theorem close_adjoint_image (q : A → B) (r : B → A)
    (h : ∀ a b, q a ≤ b ↔ a ≤ r b) (a : A) :
    cutClose (Set.range r) a = r (q a) := by
  apply le_antisymm
  · exact (close_le_cut _ _ _ (show r (q a) ∈ Set.range r from ⟨q a,rfl⟩)).2 ((h a (q a)).1 le_rfl)
  · apply le_sInf
    rintro t ⟨⟨b,rfl⟩,hab⟩
    exact adjoint_mono q r h ((h _ _).2 hab)

theorem surjective_adjunction_exact (q : A → B) (r : B → A)
    (h : ∀ a b, q a ≤ b ↔ a ≤ r b) (hs : Function.Surjective q) (b : B) :
    q (r b) = b := by
  apply le_antisymm ((h _ _).2 le_rfl)
  obtain ⟨a,rfl⟩ := hs b
  exact (h _ _).2 (((h a (q a)).1 le_rfl).trans ((h (r (q a)) (q (r (q a)))).1 le_rfl))

theorem adjoint_kernel (q : A → B) (r : B → A)
    (h : ∀ a b, q a ≤ b ↔ a ≤ r b) (hs : Function.Surjective q) {a a' : A} :
    q a = q a' ↔ cutClose (Set.range r) a = cutClose (Set.range r) a' := by
  rw [close_adjoint_image q r h,close_adjoint_image q r h]
  constructor
  · intro e; rw [e]
  · intro e
    have z := congrArg q e
    rwa [surjective_adjunction_exact q r h hs, surjective_adjunction_exact q r h hs] at z

end QuotientRepresentation

-- A genuine noncommutative word algebra: the equal-letter-count submonoid gives a lax two-valued converter.
def BalancedWord (w : List Bool) : Prop := w.count false = w.count true

theorem balanced_nil : BalancedWord [] := rfl

theorem balanced_append {a b : List Bool} (ha : BalancedWord a) (hb : BalancedWord b) :
    BalancedWord (a ++ b) := by
  unfold BalancedWord at *
  rw [List.count_append,List.count_append,ha,hb]

theorem balanced_block (n m : ℕ) :
    BalancedWord (List.replicate n false ++ List.replicate m true) ↔ n = m := by
  simp [BalancedWord,List.count_append,List.count_replicate]

theorem no_finite_balanced_grade {G : Type u} [Finite G]
    (g : List Bool → G) (mul : G → G → G)
    (hm : ∀ a b, g (a ++ b) = mul (g a) (g b))
    (obs : G → Prop)
    (ho : ∀ a, obs (g a) ↔ BalancedWord a) : False := by
  have inj : Function.Injective (fun n : ℕ => g (List.replicate n false)) := by
    intro n m he
    change g (List.replicate n false) = g (List.replicate m false) at he
    have eq :
        g (List.replicate n false ++ List.replicate n true) =
          g (List.replicate m false ++ List.replicate n true) := by
      rw [hm,hm,he]
    have H : obs (g (List.replicate n false ++ List.replicate n true)) :=
      (ho _).2 ((balanced_block n n).2 rfl)
    rw [eq,ho] at H
    exact ((balanced_block m n).1 H).symm
  exact Infinite.not_finite (Finite.of_injective _ inj)

def WordHit (S : Set (List Bool)) : Prop := ∃ a ∈ S, BalancedWord a

def WordProduct (S T : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ a ∈ S, ∃ b ∈ T, a ++ b = w}

theorem word_hit_lax (S T : Set (List Bool)) :
    WordHit S → WordHit T → WordHit (WordProduct S T) := by
  rintro ⟨a,ha,hba⟩ ⟨b,hb,hbb⟩
  exact ⟨a++b,⟨a,ha,b,hb,rfl⟩,balanced_append hba hbb⟩

theorem word_hit_union (S : Set (Set (List Bool))) :
    WordHit (⋃₀ S) ↔ ∃ T ∈ S, WordHit T := by
  constructor
  · rintro ⟨a,⟨T,hT,ha⟩,hb⟩
    exact ⟨T,hT,a,ha,hb⟩
  · rintro ⟨T,hT,a,ha,hb⟩
    exact ⟨a,⟨T,hT,ha⟩,hb⟩

theorem word_hit_unit : WordHit {[]} := ⟨[],rfl,balanced_nil⟩

section RouteNormalForms
variable {P : Type u} {A : Type v} [Monoid P] [Monoid A]
variable (T : P → A → A)

def routeMul (a b : P × A) : P × A :=
  (a.1 * b.1, T b.1 a.2 * b.2)

theorem route_normal_assoc
    (ht : ∀ p q a, T (p*q) a = T q (T p a))
    (hm : ∀ p a b, T p (a*b) = T p a * T p b)
    (a b c : P × A) :
    routeMul T (routeMul T a b) c = routeMul T a (routeMul T b c) := by
  apply Prod.ext
  · exact mul_assoc _ _ _
  · change T c.1 (T b.1 a.2 * b.2) * c.2 =
      T (b.1*c.1) a.2 * (T c.1 b.2 * c.2)
    rw [hm,ht,mul_assoc]

theorem route_assoc_forces_mul
    (hid : ∀ a, T 1 a = a)
    (ha : ∀ a b c, routeMul T (routeMul T a b) c = routeMul T a (routeMul T b c))
    (p : P) (a b : A) :
    T p (a*b) = T p a * T p b := by
  have h := congrArg Prod.snd (ha (1,a) (1,b) (p,1))
  change T p (T 1 a * b) * 1 = T (1*p) a * (T p b * 1) at h
  simpa only [hid,mul_one,one_mul] using h

theorem route_left_unit_forces_unit
    (he : ∀ x, routeMul T (1,1) x = x) (p : P) :
    T p 1 = 1 := by
  have h := congrArg Prod.snd (he (p,1))
  change T p 1 * 1 = 1 at h
  simpa using h

theorem route_normal_units (hid : ∀ a, T 1 a = a) (hu : ∀ p, T p 1 = 1)
    (a : P × A) :
    routeMul T (1,1) a = a ∧ routeMul T a (1,1) = a := by
  constructor
  · apply Prod.ext <;> simp [routeMul,hu]
  · apply Prod.ext <;> simp [routeMul,hid]

end RouteNormalForms

end Prism.Quantaloidal
