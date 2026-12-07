import Mathlib

namespace NativeLogicalRecognition

section Profiles
variable {X I : Type*}

def PosLe (g : I → X → Prop) (x y : X) : Prop :=
  ∀ i, g i x → g i y

def ProfileEq (g : I → X → Prop) (x y : X) : Prop :=
  ∀ i, g i x ↔ g i y

def PosSep (g : I → X → Prop) (S : Set X) (J : Finset I) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ∃ i ∈ J, g i x ∧ ¬ g i y

def PositiveDNF (g : I → X → Prop) (K : Finset (Finset I)) (x : X) : Prop :=
  ∃ J ∈ K, ∀ i ∈ J, g i x

theorem pos_refl (g : I → X → Prop) (x : X) : PosLe g x x :=
  fun _ h => h

theorem pos_trans (g : I → X → Prop) {x y z : X}
    (h : PosLe g x y) (h' : PosLe g y z) : PosLe g x z :=
  fun i hx => h' i (h i hx)

theorem profile_eq_iff_both (g : I → X → Prop) (x y : X) :
    ProfileEq g x y ↔ PosLe g x y ∧ PosLe g y x := by
  constructor
  · intro h
    exact ⟨fun i hi => (h i).mp hi,fun i hi => (h i).mpr hi⟩
  · rintro ⟨h,h'⟩ i; exact ⟨h i,h' i⟩

theorem dnf_monotone (g : I → X → Prop) (K : Finset (Finset I)) {x y : X}
    (h : PosLe g x y) (hK : PositiveDNF g K x) : PositiveDNF g K y := by
  obtain ⟨J,hJ,hx⟩ := hK
  exact ⟨J,hJ,fun i hi => h i (hx i hi)⟩

theorem dnf_support (g : I → X → Prop) (S : Set X) (K : Finset (Finset I))
    (h : ∀ x, x ∈ S ↔ PositiveDNF g K x) :
    ∃ J : Finset I, PosSep g S J := by
  classical
  refine ⟨K.biUnion id,?_⟩
  intro x hx y hy
  obtain ⟨L,hL,hxL⟩ := (h x).mp hx
  by_contra hn
  apply hy
  apply (h y).mpr
  refine ⟨L,hL,?_⟩
  intro i hi
  by_contra hny
  exact hn ⟨i,Finset.mem_biUnion.mpr ⟨L,hL,hi⟩,hxL i hi,hny⟩

theorem support_dnf (g : I → X → Prop) (S : Set X) (J : Finset I)
    (h : PosSep g S J) :
    ∃ K : Finset (Finset I), (∀ L ∈ K, L ⊆ J) ∧
      ∀ x, x ∈ S ↔ PositiveDNF g K x := by
  classical
  let K := J.powerset.filter (fun L => ∃ x ∈ S, L = J.filter (fun i => g i x))
  refine ⟨K,?_,?_⟩
  · intro L hL
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
  · intro x
    constructor
    · intro hx
      refine ⟨J.filter (fun i => g i x),?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),x,hx,rfl⟩
      · intro i hi; exact (Finset.mem_filter.mp hi).2
    · rintro ⟨L,hL,hxL⟩
      obtain ⟨y,hy,e⟩ := (Finset.mem_filter.mp hL).2
      by_contra hn
      obtain ⟨i,hi,hit,hnit⟩ := h y hy x hn
      exact hnit (hxL i (e.symm ▸ Finset.mem_filter.mpr ⟨hi,hit⟩))

theorem dnf_iff_finite_positive_separator (g : I → X → Prop) (S : Set X) :
    (∃ K : Finset (Finset I), ∀ x, x ∈ S ↔ PositiveDNF g K x) ↔
    ∃ J : Finset I, PosSep g S J := by
  constructor
  · rintro ⟨K,h⟩; exact dnf_support g S K h
  · rintro ⟨J,h⟩
    obtain ⟨K,_,hK⟩ := support_dnf g S J h
    exact ⟨K,hK⟩

theorem finite_all_tests_dnf (g : I → X → Prop) (S : Set X) [Finite I]
    (h : ∀ x ∈ S, ∀ y, PosLe g x y → y ∈ S) :
    ∃ K : Finset (Finset I), ∀ x, x ∈ S ↔ PositiveDNF g K x := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  apply (dnf_iff_finite_positive_separator g S).mpr
  refine ⟨Finset.univ,?_⟩
  intro x hx y hy
  by_contra hn
  apply hy
  apply h x hx y
  intro i hi
  by_contra hny
  exact hn ⟨i,Finset.mem_univ i,hi,hny⟩

def Signed (g : I → X → Prop) (i : I × Bool) (x : X) : Prop :=
  if i.2 then g i.1 x else ¬ g i.1 x

theorem signed_domination_is_equality (g : I → X → Prop) (x y : X) :
    PosLe (Signed g) x y ↔ ProfileEq g x y := by
  classical
  constructor
  · intro h i
    constructor
    · intro hi; exact h (i,true) hi
    · intro hi
      by_contra hn
      exact (h (i,false) hn) hi
  · intro h i
    cases i with
    | mk j b =>
      cases b <;> simp [Signed,h j]

theorem finite_boolean_separator (g : I → X → Prop) (S : Set X) [Finite I]
    (h : ∀ x ∈ S, ∀ y, ProfileEq g x y → y ∈ S) :
    ∃ K : Finset (Finset (I × Bool)), ∀ x, x ∈ S ↔ PositiveDNF (Signed g) K x := by
  apply finite_all_tests_dnf
  intro x hx y hy
  exact h x hx y ((signed_domination_is_equality g x y).mp hy)

def InfPos (g : I → X → Prop) (S : Set X) (y : X) : Prop :=
  ∃ x ∈ S, PosLe g x y

theorem infpos_exact (g : I → X → Prop) (S : Set X) :
    (∀ y, y ∈ S ↔ InfPos g S y) ↔ (∀ x ∈ S, ∀ y, PosLe g x y → y ∈ S) := by
  constructor
  · intro h x hx y he; exact (h y).mpr ⟨x,hx,he⟩
  · intro h y
    exact ⟨fun hy => ⟨y,hy,pos_refl g y⟩,fun ⟨x,hx,he⟩ => h x hx y he⟩

theorem infboolean_exact (g : I → X → Prop) (S : Set X) :
    (∀ y, y ∈ S ↔ InfPos (Signed g) S y) ↔
    (∀ x ∈ S, ∀ y, ProfileEq g x y → y ∈ S) := by
  rw [infpos_exact]
  simp only [signed_domination_is_equality]

def CommonTest (g : I → X → Prop) (S : Set X) (i : I) : Prop :=
  ∀ x ∈ S, g i x

theorem conjunction_exact (g : I → X → Prop) (S : Set X) (J : Finset I) :
    (∀ x, x ∈ S ↔ ∀ i ∈ J, g i x) ↔
    (∀ i ∈ J, CommonTest g S i) ∧ (∀ y ∉ S, ∃ i ∈ J, ¬ g i y) := by
  classical
  constructor
  · intro h
    refine ⟨fun i hi x hx => (h x).mp hx i hi,?_⟩
    intro y hy
    by_contra hn
    apply hy
    apply (h y).mpr
    intro i hi
    by_contra h'
    exact hn ⟨i,hi,h'⟩
  · rintro ⟨h,g'⟩ x
    constructor
    · intro hx i hi; exact h i hi x hx
    · intro hx
      by_contra hn
      obtain ⟨i,hi,hni⟩ := g' x hn
      exact hni (hx i hi)

end Profiles

section LogicalRanks

variable {X Y : Type*}

def Forth (ext : X → Y → Prop) (r : Y → Y → Prop) (x x' : X) : Prop :=
  ∀ y, ext x y → ∃ y', ext x' y' ∧ r y y'

theorem forth_refl (ext : X → Y → Prop) {r : Y → Y → Prop}
    (h : Reflexive r) : Reflexive (Forth ext r) :=
  fun _ y hy => ⟨y,hy,h y⟩

theorem forth_trans (ext : X → Y → Prop) {r : Y → Y → Prop}
    (h : Transitive r) : Transitive (Forth ext r) := by
  intro x y z hxy hyz w hw
  obtain ⟨u,hu,he⟩ := hxy w hw
  obtain ⟨v,hv,hf⟩ := hyz u hu
  exact ⟨v,hv,h he hf⟩

theorem forth_mono (ext : X → Y → Prop) {r s : Y → Y → Prop}
    (h : ∀ u v,r u v → s u v) {x y : X} (hr : Forth ext r x y) :
    Forth ext s x y := by
  intro w hw
  obtain ⟨v,hv,he⟩ := hr w hw
  exact ⟨v,hv,h _ _ he⟩

def BackForth (ext : X → Y → Prop) (r : Y → Y → Prop) (x y : X) : Prop :=
  Forth ext r x y ∧ Forth ext r y x

theorem backforth_equivalence (ext : X → Y → Prop) {r : Y → Y → Prop}
    (hr : Equivalence r) : Equivalence (BackForth ext r) := by
  refine ⟨fun x => ⟨forth_refl ext hr.refl x,forth_refl ext hr.refl x⟩,?_,?_⟩
  · intro x y h; exact ⟨h.2,h.1⟩
  · intro x y z hxy hyz
    exact ⟨forth_trans ext (r := r) (fun {_ _ _} a b => hr.trans a b) hxy.1 hyz.1,
      forth_trans ext (r := r) (fun {_ _ _} a b => hr.trans a b) hyz.2 hxy.2⟩

theorem existential_preserved_by_forth (ext : X → Y → Prop) {r : Y → Y → Prop}
    (P : Y → Prop) (hp : ∀ u v,r u v → P u → P v)
    {x y : X} (h : Forth ext r x y) (hx : ∃ u,ext x u ∧ P u) :
    ∃ v,ext y v ∧ P v := by
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨v,hv,hr⟩ := h u hu
  exact ⟨v,hv,hp _ _ hr he⟩

theorem existential_exact_by_backforth (ext : X → Y → Prop) {r : Y → Y → Prop}
    (P : Y → Prop) (hp : ∀ u v,r u v → P u → P v)
    {x y : X} (h : BackForth ext r x y) :
    (∃ u,ext x u ∧ P u) ↔ ∃ v,ext y v ∧ P v :=
  ⟨existential_preserved_by_forth ext P hp h.1,existential_preserved_by_forth ext P hp h.2⟩

end LogicalRanks

section GeneratedJoins

variable {X I : Type*}
def Incl (r s : X → X → Prop) : Prop := ∀ a b, r a b → s a b
def Step (r : I → X → X → Prop) (x y : X) : Prop := ∃ i,r i x y

def Walk (r : X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | n+1 => fun x y => ∃ z, r x z ∧ Walk r n z y

theorem walk_mono {r s : X → X → Prop} (h : Incl r s) (n : ℕ) :
    Incl (Walk r n) (Walk s n) := by
  induction n with
  | zero => intro a b h'; exact h'
  | succ n ih =>
    rintro a b ⟨z,hz,h'⟩
    exact ⟨z,h _ _ hz,ih _ _ h'⟩

theorem walk_concat (r : X → X → Prop) (n m : ℕ) {x y z : X}
    (h : Walk r n x y) (h' : Walk r m y z) : Walk r (n+m) x z := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x; simpa using h'
  | succ n ih =>
    obtain ⟨u,hu,huy⟩ := h
    rw [Nat.succ_add]
    exact ⟨u,hu,ih huy⟩

theorem walk_one (r : X → X → Prop) (x y : X) :
    Walk r 1 x y ↔ r x y := by
  constructor
  · rintro ⟨z,h,rfl⟩; exact h
  · intro h; exact ⟨y,h,rfl⟩

theorem walk_reverse {r : X → X → Prop} (h : Symmetric r) (n : ℕ)
    {x y : X} (e : Walk r n x y) : Walk r n y x := by
  induction n generalizing x y with
  | zero =>
    change x = y at e
    exact e.symm
  | succ n ih =>
    obtain ⟨z,hxz,hzy⟩ := e
    have h' := walk_concat r n 1 (ih hzy) ((walk_one r z x).mpr (h hxz))
    simpa [Nat.succ_eq_add_one] using h'

def Gen (r : X → X → Prop) (x y : X) : Prop := ∃ n, Walk r n x y

theorem gen_includes (r : X → X → Prop) : Incl r (Gen r) :=
  fun x y h => ⟨1,(walk_one r x y).mpr h⟩

theorem gen_equiv {r : X → X → Prop} (hr : Symmetric r) : Equivalence (Gen r) := by
  refine ⟨fun x => ⟨0,rfl⟩,?_,?_⟩
  · rintro x y ⟨n,h⟩; exact ⟨n,walk_reverse hr n h⟩
  · rintro x y z ⟨n,h⟩ ⟨m,h'⟩; exact ⟨n+m,walk_concat r n m h h'⟩

theorem walk_inside {r s : X → X → Prop} (h : Incl r s) (hs : Equivalence s) (n : ℕ) :
    Incl (Walk r n) s := by
  induction n with
  | zero => rintro x y rfl; exact hs.refl _
  | succ n ih =>
    rintro x y ⟨z,hz,h'⟩
    exact hs.trans (h _ _ hz) (ih _ _ h')

theorem gen_least {r s : X → X → Prop} (h : Incl r s) (hs : Equivalence s) :
    Incl (Gen r) s := by
  rintro x y ⟨n,hn⟩
  exact walk_inside h hs n _ _ hn

theorem step_symmetric (r : I → X → X → Prop) (h : ∀ i,Symmetric (r i)) :
    Symmetric (Step r) := by
  rintro a b ⟨i,hi⟩
  exact ⟨i,h i hi⟩

def Sweep (r : I → X → X → Prop) : List I → X → X → Prop
  | [] => Eq
  | i::is => fun x y => ∃ z,r i x z ∧ Sweep r is z y

theorem sweep_refl (r : I → X → X → Prop) (h : ∀ i,Reflexive (r i)) (L : List I) :
    Reflexive (Sweep r L) := by
  induction L with
  | nil => exact fun _ => rfl
  | cons i L ih => exact fun x => ⟨x,h i x,ih x⟩

theorem sweep_includes_factor (r : I → X → X → Prop)
    (h : ∀ i,Reflexive (r i)) (L : List I) (i : I) (hi : i ∈ L) :
    Incl (r i) (Sweep r L) := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    intro x y hr
    rcases List.mem_cons.mp hi with he | hm
    · subst j
      exact ⟨y,hr,sweep_refl r h L y⟩
    · exact ⟨x,h j x,ih hm x y hr⟩

theorem step_in_sweep (r : I → X → X → Prop) (h : ∀ i,Reflexive (r i))
    (L : List I) (hall : ∀ i,i ∈ L) : Incl (Step r) (Sweep r L) := by
  rintro x y ⟨i,hi⟩
  exact sweep_includes_factor r h L i (hall i) _ _ hi

theorem sweep_in_gen (r : I → X → X → Prop) (h : ∀ i,Symmetric (r i))
    (L : List I) : Incl (Sweep r L) (Gen (Step r)) := by
  induction L with
  | nil => rintro x y rfl; exact (gen_equiv (step_symmetric r h)).refl x
  | cons i L ih =>
    rintro x y ⟨z,hz,h'⟩
    exact (gen_equiv (step_symmetric r h)).trans (gen_includes _ _ _ ⟨i,hz⟩) (ih _ _ h')

theorem bounded_join_as_positive_sweeps (r : I → X → X → Prop)
    (hr : ∀ i,Equivalence (r i)) (L : List I) (hall : ∀ i,i ∈ L) (n : ℕ)
    (hbound : Incl (Gen (Step r)) (Walk (Step r) n)) :
    ∀ x y,Gen (Step r) x y ↔ Walk (Sweep r L) n x y := by
  intro x y
  constructor
  · intro h
    exact walk_mono (step_in_sweep r (fun i => (hr i).refl) L hall) n _ _ (hbound _ _ h)
  · intro h
    have hg := gen_equiv (step_symmetric r (fun i {_ _} e => (hr i).symm e))
    exact walk_inside (sweep_in_gen r (fun i {_ _} e => (hr i).symm e) L) hg n _ _ h

theorem gen_map_of_finite_walk {Y : Type*} (r : X → X → Prop) (s : Y → Y → Prop)
    (f : X → Y) (h : ∀ n x y, Walk r n x y ↔ Walk s n (f x) (f y)) (x y : X) :
    Gen r x y ↔ Gen s (f x) (f y) := by
  constructor
  · rintro ⟨n,hn⟩; exact ⟨n,(h n x y).mp hn⟩
  · rintro ⟨n,hn⟩; exact ⟨n,(h n x y).mpr hn⟩

end GeneratedJoins

section ExtremalQuotient

variable {X : Type*}
variable (N : Set (X → X → Prop)) (R : X → X → Prop)

def UpperHull (N : Set (X → X → Prop)) (R : X → X → Prop) (x y : X) : Prop :=
  ∀ E ∈ N, Incl R E → E x y

theorem upper_hull_equiv (hN : ∀ E ∈ N,Equivalence E) :
    Equivalence (UpperHull N R) := by
  refine ⟨fun x _ hE _ => (hN _ hE).refl x,?_,?_⟩
  · intro x y h E hE he; exact (hN E hE).symm (h E hE he)
  · intro x y z h h' E hE he; exact (hN E hE).trans (h E hE he) (h' E hE he)

theorem upper_contains : Incl R (UpperHull N R) :=
  fun x y h _ _ he => he x y h

theorem upper_least (E : X → X → Prop) (hE : E ∈ N) (hr : Incl R E) :
    Incl (UpperHull N R) E :=
  fun _ _ h => h E hE hr

theorem upper_principal_iff :
    (∃ E ∈ N, Incl R E ∧ ∀ F ∈ N, Incl R F → Incl E F) ↔
    UpperHull N R ∈ N := by
  constructor
  · rintro ⟨E,hE,hr,hmin⟩
    have eq : E = UpperHull N R := by
      funext x y; apply propext
      exact ⟨fun h F hf hrf => hmin F hf hrf x y h,fun h => h E hE hr⟩
    rwa [← eq]
  · intro h
    exact ⟨UpperHull N R,h,upper_contains N R,fun E hE he => upper_least N R E hE he⟩

def AllowedStep (N : Set (X → X → Prop)) (R : X → X → Prop) (x y : X) : Prop :=
  ∃ E ∈ N, Incl E R ∧ E x y

def LowerHull (N : Set (X → X → Prop)) (R : X → X → Prop) : X → X → Prop :=
  Gen (AllowedStep N R)

theorem lower_hull_equiv (hN : ∀ E ∈ N,Equivalence E) :
    Equivalence (LowerHull N R) := by
  apply gen_equiv
  rintro a b ⟨E,he,hr,h⟩
  exact ⟨E,he,hr,(hN E he).symm h⟩

theorem lower_inside (hR : Equivalence R) : Incl (LowerHull N R) R :=
  gen_least (fun _ _ ⟨_,_,he,h⟩ => he _ _ h) hR

theorem lower_contains (E : X → X → Prop) (hE : E ∈ N) (hr : Incl E R) :
    Incl E (LowerHull N R) :=
  fun _ _ h => gen_includes _ _ _ ⟨E,hE,hr,h⟩

theorem lower_principal_iff (hR : Equivalence R) (hN : ∀ E ∈ N,Equivalence E) :
    (∃ E ∈ N, Incl E R ∧ ∀ F ∈ N, Incl F R → Incl F E) ↔
    LowerHull N R ∈ N := by
  constructor
  · rintro ⟨E,hE,hr,hmax⟩
    have eq : E = LowerHull N R := by
      funext x y
      apply propext
      exact ⟨lower_contains N R E hE hr x y,
        gen_least (fun a b ⟨F,hF,hFR,h⟩ => hmax F hF hFR a b h) (hN E hE) x y⟩
    rwa [← eq]
  · intro h
    exact ⟨LowerHull N R,h,lower_inside N R hR,fun E hE he => lower_contains N R E hE he⟩

end ExtremalQuotient

section InfiniteWitnesses

variable {X I : Type*} (r : I → X → X → Prop)

def FullMatch (r : I → X → X → Prop) (l : I → X) : Prop :=
  ∃ x,∀ i,r i (l i) x

def FiniteMatch (r : I → X → X → Prop) (l : I → X) : Prop :=
  ∀ J : Finset I, ∃ x,∀ i ∈ J,r i (l i) x

def FiberCompact (r : I → X → X → Prop) : Prop :=
  ∀ l,FiniteMatch r l → FullMatch r l

def LocalMatch (edge : I → I → Prop) (s : I → I → X → X → Prop) (l : I → X) : Prop :=
  ∀ i j,edge i j → s i j (l i) (l j)

theorem full_implies_finite (l : I → X) (h : FullMatch r l) : FiniteMatch r l :=
  fun _ => ⟨Classical.choose h,fun i _ => Classical.choose_spec h i⟩

theorem finite_implies_local (edge : I → I → Prop) (s : I → I → X → X → Prop)
    (hS : ∀ i j,Equivalence (s i j))
    (h₁ : ∀ i j,Incl (r i) (s i j)) (h₂ : ∀ i j,Incl (r j) (s i j))
    (l : I → X) (h : FiniteMatch r l) : LocalMatch edge s l := by
  classical
  intro i j _
  obtain ⟨x,hx⟩ := h {i,j}
  exact (hS i j).trans (h₁ i j _ _ (hx i (by simp)))
    ((hS i j).symm (h₂ i j _ _ (hx j (by simp))))

theorem local_exact_iff_finite_plus_compact (edge : I → I → Prop)
    (s : I → I → X → X → Prop) (hS : ∀ i j,Equivalence (s i j))
    (h₁ : ∀ i j,Incl (r i) (s i j)) (h₂ : ∀ i j,Incl (r j) (s i j)) :
    (∀ l,LocalMatch edge s l → FullMatch r l) ↔
    (∀ l,LocalMatch edge s l → FiniteMatch r l) ∧ FiberCompact r := by
  constructor
  · intro h
    exact ⟨fun l hl => full_implies_finite r l (h l hl),
      fun l hf => h l (finite_implies_local r edge s hS h₁ h₂ l hf)⟩
  · rintro ⟨h,c⟩ l hl
    exact c l (h l hl)

theorem family_identity_exact (l l' : I → X) (x x' : X)
    (hr : ∀ i,Equivalence (r i)) (hsep : ∀ a b,(∀ i,r i a b) → a=b)
    (h : ∀ i,r i (l i) x) (h' : ∀ i,r i (l' i) x')
    (he : ∀ i,r i (l i) (l' i)) : x=x' := by
  apply hsep
  intro i
  exact (hr i).trans ((hr i).symm (h i)) ((hr i).trans (he i) (h' i))

end InfiniteWitnesses

section ConcreteFailure

def MemEq (i : ℕ) (x y : Finset ℕ) : Prop := (i ∈ x ↔ i ∈ y)

theorem mem_eq_equiv (i : ℕ) : Equivalence (MemEq i) := by
  refine ⟨fun _ => Iff.rfl,fun h => h.symm,fun h h' => h.trans h'⟩

theorem finite_bits_labels_realized (l : ℕ → Finset ℕ) :
    FiniteMatch MemEq l := by
  classical
  intro J
  refine ⟨J.filter (fun i => i ∈ l i),?_⟩
  intro i hi
  simp [MemEq,hi]

theorem all_ones_missing : ¬ FullMatch MemEq (fun i => {i}) := by
  rintro ⟨x,hx⟩
  have he := Finset.exists_notMem x
  obtain ⟨j,hj⟩ := he
  apply hj
  exact (hx j).mp (by simp)

theorem bit_fibres_not_compact : ¬ FiberCompact MemEq :=
  fun h => all_ones_missing (h _ (finite_bits_labels_realized _))

theorem bit_splice_all_cuts (p : ℕ → Prop) (x y : Finset ℕ) :
    ∃ z : Finset ℕ,(∀ i,p i → MemEq i x z) ∧ (∀ i,¬ p i → MemEq i z y) := by
  classical
  let z := x.filter p ∪ y.filter (fun i => ¬ p i)
  refine ⟨z,?_,?_⟩
  · intro i hp
    simp [MemEq,z,hp]
  · intro i hp
    simp [MemEq,z,hp]

theorem bit_family_separates (x y : Finset ℕ) (h : ∀ i, MemEq i x y) : x=y :=
  Finset.ext (fun i => h i)

end ConcreteFailure

end NativeLogicalRecognition
