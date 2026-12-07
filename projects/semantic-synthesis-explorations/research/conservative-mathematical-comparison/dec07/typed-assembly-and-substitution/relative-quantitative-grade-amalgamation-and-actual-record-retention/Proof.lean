import Mathlib

namespace MixedGrade
universe u v w
section Abstract
variable {Q : Type u} [CompleteLattice Q] [Monoid Q]
variable {X : Type v} {Y : Type w}

def GradeMatrix (d : X → X → Q) : Prop :=
  (∀ x, d x x = 1) ∧ (∀ x y z, d y z * d x y ≤ d x z)

def GradeMap (d : X → X → Q) (e : Y → Y → Q) (f : X → Y) : Prop :=
  ∀ x y, d x y ≤ e (f x) (f y)

def GradeExact (d : X → X → Q) (e : Y → Y → Q) (f : X → Y) : Prop :=
  ∀ x y, d x y = e (f x) (f y)

def ProfileOK (d : X → X → Q) (p q : X → Q) : Prop :=
  (∀ i j, q j * p i ≤ d i j) ∧
  (∀ i j, p j * d i j ≤ p i) ∧
  (∀ i j, d i j * q i ≤ q j)

def extendMatrix (d : X → X → Q) (p q : X → Q) : Option X → Option X → Q
  | none, none => 1
  | some i, none => p i
  | none, some i => q i
  | some i, some j => d i j

theorem exact_profile_iff (d : X → X → Q) (p q : X → Q)
    (hTop : ∀ a : Q, a ≤ 1) :
    GradeMatrix (extendMatrix d p q) ↔ GradeMatrix d ∧ ProfileOK d p q := by
  constructor
  · intro h
    refine ⟨⟨fun i => h.1 (some i), fun i j k => h.2 (some i) (some j) (some k)⟩, ?_⟩
    exact ⟨fun i j => h.2 (some i) none (some j),
      fun i j => h.2 (some i) (some j) none,
      fun i j => h.2 none (some i) (some j)⟩
  · rintro ⟨hd,hp,hq,hr⟩
    constructor
    · intro x
      cases x with
      | none => rfl
      | some a => exact hd.1 a
    · intro x y z
      cases x <;> cases y <;> cases z
      all_goals simp only [extendMatrix,one_mul,mul_one]
      all_goals first | exact le_rfl | apply hTop | apply hp | apply hq | apply hr | apply hd.2

omit [Monoid Q] in
theorem exact_to_lower (d : X → X → Q) (e : Y → Y → Q) (f : X → Y)
    (h : GradeExact d e f) : GradeMap d e f :=
  fun i j => le_of_eq (h i j)

theorem profile_composition_necessary (d : Y → Y → Q)
    (h : GradeMatrix d) (a : X → Y) (y : Y) (p q : X → Q)
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hp : ∀ i, p i ≤ d (a i) y) (hq : ∀ i, q i ≤ d y (a i)) :
    ∀ i j, q j * p i ≤ d (a i) (a j) :=
  fun i j => le_trans (hm (hq j) (hp i)) (h.2 (a i) y (a j))

theorem profile_exact_necessary (d : Y → Y → Q)
    (h : GradeMatrix d) (a : X → Y) (y : Y) (p q : X → Q)
    (hp : ∀ i, p i = d (a i) y) (hq : ∀ i, q i = d y (a i)) :
    ProfileOK (fun i j => d (a i) (a j)) p q := by
  refine ⟨?_,?_,?_⟩
  · intro i j; rw [hp,hq]; exact h.2 (a i) y (a j)
  · intro i j; rw [hp,hp]; exact h.2 (a i) (a j) y
  · intro i j; rw [hq,hq]; exact h.2 y (a i) (a j)

def optionMap (f : X → Y) (y : Y) : Option X → Y
  | none => y
  | some i => f i

theorem extend_lower_map (d : X → X → Q) (e : Y → Y → Q)
    (p q : X → Q) (f : X → Y) (he : GradeMatrix e)
    (hf : GradeMap d e f) (y : Y)
    (hp : ∀ i, p i ≤ e (f i) y) (hq : ∀ i, q i ≤ e y (f i)) :
    GradeMap (extendMatrix d p q) e (optionMap f y) := by
  intro i j
  cases i <;> cases j
  · exact le_of_eq (he.1 y).symm
  · exact hq _
  · exact hp _
  · exact hf _ _

theorem extend_exact_map (d : X → X → Q) (e : Y → Y → Q)
    (p q : X → Q) (f : X → Y) (he : GradeMatrix e)
    (hf : GradeExact d e f) (y : Y)
    (hp : ∀ i, p i = e (f i) y) (hq : ∀ i, q i = e y (f i)) :
    GradeExact (extendMatrix d p q) e (optionMap f y) := by
  intro i j
  cases i <;> cases j
  · exact (he.1 y).symm
  · exact hq _
  · exact hp _
  · exact hf _ _

theorem optionMap_fresh (f : X → Y) (y : Y) (hf : Function.Injective f)
    (hy : ∀ i, y ≠ f i) : Function.Injective (optionMap f y) := by
  intro i j hij
  cases i <;> cases j
  · rfl
  · exact False.elim (hy _ hij)
  · exact False.elim (hy _ hij.symm)
  · exact congrArg some (hf hij)

theorem exact_map_injective_if_separated (d : X → X → Q) (e : Y → Y → Q)
    (h : GradeMatrix e) (f : X → Y) (hf : GradeExact d e f)
    (sep : ∀ x y, d x y = 1 → d y x = 1 → x = y) :
    Function.Injective f := by
  intro i j hij
  apply sep
  · rw [hf,hij]; exact h.1 _
  · rw [hf,hij]; exact h.1 _

theorem mutual_unit_same_profiles (d : X → X → Q) (h : GradeMatrix d)
    (a b : X) (hab : d a b = 1) (hba : d b a = 1) :
    (∀ x, d a x = d b x) ∧ (∀ x, d x a = d x b) := by
  constructor
  · intro x
    have h1 := h.2 a b x
    have h2 := h.2 b a x
    rw [hab,mul_one] at h1
    rw [hba,mul_one] at h2
    exact le_antisymm h2 h1
  · intro x
    have h1 := h.2 x a b
    have h2 := h.2 x b a
    rw [hab,one_mul] at h1
    rw [hba,one_mul] at h2
    exact le_antisymm h1 h2

variable {Z : Type*}

def cross (p q : Z → X → Q) (a b : Z) : Q :=
  ⨆ i : X, p b i * q a i

theorem cross_from_center (p q : Z → X → Q) (a b : Z) (i : X) :
    p b i * q a i ≤ cross p q a b :=
  le_iSup (fun i => p b i * q a i) i

theorem cross_after_p (D : X → X → Q) (p q : Z → X → Q)
    (ok : ∀ z, ProfileOK D (p z) (q z))
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hMul : ∀ (f : X → Q) (a : Q), (⨆ i, f i)*a = ⨆ i, f i*a)
    (a b : Z) (i : X) : cross p q a b * p a i ≤ p b i := by
  unfold cross
  rw [hMul]
  apply iSup_le
  intro j
  rw [mul_assoc]
  exact le_trans (hm le_rfl ((ok a).1 i j)) ((ok b).2.1 i j)

theorem cross_before_q (D : X → X → Q) (p q : Z → X → Q)
    (ok : ∀ z, ProfileOK D (p z) (q z))
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hMul : ∀ (f : X → Q) (a : Q), a*(⨆ i, f i) = ⨆ i, a*f i)
    (a b : Z) (j : X) : q b j * cross p q a b ≤ q a j := by
  unfold cross
  rw [hMul]
  apply iSup_le
  intro i
  rw [← mul_assoc]
  exact le_trans (hm ((ok b).1 i j) le_rfl) ((ok a).2.2 i j)

theorem cross_trans (D : X → X → Q) (p q : Z → X → Q)
    (ok : ∀ z, ProfileOK D (p z) (q z))
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hL : ∀ (f : X → Q) (a : Q), a*(⨆ i, f i) = ⨆ i, a*f i)
    (hR : ∀ (f : X → Q) (a : Q), (⨆ i, f i)*a = ⨆ i, f i*a)
    (a b c : Z) : cross p q b c * cross p q a b ≤ cross p q a c := by
  conv_lhs => rw [show cross p q a b = ⨆ i, p b i * q a i from rfl,hL]
  apply iSup_le
  intro i
  rw [← mul_assoc]
  exact le_trans (hm (cross_after_p D p q ok hm hR b c i) le_rfl)
    (cross_from_center p q a c i)

def parallel [DecidableEq Z] (D : X → X → Q) (p q : Z → X → Q) :
    X ⊕ Z → X ⊕ Z → Q
  | Sum.inl i, Sum.inl j => D i j
  | Sum.inl i, Sum.inr a => p a i
  | Sum.inr a, Sum.inl i => q a i
  | Sum.inr a, Sum.inr b => if a=b then 1 else cross p q a b

theorem parallel_old_exact [DecidableEq Z] (D : X → X → Q) (p q : Z → X → Q)
    (a b : X) : parallel D p q (Sum.inl a) (Sum.inl b) = D a b := rfl

theorem parallel_incoming_exact [DecidableEq Z] (D : X → X → Q) (p q : Z → X → Q)
    (i : X) (z : Z) : parallel D p q (Sum.inl i) (Sum.inr z) = p z i := rfl

theorem parallel_outgoing_exact [DecidableEq Z] (D : X → X → Q) (p q : Z → X → Q)
    (i : X) (z : Z) : parallel D p q (Sum.inr z) (Sum.inl i) = q z i := rfl

theorem parallel_grade [DecidableEq Z] (D : X → X → Q) (p q : Z → X → Q)
    (hd : GradeMatrix D) (ok : ∀ z, ProfileOK D (p z) (q z))
    (hTop : ∀ a : Q, a ≤ 1)
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hL : ∀ (f : X → Q) (a : Q), a*(⨆ i, f i) = ⨆ i, a*f i)
    (hR : ∀ (f : X → Q) (a : Q), (⨆ i, f i)*a = ⨆ i, f i*a) :
    GradeMatrix (parallel D p q) := by
  constructor
  · intro x
    cases x with
    | inl i => exact hd.1 i
    | inr a => simp [parallel]
  · intro x y z
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        cases z with
        | inl k => exact hd.2 i j k
        | inr c => exact (ok c).2.1 i j
      | inr b =>
        cases z with
        | inl k => exact (ok b).1 i k
        | inr c => 
          by_cases hbc : b=c
          · subst c
            simp [parallel]
          · simp [parallel,hbc]
            exact cross_after_p D p q ok hm hR b c i
    | inr a =>
      cases y with
      | inl j =>
        cases z with
        | inl k => exact (ok a).2.2 j k
        | inr c =>
          by_cases hac : a=c
          · subst c
            simp only [parallel]
            apply hTop
          · simp only [parallel,if_neg hac]
            exact cross_from_center p q a c j
      | inr b =>
        cases z with
        | inl k =>
          by_cases hab : a=b
          · subst b; simp [parallel]
          · simp [parallel,hab]
            exact cross_before_q D p q ok hm hL a b k
        | inr c =>
          by_cases hab : a=b
          · subst b; simp [parallel]
          by_cases hbc : b=c
          · subst c; simp [parallel,hab]
          by_cases hac : a=c
          · subst c; simp only [parallel,if_neg hab,if_neg hbc]; apply hTop
          · simp only [parallel,if_neg hab,if_neg hbc,if_neg hac]
            exact cross_trans D p q ok hm hL hR a b c

inductive WeightedPath (W : X → X → Q) : X → X → Q → Prop where
  | id (x : X) : WeightedPath W x x 1
  | edge (x y : X) : WeightedPath W x y (W x y)
  | comp {x y z : X} {p q : Q} : WeightedPath W x y p →
      WeightedPath W y z q → WeightedPath W x z (q*p)

def closure (W : X → X → Q) (a b : X) : Q :=
  ⨆ p : {p : Q // WeightedPath W a b p}, (p : Q)

theorem path_le_closure (W : X → X → Q) (a b : X) (p : Q)
    (h : WeightedPath W a b p) : p ≤ closure W a b :=
  le_iSup (fun x : {p : Q // WeightedPath W a b p} => (x : Q)) ⟨p,h⟩

theorem closure_cap_iff (W : X → X → Q) (a b : X) (c : Q) :
    closure W a b ≤ c ↔ ∀ p, WeightedPath W a b p → p ≤ c := by
  constructor
  · intro h p hp
    exact le_trans (path_le_closure W a b p hp) h
  · intro h
    unfold closure
    exact iSup_le (fun p => h p p.property)

theorem bad_cap_path_witness (W : X → X → Q) (a b : X) (c : Q)
    (h : ¬ closure W a b ≤ c) : ∃ p, WeightedPath W a b p ∧ ¬ p ≤ c := by
  classical
  by_contra hn
  apply h
  apply (closure_cap_iff W a b c).mpr
  intro p hp
  by_contra hpc
  exact hn ⟨p,hp,hpc⟩

theorem closure_ge_edge (W : X → X → Q) (a b : X) :
    W a b ≤ closure W a b :=
  path_le_closure W a b _ (.edge a b)

theorem closure_grade (W : X → X → Q)
    (htop : ∀ q : Q, q ≤ 1)
    (hL : ∀ (S : Set Q) (f : S → Q) (a : Q), a*(⨆ i, f i)=⨆ i, a*f i)
    (hR : ∀ (S : Set Q) (f : S → Q) (a : Q), (⨆ i, f i)*a=⨆ i, f i*a) :
    GradeMatrix (closure W) := by
  constructor
  · intro x
    exact le_antisymm (htop _) (path_le_closure W x x 1 (.id x))
  · intro a b c
    calc
      closure W b c * closure W a b =
          ⨆ p : {p : Q // WeightedPath W a b p}, closure W b c * (p : Q) :=
        hL {p | WeightedPath W a b p} (fun p => (p : Q)) _
      _ ≤ closure W a c := by
        apply iSup_le
        intro p
        calc
          closure W b c * (p:Q) =
              ⨆ q : {q : Q // WeightedPath W b c q}, (q:Q) * (p:Q) :=
            hR {q | WeightedPath W b c q} (fun q => (q:Q)) _
          _ ≤ closure W a c := by
            apply iSup_le
            intro q
            exact path_le_closure W a c _ (.comp p.property q.property)

theorem path_le_native (W : X → X → Q) (D : Y → Y → Q)
    (hD : GradeMatrix D) (f : X → Y)
    (hW : ∀ a b, W a b ≤ D (f a) (f b))
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {a b : X} {p : Q} (h : WeightedPath W a b p) : p ≤ D (f a) (f b) := by
  induction h with
  | id x => exact le_of_eq (hD.1 (f x)).symm
  | edge a b => exact hW a b
  | @comp a b c p q h1 h2 ih1 ih2 =>
      exact le_trans (hm ih2 ih1) (hD.2 (f a) (f b) (f c))

theorem closure_map_iff (W : X → X → Q) (D : Y → Y → Q)
    (hD : GradeMatrix D) (f : X → Y)
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d) :
    GradeMap (closure W) D f ↔ ∀ a b, W a b ≤ D (f a) (f b) := by
  constructor
  · intro h a b
    exact le_trans (closure_ge_edge W a b) (h a b)
  · intro h a b
    apply (closure_cap_iff W a b _).mpr
    intro p hp
    exact path_le_native W D hD f h hm hp

theorem closure_of_matrix (D : X → X → Q) (hD : GradeMatrix D)
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d) :
    closure D = D := by
  funext a b
  apply le_antisymm
  · exact (closure_map_iff D D hD id hm).mpr (fun _ _ => le_rfl) a b
  · exact closure_ge_edge D a b

variable {T : Type*}

def TypeCap (d : X → X → Q) (ty : X → T) (B : T → T → Q) : Prop :=
  ∀ a b, d a b ≤ B (ty a) (ty b)

theorem closure_respects_type (W : X → X → Q) (ty : X → T) (B : T → T → Q)
    (hB : GradeMatrix B) (hW : TypeCap W ty B)
    (hm : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d) :
    TypeCap (closure W) ty B :=
  (closure_map_iff W B hB ty hm).mpr hW

def BallProperty (D : Y → Y → Q) (ty : Y → T) (B : T → T → Q) : Prop :=
  ∀ (a : X → Y) (t : T) (p q : X → Q),
    (∀ i j, q j*p i ≤ D (a i) (a j)) →
    (∀ i, p i ≤ B (ty (a i)) t ∧ q i ≤ B t (ty (a i))) →
    ∃ y, ty y=t ∧ ∀ i, p i≤D (a i) y ∧ q i≤D y (a i)

theorem lower_extension_from_ball (d : X → X → Q) (D : Y → Y → Q)
    (tyX : X → T) (tyY : Y → T) (B : T → T → Q) (t : T)
    (p q : X → Q) (f : X → Y)
    (hD : GradeMatrix D) (hf : GradeMap d D f)
    (ht : ∀ i, tyY (f i)=tyX i)
    (hcomp : ∀ i j, q j*p i ≤ d i j)
    (hcap : ∀ i, p i ≤ B (tyX i) t ∧ q i ≤ B t (tyX i))
    (ball : BallProperty (X:=X) D tyY B) :
    ∃ g : Option X → Y, GradeMap (extendMatrix d p q) D g ∧
      (∀ i, g (some i)=f i) ∧ tyY (g none)=t := by
  obtain ⟨y,hty,hy⟩ := ball f t p q (fun i j => le_trans (hcomp i j) (hf i j))
    (fun i => by rw [ht]; exact hcap i)
  exact ⟨optionMap f y,extend_lower_map d D p q f hD hf y
    (fun i => (hy i).1) (fun i => (hy i).2),fun _ => rfl,hty⟩

def ExactFreshProperty (D : Y → Y → Q) (ty : Y → T) (B : T → T → Q) : Prop :=
  ∀ (a : X → Y) (t : T) (p q : X → Q),
    Function.Injective a → ProfileOK (fun i j => D (a i) (a j)) p q →
    (∀ i, p i ≤ B (ty (a i)) t ∧ q i ≤ B t (ty (a i))) →
    ∃ y, ty y=t ∧ (∀ i, y ≠ a i) ∧ ∀ i, p i=D (a i) y ∧ q i=D y (a i)

theorem exact_extension_from_fresh_profile (d : X → X → Q) (D : Y → Y → Q)
    (tyX : X → T) (tyY : Y → T) (B : T → T → Q) (t : T)
    (p q : X → Q) (f : X → Y)
    (hD : GradeMatrix D) (hf : GradeExact d D f) (hi : Function.Injective f)
    (ht : ∀ i, tyY (f i)=tyX i) (hok : ProfileOK d p q)
    (hcap : ∀ i, p i ≤ B (tyX i) t ∧ q i ≤ B t (tyX i))
    (prof : ExactFreshProperty (X:=X) D tyY B) :
    ∃ g : Option X → Y, GradeExact (extendMatrix d p q) D g ∧
      Function.Injective g ∧ (∀ i, g (some i)=f i) ∧ tyY (g none)=t := by
  have hpf : ProfileOK (fun i j => D (f i) (f j)) p q := by
    refine ⟨?_,?_,?_⟩
    · intro i j; change q j*p i ≤ D (f i) (f j); rw [← hf i j]; exact hok.1 i j
    · intro i j; change p j*D (f i) (f j) ≤ p i; rw [← hf i j]; exact hok.2.1 i j
    · intro i j; change D (f i) (f j)*q i ≤ q j; rw [← hf i j]; exact hok.2.2 i j
  obtain ⟨y,hty,hfresh,hy⟩ := prof f t p q hi hpf
    (fun i => by rw [ht]; exact hcap i)
  exact ⟨optionMap f y,extend_exact_map d D p q f hD hf y
    (fun i => (hy i).1) (fun i => (hy i).2),optionMap_fresh f y hi hfresh,
    fun _ => rfl,hty⟩

theorem lower_compatibility_transport (d : X → X → Q) (e : Y → Y → Q)
    (f : X → Y) (p q : X → Q) (hf : GradeMap d e f)
    (hp : ∀ i j, q j * p i ≤ d i j) :
    ∀ i j, q j * p i ≤ e (f i) (f j) :=
  fun i j => le_trans (hp i j) (hf i j)

theorem exact_profile_transport_iff (d : X → X → Q) (e : Y → Y → Q)
    (f : X → Y) (p q : X → Q) (hf : GradeMap d e f)
    (hp : ∀ i j, q j * p i ≤ d i j)
    (he : GradeMatrix (fun i j => e (f i) (f j)))
    (htop : ∀ a : Q, a ≤ 1) :
    GradeMatrix (extendMatrix (fun i j => e (f i) (f j)) p q) ↔
      (∀ i j, p j * e (f i) (f j) ≤ p i) ∧
      (∀ i j, e (f i) (f j) * q i ≤ q j) := by
  rw [exact_profile_iff _ p q htop]
  constructor
  · intro h; exact h.2.2
  · rintro ⟨h1,h2⟩
    exact ⟨he,lower_compatibility_transport d e f p q hf hp,h1,h2⟩

end Abstract

section Product
variable {I : Type*} {A : I → Type*}
variable (J : Set ((i : I) → A i))

def ProjValue (i : I) (a : A i) : Prop := ∃ x ∈ J, x i = a

def Independent : Prop := ∀ x : (i : I) → A i,
  (∀ i, ProjValue J i (x i)) → x ∈ J

theorem independent_iff_product : Independent J ↔
    J = {x | ∀ i, ProjValue J i (x i)} := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx i; exact ⟨x,hx,rfl⟩
    · exact h x
  · intro h x hx
    rw [h]
    exact hx

theorem missing_tuple_obstruction (x : (i : I) → A i)
    (hx : ∀ i, ProjValue J i (x i)) (hn : x ∉ J) :
    ¬ Independent J := fun h => hn (h x hx)

variable {R : Type*}

def Incident (p : R → (i : I) → A i) (r : R) (x : (i : I) → A i) : Prop :=
  ∀ i, p r i=x i

theorem incident_exact (p : R → (i : I) → A i) (r : R) (x : (i : I) → A i) :
    Incident p r x ↔ p r = x :=
  ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem incident_preserves_witness (p : R → (i : I) → A i)
    (r r' : R) (x : (i : I) → A i) (h : r ≠ r')
    (hr : Incident p r x) (hr' : Incident p r' x) :
    (⟨r,hr⟩ : {s // Incident p s x}) ≠ ⟨r',hr'⟩ := by
  intro he
  exact h (congrArg Subtype.val he)

theorem witness_fibre_noncollapse (p : R → (i : I) → A i)
    (x : (i : I) → A i) :
    Function.Injective (fun r : {s // Incident p s x} => (r : R)) :=
  Subtype.val_injective

end Product

section Numeric
open scoped BigOperators

theorem separation_from_anchor (a b x y : ℝ) (r s : ℝ)
    (ha : |a-x| ≤ r) (hb : |b-y| ≤ s) :
    |a-b| ≤ r + |x-y| + s := by
  have h1 : |a-b| ≤ |a-x|+|x-b| := abs_sub_le a x b
  have h2 : |x-b| ≤ |x-y|+|y-b| := abs_sub_le x y b
  rw [abs_sub_comm y b] at h2
  linarith

theorem separation_prevents_collapse (a b x y : ℝ) (r s : ℝ)
    (ha : |a-x| ≤ r) (hb : |b-y| ≤ s) (h : r+s < |a-b|) :
    x ≠ y := by
  intro he
  have h1 := separation_from_anchor a b x y r s ha hb
  rw [he,sub_self,abs_zero] at h1
  linarith

theorem real_metric_reflection_failure :
    ¬ ∃ x : ℝ, |x-0|=1 ∧ |x-1|=1 := by
  rintro ⟨x,h₀,h₁⟩
  rw [sub_zero] at h₀
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h₀ with h|h
  · rw [h] at h₁; norm_num at h₁
  · rw [h] at h₁; norm_num at h₁

theorem chain_bound (f : ℕ → ℝ) (r : ℕ → ℝ)
    (h : ∀ i, |f (i+1)-f i| ≤ r i) (n : ℕ) :
    |f n-f 0| ≤ ∑ i ∈ Finset.range n, r i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ht := abs_sub_le (f (n+1)) (f n) (f 0)
    linarith [h n]

theorem uniform_chain_budget (f : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (h : ∀ i, |f (i+1)-f i| ≤ r) (h0 : f 0=0) (hn : f n=1) :
    1 ≤ (n:ℝ)*r := by
  have h' := chain_bound f (fun _ => r) h n
  simpa [h0,hn] using h'

theorem linear_chain_attains (n : ℕ) (hn : n ≠ 0) :
    ∃ f : ℕ → ℝ, f 0=0 ∧ f n=1 ∧ ∀ i, |f (i+1)-f i| = 1/(n:ℝ) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨fun i => (i:ℝ)/(n:ℝ), by simp, by simp [h],?_⟩
  intro i
  change |((i+1 : ℕ):ℝ)/(n:ℝ) - (i:ℝ)/(n:ℝ)| = 1/(n:ℝ)
  rw [Nat.cast_add,Nat.cast_one,← sub_div]
  have he : (i:ℝ)+1-i=1 := by ring
  rw [he,abs_of_nonneg]
  positivity

theorem simplex_lower {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (ε : ℝ)
    (hx : ∀ i, 1-ε ≤ x i) (hs : ∑ i, x i ≤ (m:ℝ)-1) :
    1/(m:ℝ) ≤ ε := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hx i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  apply (div_le_iff₀ hp).2
  nlinarith

theorem simplex_attains {m : ℕ} (hm : 0 < m) :
    ∃ x : Fin m → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∑ i, x i ≤ (m:ℝ)-1) ∧ (∀ i, |x i-1| = 1/(m:ℝ)) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1:ℝ)/(m:ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h1)
  refine ⟨fun _ => 1-1/(m:ℝ), ?_,?_,?_⟩
  · intro i; constructor <;> linarith [div_pos (by norm_num : (0:ℝ)<1) hp]
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hmul : (m:ℝ)*(1/(m:ℝ))=1 := by field_simp
    nlinarith
  · intro i
    have e : (1:ℝ)-1/(m:ℝ)-1 = -(1/(m:ℝ)) := by ring
    rw [e,abs_neg,abs_of_nonneg]
    positivity

theorem simplex_proper_exact {m : ℕ} (s : Finset (Fin m)) (h : s ≠ Finset.univ) :
    ∃ x : Fin m → ℝ, (∀ i ∈ s, x i=1) ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ≤ (m:ℝ)-1 := by
  classical
  let x : Fin m → ℝ := fun i => if i ∈ s then 1 else 0
  refine ⟨x,?_,?_,?_⟩
  · intro i hi; simp [x,hi]
  · intro i; unfold x; split <;> norm_num
  · have hc : s.card < m := by
      have ht : s ⊂ (Finset.univ : Finset (Fin m)) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,h⟩
      simpa using Finset.card_lt_card ht
    have he : (∑ i, x i) = (s.card:ℝ) := by simp [x]
    rw [he]
    have hn : (s.card:ℝ)+1 ≤ m := by exact_mod_cast hc
    linarith
variable {I : Type*}

theorem profile_repair_defect_lower (r s : I → ℝ) (d : I → I → ℝ)
    (ε : ℝ) (h : ∀ i, |s i-r i|≤ε)
    (hl : ∀ i j, s i-s j≤d i j) (i j : I) :
    (r i-r j-d i j)/2 ≤ ε := by
  have h1 := (abs_le.mp (h i)).1
  have h2 := (abs_le.mp (h j)).2
  linarith [hl i j]

theorem profile_minorant_pair_sum (r g : I → ℝ) (d : I → I → ℝ)
    (hS : ∀ i j, d i j≤r i+r j)
    (hT : ∀ i j k, d i k≤d i j+d j k)
    (hSym : ∀ i j, d i j=d j i)
    (i j a b : I)
    (hi : g i=r a+d i a) (hj : g j=r b+d j b) :
    d i j≤g i+g j := by
  have h1 := hT i a j
  have h2 := hT a b j
  have h3 := hS a b
  rw [hSym b j] at h2
  linarith

theorem profile_minorant_lipschitz (r g : I → ℝ) (d : I → I → ℝ)
    (hmin : ∀ i j, g i≤r j+d i j)
    (ht : ∀ i j k, d i k≤d i j+d j k)
    (i j a : I) (ha : g j=r a+d j a) :
    g i-g j≤d i j := by
  linarith [hmin i a,ht i j a]

theorem profile_half_shift (r g δ : ℝ)
    (hl : r-δ≤g) (hu : g≤r) :
    |(g+δ/2)-r|≤δ/2 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem profile_shift_preserve_sum (a b d δ : ℝ)
    (h : d≤a+b) (hδ : 0≤δ) : d≤(a+δ/2)+(b+δ/2) := by linarith

end Numeric
end MixedGrade
