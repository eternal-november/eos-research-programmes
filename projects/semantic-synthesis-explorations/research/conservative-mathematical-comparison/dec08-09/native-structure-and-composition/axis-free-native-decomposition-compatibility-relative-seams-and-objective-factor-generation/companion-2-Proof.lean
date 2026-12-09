import Mathlib
namespace AxisFree
open Set
universe u v w
variable {X : Type u}
def Rect (m : X → X → X) : Prop :=
  (∀ x, m x x = x) ∧ (∀ x y z, m (m x y) z = m x z) ∧
  (∀ x y z, m x (m y z) = m x z)
def Interchange (m n : X → X → X) : Prop :=
  ∀ a b c d, m (n a b) (n c d) = n (m a c) (m b d)
def Agree (m : X → X → X) (x y : X) : Prop := m x y = y
theorem agree_equivalence {m : X → X → X} (hm : Rect m) : Equivalence (Agree m) := by
  refine ⟨?_,?_,?_⟩
  · exact hm.1
  · intro x y h
    change m x y = y at h
    change m y x = x
    rw [← h,hm.2.1,hm.1]
  · intro x y z h1 h2
    change m x y = y at h1
    change m y z = z at h2
    change m x z = z
    rw [← hm.2.1 x y z,h1,h2]
def LeftSide (m : X → X → X) (o : X) := {a : X // a ∈ range (fun x => m x o)}
def RightSide (m : X → X → X) (o : X) := {b : X // b ∈ range (fun x => m o x)}
theorem left_agreement_iff {m : X → X → X} (hm : Rect m) (o x y : X) :
    m x o = m y o ↔ Agree m x y := by
  constructor
  · intro h
    change m x y = y
    rw [← hm.2.1 x o y,h,hm.2.1 y o y,hm.1]
  · intro h
    change m x y = y at h
    rw [← hm.2.1 x y o,h]
def chart {m : X → X → X} (hm : Rect m) (o : X) :
    X ≃ LeftSide m o × RightSide m o where
  toFun x := (⟨m x o,⟨x,rfl⟩⟩,⟨m o x,⟨x,rfl⟩⟩)
  invFun ab := m ab.1.1 ab.2.1
  left_inv x := by
    change m (m x o) (m o x) = x
    rw [hm.2.1,hm.2.2,hm.1]
  right_inv := by
    rintro ⟨⟨a,⟨x,rfl⟩⟩,⟨b,⟨y,rfl⟩⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only
      rw [hm.2.1,hm.2.1]
    · apply Subtype.ext
      simp only
      rw [hm.2.2,hm.2.2]
theorem chart_selects {m : X → X → X} (hm : Rect m) (o x y : X) :
    chart hm o (m x y) = ((chart hm o x).1,(chart hm o y).2) := by
  apply Prod.ext
  · apply Subtype.ext
    exact hm.2.1 x y o
  · apply Subtype.ext
    exact hm.2.2 o x y
theorem interchange_symm {m n : X → X → X} (h : Interchange m n) :
    Interchange n m := by
  intro a b c d
  exact (h a c b d).symm
theorem interchange_self {m : X → X → X} (hm : Rect m) : Interchange m m := by
  intro a b c d
  simp only [hm.2.1,hm.2.2]
def MeetCut (m n : X → X → X) : X → X → X := fun x y => m (n x y) y
def JoinCut (m n : X → X → X) : X → X → X := fun x y => m x (n x y)
def ComplementCut (m : X → X → X) : X → X → X := fun x y => m y x
theorem centralizer_meet {m n p : X → X → X}
    (hm : Interchange p m) (hn : Interchange p n) :
    Interchange p (MeetCut m n) := by
  intro a b c d
  unfold MeetCut
  rw [hm,hn]
theorem centralizer_join {m n p : X → X → X}
    (hm : Interchange p m) (hn : Interchange p n) :
    Interchange p (JoinCut m n) := by
  intro a b c d
  unfold JoinCut
  rw [hm,hn]
theorem centralizer_complement {m p : X → X → X}
    (hm : Interchange p m) :
    Interchange p (ComplementCut m) := by
  intro a b c d
  exact hm b a d c
def Preserves {I : Type*} (m : X → X → X) (R : Set (I → X)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (fun i => m (x i) (y i)) ∈ R
theorem preserve_meet {I : Type*} {R : Set (I → X)} {m n : X → X → X}
    (hm : Preserves m R) (hn : Preserves n R) : Preserves (MeetCut m n) R := by
  intro x hx y hy
  exact hm _ (hn x hx y hy) y hy
theorem preserve_join {I : Type*} {R : Set (I → X)} {m n : X → X → X}
    (hm : Preserves m R) (hn : Preserves n R) : Preserves (JoinCut m n) R := by
  intro x hx y hy
  exact hm x hx _ (hn x hx y hy)
theorem preserve_complement {I : Type*} {R : Set (I → X)} {m : X → X → X}
    (hm : Preserves m R) : Preserves (ComplementCut m) R := by
  intro x hx y hy
  exact hm y hy x hx
section Product
variable {A : Type u} {B : Type v}
def Mix (x y : A × B) : A × B := (x.1,y.2)
theorem mix_rect : Rect (Mix : A×B → A×B → A×B) := by
  constructor <;> intros
  · cases ‹A × B›; rfl
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
theorem coordinate_first {n : A×B → A×B → A×B}
    (hn : Interchange Mix n) (a a' : A) (b c b' c' : B) :
    (n (a,b) (a',c)).1 = (n (a,b') (a',c')).1 := by
  have he := congrArg Prod.fst (hn (a,b) (a',c) (a,b') (a',c'))
  exact he
theorem coordinate_second {n : A×B → A×B → A×B}
    (hn : Interchange Mix n) (a c a' c' : A) (b b' : B) :
    (n (a,b) (c,b')).2 = (n (a',b) (c',b')).2 := by
  have he := congrArg Prod.snd (hn (a',b) (c',b') (a,b) (c,b'))
  exact he
def partA (n : A×B → A×B → A×B) (b : B) (a a' : A) : A :=
  (n (a,b) (a',b)).1
def partB (n : A×B → A×B → A×B) (a : A) (b b' : B) : B :=
  (n (a,b) (a,b')).2
theorem n_coordinatewise {n : A×B → A×B → A×B}
    (hn : Interchange Mix n) (a0 : A) (b0 : B) (x y : A×B) :
    n x y = (partA n b0 x.1 y.1,partB n a0 x.2 y.2) := by
  cases x
  cases y
  apply Prod.ext
  · exact coordinate_first hn _ _ _ _ _ _
  · exact coordinate_second hn _ _ _ _ _ _
theorem partA_rect {n : A×B → A×B → A×B}
    (hn : Interchange Mix n) (hr : Rect n) (b0 : B) :
    Rect (partA n b0) := by
  constructor
  · intro a
    exact congrArg Prod.fst (hr.1 (a,b0))
  constructor
  · intro a b c
    have he := congrArg Prod.fst (hr.2.1 (a,b0) (b,b0) (c,b0))
    have hf := n_coordinatewise hn a b0 (a,b0) (b,b0)
    rw [hf] at he
    exact (coordinate_first hn _ _ _ _ _ _).symm.trans he
  · intro a b c
    have he := congrArg Prod.fst (hr.2.2 (a,b0) (b,b0) (c,b0))
    have hf := n_coordinatewise hn a b0 (b,b0) (c,b0)
    rw [hf] at he
    exact (coordinate_first hn _ _ _ _ _ _).symm.trans he
theorem partB_rect {n : A×B → A×B → A×B}
    (hn : Interchange Mix n) (hr : Rect n) (a0 : A) :
    Rect (partB n a0) := by
  constructor
  · intro b
    exact congrArg Prod.snd (hr.1 (a0,b))
  constructor
  · intro a b c
    have he := congrArg Prod.snd (hr.2.1 (a0,a) (a0,b) (a0,c))
    have hf := n_coordinatewise hn a0 a (a0,a) (a0,b)
    rw [hf] at he
    exact (coordinate_second hn _ _ _ _ _ _).symm.trans he
  · intro a b c
    have he := congrArg Prod.snd (hr.2.2 (a0,a) (a0,b) (a0,c))
    have hf := n_coordinatewise hn a0 a (a0,b) (a0,c)
    rw [hf] at he
    exact (coordinate_second hn _ _ _ _ _ _).symm.trans he
theorem relation_rectangle {I : Type*} (R : Set (I → A×B))
    (h : Preserves Mix R) (f : I → A) (g : I → B)
    (hf : ∃ x ∈ R, (fun i => (x i).1)=f)
    (hg : ∃ y ∈ R, (fun i => (y i).2)=g) :
    (fun i => (f i,g i)) ∈ R := by
  obtain ⟨x,hx,rfl⟩ := hf
  obtain ⟨y,hy,rfl⟩ := hg
  exact h x hx y hy
theorem relative_relation_rectangle {S : Type w} {I : Type*}
    (a : A → S) (b : B → S) (R : Set (I → A×B))
    (h : ∀ x ∈ R, ∀ y ∈ R, (∀ i, a (x i).1 = b (y i).2) →
      (fun i => Mix (x i) (y i)) ∈ R)
    (f : I → A) (g : I → B)
    (hf : ∃ x ∈ R, (fun i => (x i).1)=f)
    (hg : ∃ y ∈ R, (fun i => (y i).2)=g)
    (hbase : ∀ i, a (f i) = b (g i)) :
    (fun i => (f i,g i)) ∈ R := by
  obtain ⟨x,hx,rfl⟩ := hf
  obtain ⟨y,hy,rfl⟩ := hg
  exact h x hx y hy hbase
theorem cost_anchor {G : Type*} [AddCommGroup G] (c : A×B → G)
    (h : ∀ x y, c x + c y = c (Mix x y) + c (Mix y x))
    (a a0 : A) (b b0 : B) :
    c (a,b) = c (a,b0) + (c (a0,b) - c (a0,b0)) := by
  have he := h (a,b) (a0,b0)
  change c (a,b)+c (a0,b0)=c (a,b0)+c (a0,b) at he
  rw [eq_sub_of_add_eq he]
  abel
end Product
end AxisFree

namespace RelativeRepair
open Set
variable {X : Type*} {I : Type*}
def FiberClosed (E : X → X → Prop) (m : X → X → X) : Prop :=
  ∀ x y, E x y → E (m x y) x
def Safe (M : I → X → X → X) (E : X → X → Prop) : Prop :=
  ∀ i j a b c d, E a b → E a c → E a d →
    M i (M j a b) (M j c d) = M j (M i a c) (M i b d)
def Bad (M : I → X → X → X) (i j : I) (a b c d : X) : Prop :=
  M i (M j a b) (M j c d) ≠ M j (M i a c) (M i b d)
theorem safe_bad_iff (M : I → X → X → X) (E : X → X → Prop) :
    Safe M E ↔ ∀ i j a b c d, Bad M i j a b c d → ¬(E a b ∧ E a c ∧ E a d) := by
  constructor
  · intro h i j a b c d hb he
    exact hb (h i j a b c d he.1 he.2.1 he.2.2)
  · intro h i j a b c d hab hac had
    by_contra hne
    exact h i j a b c d hne ⟨hab,hac,had⟩
theorem downward_safe {M : I → X → X → X} {E F : X → X → Prop}
    (h : Safe M F) (hle : ∀ x y, E x y → F x y) : Safe M E := by
  intro i j a b c d hab hac had
  exact h i j a b c d (hle _ _ hab) (hle _ _ hac) (hle _ _ had)
theorem diagonal_safe (M : I → X → X → X) (hr : ∀ i, AxisFree.Rect (M i)) :
    Safe M (· = ·) := by
  intro i j a b c d hab hac had
  subst b; subst c; subst d
  simp only [(hr i).1,(hr j).1]
theorem fiber_congruent_closure (E : X → X → Prop) (hE : Equivalence E)
    {m : X → X → X} (hm : AxisFree.Rect m)
    (hc : ∀ a b c d, E a c → E b d → E (m a b) (m c d)) :
    FiberClosed E m := by
  intro x y h
  have he := hc x y x x (hE.refl x) (hE.symm h)
  rwa [hm.1] at he
abbrev Bits := Bool × Bool × Bool
def m (x y : Bits) : Bits := (x.1,y.2.1,y.2.2)
def n (x y : Bits) : Bits :=
  (y.1,x.2.1,Bool.xor y.2.2 (!y.1 && Bool.xor x.2.1 y.2.1))
def Aeq (x y : Bits) : Prop := x.1 = y.1
def Beq (x y : Bits) : Prop := x.2.1 = y.2.1
def cuts (i : Bool) : Bits → Bits → Bits := if i then m else n
theorem m_rect : AxisFree.Rect m := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,c⟩
    rfl
  · intros; rfl
  · intros; rfl
theorem n_rect : AxisFree.Rect n := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩ ⟨g,h,i⟩
    cases g <;> cases b <;> cases h <;> cases i <;> rfl
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩ ⟨g,h,i⟩
    cases g <;> cases b <;> cases e <;> cases h <;> cases i <;> rfl
theorem bits_same_a_congruence (i : Bool) :
    ∀ a b c d, Aeq a c → Aeq b d → Aeq (cuts i a b) (cuts i c d) := by
  cases i
  · intro a b c d ha hb
    exact hb
  · intro a b c d ha hb
    exact ha
theorem bits_same_b_congruence (i : Bool) :
    ∀ a b c d, Beq a c → Beq b d → Beq (cuts i a b) (cuts i c d) := by
  cases i
  · intro a b c d ha hb
    exact ha
  · intro a b c d ha hb
    exact hb
theorem same_a_m_is_projection {x y : Bits} (h : Aeq x y) : m x y = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  change a=d at h
  subst d
  rfl
theorem same_b_n_is_projection {x y : Bits} (h : Beq x y) : n x y = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨a',b',c'⟩
  change b=b' at h
  subst b'
  cases a' <;> cases b <;> cases c' <;> rfl
theorem safe_of_projection {E : X → X → Prop} (hE : Equivalence E)
    {m n : X → X → X} (hm : AxisFree.Rect m) (hn : AxisFree.Rect n)
    (hnc : FiberClosed E n)
    (hp : ∀ x y, E x y → m x y = y) :
    Safe (fun i : Bool => if i then m else n) E := by
  intro i j a b c d hab hac had
  have hcd := hE.trans (hE.symm hac) had
  have hbd := hE.trans (hE.symm hab) had
  cases i <;> cases j
  · exact AxisFree.interchange_self hn a b c d
  · change n (m a b) (m c d) = m (n a c) (n b d)
    rw [hp a b hab,hp c d hcd]
    apply (hp (n a c) (n b d) ?_).symm
    exact hE.trans (hnc _ _ hac) (hE.trans hab (hE.symm (hnc _ _ hbd)))
  · change m (n a b) (n c d) = n (m a c) (m b d)
    rw [hp a c hac,hp b d hbd]
    apply hp
    exact hE.trans (hnc _ _ hab) (hE.trans hac (hE.symm (hnc _ _ hcd)))
  · exact AxisFree.interchange_self hm a b c d
theorem bits_same_a_safe : Safe cuts Aeq := by
  have hE : Equivalence Aeq := ⟨fun _ => rfl,fun h => h.symm,fun h1 h2 => h1.trans h2⟩
  exact safe_of_projection hE m_rect n_rect
    (fiber_congruent_closure Aeq hE n_rect (bits_same_a_congruence false))
    (fun _ _ => same_a_m_is_projection)
theorem bits_same_b_safe : Safe cuts Beq := by
  have hE : Equivalence Beq := ⟨fun _ => rfl,fun h => h.symm,fun h1 h2 => h1.trans h2⟩
  have hh := safe_of_projection hE n_rect m_rect
    (fiber_congruent_closure Beq hE m_rect (bits_same_b_congruence true))
    (fun _ _ => same_b_n_is_projection)
  intro i j a b c d hab hac had
  cases i <;> cases j
  · exact hh true true a b c d hab hac had
  · exact hh true false a b c d hab hac had
  · exact hh false true a b c d hab hac had
  · exact hh false false a b c d hab hac had
theorem bits_incompatible : ¬ AxisFree.Interchange m n := by
  intro h
  have hbad := h (false,false,false) (false,false,false) (false,false,false) (true,true,false)
  change (false,false,false) = (false,false,true) at hbad
  contradiction
theorem bits_safe_kernels_no_common_coarsening (E : Bits → Bits → Prop)
    (htrans : Transitive E) (hA : ∀ x y, Aeq x y → E x y)
    (hB : ∀ x y, Beq x y → E x y) : ¬ Safe cuts E := by
  have hall (x y : Bits) : E x y := by
    let z : Bits := (x.1,y.2)
    exact htrans (hA x z rfl) (hB z y rfl)
  intro h
  apply bits_incompatible
  intro a b c d
  exact h true false a b c d (hall _ _) (hall _ _) (hall _ _)
def bitCost (x : Bits) : ℕ := (if x.1 then 1 else 0)+(if x.2.1 then 1 else 0)
theorem m_cost (x y : Bits) :
  bitCost x + bitCost y = bitCost (m x y) + bitCost (m y x) := by
  simp [bitCost,m]
  omega
theorem n_cost (x y : Bits) :
  bitCost x + bitCost y = bitCost (n x y) + bitCost (n y x) := by
  simp [bitCost,n]
  omega
end RelativeRepair

namespace LinearRepair
universe u v w
variable {R : Type u} [Field R] {V : Type v} [AddCommGroup V] [Module R V]
variable {I : Type w}
def linmix (P : V →ₗ[R] V) (x y : V) : V := P x + y - P y
theorem linmix_rect (P : V →ₗ[R] V) (hp : ∀ x, P (P x)=P x) :
    AxisFree.Rect (linmix P) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [linmix,add_sub_cancel_left]
  · intro x y z
    simp only [linmix,map_sub,map_add,hp]
    abel
  · intro x y z
    simp only [linmix,map_sub,map_add,hp]
    abel
theorem interchange_difference (P Q : V →ₗ[R] V) (a b c d : V) :
    linmix P (linmix Q a b) (linmix Q c d) -
      linmix Q (linmix P a c) (linmix P b d) =
    P (Q (a-b-c+d)) - Q (P (a-b-c+d)) := by
  simp only [linmix,map_sub,map_add]
  abel
theorem linear_interchange_iff (P Q : V →ₗ[R] V) :
    AxisFree.Interchange (linmix P) (linmix Q) ↔ ∀ x, P (Q x)=Q (P x) := by
  constructor
  · intro h x
    have he := interchange_difference P Q x 0 0 0
    rw [h x 0 0 0,sub_self] at he
    have hh : (0:V)=P (Q x)-Q (P x) := by simpa using he
    exact sub_eq_zero.mp hh.symm
  · intro h a b c d
    apply sub_eq_zero.mp
    rw [interchange_difference,h,sub_self]
theorem relative_interchange_iff (P : I → V →ₗ[R] V) (W : Submodule R V) :
    RelativeRepair.Safe (fun i => linmix (P i)) (fun a b => b-a ∈ W) ↔
      ∀ i j x, x ∈ W → P i (P j x) = P j (P i x) := by
  constructor
  · intro h i j x hx
    have he := h i j 0 0 0 x (by simp) (by simp) (by simpa using hx)
    change linmix (P i) (linmix (P j) 0 0) (linmix (P j) 0 x) =
      linmix (P j) (linmix (P i) 0 0) (linmix (P i) 0 x) at he
    have hd := interchange_difference (P i) (P j) 0 0 0 x
    rw [he,sub_self] at hd
    have hh : (0:V)=P i (P j x)-P j (P i x) := by simpa using hd
    exact sub_eq_zero.mp hh.symm
  · intro h i j a b c d hab hac had
    have hw : a-b-c+d ∈ W := by
      have he : a-b-c+d = -(b-a)-(c-a)+(d-a) := by abel
      rw [he]
      exact W.add_mem (W.sub_mem (W.neg_mem hab) hac) had
    apply sub_eq_zero.mp
    rw [interchange_difference,h i j _ hw,sub_self]
def Word (P : I → V →ₗ[R] V) : List I → V → V
| [],x => x
| i::w,x => P i (Word P w x)
theorem word_append_single (P : I → V →ₗ[R] V) (w : List I) (k : I) (x : V) :
    Word P (w++[k]) x = Word P w (P k x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [Word,ih]
theorem word_add (P : I → V →ₗ[R] V) (w : List I) (x y : V) :
    Word P w (x+y) = Word P w x + Word P w y := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [Word,ih]
theorem word_zero (P : I → V →ₗ[R] V) (w : List I) :
    Word P w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [Word,ih]
theorem word_smul (P : I → V →ₗ[R] V) (w : List I) (s : R) (x : V) :
    Word P w (s • x) = s • Word P w x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [Word,ih]
def Repair (P : I → V →ₗ[R] V) : Submodule R V where
  carrier := {x | ∀ i j w, P i (P j (Word P w x)) = P j (P i (Word P w x))}
  zero_mem' := by
    intro i j w
    simp [word_zero]
  add_mem' := by
    intro x y hx hy i j w
    simp only [word_add,map_add,hx i j w,hy i j w]
  smul_mem' := by
    intro s x hx i j w
    simp only [word_smul,map_smul,hx i j w]
theorem repair_invariant (P : I → V →ₗ[R] V) {x : V}
    (hx : x ∈ Repair P) (k : I) : P k x ∈ Repair P := by
  intro i j w
  have he := hx i j (w++[k])
  simpa only [word_append_single] using he
theorem repair_commutes (P : I → V →ₗ[R] V) {x : V} (hx : x ∈ Repair P) (i j : I) :
    P i (P j x) = P j (P i x) := hx i j []
theorem invariant_word (P : I → V →ₗ[R] V) (W : Submodule R V)
    (hW : ∀ i x, x ∈ W → P i x ∈ W) (w : List I) {x : V} (hx : x ∈ W) :
    Word P w x ∈ W := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact hW i _ ih
theorem repair_greatest (P : I → V →ₗ[R] V) (W : Submodule R V)
    (hW : ∀ i x, x ∈ W → P i x ∈ W)
    (hc : ∀ i j x, x ∈ W → P i (P j x)=P j (P i x)) :
    W ≤ Repair P := by
  intro x hx i j w
  exact hc i j _ (invariant_word P W hW w hx)
theorem repair_safe (P : I → V →ₗ[R] V) :
    RelativeRepair.Safe (fun i => linmix (P i)) (fun a b => b-a∈Repair P) := by
  apply (relative_interchange_iff P (Repair P)).2
  exact fun i j x hx => repair_commutes P hx i j
end LinearRepair

namespace PerturbationRecognition
open Set
variable {A B L : Type*}
def CrossFunctional (f : A → B → L) : Prop :=
  ∀ (h : L → ℝ) a a' b b', h (f a b)+h (f a' b')=h (f a b')+h (f a' b)
theorem all_functions_separate {x y : L} (h : ∀ f : L → ℝ, f x = f y) : x=y := by
  classical
  by_contra hn
  let f : L → ℝ := fun z => if z=x then 1 else 0
  have h0 := h f
  simp [f,Ne.symm hn] at h0
theorem four_label_match {a b c d : L}
    (h : ∀ f : L → ℝ, f a+f d=f b+f c) :
    (a=b ∧ d=c) ∨ (a=c ∧ d=b) := by
  classical
  by_cases hab : a=b
  · left
    refine ⟨hab,all_functions_separate ?_⟩
    intro f
    have he := h f
    rw [hab] at he
    linarith
  · right
    have hac : a=c := by
      by_contra hn
      let f : L → ℝ := fun z => if z=a then 1 else 0
      have he := h f
      have hd : 0 ≤ f d := by unfold f; split <;> norm_num
      simp [f,Ne.symm hab,Ne.symm hn] at he
      change 0 ≤ if d=a then 1 else 0 at hd
      linarith
    refine ⟨hac,all_functions_separate ?_⟩
    intro f
    have he := h f
    rw [hac] at he
    linarith
theorem varying_row_forces_column {f : A → B → L} (h : CrossFunctional f)
    {a : A} {b b' : B} (hne : f a b ≠ f a b') (a' : A) :
    f a b = f a' b ∧ f a b' = f a' b' := by
  rcases four_label_match (fun g => h g a a' b b') with hr|hc
  · exact False.elim (hne hr.1)
  · exact ⟨hc.1,hc.2.symm⟩
theorem cross_dichotomy (f : A → B → L) (h : CrossFunctional f) :
    (∀ a b b', f a b = f a b') ∨ (∀ b a a', f a b = f a' b) := by
  classical
  by_cases hr : ∀ a b b', f a b = f a b'
  · exact Or.inl hr
  · push_neg at hr
    obtain ⟨a,b,b',hne⟩ := hr
    right
    have he : ∀ t z, f a t = f z t := by
      intro t z
      by_cases ht : f a t = f a b
      · have hn : f a t ≠ f a b' := by rwa [ht]
        exact (varying_row_forces_column h hn z).1
      · exact (varying_row_forces_column h ht z).1
    intro t z z'
    exact (he t z).symm.trans (he t z')
theorem dependent_group_selection {I : Type*} {L : I → Type*}
    (f : A × B → (i : I) → L i)
    (h : ∀ i, CrossFunctional (fun a b => f (a,b) i)) :
    ∃ S : Set I, ∀ (x y : A×B) (i : I),
      (i∈S → f (AxisFree.Mix x y) i = f x i) ∧
      (i∉S → f (AxisFree.Mix x y) i = f y i) := by
  classical
  let S : Set I := {i | ∀ a b b', f (a,b) i = f (a,b') i}
  refine ⟨S,?_⟩
  intro x y i
  constructor
  · intro hi
    exact hi x.1 y.2 x.2
  · intro hi
    rcases cross_dichotomy (fun a b => f (a,b) i) (h i) with ha|hb
    · exact False.elim (hi ha)
    · exact hb y.2 x.1 y.1
end PerturbationRecognition

namespace GradeGeneration
open Set
variable {X A B M : Type*} [CommMonoid M]
def Fiber (g : X → M) (m : M) := {x : X // g x = m}
def PairGrade (a : A → M) (b : B → M) (x : A×B) : M := a x.1 * b x.2
def fiberEquiv (g : X → M) (a : A → M) (b : B → M)
    (e : A×B ≃ X) (h : ∀ x, g (e x)=PairGrade a b x) (m : M) :
    Fiber (PairGrade a b) m ≃ Fiber g m where
  toFun x := ⟨e x.1,(h x.1).trans x.2⟩
  invFun y := ⟨e.symm y.1,by rw [← h,e.apply_symm_apply,y.2]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
def fiberSigmaEquiv (g : X → M) : (Σ m, Fiber g m) ≃ X where
  toFun x := x.2.1
  invFun x := ⟨g x,⟨x,rfl⟩⟩
  left_inv := by
    rintro ⟨m,x,hx⟩
    cases hx
    rfl
  right_inv _ := rfl
def assembleFibers (g : X → M) (a : A → M) (b : B → M)
    (es : ∀ m, Fiber (PairGrade a b) m ≃ Fiber g m) : A×B ≃ X :=
  ((fiberSigmaEquiv (PairGrade a b)).symm.trans (Equiv.sigmaCongrRight es)).trans (fiberSigmaEquiv g)
theorem assembled_grade (g : X → M) (a : A → M) (b : B → M)
    (es : ∀ m, Fiber (PairGrade a b) m ≃ Fiber g m) (x : A×B) :
    g (assembleFibers g a b es x) = PairGrade a b x :=
  (es (PairGrade a b x) ⟨x,rfl⟩).2
end GradeGeneration

namespace SixCosts
def m (x y : Fin 6) : Fin 6 := ⟨x.val%2+2*(y.val/2),by omega⟩
def n (x y : Fin 6) : Fin 6 := ⟨x.val%3+3*(y.val/3),by omega⟩
theorem m_rect : AxisFree.Rect m := by
  refine ⟨?_,?_,?_⟩
  · intro x; apply Fin.ext; simp [m]; omega
  · intro x y z; apply Fin.ext; simp [m]
  · intro x y z; apply Fin.ext; simp [m]; omega
theorem n_rect : AxisFree.Rect n := by
  refine ⟨?_,?_,?_⟩
  · intro x; apply Fin.ext; simp [n]; omega
  · intro x y z; apply Fin.ext; simp [n]
  · intro x y z; apply Fin.ext; simp [n]; omega
theorem m_additive (x y : Fin 6) :
    x.val+y.val=(m x y).val+(m y x).val := by simp [m]; omega
theorem n_additive (x y : Fin 6) :
    x.val+y.val=(n x y).val+(n y x).val := by simp [n]; omega
theorem incompatible : ¬ AxisFree.Interchange m n := by
  intro h
  have he := h 0 0 0 3
  change (2:Fin 6)=0 at he
  omega
theorem actual_injective_cost : Function.Injective (fun x : Fin 6 => x.val) :=
  Fin.val_injective
end SixCosts

namespace CompatibleBlocks
open Set
variable {T : Type*}
def Family (U : Set T) (R : T → T → Prop) (A : Set T) : Prop :=
  A ⊆ U ∧ ∀ x ∈ A, ∀ y ∈ A, R x y
def Block (U : Set T) (R : T → T → Prop) (A : Set T) : Prop :=
  Maximal (Family U R) A
theorem extend_block (U : Set T) (R : T → T → Prop) (A : Set T)
    (hA : Family U R A) : ∃ B, A ⊆ B ∧ Block U R B := by
  let S : Set (Set T) := {A | Family U R A}
  have hc : ∀ c ⊆ S, IsChain (fun a b => a ⊆ b) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c,⟨?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨a,ha,hxa⟩ := Set.mem_sUnion.mp hx
      exact (hc ha).1 hxa
    · intro x hx y hy
      obtain ⟨a,ha,hxa⟩ := Set.mem_sUnion.mp hx
      obtain ⟨b,hb,hyb⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total ha hb with hab|hba
      · exact (hc hb).2 x (hab hxa) y hyb
      · exact (hc ha).2 x hxa y (hba hyb)
    · intro a ha x hx
      exact Set.mem_sUnion.mpr ⟨a,ha,hx⟩
  exact zorn_subset_nonempty S hc A hA
theorem center_iff_every_block (U : Set T) (R : T → T → Prop)
    (href : Reflexive R) (hsym : Symmetric R) (x : T) (hx : x∈U) :
    (∀ y∈U, R x y) ↔ (∀ B, Block U R B → x∈B) := by
  constructor
  · intro h B hB
    have hF : Family U R (insert x B) := by
      refine ⟨Set.insert_subset_iff.mpr ⟨hx,hB.prop.1⟩,?_⟩
      intro a ha b hb
      rcases Set.mem_insert_iff.mp ha with haeq|ha'
      · subst a
        rcases Set.mem_insert_iff.mp hb with hbeq|hb'
        · subst b; exact href _
        · exact h _ (hB.prop.1 hb')
      · rcases Set.mem_insert_iff.mp hb with hbeq|hb'
        · subst b; exact hsym (h _ (hB.prop.1 ha'))
        · exact hB.prop.2 _ ha' _ hb'
    exact hB.le_of_ge hF (Set.subset_insert _ _) (Set.mem_insert _ _)
  · intro h y hy
    have hyF : Family U R ({y} : Set T) := by
      refine ⟨by simpa using hy,?_⟩
      intro a ha b hb
      have ha' : a=y := by simpa using ha
      have hb' : b=y := by simpa using hb
      subst a; subst b
      exact href _
    obtain ⟨B,hyB,hB⟩ := extend_block U R {y} hyF
    exact hB.prop.2 x (h B hB) y (hyB (by simp))
end CompatibleBlocks

namespace BooleanPatching
variable {B X : Type*} [BooleanAlgebra B]
structure Action (B : Type*) (X : Type*) [BooleanAlgebra B] where
  splice : B → X → X → X
  rect : ∀ b, AxisFree.Rect (splice b)
  zero : ∀ x y, splice ⊥ x y = y
  one : ∀ x y, splice ⊤ x y = x
  meet : ∀ b c x y, splice (b⊓c) x y = splice b (splice c x y) y
  join : ∀ b c x y, splice (b⊔c) x y = splice b x (splice c x y)
def Agree (A : Action B X) (b : B) (x y : X) : Prop := A.splice b x y = y
theorem agree_rect (A : Action B X) (b : B) : Equivalence (Agree A b) :=
  AxisFree.agree_equivalence (A.rect b)
theorem agree_down (A : Action B X) {b c : B} (hbc : b≤c) {x y : X}
    (h : Agree A c x y) : Agree A b x y := by
  change A.splice c x y = y at h
  change A.splice b x y = y
  rw [← inf_eq_left.mpr hbc,A.meet,h,(A.rect b).1]
theorem agree_join (A : Action B X) {b c : B} {x y : X}
    (hb : Agree A b x y) (hc : Agree A c x y) : Agree A (b⊔c) x y := by
  unfold Agree at *
  rw [A.join,hc,hb]
theorem agree_one (A : Action B X) {x y : X} :
    Agree A ⊤ x y ↔ x=y := by unfold Agree; rw [A.one]
theorem splice_agrees_selected (A : Action B X) (b : B) (x y : X) :
    Agree A b (A.splice b x y) x := by
  unfold Agree
  rw [(A.rect b).2.1,(A.rect b).1]
theorem disjoint_splice_agrees_other (A : Action B X) {b c : B}
    (h : b⊓c=⊥) (x y : X) : Agree A b (A.splice c x y) y := by
  unfold Agree
  rw [← A.meet,h,A.zero]
def Patch (A : Action B X) : List (B×X) → X → X
| [],x => x
| p::ps,x => A.splice p.1 p.2 (Patch A ps x)
theorem patch_agrees (A : Action B X) (ps : List (B×X))
    (hps : ps.Pairwise (fun p q => p.1⊓q.1=⊥))
    (z : X) (p : B×X) (hp : p∈ps) :
    Agree A p.1 (Patch A ps z) p.2 := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hps
    rcases List.mem_cons.mp hp with rfl|hp
    · exact splice_agrees_selected A _ _ _
    · have hdis : p.1⊓q.1=⊥ := by rw [inf_comm]; exact hps.1 p hp
      have h1 := disjoint_splice_agrees_other A hdis q.2 (Patch A qs z)
      have h2 := ih hps.2 hp
      exact (agree_rect A p.1).trans h1 h2
def JoinParts (ps : List (B×X)) : B := (ps.map Prod.fst).foldr (·⊔·) ⊥
theorem agree_all_parts (A : Action B X) (ps : List (B×X)) (x y : X)
    (h : ∀ p∈ps, Agree A p.1 x y) : Agree A (JoinParts ps) x y := by
  induction ps with
  | nil => exact A.zero _ _
  | cons p ps ih =>
    apply agree_join A (h p (by simp)) (ih ?_)
    intro q hq
    exact h q (List.mem_cons_of_mem _ hq)
theorem covered_patch_eq (A : Action B X) (ps : List (B×X))
    (hps : ps.Pairwise (fun p q => p.1⊓q.1=⊥))
    (htop : JoinParts ps=⊤) (x z : X)
    (h : ∀ p∈ps, Agree A p.1 p.2 x) :
    Patch A ps z=x := by
  have hA := agree_all_parts A ps (Patch A ps z) x (fun p hp =>
    (agree_rect A p.1).trans (patch_agrees A ps hps z p hp) (h p hp))
  rw [htop,agree_one] at hA
  exact hA
theorem patch_preserves_relation (A : Action B X) {I : Type*} (R : Set (I→X))
    (hR : ∀ b, AxisFree.Preserves (A.splice b) R)
    (ps : List (B×(I→X))) (z : I→X) (hz : z∈R)
    (h : ∀ p∈ps, p.2∈R) :
    (fun i => Patch A (ps.map (fun p => (p.1,p.2 i))) (z i)) ∈ R := by
  induction ps with
  | nil => exact hz
  | cons p ps ih =>
    exact hR p.1 p.2 (h p (by simp)) _ (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
end BooleanPatching
