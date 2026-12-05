import Mathlib

namespace MeridianRect
universe u v s t w a b
variable {X : Type u} {Y : Type v} {U : Type s} {V : Type t} {O : Type w}

def Covers (R : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y)

def Sub (R T : X → Y → Prop) : Prop := ∀ x y, R x y → T x y

variable (A : X → U → O) (B : Y → V → O)
variable (R : X → Y → Prop) (S : U → V → Prop)

def flipM (u : U) (x : X) := A x u

def Rows (x : X) (y : Y) : Prop := ∀ u v, S u v → A x u = B y v
def Cols := Rows (flipM A) (flipM B) R
def Agrees : Prop := Sub R (Rows A B S)

theorem polarity : Agrees A B R S ↔ Sub S (Cols A B R) :=
  ⟨fun h u v p x y q => h x y q u v p, fun h x y q u v p => h u v p x y q⟩

-- Equal rows are identified by taking the actual image.
def Red := ↥(Set.range A)
def mark (x : X) : Red A := ⟨A x, x, rfl⟩

theorem mark_onto : Function.Surjective (mark A) := by
  rintro ⟨z, x, h⟩
  exact ⟨x, Subtype.ext h⟩

def Link (e : Red A ≃ Red B) (x : X) (y : Y) := e (mark A x) = mark B y

theorem link_covers (e : Red A ≃ Red B) : Covers (Link A B e) := by
  constructor
  · intro x
    obtain ⟨y, h⟩ := mark_onto B (e (mark A x))
    exact ⟨y, h.symm⟩
  · intro y
    obtain ⟨a, ha⟩ := e.surjective (mark B y)
    obtain ⟨x, hx⟩ := mark_onto A a
    exact ⟨x, (congrArg e hx).trans ha⟩

theorem same_rows (c : Covers S) {x x' : X} {y y' : Y}
    (p : Rows A B S x y) (q : Rows A B S x' y') :
    mark A x = mark A x' ↔ mark B y = mark B y' := by
  constructor
  · intro h
    have he : A x = A x' := congrArg Subtype.val h
    apply Subtype.ext
    funext v
    obtain ⟨u, hu⟩ := c.2 v
    exact (p u v hu).symm.trans ((congrFun he u).trans (q u v hu))
  · intro h
    have he : B y = B y' := congrArg Subtype.val h
    apply Subtype.ext
    funext u
    obtain ⟨v, hv⟩ := c.1 u
    exact (p u v hv).trans ((congrFun he v).trans (q u v hv).symm)

theorem row_equiv (r : Covers R) (c : Covers S) (h : Agrees A B R S) :
    ∃! e : Red A ≃ Red B, Sub R (Link A B e) := by
  classical
  choose rep hr using mark_onto A
  choose f hf using r.1
  let k (a : Red A) := mark B (f (rep a))
  have ek (x : X) (y : Y) (p : R x y) : k (mark A x) = mark B y :=
    (same_rows A B S c (h _ _ (hf _)) (h x y p)).mp (hr (mark A x))
  have inj : Function.Injective k := by
    intro a b p
    have eq := (same_rows A B S c (h _ _ (hf (rep a))) (h _ _ (hf (rep b)))).mpr p
    exact (hr a).symm.trans (eq.trans (hr b))
  have sur : Function.Surjective k := by
    intro b
    obtain ⟨y, hy⟩ := mark_onto B b
    obtain ⟨x, hx⟩ := r.2 y
    exact ⟨mark A x, (ek x y hx).trans hy⟩
  refine ⟨Equiv.ofBijective k ⟨inj, sur⟩, ek, ?_⟩
  intro e he
  apply Equiv.ext
  intro a
  obtain ⟨x, rfl⟩ := mark_onto A a
  exact (he _ _ (hf x)).trans (ek _ _ (hf x)).symm

theorem polar_graph (r : Covers R) (c : Covers S) (h : Agrees A B R S)
    (e : Red A ≃ Red B) (he : Sub R (Link A B e)) :
    Rows A B S = Link A B e := by
  funext x y
  apply propext
  obtain ⟨z, hz⟩ := r.1 x
  have t := h x z hz
  constructor
  · intro p
    exact (he x z hz).trans ((same_rows A B S c t p).mp rfl)
  · intro p
    have eq : B z = B y := congrArg Subtype.val ((he x z hz).symm.trans p)
    exact fun u v q => (t u v q).trans (congrFun eq v)

theorem both_equivs (r : Covers R) (c : Covers S) (h : Agrees A B R S) :
    (∃! e : Red A ≃ Red B, Sub R (Link A B e)) ∧
    (∃! f : Red (flipM A) ≃ Red (flipM B), Sub S (Link (flipM A) (flipM B) f)) :=
  ⟨row_equiv A B R S r c h,
   row_equiv (flipM A) (flipM B) S R c r ((polarity A B R S).mp h)⟩

theorem saturated (r : Covers R) (c : Covers S) (h : Agrees A B R S) :
    Agrees A B (Rows A B S) (Cols A B R) := by
  intro x y p u v q
  obtain ⟨z, hz⟩ := r.1 x
  have eq : B z = B y :=
    congrArg Subtype.val ((same_rows A B S c (h x z hz) p).mp rfl)
  exact (q x z hz).trans (congrFun eq v)

theorem closed_rectangle (r : Covers R) (c : Covers S) (h : Agrees A B R S) :
    Rows A B (Cols A B R) = Rows A B S ∧ Cols A B (Rows A B S) = Cols A B R := by
  have sat := saturated A B R S r c h
  constructor
  · funext x y
    apply propext
    exact ⟨fun p u v q => p u v ((polarity A B R S).mp h u v q), sat x y⟩
  · funext u v
    apply propext
    exact ⟨fun p x y q => p x y (h x y q), fun p x y q => sat x y q u v p⟩

theorem greatest_extension (r : Covers R) (c : Covers S) (h : Agrees A B R S)
    (R' : X → Y → Prop) (S' : U → V → Prop) (hr : Sub R R') (hc : Sub S S') :
    Agrees A B R' S' ↔ Sub R' (Rows A B S) ∧ Sub S' (Cols A B R) := by
  constructor
  · intro p
    exact ⟨fun x y e u v f => p x y e u v (hc u v f),
           fun u v f x y e => p x y (hr x y e) u v f⟩
  · rintro ⟨i,j⟩ x y e u v f
    exact saturated A B R S r c h x y (i x y e) u v (j u v f)

theorem covering_iff :
    (∃ (T : X → Y → Prop) (P : U → V → Prop),
        Covers T ∧ Covers P ∧ Agrees A B T P) ↔
    ∃ (e : Red A ≃ Red B) (f : Red (flipM A) ≃ Red (flipM B)),
        Agrees A B (Link A B e) (Link (flipM A) (flipM B) f) := by
  constructor
  · rintro ⟨T,P,r,c,h⟩
    obtain ⟨⟨e,he,_⟩,⟨f,hf,_⟩⟩ := both_equivs A B T P r c h
    refine ⟨e,f,?_⟩
    rw [← polar_graph A B T P r c h e he,
        ← polar_graph (flipM A) (flipM B) P T c r ((polarity A B T P).mp h) f hf]
    exact saturated A B T P r c h
  · rintro ⟨e,f,h⟩
    exact ⟨_,_,link_covers A B e,link_covers (flipM A) (flipM B) f,h⟩

variable {Z : Type a} {W : Type b} (D : Z → W → O)

def chain (T : Y → Z → Prop) (x : X) (z : Z) := ∃ y, R x y ∧ T y z

theorem chain_covers (T : Y → Z → Prop) (r : Covers R) (l : Covers T) :
    Covers (chain R T) := by
  constructor
  · intro x
    obtain ⟨y, p⟩ := r.1 x
    obtain ⟨z, q⟩ := l.1 y
    exact ⟨z,y,p,q⟩
  · intro z
    obtain ⟨y, q⟩ := l.2 z
    obtain ⟨x, p⟩ := r.2 y
    exact ⟨x,y,p,q⟩

theorem chain_agrees (T : Y → Z → Prop) (P : V → W → Prop)
    (h : Agrees A B R S) (g : Agrees B D T P) :
    Agrees A D (chain R T) (chain S P) := by
  rintro x z ⟨y,p,q⟩ u w ⟨v,d,e⟩
  exact (h x y p u v d).trans (g y z q v w e)

theorem chain_links (e : Red A ≃ Red B) (f : Red B ≃ Red D) :
    chain (Link A B e) (Link B D f) = Link A D (e.trans f) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y,p,q⟩
    exact (congrArg f p).trans q
  · intro p
    obtain ⟨y,h⟩ := mark_onto B (e (mark A x))
    exact ⟨y,h.symm,(congrArg f h).trans p⟩

end MeridianRect
