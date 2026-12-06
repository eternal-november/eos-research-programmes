import Mathlib

/- Waymark III, independent abstract audit: square limits and ordinal pruning.
   No application semantics, computability oracle, or analytic normal-form theorem is assumed. -/
namespace WaymarkDiagonal

abbrev Word (n : ℕ) := Fin n → ℕ
abbrev Square (n : ℕ) := Fin n → Fin n → ℕ
abbrev Rows := ℕ → ℕ → ℕ

def crop {m n : ℕ} (h : m ≤ n) (w : Word n) : Word m :=
  fun j => w (j.castLE h)

structure RowTree where
  node : (n : ℕ) → Word n → Prop
  closed : ∀ {m n} (h : m ≤ n) (w : Word n), node n w → node m (crop h w)

def IsPath (T : RowTree) (a : ℕ → ℕ) : Prop :=
  ∀ n, T.node n (fun j => a j.val)

def validSquare (T : ℕ → RowTree) {n : ℕ} (s : Square n) : Prop :=
  ∀ i : Fin n, (T i.val).node n (s i)

def restrictSquare {m n : ℕ} (h : m ≤ n) (s : Square n) : Square m :=
  fun i j => s (i.castLE h) (j.castLE h)

def squareOf (x : Rows) (n : ℕ) : Square n := fun i j => x i.val j.val

theorem restrict_preserves {T : ℕ → RowTree} {m n : ℕ} (h : m ≤ n)
    {s : Square n} (hs : validSquare T s) :
    validSquare T (restrictSquare h s) := by
  intro i
  exact (T i.val).closed h (s (i.castLE h)) (hs (i.castLE h))

structure Thread where
  level : (n : ℕ) → Square n
  coherent : ∀ {m n} (h : m ≤ n), restrictSquare h (level n) = level m

def threadOf (x : Rows) : Thread := ⟨squareOf x, fun _ => rfl⟩

def depth (i j : ℕ) := max i j + 1

def decode (t : Thread) (i j : ℕ) : ℕ :=
  t.level (depth i j) ⟨i, by dsimp [depth]; omega⟩ ⟨j, by dsimp [depth]; omega⟩

theorem decode_at (t : Thread) {n : ℕ} (i j : Fin n) :
    decode t i.val j.val = t.level n i j := by
  have h : depth i.val j.val ≤ n := by
    dsimp [depth]
    have := i.isLt
    have := j.isLt
    omega
  have eq := congrFun (congrFun (t.coherent h)
    (⟨i.val, by dsimp [depth]; omega⟩ : Fin (depth i.val j.val)))
    (⟨j.val, by dsimp [depth]; omega⟩ : Fin (depth i.val j.val))
  exact eq.symm

theorem decode_threadOf (x : Rows) : decode (threadOf x) = x := by rfl

theorem threadOf_decode (t : Thread) : threadOf (decode t) = t := by
  cases t with
  | mk level coherent =>
    have e : squareOf (decode ⟨level, coherent⟩) = level := by
      funext n i j
      exact decode_at ⟨level, coherent⟩ i j
    unfold threadOf
    congr

def threadEquiv : Thread ≃ Rows :=
  ⟨decode, threadOf, threadOf_decode, decode_threadOf⟩

def Valid (T : ℕ → RowTree) (t : Thread) : Prop :=
  ∀ n, validSquare T (t.level n)

theorem valid_iff_all_rows (T : ℕ → RowTree) (t : Thread) :
    Valid T t ↔ ∀ i, IsPath (T i) (decode t i) := by
  constructor
  · intro ht i k
    let m := max k (i+1)
    have hk : k ≤ m := Nat.le_max_left _ _
    have hi : i < m := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    let ii : Fin m := ⟨i,hi⟩
    have v := (T i).closed hk (t.level m ii) (ht m ii)
    have e : crop hk (t.level m ii) = (fun j : Fin k => decode t i j.val) := by
      funext j
      exact (decode_at t ii (j.castLE hk)).symm
    rw [← e]
    exact v
  · intro h n i
    have e : (fun j : Fin n => decode t i.val j.val) = t.level n i := by
      funext j
      exact decode_at t i j
    exact e ▸ h i.val n

theorem aggregate_path_iff (T : ℕ → RowTree) :
    (∃ t, Valid T t) ↔ ∀ i, ∃ a, IsPath (T i) a := by
  constructor
  · rintro ⟨t, ht⟩ i
    exact ⟨decode t i, (valid_iff_all_rows T t).mp ht i⟩
  · intro h
    choose a ha using h
    exact ⟨threadOf a, (valid_iff_all_rows T _).mpr ha⟩

theorem aggregate_pathless_iff (T : ℕ → RowTree) :
    (¬ ∃ t, Valid T t) ↔ ∃ i, ¬ ∃ a, IsPath (T i) a := by
  classical
  rw [aggregate_path_iff]
  exact not_forall


structure Node (T : ℕ → RowTree) where
  size : ℕ
  data : Square size
  ok : validSquare T data

def Extends {T : ℕ → RowTree} (v u : Node T) : Prop :=
  ∃ h : u.size ≤ v.size, restrictSquare h v.data = u.data

def Below {T : ℕ → RowTree} (v u : Node T) : Prop :=
  u.size < v.size ∧ Extends v u

theorem extends_refl {T : ℕ → RowTree} (u : Node T) : Extends u u := ⟨le_rfl, rfl⟩

theorem extends_trans {T : ℕ → RowTree} {u v w : Node T}
    (h : Extends v u) (k : Extends w v) : Extends w u := by
  obtain ⟨h, eh⟩ := h
  obtain ⟨k, ek⟩ := k
  refine ⟨le_trans h k, ?_⟩
  exact (congrArg (restrictSquare h) ek).trans eh

theorem chain_extends {T : ℕ → RowTree} (f : ℕ → Node T)
    (hc : ∀ n, Below (f (n+1)) (f n)) {n m : ℕ} (hn : n ≤ m) : Extends (f m) (f n) := by
  induction m, hn using Nat.le_induction with
  | base => exact extends_refl _
  | succ m _ ih => exact extends_trans ih (hc m).2

theorem chain_size {T : ℕ → RowTree} (f : ℕ → Node T)
    (hc : ∀ n, Below (f (n+1)) (f n)) (n : ℕ) : n ≤ (f n).size := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact le_trans (Nat.succ_le_succ ih) (hc n).1

def threadFromChain {T : ℕ → RowTree} (f : ℕ → Node T)
    (hc : ∀ n, Below (f (n+1)) (f n)) : Thread where
  level n := restrictSquare (chain_size f hc n) (f n).data
  coherent := by
    intro m n h
    obtain ⟨_, eq⟩ := chain_extends f hc h
    exact congrArg (restrictSquare (chain_size f hc m)) eq

theorem wellFounded_iff_no_thread (T : ℕ → RowTree) :
    WellFounded (@Below T) ↔ ¬ ∃ t, Valid T t := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro hw ht
    obtain ⟨t, h⟩ := ht
    let f : ℕ → Node T := fun n => ⟨n,t.level n,h n⟩
    exact hw.false ⟨f, fun n => ⟨Nat.lt_succ_self _, Nat.le_succ _, t.coherent _⟩⟩
  · intro h
    constructor
    rintro ⟨f,hf⟩
    apply h
    exact ⟨threadFromChain f hf, fun n => restrict_preserves (chain_size f hf n) (f n).ok⟩

theorem aggregate_wellFounded_iff (T : ℕ → RowTree) :
    WellFounded (@Below T) ↔ ∃ i, ¬ ∃ a, IsPath (T i) a :=
  (wellFounded_iff_no_thread T).trans (aggregate_pathless_iff T)

end WaymarkDiagonal

namespace WaymarkPruning

universe u v

/- At stage a, a node is added if all children were present together at
   some earlier stage b<a. This gives successors and unions at limit stages. -/
inductive AtStage {X : Type u} (r : X → X → Prop) : Ordinal.{u} → X → Prop where
  | enter {a b : Ordinal.{u}} {x : X} (hb : b < a)
      (children : ∀ y, r y x → AtStage r b y) : AtStage r a x

theorem stage_mono {X : Type u} {r : X → X → Prop} {a b : Ordinal.{u}} {x : X}
    (h : AtStage r a x) (hab : a ≤ b) : AtStage r b x := by
  cases h with
  | enter hc ch => exact .enter (lt_of_lt_of_le hc hab) ch

theorem stage_successor {X : Type u} {r : X → X → Prop} (a : Ordinal.{u}) (x : X) :
    AtStage r (Order.succ a) x ↔ ∀ y, r y x → AtStage r a y := by
  constructor
  · rintro ⟨hb, ch⟩ y hy
    exact stage_mono (ch y hy) (Order.lt_succ_iff.mp hb)
  · intro h
    exact .enter (Order.lt_succ _) h

theorem stage_limit {X : Type u} {r : X → X → Prop} {a : Ordinal.{u}} {x : X}
    (hlim : ∀ b < a, Order.succ b < a) :
    AtStage r a x ↔ ∃ b < a, AtStage r b x := by
  constructor
  · rintro ⟨hb, ch⟩
    exact ⟨_, hlim _ hb, (stage_successor _ _).mpr ch⟩
  · rintro ⟨_, hb, h⟩
    exact stage_mono h hb.le

theorem stage_accessible {X : Type u} {r : X → X → Prop} {a : Ordinal.{u}} {x : X}
    (h : AtStage r a x) : Acc r x := by
  induction h with
  | enter _ _ ih => exact .intro _ ih

theorem rank_le_iff {X : Type u} {r : X → X → Prop} [IsWellFounded X r]
    (a : Ordinal.{u}) (x : X) :
    IsWellFounded.rank r x ≤ a ↔ ∀ y, r y x → IsWellFounded.rank r y < a := by
  rw [IsWellFounded.rank_eq r x, Ordinal.iSup_le_iff]
  simp only [Order.succ_le_iff, Subtype.forall]

theorem stage_iff_rank {X : Type u} {r : X → X → Prop} [IsWellFounded X r]
    (a : Ordinal.{u}) (x : X) :
    AtStage r a x ↔ IsWellFounded.rank r x < a := by
  constructor
  · intro h
    induction h with
    | enter hb ch ih => exact lt_of_le_of_lt ((rank_le_iff _ _).mpr ih) hb
  · revert a
    apply (IsWellFounded.wf (r := r)).induction x
    intro y ih a hy
    exact .enter hy (fun z hzy => ih z hzy _ (IsWellFounded.rank_lt_of_rel hzy))

theorem wellFounded_iff_global_stages {X : Type u} (r : X → X → Prop) :
    WellFounded r ↔ ∀ x, ∃ a : Ordinal.{u}, AtStage r a x := by
  constructor
  · intro h x
    letI : IsWellFounded X r := ⟨h⟩
    exact ⟨_, (stage_iff_rank (Order.succ (IsWellFounded.rank r x)) x).mpr (Order.lt_succ _)⟩
  · intro h
    exact ⟨fun x => (h x).elim fun _ hx => stage_accessible hx⟩

theorem rank_minimal {X : Type u} {r : X → X → Prop} [IsWellFounded X r]
    (label : X → Ordinal.{u}) (decr : ∀ y x, r y x → label y < label x) (x : X) :
    IsWellFounded.rank r x ≤ label x := by
  refine (IsWellFounded.wf (r := r)).induction (C := fun k => IsWellFounded.rank r k ≤ label k) x ?_
  intro z ih
  apply (rank_le_iff _ _).mpr
  intro y hy
  exact lt_of_le_of_lt (ih y hy) (decr y z hy)


theorem decreasing_map_wf {X : Type u} {Y : Type v} {r : X → X → Prop} {s : Y → Y → Prop}
    (g : X → Y) (emb : ∀ {x y}, r x y → s (g x) (g y)) (h : WellFounded s) :
    WellFounded r :=
  Subrelation.wf (fun {x y} e => @emb x y e) (InvImage.wf g h)

theorem rank_map_bound {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop}
    [IsWellFounded X r] [IsWellFounded Y s]
    (g : X → Y) (emb : ∀ {x y}, r x y → s (g x) (g y)) (x : X) :
    IsWellFounded.rank r x ≤ IsWellFounded.rank s (g x) :=
  rank_minimal (fun z => IsWellFounded.rank s (g z))
    (fun _ _ h => IsWellFounded.rank_lt_of_rel (emb h)) x

theorem wellFounded_iff_decreasing_label {X : Type u} (r : X → X → Prop) :
    WellFounded r ↔ ∃ f : X → Ordinal.{u}, ∀ ⦃x y⦄, r x y → f x < f y := by
  constructor
  · intro h
    letI : IsWellFounded X r := ⟨h⟩
    exact ⟨IsWellFounded.rank r, fun {_ _} hxy => IsWellFounded.rank_lt_of_rel hxy⟩
  · rintro ⟨f, hf⟩
    exact decreasing_map_wf (s := fun a b : Ordinal.{u} => a < b) f (fun {_ _} e => hf e) IsWellFounded.wf

end WaymarkPruning
