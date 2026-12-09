import Mathlib
namespace GrammarRecognition
universe u v
abbrev Op (A : Type u) (n : ℕ) := (Fin (n+1) → A) → A
abbrev Fam (A : Type u) := ∀ n, Set (Op A n)

def proj {A : Type u} {n : ℕ} (j : Fin (n+1)) : Op A n := fun x => x j
def subst {A : Type u} {m n : ℕ} (f : Op A m) (g : Fin (m+1) → Op A n) : Op A n :=
  fun x => f (fun i => g i x)

structure Clone (A : Type u) where
  ops : Fam A
  project : ∀ n (j : Fin (n+1)), proj j ∈ ops n
  compose : ∀ m n (f : Op A m) (g : Fin (m+1) → Op A n),
    f ∈ ops m → (∀ i, g i ∈ ops n) → subst f g ∈ ops n

section Evaluation
variable {A : Type u} {I : Type v} {n m : ℕ}
def Pres (f : Op A n) (R : Set (I → A)) : Prop :=
  ∀ c : Fin (n+1) → I → A, (∀ j, c j ∈ R) →
    (fun i => f (fun j => c j i)) ∈ R
def Inv (C : Clone A) (R : Set (I → A)) : Prop :=
  ∀ m (g : Op A m), g ∈ C.ops m → Pres g R

def Eval (C : Clone A) (rows : I → Fin (n+1) → A) : Set (I → A) :=
  {w | ∃ g ∈ C.ops n, ∀ i, w i = g (rows i)}

theorem evaluation_projection (C : Clone A) (rows : I → Fin (n+1) → A) (j : Fin (n+1)) :
    (fun i => rows i j) ∈ Eval C rows :=
  ⟨proj j,C.project _ _,fun _ => rfl⟩

theorem evaluation_invariant (C : Clone A) (rows : I → Fin (n+1) → A) :
    Inv C (Eval C rows) := by
  classical
  intro m f hf c hc
  choose g hg he using hc
  refine ⟨subst f g,C.compose _ _ _ _ hf hg,?_⟩
  intro i
  change f (fun j => c j i) = f (fun j => g j (rows i))
  congr 1
  funext j
  exact he j i

theorem evaluation_recovers_matches (C : Clone A) (f : Op A n) (rows : I → Fin (n+1) → A)
    (h : Pres f (Eval C rows)) : ∃ g ∈ C.ops n, ∀ i, f (rows i) = g (rows i) := by
  exact h (fun j i => rows i j) (fun j => evaluation_projection C rows j)

theorem matches_preserve (C : Clone A) (f : Op A n)
    (h : ∀ rows : I → Fin (n+1) → A, ∃ g ∈ C.ops n, ∀ i, f (rows i) = g (rows i))
    (R : Set (I → A)) (hR : Inv C R) : Pres f R := by
  intro c hc
  obtain ⟨g,hg,he⟩ := h (fun i j => c j i)
  have hm := hR n g hg c hc
  have eq : (fun i => f (fun j => c j i)) = (fun i => g (fun j => c j i)) := funext he
  rwa [eq]

theorem all_invariants_iff_matches (C : Clone A) (f : Op A n) :
    (∀ R : Set (I → A), Inv C R → Pres f R) ↔
    (∀ rows : I → Fin (n+1) → A, ∃ g ∈ C.ops n, ∀ i, f (rows i) = g (rows i)) := by
  constructor
  · intro h rows
    exact evaluation_recovers_matches C f rows (h _ (evaluation_invariant C rows))
  · intro h R hR
    exact matches_preserve C f h R hR

theorem full_evaluation_recovers_operation (C : Clone A) (f : Op A n)
    (h : Pres f (Eval C (fun x : Fin (n+1) → A => x))) : f ∈ C.ops n := by
  obtain ⟨g,hg,he⟩ := evaluation_recovers_matches C f (fun x : Fin (n+1) → A => x) h
  have e : f = g := funext he
  rwa [e]

theorem distinct_operation_has_invariant_separator (C : Clone A) (f : Op A n)
    (hn : f ∉ C.ops n) :
    ∃ R : Set ((Fin (n+1) → A) → A), Inv C R ∧ ¬ Pres f R := by
  refine ⟨Eval C id,evaluation_invariant C id,?_⟩
  intro h
  exact hn (full_evaluation_recovers_operation C f h)
end Evaluation

section Centralizers
variable {A : Type u}
def Commutes {m n : ℕ} (f : Op A m) (g : Op A n) : Prop :=
  ∀ a : Fin (m+1) → Fin (n+1) → A,
    f (fun i => g (a i)) = g (fun j => f (fun i => a i j))

def Perp (C : Fam A) : Fam A := fun m => { f : Op A m | ∀ n (g : Op A n), g ∈ C n → Commutes f g}
def LeF (C D : Fam A) : Prop := ∀ n, C n ⊆ D n

theorem comm_symm {m n : ℕ} {f : Op A m} {g : Op A n} :
    Commutes f g ↔ Commutes g f := by
  constructor
  · intro h a; exact (h (fun i j => a j i)).symm
  · intro h a; exact (h (fun j i => a i j)).symm

theorem perp_anti {C D : Fam A} (h : LeF C D) : LeF (Perp D) (Perp C) := by
  intro m f hf n g hg; exact hf n g (h n hg)

theorem included_double_perp (C : Fam A) : LeF C (Perp (Perp C)) := by
  intro m f hf n g hg
  exact comm_symm.mp (hg m f hf)

theorem triple_perp (C : Fam A) : Perp (Perp (Perp C)) = Perp C := by
  funext n; ext f; constructor
  · intro hf; exact perp_anti (included_double_perp C) n hf
  · intro hf; exact included_double_perp (Perp C) n hf

theorem same_perp_bounded (C D : Fam A) (h : Perp C = Perp D) :
    LeF D (Perp (Perp C)) := by
  rw [h]; exact included_double_perp D

theorem perp_projection (C : Fam A) (n : ℕ) (j : Fin (n+1)) :
    proj j ∈ Perp C n := by
  intro m f hf a; rfl

theorem perp_substitution (C : Fam A) (m n : ℕ) (f : Op A m)
    (g : Fin (m+1) → Op A n) (hf : f ∈ Perp C m) (hg : ∀ i, g i ∈ Perp C n) : subst f g ∈ Perp C n := by
  intro l h hh a
  change f (fun i => g i (fun j => h (a j))) =
    h (fun b => f (fun i => g i (fun j => a j b)))
  have hg' : ∀ i, g i (fun j => h (a j)) = h (fun b => g i (fun j => a j b)) :=
    fun i => hg i l h hh a
  simp_rw [hg']
  exact hf l h hh (fun i b => g i (fun j => a j b))

def centralizerClone (C : Fam A) : Clone A where
  ops := Perp C
  project := perp_projection C
  compose := perp_substitution C

theorem outsider_separation (C : Fam A) (m : ℕ) (f : Op A m)
    (hn : f ∉ Perp C m) :
    ∃ (n : ℕ) (g : Op A n), g ∈ C n ∧ ¬ Commutes f g := by
  classical
  by_contra h
  apply hn
  intro n g hg
  by_contra hcom
  exact h ⟨n,g,hg,hcom⟩
end Centralizers
section BooleanObstruction
def imp (a b : Bool) : Bool := (!a) || b

def GlobalSep {n : ℕ} (f : Op Bool n) : Prop :=
  ∃ i : Fin (n+1), ∀ x : Fin (n+1) → Bool, x i = true → f x = true

def Sep {n : ℕ} (k : ℕ) (f : Op Bool n) : Prop :=
  ∀ rows : Fin k → Fin (n+1) → Bool, (∀ r, f (rows r) = false) →
    ∃ i, ∀ r, rows r i = false

theorem implication_sep : GlobalSep (fun x : Fin 2 → Bool => imp (x 0) (x 1)) := by
  refine ⟨1,?_⟩
  intro x hx
  simp [imp,hx]

theorem globalsep_to_sep {n k : ℕ} {f : Op Bool n} (hf : GlobalSep f) : Sep k f := by
  obtain ⟨i,hi⟩ := hf
  intro rows hz
  refine ⟨i,?_⟩
  intro r
  cases he : rows r i
  · rfl
  · have h := hi (rows r) he
    simp [hz r] at h

theorem sep_proj {n k : ℕ} (j : Fin (n+1)) : Sep k (proj (A:=Bool) j) :=
  fun _ hz => ⟨j,hz⟩

theorem sep_subst {m n k : ℕ} {f : Op Bool m} {g : Fin (m+1) → Op Bool n}
    (hf : Sep k f) (hg : ∀ i, Sep k (g i)) : Sep k (subst f g) := by
  intro rows h
  obtain ⟨j,hj⟩ := hf (fun r i => g i (rows r)) h
  exact hg j rows hj

theorem global_projection {n : ℕ} (i : Fin (n+1)) : GlobalSep (proj (A:=Bool) i) :=
  ⟨i,fun _ h => h⟩

theorem global_subst {m n : ℕ} {f : Op Bool m} {g : Fin (m+1) → Op Bool n}
    (hf : GlobalSep f) (hg : ∀ i, GlobalSep (g i)) : GlobalSep (subst f g) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨i,hi⟩ := hg j
  exact ⟨i,fun x hx => hj _ (hi x hx)⟩

theorem sep_for_arity {n k : ℕ} {f : Op Bool n} (hk : n+1 ≤ k) (hs : Sep k f) :
    GlobalSep f := by
  classical
  by_contra hnot
  unfold GlobalSep at hnot
  push_neg at hnot
  have hex : ∀ i : Fin (n+1), ∃ x : Fin (n+1) → Bool, x i = true ∧ f x = false := by
    intro i
    obtain ⟨x,hx,hf⟩ := hnot i
    refine ⟨x,hx,?_⟩
    cases he : f x
    · rfl
    · exact False.elim (hf he)
  choose row hr hc using hex
  let idx : Fin k → Fin (n+1) := fun r => if h : r.val < n+1 then ⟨r.val,h⟩ else 0
  obtain ⟨i,hi⟩ := hs (fun r => row (idx r)) (fun r => hc (idx r))
  let r : Fin k := ⟨i.val,lt_of_lt_of_le i.isLt hk⟩
  have hidx : idx r = i := by
    apply Fin.ext
    dsimp [idx,r]
    rw [if_pos i.isLt]
  have := hi r
  rw [hidx,hr i] at this
  contradiction

def unitRow {n : ℕ} (i : Fin (n+1)) : Fin (n+1) → Bool :=
  fun j => decide (j = i)
noncomputable def singletonZero {n : ℕ} : Op Bool n := fun x =>
  if ∃ i, x = unitRow i then false else true

theorem singleton_zero_iff {n : ℕ} (x : Fin (n+1) → Bool) :
    singletonZero x = false ↔ ∃ i, x = unitRow i := by
  classical
  unfold singletonZero
  split <;> simp_all

theorem singleton_not_global {n : ℕ} : ¬ GlobalSep (@singletonZero n) := by
  rintro ⟨i,hi⟩
  have h := hi (unitRow i) (by simp [unitRow])
  have h' := (singleton_zero_iff (unitRow i)).mpr ⟨i,rfl⟩
  simp [h'] at h

theorem singleton_k_sep (k : ℕ) : Sep k (@singletonZero k) := by
  classical
  intro rows hz
  choose idx hidx using (fun r => (singleton_zero_iff (rows r)).mp (hz r))
  have hn : ¬ Function.Surjective idx := by
    intro hs
    have he := Fintype.card_le_of_surjective idx hs
    simp at he
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_⟩
  intro r
  rw [hidx r]
  simp [unitRow,Ne.symm (hi r)]

theorem singleton_fails_next (k : ℕ) : ¬ Sep (k+1) (@singletonZero k) := by
  intro hs
  obtain ⟨i,hi⟩ := hs unitRow (fun r => (singleton_zero_iff (unitRow r)).mpr ⟨r,rfl⟩)
  have h := hi i
  simp [unitRow] at h

theorem singleton_top (k : ℕ) (hk : 1 ≤ k) : @singletonZero k (fun _ => true) = true := by
  classical
  unfold singletonZero
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    have hn : ¬ ∀ j : Fin (k+1), j = i := by
      intro hall
      have h0 := hall 0
      have h1 := hall ⟨1,by omega⟩
      have h := h0.trans h1.symm
      have e := congrArg Fin.val h
      simp at e
    push_neg at hn
    obtain ⟨j,hj⟩ := hn
    have h := congrFun hi j
    simp [unitRow,hj] at h
  · rfl

def nonzero (k : ℕ) : Set (Fin k → Bool) := {a | ∃ r, a r = true}

theorem sep_iff_pres {n k : ℕ} (f : Op Bool n) :
    Sep k f ↔ Pres f (nonzero k) := by
  classical
  constructor
  · intro hs cols hc
    by_contra hn
    change ¬ ∃ r, f (fun j => cols j r) = true at hn
    push_neg at hn
    have hz : ∀ r, f (fun j => cols j r) = false := by
      intro r
      cases h : f (fun j => cols j r)
      · rfl
      · exact False.elim (hn r h)
    obtain ⟨i,hi⟩ := hs (fun r j => cols j r) hz
    obtain ⟨r,hr⟩ := hc i
    have hf := hi r
    rw [hr] at hf
    contradiction
  · intro h rows hz
    by_contra hn
    push_neg at hn
    have hcols : ∀ j, (fun r => rows r j) ∈ nonzero k := by
      intro j
      obtain ⟨r,hr⟩ := hn j
      refine ⟨r,?_⟩
      cases h : rows r j
      · exact False.elim (hr h)
      · exact h
    obtain ⟨r,hr⟩ := h (fun j r => rows r j) hcols
    change f (rows r) = true at hr
    rw [hz r] at hr
    contradiction

theorem sep_matches_global {n k : ℕ} (f : Op Bool n) (hs : Sep k f)
    (rows : Fin k → Fin (n+1) → Bool) :
    ∃ g : Op Bool n, GlobalSep g ∧ ∀ r, f (rows r) = g (rows r) := by
  classical
  by_cases hn : ∃ r, f (rows r) = false
  · obtain ⟨r0,hr0⟩ := hn
    let r' : Fin k → Fin (n+1) → Bool := fun r =>
      if f (rows r) = false then rows r else rows r0
    have hz : ∀ r, f (r' r) = false := by
      intro r
      simp [r']
      split <;> simp_all
    obtain ⟨i,hi⟩ := hs r' hz
    let g : Op Bool n := fun x => if ∃ r, rows r = x then f x else true
    refine ⟨g,⟨i,?_⟩,?_⟩
    · intro x hx
      by_cases hp : ∃ r, rows r = x
      · obtain ⟨r,rfl⟩ := hp
        have hh : f (rows r) = true := by
          cases he : f (rows r)
          · have h' := hi r
            simp [r',he,hx] at h'
          · rfl
        simp [g,hh]
      · simp [g,hp]
    · intro r
      have he : ∃ s, rows s = rows r := ⟨r,rfl⟩
      simp [g,he]
  · refine ⟨fun _ => true,⟨0,fun _ _ => rfl⟩,?_⟩
    intro r
    cases he : f (rows r)
    · exact False.elim (hn ⟨r,he⟩)
    · rfl

theorem local_global_to_sep {n k : ℕ} (f : Op Bool n)
    (h : ∀ rows : Fin k → Fin (n+1) → Bool,
      ∃ g : Op Bool n, GlobalSep g ∧ ∀ r, f (rows r) = g (rows r)) : Sep k f := by
  intro rows hz
  obtain ⟨g,hg,hmatch⟩ := h rows
  exact globalsep_to_sep hg rows (fun r => (hmatch r).symm.trans (hz r))

end BooleanObstruction

section ImplicationHom
variable {I : Type v}
def ImpHom (h : (I → Bool) → Bool) : Prop :=
  ∀ x y : I → Bool, h (fun i => imp (x i) (y i)) = imp (h x) (h y)

theorem imp_hom_top (h : (I → Bool) → Bool) (hh : ImpHom h) :
    h (fun _ => true) = true := by
  have he := hh (fun _ => false) (fun _ => false)
  simpa [imp] using he

theorem imp_hom_bottom_one (h : (I → Bool) → Bool) (hh : ImpHom h)
    (hb : h (fun _ => false) = true) (x : I → Bool) : h x = true := by
  have he := hh (fun _ => false) x
  simpa [imp,hb,imp_hom_top h hh] using he.symm

theorem imp_hom_neg (h : (I → Bool) → Bool) (hh : ImpHom h)
    (hb : h (fun _ => false) = false) (x : I → Bool) :
    h (fun i => !(x i)) = !(h x) := by
  simpa [imp,hb] using hh x (fun _ => false)

theorem bool_or_imp (x y : Bool) : imp (imp x y) y = (x || y) := by
  cases x <;> cases y <;> decide

theorem imp_hom_or (h : (I → Bool) → Bool) (hh : ImpHom h) (x y : I → Bool) :
    h (fun i => x i || y i) = (h x || h y) := by
  have he := hh (fun i => imp (x i) (y i)) y
  rw [hh x y] at he
  simpa only [bool_or_imp] using he

theorem imp_hom_and (h : (I → Bool) → Bool) (hh : ImpHom h)
    (hb : h (fun _ => false) = false) (x y : I → Bool) :
    h (fun i => x i && y i) = (h x && h y) := by
  have ho := imp_hom_or h hh (fun i => !(x i)) (fun i => !(y i))
  rw [imp_hom_neg h hh hb x, imp_hom_neg h hh hb y] at ho
  have he := imp_hom_neg h hh hb (fun i => (!(x i)) || (!(y i)))
  rw [ho] at he
  simpa only [Bool.not_or, Bool.not_not] using he

inductive BTerm (n : ℕ) where
  | atom : Fin (n+1) → BTerm n
  | bot : BTerm n
  | implies : BTerm n → BTerm n → BTerm n

def eval {n : ℕ} : BTerm n → Op Bool n
  | .atom j, x => x j
  | .bot, _ => false
  | .implies t s, x => imp (eval t x) (eval s x)

theorem imp_hom_pres_term (h : (I → Bool) → Bool) (hh : ImpHom h)
    (hb : h (fun _ => false) = false) {n : ℕ} (t : BTerm n)
    (x : Fin (n+1) → I → Bool) :
    h (fun i => eval t (fun j => x j i)) = eval t (fun j => h (x j)) := by
  induction t with
  | atom j => rfl
  | bot => exact hb
  | implies t s iht ihs =>
    change h (fun i => imp (eval t (fun j => x j i)) (eval s (fun j => x j i))) =
      imp (eval t (fun j => h (x j))) (eval s (fun j => h (x j)))
    rw [hh,iht,ihs]

def BTerm.top {n : ℕ} : BTerm n := .implies .bot .bot
def BTerm.not {n : ℕ} (t : BTerm n) : BTerm n := .implies t .bot
def BTerm.or {n : ℕ} (t s : BTerm n) : BTerm n := .implies (.implies t s) s
def BTerm.and {n : ℕ} (t s : BTerm n) : BTerm n := (t.not.or s.not).not

theorem eval_top {n : ℕ} (x : Fin (n+1) → Bool) : eval BTerm.top x = true := by rfl
theorem eval_not {n : ℕ} (t : BTerm n) (x : Fin (n+1) → Bool) :
    eval t.not x = !(eval t x) := by simp [BTerm.not,eval,imp]
theorem eval_or {n : ℕ} (t s : BTerm n) (x : Fin (n+1) → Bool) :
    eval (t.or s) x = (eval t x || eval s x) := by
  simp only [BTerm.or,eval,bool_or_imp]
theorem eval_and {n : ℕ} (t s : BTerm n) (x : Fin (n+1) → Bool) :
    eval (t.and s) x = (eval t x && eval s x) := by
  simp only [BTerm.and,eval_not,eval_or,Bool.not_or,Bool.not_not]

def lit {n : ℕ} (a : Fin (n+1) → Bool) (j : Fin (n+1)) : BTerm n :=
  if a j then BTerm.atom j else (BTerm.atom j).not

theorem lit_eval {n : ℕ} (a x : Fin (n+1) → Bool) (j : Fin (n+1)) :
    eval (lit a j) x = true ↔ x j = a j := by
  cases h : a j <;> cases h' : x j <;> simp [lit,h,h',eval_not,eval]

def rowTerm {n : ℕ} (a : Fin (n+1) → Bool) : List (Fin (n+1)) → BTerm n
  | [] => .top
  | j::js => (lit a j).and (rowTerm a js)

theorem rowTerm_eval {n : ℕ} (a x : Fin (n+1) → Bool) (l : List (Fin (n+1))) :
    eval (rowTerm a l) x = true ↔ ∀ j ∈ l, x j = a j := by
  induction l with
  | nil => simp [rowTerm,eval_top]
  | cons j js ih =>
    simp only [rowTerm,eval_and,Bool.and_eq_true,lit_eval,ih,List.mem_cons]
    constructor
    · rintro ⟨hj,hjs⟩ i (rfl|hm)
      · exact hj
      · exact hjs i hm
    · intro h
      exact ⟨h j (Or.inl rfl),fun i hi => h i (Or.inr hi)⟩

def minterm {n : ℕ} (a : Fin (n+1) → Bool) : BTerm n :=
  rowTerm a (List.finRange (n+1))

theorem minterm_eval {n : ℕ} (a x : Fin (n+1) → Bool) :
    eval (minterm a) x = true ↔ x = a := by
  rw [minterm,rowTerm_eval]
  constructor
  · intro h; funext j; exact h j (List.mem_finRange j)
  · rintro rfl; simp

def disjoin {n : ℕ} : List (BTerm n) → BTerm n
  | [] => .bot
  | t::ts => t.or (disjoin ts)

theorem eval_disjoin {n : ℕ} (l : List (BTerm n)) (x : Fin (n+1) → Bool) :
    eval (disjoin l) x = true ↔ ∃ t ∈ l, eval t x = true := by
  induction l with
  | nil => simp [disjoin,eval]
  | cons t ts ih =>
    rw [disjoin,eval_or,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨s,hs,he⟩)
      · exact ⟨t,List.mem_cons_self, h⟩
      · exact ⟨s,List.mem_cons_of_mem _ hs,he⟩
    · rintro ⟨s,hs,he⟩
      rcases List.mem_cons.mp hs with rfl|hm
      · exact Or.inl he
      · exact Or.inr ⟨s,hm,he⟩

theorem representable_bool {n : ℕ} (f : Op Bool n) :
    ∃ t : BTerm n, ∀ x, eval t x = f x := by
  classical
  let vals : List (Fin (n+1) → Bool) := (Finset.univ.filter (fun a => f a = true)).toList
  let term := disjoin (vals.map minterm)
  refine ⟨term,?_⟩
  intro x
  have h : eval term x = true ↔ f x = true := by
    rw [show term = disjoin (vals.map minterm) from rfl,eval_disjoin]
    constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      have hx := (minterm_eval a x).mp he
      subst a
      simpa [vals] using ha
    · intro hf
      refine ⟨minterm x,List.mem_map.mpr ⟨x,?_ ,rfl⟩,(minterm_eval x x).mpr rfl⟩
      simp [vals,hf]
  cases h1 : eval term x <;> cases h2 : f x <;> simp_all

theorem imp_hom_pres_any (h : (I → Bool) → Bool) (hh : ImpHom h)
    (hb : h (fun _ => false) = false) {n : ℕ} (f : Op Bool n)
    (x : Fin (n+1) → I → Bool) :
    h (fun i => f (fun j => x j i)) = f (fun j => h (x j)) := by
  obtain ⟨t,he⟩ := representable_bool f
  have htf : eval t = f := funext he
  rw [← htf]
  exact imp_hom_pres_term h hh hb t x

theorem imp_hom_pres_top_preserving (h : (I → Bool) → Bool) (hh : ImpHom h)
    {n : ℕ} (f : Op Bool n) (hf : f (fun _ => true) = true)
    (x : Fin (n+1) → I → Bool) :
    h (fun i => f (fun j => x j i)) = f (fun j => h (x j)) := by
  cases hb : h (fun _ => false)
  · exact imp_hom_pres_any _ hh hb f x
  · simp_rw [imp_hom_bottom_one h hh hb]
    exact hf.symm

inductive ITerm (n : ℕ) where
  | atom : Fin (n+1) → ITerm n
  | implies : ITerm n → ITerm n → ITerm n

def ieval {n : ℕ} : ITerm n → Op Bool n
  | .atom j, x => x j
  | .implies t s, x => imp (ieval t x) (ieval s x)

def ITerm.or {n : ℕ} (t s : ITerm n) : ITerm n := .implies (.implies t s) s

def liftTerm {n : ℕ} (i : Fin (n+1)) : BTerm n → ITerm n
  | .atom j => (ITerm.atom i).or (.atom j)
  | .bot => .atom i
  | .implies t s => .implies (liftTerm i t) (liftTerm i s)

theorem liftTerm_eval {n : ℕ} (i : Fin (n+1)) (t : BTerm n) (x : Fin (n+1) → Bool) :
    ieval (liftTerm i t) x = if x i then true else eval t x := by
  induction t with
  | atom j =>
    simp only [liftTerm,ITerm.or,ieval,bool_or_imp,eval]
    cases h : x i <;> simp
  | bot =>
    simp only [liftTerm,ieval,eval]
    cases h : x i <;> simp
  | implies t s ht hs =>
    simp only [liftTerm,ieval,eval,ht,hs]
    cases h : x i <;> simp [imp]

theorem implication_term_global {n : ℕ} (t : ITerm n) : GlobalSep (ieval t) := by
  induction t with
  | atom j => exact global_projection j
  | implies t s ht hs =>
    obtain ⟨i,hi⟩ := hs
    refine ⟨i,?_⟩
    intro x hx
    change imp (ieval t x) (ieval s x) = true
    simp [imp,hi x hx]

theorem implication_grammar_exact {n : ℕ} (f : Op Bool n) :
    GlobalSep f ↔ ∃ t : ITerm n, ieval t = f := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht⟩ := representable_bool f
    refine ⟨liftTerm i t,funext ?_⟩
    intro x
    rw [liftTerm_eval,ht]
    cases he : x i
    · rfl
    · simpa using (hi x he).symm
  · rintro ⟨t,rfl⟩
    exact implication_term_global t

inductive ETerm (k n : ℕ) where
  | atom : Fin (n+1) → ETerm k n
  | implies : ETerm k n → ETerm k n → ETerm k n
  | extra : (Fin (k+1) → ETerm k n) → ETerm k n

noncomputable def eeval {k n : ℕ} : ETerm k n → Op Bool n
  | .atom j, x => x j
  | .implies t s, x => imp (eeval t x) (eeval s x)
  | .extra gs, x => singletonZero (fun j => eeval (gs j) x)

theorem extended_grammar_sep {k n : ℕ} (t : ETerm k n) : Sep k (eeval t) := by
  induction t with
  | atom j => exact sep_proj j
  | implies t s ht hs =>
    intro rows hz
    apply hs rows
    intro r
    have h := hz r
    change imp (eeval t (rows r)) (eeval s (rows r)) = false at h
    cases he : eeval s (rows r)
    · rfl
    · simp [imp,he] at h
  | extra gs hg =>
    exact sep_subst (singleton_k_sep k) hg

theorem all_low_terms_covered {k n : ℕ} (h : n+1 ≤ k) (t : ETerm k n) :
    ∃ s : ITerm n, ieval s = eeval t := by
  exact (implication_grammar_exact _).mp (sep_for_arity h (extended_grammar_sep t))

theorem extra_actual_term (k : ℕ) :
    ∃ t : ETerm k k, eeval t = @singletonZero k := by
  exact ⟨.extra ETerm.atom,rfl⟩

theorem strict_new_operation (k : ℕ) :
    ∃ t : ETerm k k, ¬ ∃ s : ITerm k, ieval s = eeval t := by
  obtain ⟨t,ht⟩ := extra_actual_term k
  exact ⟨t,fun hed => singleton_not_global ((implication_grammar_exact _).mpr (by rwa [ht] at hed))⟩

theorem extended_matches_imp {k n : ℕ} (t : ETerm k n)
    (rows : Fin k → Fin (n+1) → Bool) :
    ∃ s : ITerm n, ∀ r, eeval t (rows r) = ieval s (rows r) := by
  obtain ⟨g,hg,hm⟩ := sep_matches_global (eeval t) (extended_grammar_sep t) rows
  obtain ⟨s,hs⟩ := (implication_grammar_exact g).mp hg
  exact ⟨s,fun r => by simpa only [hs] using hm r⟩

theorem extended_top {k n : ℕ} (hk : 1 ≤ k) (t : ETerm k n) :
    eeval t (fun _ => true) = true := by
  induction t with
  | atom j => rfl
  | implies t s ht hs =>
    simp [eeval,imp,ht,hs]
  | extra gs hg =>
    change singletonZero (fun j => eeval (gs j) (fun _ => true)) = true
    simp_rw [hg]
    exact singleton_top k hk

theorem implication_homs_preserve_all_extended (h : (I → Bool) → Bool)
    (hh : ImpHom h) {k n : ℕ} (hk : 1 ≤ k)
    (t : ETerm k n) (x : Fin (n+1) → I → Bool) :
    h (fun i => eeval t (fun j => x j i)) = eeval t (fun j => h (x j)) :=
  imp_hom_pres_top_preserving h hh (eeval t) (extended_top hk t) x

end ImplicationHom
section ResourceObstruction
inductive BinaryTree where
  | leaf
  | node (left right : BinaryTree)

def leaves : BinaryTree → ℕ
  | .leaf => 1
  | .node a b => leaves a + leaves b

theorem positive_leaves (t : BinaryTree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | node a b ha hb => simp only [leaves]; omega

theorem one_leaf (t : BinaryTree) (h : leaves t = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node a b =>
    have ha := positive_leaves a
    have hb := positive_leaves b
    simp only [leaves] at h
    omega

theorem two_leaves (t : BinaryTree) (h : leaves t = 2) : t = .node .leaf .leaf := by
  cases t with
  | leaf => simp [leaves] at h
  | node a b =>
    have ha := positive_leaves a
    have hb := positive_leaves b
    simp only [leaves] at h
    rw [one_leaf a (by omega),one_leaf b (by omega)]

theorem or_not_imp : (fun a b : Bool => a || b) ≠ imp := by
  intro h
  have h' := congrFun (congrFun h false) false
  simp [imp] at h'
theorem or_not_swapped : (fun a b : Bool => a || b) ≠ fun a b => imp b a := by
  intro h
  have h' := congrFun (congrFun h false) false
  simp [imp] at h'
end ResourceObstruction
end GrammarRecognition
