import Mathlib

set_option autoImplicit false

namespace IntrinsicFactors

variable {M : Type*} [Monoid M]

def ClosedFactors (A : Set M) : Prop :=
  1 ∈ A ∧ (∀ ⦃x y⦄, x ∈ A → y ∈ A → x * y ∈ A) ∧
  (∀ ⦃x y : M⦄, x * y ∈ A → x ∈ A ∧ y ∈ A)

def ExactPair (A B : Set M) : Prop :=
  (∀ z : M, ∃ a ∈ A, ∃ b ∈ B, a * b = z) ∧
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a * b = c * d → a = c ∧ b = d

theorem closed_inter {A B : Set M} (ha : ClosedFactors A) (hb : ClosedFactors B) :
    ClosedFactors (A ∩ B) := by
  refine ⟨⟨ha.1,hb.1⟩, ?_, ?_⟩
  · intro x y hx hy
    exact ⟨ha.2.1 hx.1 hy.1,hb.2.1 hx.2 hy.2⟩
  · intro x y h
    exact ⟨⟨(ha.2.2 h.1).1,(hb.2.2 h.2).1⟩,⟨(ha.2.2 h.1).2,(hb.2.2 h.2).2⟩⟩

theorem cross_trivial {A B : Set M} (ha : 1 ∈ A) (hb : 1 ∈ B)
    (h : ExactPair A B) {x : M} (hx : x ∈ A ∩ B) : x = 1 :=
  (h.2 x hx.1 1 hb 1 ha x hx.2 (by simp)).1

theorem restricted_pair {A B P : Set M} (h : ExactPair A B) (p : ClosedFactors P)
    {x : M} (hx : x ∈ P) :
    ∃ a ∈ P ∩ A, ∃ b ∈ P ∩ B, a * b = x := by
  obtain ⟨a,ha,b,hb,e⟩ := h.1 x
  have q := p.2.2 (e ▸ hx : a * b ∈ P)
  exact ⟨a,⟨q.1,ha⟩,b,⟨q.2,hb⟩,e⟩

def ExactQuad (A B C D : Set M) : Prop :=
  (∀ x : M, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, (a*b)*(c*d) = x) ∧
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
    ∀ w ∈ A, ∀ x ∈ B, ∀ y ∈ C, ∀ z ∈ D,
      (a*b)*(c*d) = (w*x)*(y*z) → a = w ∧ b = x ∧ c = y ∧ d = z

theorem exact_inter_refinement {A B P Q : Set M} (ha : ClosedFactors A) (hb : ClosedFactors B)
    (h : ExactPair A B) (g : ExactPair P Q) :
    ExactQuad (A ∩ P) (A ∩ Q) (B ∩ P) (B ∩ Q) := by
  constructor
  · intro z
    obtain ⟨x,hx,y,hy,eq⟩ := h.1 z
    obtain ⟨a,haa,b,hbb,e⟩ := restricted_pair g ha hx
    obtain ⟨c,hcc,d,hdd,f⟩ := restricted_pair g hb hy
    exact ⟨a,haa,b,hbb,c,hcc,d,hdd,by rw [e,f,eq]⟩
  · intro a haa b hbb c hcc d hdd w hww x hxx y hyy z hzz e
    have h' := h.2 _ (ha.2.1 haa.1 hbb.1) _ (hb.2.1 hcc.1 hdd.1)
        _ (ha.2.1 hww.1 hxx.1) _ (hb.2.1 hyy.1 hzz.1) e
    have h₁ := g.2 _ haa.2 _ hbb.2 _ hww.2 _ hxx.2 h'.1
    have h₂ := g.2 _ hcc.2 _ hdd.2 _ hyy.2 _ hzz.2 h'.2
    exact ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩

theorem closed_factors_of_prod {A : Set M} (h : ClosedFactors A) (l : List M) :
    l.prod ∈ A ↔ ∀ x ∈ l, x ∈ A := by
  induction l with
  | nil => simp [h.1]
  | cons x l ih =>
    simp only [List.prod_cons, List.mem_cons]
    constructor
    · intro hh y hy
      obtain ⟨hx,ht⟩ := h.2.2 hh
      rcases hy with rfl | hy
      · exact hx
      · exact ih.mp ht _ hy
    · intro hh
      exact h.2.1 (hh _ (Or.inl rfl)) (ih.mpr (fun y hy => hh _ (Or.inr hy)))

theorem closed_generated_eq {A B G : Set M} (ha : ClosedFactors A) (hb : ClosedFactors B)
    (gen : ∀ x : M, ∃ l : List M, l.prod = x ∧ ∀ g ∈ l, g ∈ G)
    (eqG : ∀ g ∈ G, g ∈ A ↔ g ∈ B) : A = B := by
  ext x
  obtain ⟨l,hl,hg⟩ := gen x
  rw [← hl, closed_factors_of_prod ha, closed_factors_of_prod hb]
  constructor <;> intro hh y hy
  · exact (eqG y (hg y hy)).1 (hh y hy)
  · exact (eqG y (hg y hy)).2 (hh y hy)

theorem productive_factor_has_generator {A G : Set M} (ha : ClosedFactors A)
    (gen : ∀ x : M, ∃ l : List M, l.prod = x ∧ ∀ g ∈ l, g ∈ G)
    (x : M) (hx : x ∈ A) (hn : x ≠ 1) :
    ∃ g ∈ G, g ∈ A ∧ g ≠ 1 := by
  obtain ⟨l,hl,hg⟩ := gen x
  have hm : ∀ g ∈ l, g ∈ A := (closed_factors_of_prod ha l).mp (hl.symm ▸ hx)
  by_contra! h
  have one : ∀ g ∈ l, g = 1 := fun g hg' => h g (hg g hg') (hm g hg')
  have aux : ∀ t : List M, (∀ a ∈ t, a = 1) → t.prod = 1 := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih =>
      intro o
      rw [List.prod_cons, o a (by simp), one_mul]
      exact ih (fun g hgt => o g (by simp [hgt]))
  exact hn (hl.symm.trans (aux l one))

def FitsList (L : List (Set M)) (xs : List M) : Prop :=
  List.Forall₂ (fun x A => x ∈ A) xs L

def ExactList (L : List (Set M)) : Prop :=
  (∀ x : M, ∃ xs : List M, FitsList L xs ∧ xs.prod = x) ∧
  ∀ xs ys : List M, FitsList L xs → FitsList L ys → xs.prod = ys.prod → xs = ys

theorem restrict_list {P : Set M} {L : List (Set M)} (h : ExactList L)
    (hp : ClosedFactors P) {x : M} (hx : x ∈ P) :
    ∃ xs : List M, FitsList L xs ∧ xs.prod = x ∧ ∀ y ∈ xs, y ∈ P := by
  obtain ⟨xs,hxs,he⟩ := h.1 x
  refine ⟨xs,hxs,he,?_⟩
  exact (closed_factors_of_prod hp xs).mp (he.symm ▸ hx)

def RowOK (Q : List (Set M)) (row : List M) (P : Set M) : Prop :=
  FitsList Q row ∧ ∀ x ∈ row, x ∈ P

def GridOK (P Q : List (Set M)) (grid : List (List M)) : Prop :=
  List.Forall₂ (RowOK Q) grid P

theorem rows_product_fits {P Q : List (Set M)} {grid : List (List M)}
    (closed : ∀ A ∈ P, ClosedFactors A) (hg : GridOK P Q grid) :
    FitsList P (grid.map List.prod) := by
  induction hg with
  | nil => exact List.Forall₂.nil
  | @cons row A rows As hr hrows ih =>
    change List.Forall₂ _ (row.prod :: rows.map List.prod) (A :: As)
    have hc : ClosedFactors A := closed A (by simp)
    have hin : row.prod ∈ A := (closed_factors_of_prod hc row).2 hr.2
    exact List.Forall₂.cons hin (ih (fun C hC => closed C (by simp [hC])))

theorem construct_rows {P Q : List (Set M)} (hQ : ExactList Q) {xs : List M}
    (hf : FitsList P xs) (closed : ∀ A ∈ P, ClosedFactors A) :
    ∃ grid : List (List M), GridOK P Q grid ∧ grid.map List.prod = xs := by
  induction hf with
  | nil => exact ⟨[],List.Forall₂.nil,rfl⟩
  | @cons x A xs As hx hxs ih =>
    obtain ⟨row,hr,he,hm⟩ := restrict_list hQ (closed A (by simp)) hx
    obtain ⟨tail,ht,he'⟩ := ih (fun C hC => closed C (by simp [hC]))
    exact ⟨row :: tail,List.Forall₂.cons ⟨hr,hm⟩ ht,by simp [he,he']⟩

theorem row_grid_injective {P Q : List (Set M)} {g h : List (List M)}
    (ex : ExactList Q) (hg : GridOK P Q g) (hh : GridOK P Q h)
    (eq : g.map List.prod = h.map List.prod) : g = h := by
  induction hg generalizing h with
  | nil =>
    cases hh
    rfl
  | @cons r A rs As hr hrs ih =>
    cases hh with
    | @cons t ts _ _ ht hts =>
      simp only [List.map_cons, List.cons.injEq] at eq
      have e := ex.2 r t hr.1 ht.1 eq.1
      exact congrArg₂ List.cons e (ih hts eq.2)

theorem all_rows_refine {P Q : List (Set M)} (hP : ExactList P) (hQ : ExactList Q)
    (closed : ∀ A ∈ P, ClosedFactors A) :
    (∀ x : M, ∃ grid : List (List M), GridOK P Q grid ∧
       (grid.map List.prod).prod = x) ∧
    ∀ g h : List (List M), GridOK P Q g → GridOK P Q h →
      (g.map List.prod).prod = (h.map List.prod).prod → g = h := by
  constructor
  · intro x
    obtain ⟨xs,hxs,he⟩ := hP.1 x
    obtain ⟨grid,hg,eq⟩ := construct_rows hQ hxs closed
    exact ⟨grid,hg,by rw [eq,he]⟩
  · intro g h hg hh e
    have eq := hP.2 _ _ (rows_product_fits closed hg) (rows_product_fits closed hh) e
    exact row_grid_injective hQ hg hh eq

theorem bounded_by_generators {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Set M) (g : J → M) (hA : ∀ i, ClosedFactors (A i))
    (gen : ∀ x : M, ∃ l : List M, l.prod = x ∧ ∀ y ∈ l, y ∈ Set.range g)
    (prod : ∀ i, ∃ x ∈ A i, x ≠ 1)
    (disj : ∀ i j, ∀ x ∈ A i ∩ A j, x ≠ 1 → i = j) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have h : ∀ i, ∃ j, g j ∈ A i ∧ g j ≠ 1 := by
    intro i
    obtain ⟨x,hx,hn⟩ := prod i
    obtain ⟨y,hy,hm,hn'⟩ := productive_factor_has_generator (hA i) gen x hx hn
    obtain ⟨j,rfl⟩ := hy
    exact ⟨j,hm,hn'⟩
  choose sel hs using h
  apply Fintype.card_le_of_injective sel
  intro i j eq
  apply disj i j (g (sel i)) ⟨(hs i).1, ?_⟩ (hs i).2
  rw [eq]
  exact (hs j).1

section Stable
def PairStable (C A B : Set M) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a*b ∈ C → a ∈ C ∧ b ∈ C

theorem relative_lex_iff {A B P Q : Set M} (h : ExactPair A B) (g : ExactPair P Q)
    (aone : 1 ∈ A) (bone : 1 ∈ B)
    (am : ∀ ⦃a b : M⦄, a ∈ A → b ∈ A → a*b ∈ A)
    (bm : ∀ ⦃a b : M⦄, a ∈ B → b ∈ B → a*b ∈ B) :
    ExactQuad (A ∩ P) (A ∩ Q) (B ∩ P) (B ∩ Q) ↔
      PairStable A P Q ∧ PairStable B P Q := by
  constructor
  · intro e
    constructor
    · intro p hp q hq hx
      obtain ⟨a,ha,b,hb,c,hc,d,hd,hz⟩ := e.1 (p*q)
      have hf := h.2 (a*b) (am ha.1 hb.1) (c*d) (bm hc.1 hd.1) (p*q) hx 1 bone (by simpa using hz)
      have hh := g.2 a ha.2 b hb.2 p hp q hq hf.1
      exact ⟨hh.1 ▸ ha.1,hh.2 ▸ hb.1⟩
    · intro p hp q hq hx
      obtain ⟨a,ha,b,hb,c,hc,d,hd,hz⟩ := e.1 (p*q)
      have hf := h.2 (a*b) (am ha.1 hb.1) (c*d) (bm hc.1 hd.1) 1 aone (p*q) hx (by simpa using hz)
      have hh := g.2 c hc.2 d hd.2 p hp q hq hf.2
      exact ⟨hh.1 ▸ hc.1,hh.2 ▸ hd.1⟩
  · rintro ⟨ha,hb⟩
    constructor
    · intro z
      obtain ⟨x,hx,y,hy,e⟩ := h.1 z
      obtain ⟨a,hap,b,hbq,e'⟩ := g.1 x
      obtain ⟨c,hcp,d,hdq,e''⟩ := g.1 y
      have u := ha a hap b hbq (e'.symm ▸ hx)
      have v := hb c hcp d hdq (e''.symm ▸ hy)
      exact ⟨a,⟨u.1,hap⟩,b,⟨u.2,hbq⟩,c,⟨v.1,hcp⟩,d,⟨v.2,hdq⟩,by rw [e',e'',e]⟩
    · intro a ha b hb c hc d hd w hw x hx y hy z hz e
      have h₁ := h.2 _ (am ha.1 hb.1) _ (bm hc.1 hd.1) _ (am hw.1 hx.1) _ (bm hy.1 hz.1) e
      have h₂ := g.2 _ ha.2 _ hb.2 _ hw.2 _ hx.2 h₁.1
      have h₃ := g.2 _ hc.2 _ hd.2 _ hy.2 _ hz.2 h₁.2
      exact ⟨h₂.1,h₂.2,h₃.1,h₃.2⟩

theorem stability_inter {C D A B : Set M} (hc : PairStable C A B) (hd : PairStable D A B) :
    PairStable (C ∩ D) A B := by
  intro a ha b hb h
  exact ⟨⟨(hc a ha b hb h.1).1,(hd a ha b hb h.2).1⟩,⟨(hc a ha b hb h.1).2,(hd a ha b hb h.2).2⟩⟩

theorem stability_nested {C A B P Q : Set M}
    (h : PairStable C A B) (g : PairStable C P Q)
    (am : ∀ ⦃a b : M⦄, a ∈ A → b ∈ A → a*b ∈ A)
    (bm : ∀ ⦃a b : M⦄, a ∈ B → b ∈ B → a*b ∈ B)
    {a b c d : M}
    (ha : a ∈ A ∩ P) (hb : b ∈ A ∩ Q)
    (hc : c ∈ B ∩ P) (hd : d ∈ B ∩ Q)
    (hm : (a*b)*(c*d) ∈ C) :
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C := by
  have pr := h (a*b) (am ha.1 hb.1) (c*d) (bm hc.1 hd.1) hm
  have e := g a ha.2 b hb.2 pr.1
  have f := g c hc.2 d hd.2 pr.2
  exact ⟨e.1,e.2,f.1,f.2⟩
end Stable

end IntrinsicFactors

section PresentedWords
variable {E : Type*}
def WordIn (B : Set E) (w : List E) : Prop := ∀ a ∈ w, a ∈ B

theorem wordIn_append {B : Set E} {p q : List E} :
    WordIn B (p ++ q) ↔ WordIn B p ∧ WordIn B q := by
  simp [WordIn,List.mem_append,or_imp,forall_and]

inductive WRel (R : List E → List E → Prop) : List E → List E → Prop where
  | refl (x : List E) : WRel R x x
  | symm {x y : List E} : WRel R x y → WRel R y x
  | trans {x y z : List E} : WRel R x y → WRel R y z → WRel R x z
  | step (p q : List E) {x y : List E} : R x y → WRel R (p ++ x ++ q) (p ++ y ++ q)

theorem closure_compiler {R : List E → List E → Prop} {B : Set E}
    (h : ∀ p q, R p q → (WordIn B p ↔ WordIn B q)) :
    ∀ p q, WRel R p q → (WordIn B p ↔ WordIn B q) := by
  intro p q h'
  induction h' with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step p q hxy =>
    simp only [wordIn_append, h _ _ hxy]

theorem count_compiler {R : List E → List E → Prop} (c : E → Bool)
    (h : ∀ p q, R p q → p.countP c = q.countP c) :
    ∀ p q, WRel R p q → p.countP c = q.countP c := by
  intro p q h'
  induction h' with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step p q hxy => simp only [List.countP_append,h _ _ hxy]

theorem weight_compiler {W : Type*} [Monoid W] {R : List E → List E → Prop} (w : E → W)
    (h : ∀ p q, R p q → (p.map w).prod = (q.map w).prod) :
    ∀ p q, WRel R p q → (p.map w).prod = (q.map w).prod := by
  intro p q h'
  induction h' with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step p q hxy => simp only [List.map_append,List.prod_append,h _ _ hxy]

end PresentedWords

section MaximalRank
variable {A : Type*} [Preorder A]
theorem a_maximal_rank_is_greatest (r : A → ℕ)
    (dir : ∀ a b : A, ∃ c : A, a ≤ c ∧ b ≤ c)
    (strict : ∀ a b, a ≤ b → r b ≤ r a → b ≤ a)
    (a : A) (maximal : ∀ b, r b ≤ r a) : ∀ b, b ≤ a := by
  intro b
  obtain ⟨c,hac,hbc⟩ := dir a b
  exact hbc.trans (strict a c hac (maximal c))
end MaximalRank
