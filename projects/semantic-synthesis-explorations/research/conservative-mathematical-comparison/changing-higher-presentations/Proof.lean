import Mathlib
open CategoryTheory
namespace GradeRect
universe u v
section Profiles
variable {X : Type u} {G : Type v} [CompleteLattice G]
def contrib (R : X→X→Prop) (g : X→G) (x : X) : Set G :=
  {z | ∃ y, R x y ∧ g y=z}
def classGrade (R : X→X→Prop) (g : X→G) (x : X) : G :=
  sSup (contrib R g x)
theorem grade_of_contributor (R : X→X→Prop) (g : X→G) {x y : X} (h : R x y) :
    g y ≤ classGrade R g x :=
  le_sSup ⟨y,h,rfl⟩
theorem grade_upper_bound (R : X→X→Prop) (g : X→G) (x : X) (m : G)
    (h : ∀ y, R x y → g y ≤ m) : classGrade R g x ≤ m := by
  apply sSup_le
  rintro z ⟨y,hy,rfl⟩
  exact h y hy
theorem grade_eq_iff_no_inflation (R : X→X→Prop) (g : X→G) (x : X) (h : R x x) :
    classGrade R g x = g x ↔ ∀ y, R x y → g y ≤ g x := by
  constructor
  · intro he y hy
    rw [←he]
    exact grade_of_contributor R g hy
  · intro hm
    exact le_antisymm (grade_upper_bound R g x (g x) hm) (grade_of_contributor R g h)
theorem classGrade_congr (R : X→X→Prop) (g : X→G)
    (he : Equivalence R) {x y : X} (h : R x y) : classGrade R g x = classGrade R g y := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨a,ha,hg⟩
    exact ⟨a,he.trans (he.symm h) ha,hg⟩
  · rintro ⟨a,ha,hg⟩
    exact ⟨a,he.trans h ha,hg⟩
theorem mapped_class_grade_bound {Y : Type u} (R : X→X→Prop) (g : X→G)
    (k : Y→G) (f : X→Y) (he : ∀ x y, R x y→f x=f y)
    (hg : ∀ x, g x≤k (f x)) (x : X) :
    classGrade R g x ≤ k (f x) := by
  apply grade_upper_bound
  intro y hy
  rw [he x y hy]
  exact hg y
theorem protected_grade_factor_obstruction {A Y : Type u} (R : X→X→Prop)
    (g : X→G) (ga : A→G) (k : Y→G) (ι : A→X) (f : X→Y)
    (he : ∀ x y, R x y→f x=f y) (hg : ∀ x,g x≤k (f x))
    (a : A) (y : X) (hy : R (ι a) y) (hstrict : ga a < g y) :
    k (f (ι a)) ≠ ga a := by
  intro h
  have hh := mapped_class_grade_bound R g k f he hg (ι a)
  rw [h] at hh
  exact (not_le_of_gt hstrict) ((grade_of_contributor R g hy).trans hh)
theorem protected_identity_factor_obstruction {A Y : Type u} (R : X→X→Prop)
    (ι : A→X) (f : X→Y) (he : ∀ x y,R x y→f x=f y)
    {a b : A} (hn : a≠b) (h : R (ι a) (ι b)) : ¬ Function.Injective (f∘ι) := by
  intro hi
  exact hn (hi (he _ _ h))
theorem exact_unit_on_protected_iff {A Y : Type u} (g : A→G) (h : Y→G)
    (η : A→Y) (P : Set A) (hl : ∀ a,g a≤h (η a)) :
    (∀ a∈P,h (η a)=g a) ↔ (∀ a∈P,h (η a)≤g a) := by
  constructor
  · intro he a ha
    exact le_of_eq (he a ha)
  · intro he a ha
    exact le_antisymm (he a ha) (hl a)
end Profiles
section Cylinder
variable {A B I : Type u}
abbrev Fresh (A I : Type u) (H : A→Prop) (t : I) :=
  {x : A×I // ¬H x.1 ∧ x.2≠t}
abbrev Cyl (A B I : Type u) (H : A→Prop) (t : I) := B ⊕ Fresh A I H t
variable (H : A→Prop) (a : A→B) (t : I)
noncomputable def pairIn (x : A) (i : I) : Cyl A B I H t := by
  classical
  exact if h : ¬H x ∧ i≠t then Sum.inr ⟨(x,i),h⟩ else Sum.inl (a x)
def targetIn (b : B) : Cyl A B I H t := Sum.inl b
noncomputable def sourceIn (o : I) (x : A) : Cyl A B I H t := pairIn H a t x o
def project : Cyl A B I H t → B := Sum.elim id (fun p => a p.val.1)
theorem source_pair_old {x : A} (hx : H x) (i : I) :
    pairIn H a t x i = targetIn H t (a x) := by
  classical
  simp [pairIn,targetIn,hx]
theorem source_pair_terminal (x : A) :
    pairIn H a t x t = targetIn H t (a x) := by
  classical
  simp [pairIn,targetIn]
theorem source_pair_fresh {x : A} {i : I} (hn : ¬H x) (hi : i≠t) :
    pairIn H a t x i = Sum.inr ⟨(x,i),hn,hi⟩ := by
  classical
  simp [pairIn,hn,hi]
theorem project_pair (x : A) (i : I) :
    project H a t (pairIn H a t x i) = a x := by
  classical
  unfold pairIn
  split <;> rfl
theorem project_target (b : B) : project H a t (targetIn H t b)=b := rfl
theorem center_target_inj : Function.Injective (targetIn (A:=A) (B:=B) H t) :=
  fun _ _ h => Sum.inl.inj h
theorem source_target_eq_iff (o : I) (ho : o≠t) (x : A) (b : B) :
    sourceIn H a t o x = targetIn H t b ↔ H x ∧ a x=b := by
  classical
  by_cases hx : H x
  · rw [sourceIn,source_pair_old H a t hx]
    simp [targetIn,hx]
  · rw [sourceIn,source_pair_fresh H a t hx ho]
    simp [targetIn,hx]
theorem sourceInj_iff (o : I) (ho : o≠t) :
    Function.Injective (sourceIn H a t o) ↔ ∀ x y,H x→H y→a x=a y→x=y := by
  classical
  constructor
  · intro hj x y hx hy ha
    apply hj
    unfold sourceIn
    rw [source_pair_old H a t hx,source_pair_old H a t hy,ha]
  · intro h x y he
    by_cases hx : H x <;> by_cases hy : H y
    · unfold sourceIn at he
      rw [source_pair_old H a t hx,source_pair_old H a t hy] at he
      exact h x y hx hy (Sum.inl.inj he)
    · unfold sourceIn at he
      rw [source_pair_old H a t hx,source_pair_fresh H a t hy ho] at he
      cases he
    · unfold sourceIn at he
      rw [source_pair_fresh H a t hx ho,source_pair_old H a t hy] at he
      cases he
    · unfold sourceIn at he
      rw [source_pair_fresh H a t hx ho,source_pair_fresh H a t hy ho] at he
      exact congrArg (fun p : Fresh A I H t => p.val.1) (Sum.inr.inj he)
variable {G : Type v} [PartialOrder G]
def cylGrade (ga : A→G) (gb : B→G) : Cyl A B I H t→G :=
  Sum.elim gb (fun p => ga p.val.1)
omit [PartialOrder G] in
theorem target_grade_exact (ga : A→G) (gb : B→G) (b : B) :
    cylGrade H t ga gb (targetIn H t b)=gb b := rfl
theorem pair_grade_nondecreasing (ga : A→G) (gb : B→G) (ha : ∀ x,ga x≤gb (a x))
    (x : A) (i : I) : ga x≤cylGrade H t ga gb (pairIn H a t x i) := by
  classical
  unfold pairIn
  split
  · exact le_rfl
  · exact ha x
theorem project_grade_nondecreasing (ga : A→G) (gb : B→G) (ha : ∀ x,ga x≤gb (a x))
    (z : Cyl A B I H t) : cylGrade H t ga gb z≤gb (project H a t z) := by
  cases z with
  | inl b => exact le_rfl
  | inr x => exact ha x.val.1
omit [PartialOrder G] in
theorem source_grade_exact_iff (ga : A→G) (gb : B→G) (o : I) (ho : o≠t) :
    (∀ x, cylGrade H t ga gb (sourceIn H a t o x) = ga x) ↔
      (∀ x, H x → gb (a x) = ga x) := by
  classical
  constructor
  · intro h x hx
    have he := h x
    rw [sourceIn,source_pair_old H a t hx] at he
    exact he
  · intro h x
    by_cases hx : H x
    · rw [sourceIn,source_pair_old H a t hx]
      exact h x hx
    · rw [sourceIn,source_pair_fresh H a t hx ho]
      rfl
theorem intersection_exact (o : I) (ho : o≠t) (b : B) :
    (∃x,sourceIn H a t o x=targetIn H t b) ↔ ∃x,H x∧a x=b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(source_target_eq_iff H a t o ho x b).mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(source_target_eq_iff H a t o ho x b).mpr hx⟩
noncomputable def contract (advance : I→I→I) (z : Cyl A B I H t) (s : I) :
    Cyl A B I H t :=
  Sum.elim (fun b => targetIn H t b)
    (fun p => pairIn H a t p.val.1 (advance p.val.2 s)) z
theorem contract_pair (advance : I→I→I)
    (ht : ∀ s,advance t s=t) (x : A) (i s : I) :
    contract H a t advance (pairIn H a t x i) s =
      pairIn H a t x (advance i s) := by
  classical
  by_cases hx : H x
  · rw [source_pair_old H a t hx,source_pair_old H a t hx]
    rfl
  · by_cases hi : i=t
    · subst i
      rw [ht,source_pair_terminal]
      rfl
    · rw [source_pair_fresh H a t hx hi]
      rfl
theorem contract_bottom (advance : I→I→I) (o : I) (ho : ∀ i,advance i o=i)
    (z : Cyl A B I H t) : contract H a t advance z o=z := by
  cases z with
  | inl b => rfl
  | inr x =>
    change pairIn H a t x.val.1 (advance x.val.2 o)=Sum.inr x
    rw [ho,source_pair_fresh H a t x.property.1 x.property.2]
theorem contract_top (advance : I→I→I) (ht : ∀ i,advance i t=t) (z : Cyl A B I H t) :
    contract H a t advance z t = targetIn H t (project H a t z) := by
  cases z with
  | inl b => rfl
  | inr x =>
    change pairIn H a t x.val.1 (advance x.val.2 t)=targetIn H t (a x.val.1)
    rw [ht,source_pair_terminal]
theorem contract_fixed_target (advance : I→I→I) (b : B) (s : I) :
    contract H a t advance (targetIn H t b) s=targetIn H t b := rfl
theorem contract_grade (ga : A→G) (gb : B→G) (ha : ∀ x,ga x≤gb (a x))
    (advance : I→I→I) (z : Cyl A B I H t) (s : I) :
    cylGrade H t ga gb z ≤ cylGrade H t ga gb (contract H a t advance z s) := by
  cases z with
  | inl b => exact le_rfl
  | inr x =>
    exact pair_grade_nondecreasing H a t ga gb ha x.val.1 (advance x.val.2 s)
variable {Z : Type u}
def descend (v : B→Z) (f : A→I→Z) : Cyl A B I H t → Z :=
  Sum.elim v (fun p=>f p.val.1 p.val.2)
theorem descend_target (v : B→Z) (f : A→I→Z) (b : B) :
    descend H t v f (targetIn H t b)=v b := rfl
theorem descend_pair (v : B→Z) (f : A→I→Z)
    (h1 : ∀ x,f x t=v (a x))
    (hH : ∀ x,H x→∀ i,f x i=v (a x)) (x : A) (i : I) :
    descend H t v f (pairIn H a t x i)=f x i := by
  classical
  by_cases hx : H x
  · rw [source_pair_old H a t hx,hH x hx i]
    rfl
  · by_cases hi : i=t
    · subst i
      rw [source_pair_terminal,h1]
      rfl
    · rw [source_pair_fresh H a t hx hi]
      rfl
theorem descend_unique (l : Cyl A B I H t→Z) (v : B→Z) (f : A→I→Z)
    (hv : ∀ b,l (targetIn H t b)=v b) (hf : ∀ x i,l (pairIn H a t x i)=f x i) :
    l=descend H t v f := by
  funext z
  cases z with
  | inl b => exact hv b
  | inr p =>
    have he := hf p.val.1 p.val.2
    rw [source_pair_fresh H a t p.property.1 p.property.2] at he
    exact he
theorem descend_grade (ga : A→G) (gb : B→G) (gz : Z→G)
    (v : B→Z) (f : A→I→Z)
    (hv : ∀ b,gb b≤gz (v b)) (hf : ∀ x i,ga x≤gz (f x i))
    (z : Cyl A B I H t) : cylGrade H t ga gb z≤gz (descend H t v f z) := by
  cases z with
  | inl b => exact hv b
  | inr p => exact hf p.val.1 p.val.2

theorem sourceInjOn_iff (o : I) (ho : o≠t) (P : Set A) :
    Set.InjOn (sourceIn H a t o) P ↔
      ∀ x y, x∈P→y∈P→H x→H y→a x=a y→x=y := by
  classical
  constructor
  · intro h x y hp hq hx hy he
    apply h hp hq
    unfold sourceIn
    rw [source_pair_old H a t hx,source_pair_old H a t hy,he]
  · intro h x hp y hq he
    by_cases hx : H x <;> by_cases hy : H y
    · unfold sourceIn at he
      rw [source_pair_old H a t hx,source_pair_old H a t hy] at he
      exact h x y hp hq hx hy (Sum.inl.inj he)
    · unfold sourceIn at he
      rw [source_pair_old H a t hx,source_pair_fresh H a t hy ho] at he
      cases he
    · unfold sourceIn at he
      rw [source_pair_fresh H a t hx ho,source_pair_old H a t hy] at he
      cases he
    · unfold sourceIn at he
      rw [source_pair_fresh H a t hx ho,source_pair_fresh H a t hy ho] at he
      exact congrArg (fun p : Fresh A I H t => p.val.1) (Sum.inr.inj he)
omit [PartialOrder G] in
theorem source_grade_exact_on_iff (ga : A→G) (gb : B→G) (o : I) (ho : o≠t) (P : Set A) :
    (∀ x∈P, cylGrade H t ga gb (sourceIn H a t o x) = ga x) ↔
      (∀ x∈P, H x → gb (a x)=ga x) := by
  classical
  constructor
  · intro h x hp hx
    have he := h x hp
    rw [sourceIn,source_pair_old H a t hx] at he
    exact he
  · intro h x hp
    by_cases hx : H x
    · rw [sourceIn,source_pair_old H a t hx]
      exact h x hp hx
    · rw [sourceIn,source_pair_fresh H a t hx ho]
      rfl
theorem cross_disequality_iff (o : I) (ho : o≠t) (x : A) (y : B) :
    sourceIn H a t o x ≠ targetIn H t y ↔ ¬ (H x ∧ a x=y) :=
  not_congr (source_target_eq_iff H a t o ho x y)

end Cylinder
section Coends
variable {X : Type u}
inductive Bal (act : X→Nat→X) : X×ℤ → X×ℤ → Prop
  | refl x : Bal act x x
  | symm {x y} : Bal act x y → Bal act y x
  | trans {x y z} : Bal act x y → Bal act y z → Bal act x z
  | step (x : X) (n : Nat) (z : ℤ) : Bal act (act x n,z) (x,z+n)
theorem add_bal_preserves_sum {x y : Nat×ℤ} (h : Bal (fun x n : Nat=>x+n) x y) :
    (x.1:ℤ)+x.2=(y.1:ℤ)+y.2 := by
  induction h with
  | refl x => rfl
  | symm h ih => exact ih.symm
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
  | step x n z =>
    simp only [Nat.cast_add]
    omega
theorem add_bal_normal (x : Nat) (z : ℤ) :
    Bal (fun x n:Nat=>x+n) (x,z) (0,z+x) := by
  have h : Bal (fun x n : Nat => x+n) (0+x,z) (0,z+x) := Bal.step 0 x z
  simpa using h
theorem add_bal_iff_sum {x y : Nat×ℤ} :
    Bal (fun x n:Nat=>x+n) x y ↔ (x.1:ℤ)+x.2=(y.1:ℤ)+y.2 := by
  constructor
  · exact add_bal_preserves_sum
  · intro h
    have hn := add_bal_normal x.1 x.2
    have hm := add_bal_normal y.1 y.2
    have he : x.2+x.1=y.2+y.1 := by omega
    rw [he] at hn
    exact Bal.trans hn (Bal.symm hm)
theorem additive_unit_injective (x y : Nat)
    (h : Bal (fun x n:Nat=>x+n) (x,0) (y,0)) : x=y := by
  have hh := add_bal_preserves_sum h
  omega
def collapseAct (x : Bool) (n : Nat) : Bool := if n=0 then x else false
theorem collapse_unit_noninjective :
    Bal collapseAct (false,0) (true,0) := by
  have h0 : Bal collapseAct (collapseAct false 1,-1) (false,-1+(1:Nat)) := Bal.step false 1 (-1)
  have h1 : Bal collapseAct (collapseAct true 1,-1) (true,-1+(1:Nat)) := Bal.step true 1 (-1)
  norm_num [collapseAct] at h0 h1
  exact Bal.trans (Bal.symm h0) h1
theorem grade_inflation_same_class :
    Bal (fun x n:Nat=>x+n) (0,0) (1,-1) := by
  apply add_bal_iff_sum.mpr
  norm_num
def twoGrade (p : Nat×ℤ) : Bool := decide (p.1≠0)
theorem grade_inflation_zero_label : twoGrade (0,0)=false := by decide
theorem grade_inflation_positive_label : twoGrade (1,-1)=true := by decide
theorem additive_class_grade_strict :
    classGrade (Bal (fun x n:Nat=>x+n)) twoGrade (0,0)=true := by
  apply le_antisymm le_top
  have hh := grade_of_contributor (Bal (fun x n:Nat=>x+n)) twoGrade grade_inflation_same_class
  simpa [twoGrade] using hh
end Coends
section SumUnits
variable {I : Type u} {X Y : I→Type v}
def indexedMap (f : ∀ i,X i→Y i) : (Σ i,X i) → (Σ i,Y i) := fun x=>⟨x.1,f x.1 x.2⟩
theorem indexedMap_inj_iff (f : ∀ i,X i→Y i) :
    Function.Injective (indexedMap f) ↔ ∀ i,Function.Injective (f i) := by
  constructor
  · intro h i a b he
    have hh : indexedMap f ⟨i,a⟩ = indexedMap f ⟨i,b⟩ := by simp [indexedMap,he]
    have he' := h hh
    cases he'
    rfl
  · intro h a b he
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    have hij : i=j := congrArg Sigma.fst he
    subst j
    have hxy : f i x=f i y := by simpa [indexedMap] using he
    have hx := h i hxy
    rw [hx]
theorem indexedMap_grade_exact {G : Type u} (f : ∀i,X i→Y i)
    (gx : ∀i,X i→G) (gy : ∀i,Y i→G) (he : ∀i x,gy i (f i x)=gx i x)
    (x : Σi,X i) :
    gy (indexedMap f x).1 (indexedMap f x).2=gx x.1 x.2 := he x.1 x.2
end SumUnits

section Shared
variable {X Y Z : Type u}
inductive Generated (R : X→X→Prop) (S : Set X) : X→Prop
  | seed {x} : x∈S → Generated R S x
  | next {x y} : Generated R S x → R x y → Generated R S y
theorem generated_eliminate (R : X→X→Prop) (S : Set X) (P : X→Prop)
    (hs : ∀ x∈S,P x) (hc : ∀ x y,P x→R x y→P y) {x : X}
    (hx : Generated R S x) : P x := by
  induction hx with
  | seed h => exact hs _ h
  | next h r ih => exact hc _ _ ih r
theorem shared_marks_propagate (R : X→X→Prop) (S : Set X)
    (a : X→Y) (i : X→Z) (j : Y→Z)
    (hs : ∀ x∈S,i x=j (a x))
    (hc : ∀ x y,i x=j (a x)→R x y→i y=j (a y)) {x : X}
    (hx : Generated R S x) : i x=j (a x) :=
  generated_eliminate R S (fun x=>i x=j (a x)) hs hc hx
theorem shared_protection_forces_inj (R : X→X→Prop) (S : Set X)
    (a : X→Y) (i : X→Z) (j : Y→Z) (hi : Function.Injective i)
    (hs : ∀ x∈S,i x=j (a x))
    (hc : ∀ x y,i x=j (a x)→R x y→i y=j (a y))
    {x y : X} (hx : Generated R S x) (hy : Generated R S y)
    (he : a x=a y) : x=y := by
  apply hi
  rw [shared_marks_propagate R S a i j hs hc hx,
      shared_marks_propagate R S a i j hs hc hy,he]
theorem shared_protection_forces_grade {G : Type v} (R : X→X→Prop) (S : Set X)
    (gx : X→G) (gy : Y→G) (gz : Z→G)
    (a : X→Y) (i : X→Z) (j : Y→Z)
    (hi : ∀ x,gz (i x)=gx x) (hj : ∀ y,gz (j y)=gy y)
    (hs : ∀ x∈S,i x=j (a x))
    (hc : ∀ x y,i x=j (a x)→R x y→i y=j (a y))
    {x : X} (hx : Generated R S x) : gx x=gy (a x) := by
  rw [←hi,←hj,shared_marks_propagate R S a i j hs hc hx]
inductive Zigzag (R : X→X→Prop) : X→X→Prop
  | refl x : Zigzag R x x
  | fwd {x y} : R x y → Zigzag R x y
  | back {x y} : R y x → Zigzag R x y
  | trans {x y z} : Zigzag R x y → Zigzag R y z → Zigzag R x z
theorem constant_across_components (R : X→X→Prop) (f : X→Y)
    (h : ∀ x y,R x y→f x=f y) {x y : X} (hz : Zigzag R x y) : f x=f y := by
  induction hz with
  | refl x => rfl
  | fwd h1 => exact h _ _ h1
  | back h1 => exact (h _ _ h1).symm
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
end Shared
section TransferIso
variable {G H : Type u} [PartialOrder G] [PartialOrder H]
theorem inverse_transfer_threshold (f : G→H) (g : H→G)
    (hf : Monotone f) (hg : Monotone g) (hr : Function.LeftInverse f g)
    (hl : Function.LeftInverse g f) (x : G) (y : H) :
    f x≤y ↔ x≤g y := by
  constructor
  · intro h
    have hh := hg h
    rwa [hl] at hh
  · intro h
    have hh := hf h
    rwa [hr] at hh
theorem inverse_transfer_order_iff (f : G→H) (g : H→G)
    (hf : Monotone f) (hg : Monotone g) (hl : Function.LeftInverse g f)
    (x y : G) : f x≤f y ↔ x≤y := by
  constructor
  · intro h
    have hh := hg h
    rwa [hl,hl] at hh
  · intro h
    exact hf h
end TransferIso
section Retractions
variable {A B X Y : Type u}
theorem retract_arrow_injective (f : A→B) (g : X→Y)
    (sA : A→X) (sB : B→Y) (rA : X→A)
    (hs : ∀ a,sB (f a)=g (sA a))
    (retA : Function.LeftInverse rA sA)
    (hg : Function.Injective g) : Function.Injective f := by
  intro a b h
  have hh := congrArg sB h
  rw [hs,hs] at hh
  exact retA.injective (hg hh)
theorem retract_arrow_exact_grade {G : Type v} [PartialOrder G]
    (f : A→B) (g : X→Y)
    (sA : A→X) (sB : B→Y) (rA : X→A) (rB : Y→B)
    (ga : A→G) (gb : B→G) (gx : X→G) (gy : Y→G)
    (hs : ∀ a,sB (f a)=g (sA a))
    (retA : Function.LeftInverse rA sA) (retB : Function.LeftInverse rB sB)
    (sag : ∀ a,ga a≤gx (sA a)) (rag : ∀ x,gx x≤ga (rA x))
    (sbg : ∀ b,gb b≤gy (sB b)) (rbg : ∀ y,gy y≤gb (rB y))
    (he : ∀ x,gy (g x)=gx x) (a : A) :
    gb (f a)=ga a := by
  have ea : ga a=gx (sA a) := by
    apply le_antisymm (sag a)
    have hh := rag (sA a)
    rwa [retA] at hh
  have eb : gb (f a)=gy (sB (f a)) := by
    apply le_antisymm (sbg (f a))
    have hh := rbg (sB (f a))
    rwa [retB] at hh
  rw [eb,hs,he,←ea]
end Retractions
section WeakClass
variable {C : Type u} [Category.{v} C]
variable (W : ∀ {a b : C}, (a⟶b)→Prop)
variable (hcomp : ∀ {a b c : C} (f : a⟶b) (g : b⟶c),
    W g → (W (f≫g) ↔ W f))
include hcomp in
theorem cylinder_source_we_iff {K D V : C}
    (i : K⟶D) (p : D⟶V) (a : K⟶V)
    (he : i≫p=a) (hp : W p) : W i ↔ W a := by
  have h := hcomp i p hp
  rw [he] at h
  exact h.symm
end WeakClass

end GradeRect