import Mathlib

namespace VariableHierarchy

section Residual
variable {A B C : Type*}

def Residual (D : A → B → Prop) (c : A → B → ℝ) (a a' : A) : Prop :=
  (∀ b, D a b ↔ D a' b) ∧
    ∃ k : ℝ, ∀ b, D a b → c a b - c a' b = k

theorem residual_refl (D : A → B → Prop) (c : A → B → ℝ) (a : A) :
    Residual D c a a := by
  exact ⟨fun _ => Iff.rfl, 0, fun _ _ => sub_self _⟩

theorem residual_symm (D : A → B → Prop) (c : A → B → ℝ) (a a' : A)
    (h : Residual D c a a') : Residual D c a' a := by
  rcases h with ⟨hd,k,hk⟩
  refine ⟨fun b => (hd b).symm, -k, ?_⟩
  intro b hb
  linarith [hk b ((hd b).mpr hb)]

theorem residual_trans (D : A → B → Prop) (c : A → B → ℝ) (a a' a'' : A)
    (h : Residual D c a a') (g : Residual D c a' a'') :
    Residual D c a a'' := by
  rcases h with ⟨hd,k,hk⟩
  rcases g with ⟨gd,l,gl⟩
  refine ⟨fun b => (hd b).trans (gd b), k+l, ?_⟩
  intro b hb
  linarith [hk b hb,gl b ((hd b).mp hb)]

theorem residual_unique_shift (D : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (k l : ℝ) (h : ∃ b, D a b)
    (hk : ∀ b, D a b → c a b - c a' b = k)
    (hl : ∀ b, D a b → c a b - c a' b = l) : k=l := by
  obtain ⟨b,hb⟩ := h
  exact (hk b hb).symm.trans (hl b hb)

theorem residual_restrict (D : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (P : B → Prop) (h : Residual D c a a') :
    Residual (fun x b => D x b ∧ P b) c a a' := by
  rcases h with ⟨hd,k,hk⟩
  exact ⟨fun b => and_congr (hd b) Iff.rfl, k, fun b hb => hk b hb.1⟩

theorem residual_reindex (D : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (f : C → B) (h : Residual D c a a') :
    Residual (fun x t => D x (f t)) (fun x t => c x (f t)) a a' := by
  rcases h with ⟨hd,k,hk⟩
  exact ⟨fun t => hd (f t),k,fun t => hk (f t)⟩

theorem residual_normalized_iff (D : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (h h' k : ℝ) (hd : ∀ b, D a b ↔ D a' b)
    (hshift : ∀ b, D a b → c a b - c a' b=k)
    (hm : ∀ b, D a b → h ≤ c a b)
    (hm' : ∀ b, D a' b → h' ≤ c a' b)
    (hex : ∃ b, D a b ∧ c a b=h)
    (hex' : ∃ b, D a' b ∧ c a' b=h') :
    h-h'=k ∧ ∀ b, D a b → c a b-h=c a' b-h' := by
  obtain ⟨b,hb,hb'⟩ := hex
  obtain ⟨d,hd',hd''⟩ := hex'
  have hs1:=hshift b hb
  have hs2:=hshift d ((hd d).mpr hd')
  have hh1:=hm' b ((hd b).mp hb)
  have hh2:=hm d ((hd d).mpr hd')
  have hmin : h-h'=k := by linarith
  exact ⟨hmin,fun t ht => by linarith [hshift t ht]⟩

theorem normalized_residual (D : A → B → Prop) (c : A → B → ℝ)
    (a a' : A) (h h' : ℝ) (hd : ∀ b, D a b ↔ D a' b)
    (H : ∀ b, D a b → c a b-h=c a' b-h') :
    Residual D c a a' := by
  exact ⟨hd,h-h',fun b hb => by linarith [H b hb]⟩

theorem residual_two_replacements (D : A → B → C → Prop)
    (c : A → B → C → ℝ) (a a' : A) (b b' : B)
    (ha : Residual (fun x (yz : B × C) => D x yz.1 yz.2)
       (fun x yz => c x yz.1 yz.2) a a')
    (hb : Residual (fun y (xz : A × C) => D xz.1 y xz.2)
       (fun y xz => c xz.1 y xz.2) b b') :
    Residual (fun ab : A × B => fun z => D ab.1 ab.2 z)
       (fun ab z => c ab.1 ab.2 z) (a,b) (a',b') := by
  rcases ha with ⟨had,k,hk⟩
  rcases hb with ⟨hbd,l,hl⟩
  refine ⟨fun z => (had (b,z)).trans (hbd (a',z)), k+l, ?_⟩
  intro z hz
  have h1:=hk (b,z) hz
  have h2:=hl (a',z) ((had (b,z)).mp hz)
  change c a b z - c a' b' z = k+l
  linarith

theorem all_representatives_viable (D : A → B → C → Prop)
    (c : A → B → C → ℝ) (a a' : A) (b b' : B) (z : C)
    (ha : Residual (fun x (yz : B × C) => D x yz.1 yz.2)
       (fun x yz => c x yz.1 yz.2) a a')
    (hb : Residual (fun y (xz : A × C) => D xz.1 y xz.2)
       (fun y xz => c xz.1 y xz.2) b b') (h : D a b z) :
    D a' b' z := (residual_two_replacements D c a a' b b' ha hb).1 z |>.mp h

theorem normalized_weight_invariance (hA hA' hB hB' hU hU' kA kB : ℝ)
    (ha : hA-hA'=kA) (hb : hB-hB'=kB) (hu : hU-hU'=kA+kB) :
    hU-hA-hB=hU'-hA'-hB' := by linarith

theorem weight_associativity (ha hb hc hab hbc habc : ℝ) :
    (hab-ha-hb)+(habc-hab-hc)=(hbc-hb-hc)+(habc-ha-hbc) := by ring

theorem weight_permutation (h ha hb hc : ℝ) :
    h-ha-hb-hc=h-hc-ha-hb := by ring

theorem weight_telescope_four (h1 h2 h3 h4 h12 h34 h1234 : ℝ) :
    h1+h2+h3+h4+(h12-h1-h2)+(h34-h3-h4)+
      (h1234-h12-h34)=h1234 := by ring

end Residual

section State
variable {A Z W R V : Type*}

theorem coarsest_state_factor (q : A → Z) (r : A → W)
    (hq : Function.Surjective q)
    (H : ∀ a b, q a=q b → r a=r b) :
    ∃! f : Z → W, f ∘ q = r := by
  classical
  let f : Z → W := fun z => r (Classical.choose (hq z))
  have hf : f ∘ q = r := by
    funext a
    exact H _ _ (Classical.choose_spec (hq (q a)))
  refine ⟨f,hf,?_⟩
  intro g hg
  funext z
  obtain ⟨a,ha⟩:=hq z
  subst z
  exact (congrFun hg a).trans (congrFun hf a).symm

theorem state_factor_surj (q : A → Z) (r : A → W) (f : Z → W)
    (hr : Function.Surjective r) (h : f ∘ q = r) :
    Function.Surjective f := by
  intro w
  obtain ⟨a,ha⟩ := hr w
  exact ⟨q a, (congrFun h a).trans ha⟩

theorem actual_row_image (q : R → A) (f : A → W) :
    f '' Set.range q = Set.range (f ∘ q) := by
  ext w
  constructor
  · rintro ⟨a,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨q x,⟨x,rfl⟩,rfl⟩

theorem actual_two_rows (p : R → A) (q : R → Z) (f : A → V) (g : Z → W) :
    (fun x : A × Z => (f x.1,g x.2)) '' Set.range (fun x => (p x,q x)) =
      Set.range (fun x => (f (p x),g (q x))) := by
  exact actual_row_image _ _

theorem state_card_le [Fintype Z] [Fintype W] (f : Z → W)
    (hf : Function.Surjective f) : Fintype.card W ≤ Fintype.card Z :=
  Fintype.card_le_of_surjective f hf

theorem viable_pair_card [Fintype A] [Fintype B] (D : Set (A × B))
    [Fintype D] : Fintype.card D ≤ Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end State

section Capacity
variable {X L : Type*} [Fintype X] [Fintype L] [DecidableEq X]

theorem covering_rows_capacity (F : L → Finset X)
    (h : ∀ x : X, ∃ l : L, x ∈ F l) :
    Fintype.card X ≤ ∑ l, (F l).card := by
  classical
  have hh : (Finset.univ : Finset X) ⊆ (Finset.univ : Finset L).biUnion F := by
    intro x hx
    obtain ⟨l,hl⟩ := h x
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hl⟩
  have h1:=Finset.card_le_card hh
  rw [Finset.card_univ] at h1
  exact h1.trans (Finset.card_biUnion_le)

theorem covering_rows_uniform (F : L → Finset X) (k : ℕ)
    (h : ∀ x : X, ∃ l : L, x ∈ F l) (hk : ∀ l, (F l).card ≤ k) :
    Fintype.card X ≤ Fintype.card L * k := by
  calc
    _ ≤ ∑ l, (F l).card := covering_rows_capacity F h
    _ ≤ ∑ l : L, k := Finset.sum_le_sum (fun l _ => hk l)
    _ = _ := by simp

theorem single_identifying_row_lower_bound (F : L → Finset X)
    (h : ∀ x : X, ∃ l : L, x ∈ F l) (hk : ∀ l, (F l).card ≤ 1) :
    Fintype.card X ≤ Fintype.card L := by
  simpa using covering_rows_uniform F 1 h hk

end Capacity

section Principal
variable {P : Type*} [CompleteLattice P]

theorem principal_iff_inf_mem (F : Set P) :
    (∃ p ∈ F, ∀ q ∈ F, p ≤ q) ↔ sInf F ∈ F := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hp' : p = sInf F := le_antisymm (le_sInf h) (sInf_le hp)
    simpa [← hp'] using hp
  · intro h
    exact ⟨sInf F,h,fun q hq => sInf_le hq⟩

theorem principal_forced_unique (F : Set P) (p q : P) (hp : p∈F) (hq : q∈F)
    (h : ∀ t∈F, p≤t) (g : ∀ t∈F, q≤t) : p=q :=
  le_antisymm (h q hq) (g p hp)

theorem additive_charge_monotone (a b c d : Nat) (h : a≤b) (g : c≤d) :
    a+c≤b+d := Nat.add_le_add h g

theorem maximum_charge_monotone (a b c d : Nat) (h : a≤b) (g : c≤d) :
    max a c ≤ max b d := max_le_max h g

end Principal

section Thin
variable {A B V : Type*}

theorem affine_cross_determinant (t t' s s' : ℝ) :
    (1+t+s)*(1+t'+s')-(1+t+s')*(1+t'+s)=(t-t')*(s'-s) := by ring

theorem distinct_cross_determinant_nonzero (t t' s s' : ℝ)
    (ht : t ≠ t') (hs : s ≠ s') :
    (1+t+s)*(1+t'+s') ≠ (1+t+s')*(1+t'+s) := by
  intro h
  have hz : (t-t')*(s'-s) = 0 := by
    rw [← affine_cross_determinant, h, sub_self]
  exact mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr (Ne.symm hs)) hz

theorem product_rank_one_cross (a a' b b' : ℝ) :
    (a*b)*(a'*b')=(a*b')*(a'*b) := by ring

theorem additive_exp_rectangle (a a' b b' : ℝ) :
    Real.exp (a+b) * Real.exp (a'+b') =
      Real.exp (a+b') * Real.exp (a'+b) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem thin_positive_rect (t : A → ℝ) (s : B → ℝ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (a a' : A) (b b' : B)
    (h : (1+t a+s b)*(1+t a'+s b') =
      (1+t a+s b')*(1+t a'+s b)) :
    a=a' ∨ b=b' := by
  by_contra hm
  push_neg at hm
  exact distinct_cross_determinant_nonzero _ _ _ _
      (fun h=>hm.1 (ht h)) (fun h=>hm.2 (hs h)) h

theorem affine_rank_two_entry (t s : ℝ) : 1+t+s=(1+t)*1+1*s := by ring

theorem smaller_rect_capacity (a b : Nat) (h : a=1 ∨ b=1) :
    a*b ≤ max a b := by
  rcases h with rfl|rfl <;> simp

theorem partition_capacity [Fintype V] (f : V → Nat) (k : Nat)
    (h : ∀ v, f v≤k) :
    (∑ v, f v) ≤ Fintype.card V*k := by
  calc
    _ ≤ ∑ v : V, k := Finset.sum_le_sum (fun v _ => h v)
    _ = _ := by simp

theorem part_count_bound [Fintype V] (f : V → Nat) (d k n : Nat)
    (h : ∀ v, f v≤k) (hc : Fintype.card V≤d) (hs : n=∑ v, f v) :
    n≤d*k := by
  rw [hs]
  exact (partition_capacity f k h).trans (Nat.mul_le_mul_right k hc)

theorem common_observation_constant_rectangle (p : A → V) (q : B → V)
    (a a' : A) (b : B) (h : p a=q b) (h' : p a'=q b) :
    p a=p a' := h.trans h'.symm

theorem residual_log_submodular_counter_count : (2:Nat)*3 < 3*3 := by decide

end Thin

end VariableHierarchy
