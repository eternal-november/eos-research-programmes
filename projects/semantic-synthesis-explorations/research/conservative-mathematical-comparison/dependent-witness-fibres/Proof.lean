import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace DependentCompletion
universe u v w
section Rounding
variable {A : Type u} [Preorder A] {R : Type v} {B : R → Type w}
variable [∀ r, Preorder (B r)]
variable (F G : (r : R) → A → B r) (W : Set A)
def Exact (a : A) : Prop := ∀ r, F r a ≤ G r a
def Sol : Set A := {a | a ∈ W ∧ Exact F G a}
def Rounds : Prop := ∀ a ∈ W, ∃ b ∈ Sol F G W, a ≤ b
def Approx : Prop := ∀ a ∈ W, ∃ b ∈ W, a ≤ b ∧ ∀ r, F r a ≤ G r b
def ChainBound : Prop := ∀ c : ℕ → A, Monotone c → (∀ n, c n ∈ W) →
  ∃ z ∈ W, (∀ n, c n ≤ z) ∧
    (∀ r (b : B r), (∀ n, F r (c n) ≤ b) → F r z ≤ b)

theorem sol_subset : Sol F G W ⊆ W := fun _ h => h.1

theorem exact_self_approx {a : A} (hW : a ∈ W) (h : Exact F G a) :
    ∃ b ∈ W, a ≤ b ∧ ∀ r, F r a ≤ G r b :=
  ⟨a,hW,le_rfl,h⟩

theorem rounds_approx (h : Rounds F G W) (hF : ∀ r, Monotone (F r)) :
    Approx F G W := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := h a ha
  exact ⟨b,hb.1,hab,fun r => (hF r hab).trans (hb.2 r)⟩

noncomputable def nxt (h : Approx F G W) (a : W) : W :=
  ⟨Classical.choose (h a.val a.property), (Classical.choose_spec (h a.val a.property)).1⟩

theorem nxt_above (h : Approx F G W) (a : W) :
    a.val ≤ (nxt F G W h a).val :=
  (Classical.choose_spec (h a.val a.property)).2.1

theorem nxt_compare (h : Approx F G W) (a : W) (r : R) :
    F r a.val ≤ G r (nxt F G W h a).val :=
  (Classical.choose_spec (h a.val a.property)).2.2 r

noncomputable def chain (h : Approx F G W) (a : W) : ℕ → W
  | 0 => a
  | n+1 => nxt F G W h (chain h a n)

theorem chain_succ (h : Approx F G W) (a : W) (n : ℕ) :
    (chain F G W h a n).val ≤ (chain F G W h a (n+1)).val :=
  nxt_above F G W h _

theorem chain_mono (h : Approx F G W) (a : W) :
    Monotone (fun n => (chain F G W h a n).val) :=
  monotone_nat_of_le_succ (chain_succ F G W h a)

theorem chain_step_compare (h : Approx F G W) (a : W) (n : ℕ) (r : R) :
    F r (chain F G W h a n).val ≤ G r (chain F G W h a (n+1)).val :=
  nxt_compare F G W h _ r

theorem approximation_rounds (h : Approx F G W) (hc : ChainBound F W)
    (hG : ∀ r, Monotone (G r)) : Rounds F G W := by
  intro a ha
  let c := chain F G W h ⟨a,ha⟩
  obtain ⟨z,hz,hu,hpres⟩ := hc (fun n => (c n).val)
      (chain_mono F G W h ⟨a,ha⟩) (fun n => (c n).property)
  refine ⟨z,⟨hz,?_⟩,hu 0⟩
  intro r
  apply hpres r
  intro n
  exact (chain_step_compare F G W h ⟨a,ha⟩ n r).trans (hG r (hu (n+1)))

theorem exact_chain_iff (hF : ∀ r, Monotone (F r)) (hG : ∀ r, Monotone (G r))
    (hc : ChainBound F W) : Rounds F G W ↔ Approx F G W :=
  ⟨fun h => rounds_approx F G W h hF,fun h => approximation_rounds F G W h hc hG⟩

theorem chainbound_from_lubs
    (hc : ∀ c : ℕ → A, Monotone c → (∀ n,c n ∈ W) →
      ∃ z ∈ W, IsLUB (Set.range c) z)
    (hF : ∀ r (c : ℕ → A) z, Monotone c → IsLUB (Set.range c) z →
      IsLUB (Set.range (fun n => F r (c n))) (F r z)) :
    ChainBound F W := by
  intro c hm hw
  obtain ⟨z,hz,hl⟩ := hc c hm hw
  refine ⟨z,hz,fun n => hl.1 ⟨n,rfl⟩,?_⟩
  intro r b hb
  apply (hF r c z hm hl).2
  rintro y ⟨n,rfl⟩
  exact hb n

theorem exact_sol_nonempty (h : Rounds F G W) (hw : W.Nonempty) :
    (Sol F G W).Nonempty := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb,_⟩ := h a ha
  exact ⟨b,hb⟩

theorem cofinal_rounds_directed (h : Rounds F G W)
    (hd : DirectedOn (· ≤ ·) W) : DirectedOn (· ≤ ·) (Sol F G W) := by
  intro a ha b hb
  obtain ⟨x,hx,hax,hbx⟩ := hd a ha.1 b hb.1
  obtain ⟨z,hz,hxz⟩ := h x hx
  exact ⟨z,hz,hax.trans hxz,hbx.trans hxz⟩

def lower (S : Set A) : Set A := {x | ∃ y ∈ S, x ≤ y}

theorem cofinal_same_lower (h : Rounds F G W) :
    lower (Sol F G W) = lower W := by
  ext x
  constructor
  · rintro ⟨a,ha,hxa⟩
    exact ⟨a,ha.1,hxa⟩
  · rintro ⟨a,ha,hxa⟩
    obtain ⟨b,hb,hab⟩ := h a ha
    exact ⟨b,hb,hxa.trans hab⟩

theorem cofinal_old_exclusion {S : Set A} (hs : Sol F G W ⊆ S)
    (h : Rounds F G W) (hw : W.Nonempty) : S.Nonempty := by
  obtain ⟨a,ha⟩ := exact_sol_nonempty F G W h hw
  exact ⟨a,hs ha⟩

theorem no_rounding_if_empty (hw : W.Nonempty)
    (h : ∀ a ∈ W, ¬ Exact F G a) : ¬ Rounds F G W := by
  intro hr
  obtain ⟨a,ha⟩ := exact_sol_nonempty F G W hr hw
  exact h a ha.1 ha.2

theorem singleton_fibre_round (p : A) (h : Rounds F G W)
    (hw : W.Nonempty) (hs : ∀ a ∈ Sol F G W, a = p) :
    p ∈ W ∧ ∀ a ∈ W, a ≤ p := by
  obtain ⟨b,hb⟩ := exact_sol_nonempty F G W h hw
  have e := hs b hb
  refine ⟨e ▸ hb.1,?_⟩
  intro a ha
  obtain ⟨z,hz,haz⟩ := h a ha
  exact hs z hz ▸ haz

theorem finite_upper (S : Set A) (hw : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) (t : Finset A)
    (ht : ∀ a ∈ t, a ∈ S) : ∃ z ∈ S, ∀ a ∈ t, a ≤ z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := hw
    exact ⟨z,hz,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨z,hz,hup⟩ := ih (fun b hb => ht b (Finset.mem_insert_of_mem hb))
    obtain ⟨v,hv,hav,hzv⟩ := hd a (ht a (Finset.mem_insert_self _ _)) z hz
    refine ⟨v,hv,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hav
    · exact (hup b hb).trans hzv

theorem finite_directed_max (S : Set A) (hf : S.Finite) (hw : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) : ∃ z ∈ S, ∀ a ∈ S, a ≤ z := by
  classical
  obtain ⟨z,hz,hup⟩ := finite_upper S hw hd hf.toFinset
    (fun a ha => hf.mem_toFinset.mp ha)
  exact ⟨z,hz,fun a ha => hup a (hf.mem_toFinset.mpr ha)⟩

theorem finite_fibre_principal (h : Rounds F G W) (hw : W.Nonempty)
    (hd : DirectedOn (· ≤ ·) W) (hf : (Sol F G W).Finite) :
    ∃ z ∈ Sol F G W, ∀ a ∈ W, a ≤ z := by
  obtain ⟨z,hz,hup⟩ := finite_directed_max (Sol F G W) hf
    (exact_sol_nonempty F G W h hw) (cofinal_rounds_directed F G W h hd)
  refine ⟨z,hz,?_⟩
  intro a ha
  obtain ⟨b,hb,hab⟩ := h a ha
  exact hab.trans (hup b hb)

theorem lower_eq_principal_of_max (S : Set A) (p : A) (hp : p ∈ S)
    (h : ∀ x ∈ S,x≤p) : lower S = {a | a≤p} := by
  ext x
  constructor
  · rintro ⟨a,ha,hxa⟩
    exact hxa.trans (h a ha)
  · intro hx
    exact ⟨p,hp,hx⟩

end Rounding
section Examples
def sumset (S T : Set ℕ) : Set ℕ := {n | ∃ a ∈ S, ∃ b ∈ T, n = a+b}

theorem finite_add_idempotent_has_only_zero (S : Finset ℕ)
    (h : ∀ a ∈ S,a+a ∈ S) : ∀ a ∈ S, a=0 := by
  intro a ha
  let M := S.max' ⟨a,ha⟩
  have hm : M ∈ S := S.max'_mem _
  have hh : M+M ≤ M := S.le_max' _ (h M hm)
  have ha' : a≤M := S.le_max' _ ha
  omega

theorem positive_nat_precludes_finite_idempotent (S : Finset ℕ)
    (h : ∀ a ∈ S,a+a ∈ S) (a : ℕ) (ha : a ∈ S) (hp : 0<a) : False :=
  (Nat.ne_of_gt hp) (finite_add_idempotent_has_only_zero S h a ha)

theorem infinite_language_idempotent : sumset Set.univ Set.univ = Set.univ := by
  ext n
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    exact ⟨n,Set.mem_univ _,0,Set.mem_univ _,by simp⟩

theorem finite_language_not_top (S : Finset ℕ) : (S : Set ℕ) ≠ Set.univ := by
  intro h
  exact Set.infinite_univ (h ▸ S.finite_toSet)

def lowerImage (f : ℕ → ℕ) (S : Set ℕ) : Set ℕ := {n | ∃ a ∈ S,n≤f a}

theorem succ_completed_top_fixed :
    lowerImage Nat.succ Set.univ = Set.univ := by
  ext n
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    exact ⟨n,Set.mem_univ _,Nat.le_succ _⟩

theorem succ_no_old_fixed (a : ℕ) : Nat.succ a ≠ a := Nat.succ_ne_self a

theorem nat_unbounded_principal (a : ℕ) :
    {n : ℕ | n≤a} ≠ Set.univ := by
  intro h
  have hn : a+1 ≤ a := show a+1 ∈ {n : ℕ | n≤a} from h.symm ▸ Set.mem_univ _
  omega

theorem two_safe_grades_not_joint (A B : Type*) (p : A → Prop) (q : B → Prop)
    (X X' : Set A) (Y Y' : Set B)
    (hx : ∀ a ∈ X, ¬ p a) (hy : ∀ b ∈ Y, ¬ q b)
    (hx' : ∃ a ∈ X', p a) (hy' : ∃ b ∈ Y', q b) :
    (¬∃ a ∈ X',∃ b ∈ Y,p a ∧ q b) ∧
    (¬∃ a ∈ X,∃ b ∈ Y',p a ∧ q b) ∧
    (∃ a ∈ X',∃ b ∈ Y',p a ∧ q b) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,ha,b,hb,hp,hq⟩
    exact hy b hb hq
  · rintro ⟨a,ha,b,hb,hp,hq⟩
    exact hx a ha hp
  · obtain ⟨a,ha,hp⟩ := hx'
    obtain ⟨b,hb,hq⟩ := hy'
    exact ⟨a,ha,b,hb,hp,hq⟩

end Examples

section EventualSplitting
universe uI vI uC vC
variable {I : Type uI} [Category.{vI} I] {C : Type uC} [Category.{vC} C]
variable {D : I ⥤ C} (c α : Cocone D) (hc : IsColimit c)
variable (i0 : I) (β : α.pt ⟶ D.obj i0)

theorem split_forward (h : β ≫ α.ι.app i0 = 𝟙 α.pt) :
    β ≫ c.ι.app i0 ≫ hc.desc α = 𝟙 α.pt := by
  rw [hc.fac α i0, h]

theorem split_reverse
    (h : ∀ i : I, ∃ (j : I) (f : i ⟶ j) (g : i0 ⟶ j),
      D.map f = α.ι.app i ≫ β ≫ D.map g) :
    hc.desc α ≫ β ≫ c.ι.app i0 = 𝟙 c.pt := by
  apply hc.hom_ext
  intro i
  obtain ⟨j,f,g,hh⟩ := h i
  calc
    c.ι.app i ≫ hc.desc α ≫ β ≫ c.ι.app i0 =
        α.ι.app i ≫ β ≫ c.ι.app i0 := by
      simp only [IsColimit.fac_assoc]
    _ = α.ι.app i ≫ β ≫ D.map g ≫ c.ι.app j := by rw [c.w g]
    _ = D.map f ≫ c.ι.app j := by rw [hh]; simp
    _ = c.ι.app i ≫ 𝟙 c.pt := by rw [c.w f]; simp

noncomputable def eventualSplitIso
    (hf : β ≫ α.ι.app i0 = 𝟙 α.pt)
    (hr : ∀ i : I, ∃ (j : I) (f : i ⟶ j) (g : i0 ⟶ j),
      D.map f = α.ι.app i ≫ β ≫ D.map g) :
    c.pt ≅ α.pt where
  hom := hc.desc α
  inv := β ≫ c.ι.app i0
  hom_inv_id := split_reverse c α hc i0 β hr
  inv_hom_id := by
    rw [Category.assoc]
    exact split_forward c α hc i0 β hf

theorem eventual_split_necessity (e : c.pt ≅ α.pt)
    (he : ∀ i, c.ι.app i ≫ e.hom = α.ι.app i)
    (hb : β ≫ c.ι.app i0 = e.inv) :
    β ≫ α.ι.app i0 = 𝟙 α.pt := by
  rw [← he i0,← Category.assoc,hb,e.inv_hom_id]

theorem eventual_split_equal_at_colimit (e : c.pt ≅ α.pt)
    (he : ∀ i, c.ι.app i ≫ e.hom = α.ι.app i)
    (hb : β ≫ c.ι.app i0 = e.inv) (i : I) :
    α.ι.app i ≫ β ≫ c.ι.app i0 = c.ι.app i := by
  rw [hb, ← he i, Category.assoc,e.hom_inv_id]
  simp

end EventualSplitting
section ReturnLifts
universe uE vE uD vD
variable {E : Type uE} [Category.{vE} E] {D : Type uD} [Category.{vD} D]
variable (p : E ⥤ D)
def OpLift {e v : E} (u : e ⟶ v) : Prop :=
  ∀ (w : E) (g : e ⟶ w) (h : p.obj v ⟶ p.obj w),
    p.map g = p.map u ≫ h → ∃! k : v ⟶ w, u ≫ k = g ∧ p.map k = h

theorem actual_return_factor {e v w : E} (u : e ⟶ v) (g : e ⟶ w)
    (hl : OpLift p u) (h : p.obj v ⟶ p.obj w)
    (hg : p.map g = p.map u ≫ h) :
    ∃ k : v ⟶ w, u ≫ k = g ∧ p.map k = h := by
  obtain ⟨k,hk,_⟩ := hl w g h hg
  exact ⟨k,hk⟩

theorem actual_return_has_base {e v w : E} {d : D}
    (u : e ⟶ v) (g : e ⟶ w) (hl : OpLift p u)
    (θ : p.obj v ≅ d) (γe : p.obj e ⟶ d) (γw : p.obj w ⟶ d)
    (h : d ⟶ p.obj w)
    (hu : p.map u ≫ θ.hom = γe)
    (hh : h ≫ γw = 𝟙 d) (hg : p.map g = γe ≫ h) :
    ∃ k : v ⟶ w, u ≫ k = g ∧ p.map k ≫ γw = θ.hom := by
  have hx : p.map g = p.map u ≫ θ.hom ≫ h := by
    rw [← Category.assoc,hu]
    exact hg
  obtain ⟨k,hk,hm⟩ := actual_return_factor p u g hl (θ.hom ≫ h) hx
  refine ⟨k,hk,?_⟩
  rw [hm,Category.assoc,hh]
  simp

theorem actual_vertical_rebase_unique {e v w : E} (u : e ⟶ v)
    (hl : OpLift p u) (i j : v ⟶ w)
    (he : u ≫ i = u ≫ j) (hp : p.map i = p.map j) : i=j := by
  have hnat : p.map (u ≫ i) = p.map u ≫ p.map i := Functor.map_comp _ _ _
  obtain ⟨k,hk,huniq⟩ := hl w (u ≫ i) (p.map i) hnat
  have hi : i=k := huniq i ⟨rfl,rfl⟩
  have hj : j=k := huniq j ⟨he.symm,hp.symm⟩
  exact hi.trans hj.symm

end ReturnLifts
section Idempotents
theorem unsplit_bool_idempotent : (false && false) = false := rfl
theorem bool_idempotent_not_split :
    ¬∃ a b : Bool, (a && b) = true ∧ (b && a) = false := by
  rintro ⟨a,b,h₁,h₂⟩
  cases a <;> cases b <;> simp_all
end Idempotents
end DependentCompletion
