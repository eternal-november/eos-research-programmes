import Mathlib

namespace AffineSubmodularRecognition
open Classical
open scoped BigOperators
noncomputable section

section Projection
variable {K U H W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup H] [Module K H] [AddCommGroup W] [Module K W]

def projected (A : U→ₗ[K] W) (B : H→ₗ[K] W) :
    U→ₗ[K] (W ⧸ LinearMap.range B) :=
  (LinearMap.range B).mkQ.comp A

theorem projection_apply (A : U→ₗ[K] W) (B : H→ₗ[K] W) (u : U) :
    projected A B u=(LinearMap.range B).mkQ (A u) := rfl

theorem projection_exact (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W) (u : U) :
    projected A B u=(LinearMap.range B).mkQ b ↔ ∃h:H,A u+B h=b := by
  rw [projection_apply]
  simp only [Submodule.mkQ_apply]
  rw [eq_comm,Submodule.Quotient.eq,LinearMap.mem_range]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,by rw [hh]; abel⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,by rw [←hh]; abel⟩

theorem projection_kernel (A : U→ₗ[K] W) (B : H→ₗ[K] W) :
    LinearMap.ker (projected A B)=Submodule.comap A (LinearMap.range B) := by
  ext u
  simp [projected,LinearMap.mem_ker,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem quotient_kills_hidden (B : H→ₗ[K] W) (h : H) :
    (LinearMap.range B).mkQ (B h)=0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range.mpr ⟨h,rfl⟩

theorem projection_same_boundary (A : U→ₗ[K] W) (B : H→ₗ[K] W) (u v : U) :
    projected A B u=projected A B v ↔ ∃h:H,A u+B h=A v := by
  exact projection_exact A B (A v) u

theorem range_mkQ_sup (A : U→ₗ[K] W) (B : H→ₗ[K] W) :
    ((LinearMap.range B).mkQ.domRestrict (LinearMap.range A⊔LinearMap.range B)).range=
      (projected A B).range := by
  rw [LinearMap.range_domRestrict,Submodule.map_sup,projected,LinearMap.range_comp]
  have h : Submodule.map (LinearMap.range B).mkQ (LinearMap.range B)=⊥ := by
    apply bot_unique
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    change (LinearMap.range B).mkQ x∈(⊥:Submodule K _)
    rw [Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hx
  rw [h,sup_bot_eq]

theorem projection_rank [FiniteDimensional K W] (A : U→ₗ[K] W) (B : H→ₗ[K] W) :
    Module.finrank K (projected A B).range + Module.finrank K B.range =
      Module.finrank K (A.coprod B).range := by
  let T:=A.range⊔B.range
  let q: T→ₗ[K] (W ⧸ B.range):= B.range.mkQ.domRestrict T
  have hr : q.range=(projected A B).range := range_mkQ_sup A B
  have hk : q.ker=Submodule.comap T.subtype B.range := by
    unfold q; rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
  have hkd : Module.finrank K q.ker=Module.finrank K B.range := by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe (show B.range≤T from le_sup_right)).finrank_eq
  have h := q.finrank_range_add_finrank_ker
  rw [hr,hkd] at h
  rw [LinearMap.range_coprod]
  exact h

theorem same_fiber_same_kernel {Z Z' : Type*} [AddCommGroup Z] [Module K Z]
    [AddCommGroup Z'] [Module K Z']
    (P : U→ₗ[K] Z) (Q : U→ₗ[K] Z') (u0 : U)
    (he : ∀ u,P u=P u0 ↔ Q u=Q u0) : P.ker=Q.ker := by
  ext u
  have h := he (u+u0)
  simpa [LinearMap.mem_ker,map_add] using h

theorem rank_minimum_interface [FiniteDimensional K U]
    {Z : Type*} [AddCommGroup Z] [Module K Z]
    (P : U→ₗ[K] Z) (k : ℕ) (Q : U→ₗ[K] (Fin k→K)) (u0 : U)
    (he : ∀u,P u=P u0 ↔ Q u=Q u0) :
    Module.finrank K P.range≤k := by
  have hk:=same_fiber_same_kernel P Q u0 he
  have hP:=P.finrank_range_add_finrank_ker
  have hQ:=Q.finrank_range_add_finrank_ker
  rw [hk] at hP
  have hr : Module.finrank K P.range=Module.finrank K Q.range := by omega
  rw [hr]
  simpa [Module.finrank_fin_fun] using Q.range.finrank_le

def hiddenFiber (B : H→ₗ[K] W) (w : W) := {h:H // B h=w}

def fiberEquiv (B : H→ₗ[K] W) (w : W) (h0 : H) (hh0 : B h0=w) :
    B.ker ≃ hiddenFiber B w where
  toFun k:=⟨h0+k.val,by simp [map_add,hh0,LinearMap.mem_ker.mp k.property]⟩
  invFun h:=⟨h.val-h0,by rw [LinearMap.mem_ker,map_sub,h.property,hh0,sub_self]⟩
  left_inv k:=by apply Subtype.ext; simp
  right_inv h:=by apply Subtype.ext; simp

theorem fiberEquiv_forward (B : H→ₗ[K] W) (w : W) (h0 : H)
    (hh0 : B h0=w) (z : B.ker) : (fiberEquiv B w h0 hh0 z).val=h0+z.val := rfl

theorem fiberEquiv_backward (B : H→ₗ[K] W) (w : W) (h0 : H)
    (hh0 : B h0=w) (z : hiddenFiber B w) :
    ((fiberEquiv B w h0 hh0).symm z).val=z.val-h0 := rfl

def Active (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W) :=
    {u : U // projected A B u=(LinearMap.range B).mkQ b}
def Original (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W) :=
    {x : U×H // A x.1+B x.2=b}

def chooseLift (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W)
    (u : Active A B b) : H := Classical.choose ((projection_exact A B b u.val).1 u.property)

theorem chooseLift_spec (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W)
    (u : Active A B b) : A u.val+B (chooseLift A B b u)=b :=
  Classical.choose_spec ((projection_exact A B b u.val).1 u.property)

def fullEquiv (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W) :
    Active A B b × B.ker ≃ Original A B b where
  toFun q:=⟨(q.1.val,chooseLift A B b q.1+q.2.val),by
    rw [map_add,LinearMap.mem_ker.mp q.2.property,add_zero,chooseLift_spec]⟩
  invFun x:=let u:Active A B b:=⟨x.val.1,(projection_exact A B b x.val.1).2 ⟨x.val.2,x.property⟩⟩
    (u,⟨x.val.2-chooseLift A B b u,by
       rw [LinearMap.mem_ker,map_sub]
       have h1:=x.property
       have h2:=chooseLift_spec A B b u
       change A x.val.1+B (chooseLift A B b u)=b at h2
       have h3 : B x.val.2=B (chooseLift A B b u):=add_left_cancel (h1.trans h2.symm)
       rw [h3,sub_self]⟩)
  left_inv q:=by
    have he : (⟨q.1.val,(projection_exact A B b q.1.val).2
           ⟨chooseLift A B b q.1+q.2.val, (by
              rw [map_add,LinearMap.mem_ker.mp q.2.property,add_zero,chooseLift_spec])⟩⟩ : Active A B b)=q.1:=Subtype.ext rfl
    apply Prod.ext
    · exact he
    · apply Subtype.ext
      change chooseLift A B b q.1+q.2.val-chooseLift A B b _=q.2.val
      rw [he]
      abel
  right_inv x:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change chooseLift A B b _+(x.val.2-chooseLift A B b _)=x.val.2
      abel

theorem fullEquiv_active_id (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W)
    (q : Active A B b × B.ker) : (fullEquiv A B b q).val.1=q.1.val := rfl

theorem fullEquiv_cost (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W)
    {C : Type*} (f : U→C) (q : Active A B b × B.ker) :
    f ((fullEquiv A B b q).val.1)=f q.1.val := rfl

theorem optimum_projection (A : U→ₗ[K] W) (B : H→ₗ[K] W) (b : W)
    {C : Type*} [Preorder C] (f : U→C) (u : Active A B b) (h : B.ker) :
    (∀ v:Active A B b, f u.val≤f v.val) ↔
      (∀x:Original A B b,f (fullEquiv A B b (u,h)).val.1≤f x.val.1) := by
  constructor
  · intro hu x
    exact hu ⟨x.val.1,(projection_exact A B b x.val.1).2 ⟨x.val.2,x.property⟩⟩
  · intro hx v
    exact hx (fullEquiv A B b (v,0))

end Projection


section Essential
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C : Type*} [AddCommGroup C]

def mobEval (c : Finset I→C) (S : Finset I) : C := ∑ T∈S.powerset,c T

theorem mob_insert (c : Finset I→C) {S : Finset I} {i : I} (hi : i∉S) :
    mobEval c (insert i S)=mobEval c S+∑ T∈S.powerset,c (insert i T) := by
  unfold mobEval
  exact Finset.sum_powerset_insert hi c

def Inert (f : Finset I→C) (i : I) : Prop := ∀S:Finset I,i∉S→f (insert i S)=f S

theorem inert_zero_monomials (c : Finset I→C) (i : I)
    (h : ∀T : Finset I,i∈T→c T=0) : Inert (mobEval c) i := by
  intro S hi
  rw [mob_insert c hi]
  have he : (∑ T∈S.powerset,c (insert i T))=0 :=
    Finset.sum_eq_zero (fun T hT=>h _ (Finset.mem_insert_self _ _))
  rw [he,add_zero]

theorem inert_insertion_coeff (c : Finset I→C) (i : I)
    (h : Inert (mobEval c) i) (S : Finset I) (hi : i∉S) :
    c (insert i S)=0 := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    have hsum : (∑ T∈S.powerset,c (insert i T))=0 := by
      have hh:=h S hi
      rw [mob_insert c hi] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    rw [Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (by rfl))] at hsum
    · exact hsum
    · intro T hT hTS
      have hsub:=Finset.mem_powerset.mp hT
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hTS⟩)
        (fun hmem=>hi (hsub hmem))

theorem inert_coeff_iff (c : Finset I→C) (i : I) :
    Inert (mobEval c) i ↔ ∀T:Finset I,i∈T→c T=0 := by
  constructor
  · intro h T hi
    have he:=inert_insertion_coeff c i h (T.erase i) (by simp)
    rwa [Finset.insert_erase hi] at he
  · exact inert_zero_monomials c i

def ObjectiveSupport (c : Finset I→C) : Finset I :=
    Finset.univ.filter (fun i=>∃T:Finset I, i∈T ∧ c T≠0)

theorem support_exact (c : Finset I→C) (i : I) :
    i∉ObjectiveSupport c ↔ Inert (mobEval c) i := by
  rw [inert_coeff_iff]
  simp [ObjectiveSupport]

theorem support_contains_nonzero (c : Finset I→C) (T : Finset I) (hc : c T≠0) :
    T⊆ObjectiveSupport c := by
  intro i hi; simp [ObjectiveSupport]; exact ⟨T,hi,hc⟩

theorem objective_prune (c : Finset I→C) (S : Finset I) :
    mobEval c S=mobEval c (S∩ObjectiveSupport c) := by
  unfold mobEval
  symm
  apply Finset.sum_subset
  · intro T hT
    apply Finset.mem_powerset.mpr
    exact (Finset.mem_powerset.mp hT).trans Finset.inter_subset_left
  · intro T hT hn
    by_contra hh
    apply hn
    apply Finset.mem_powerset.mpr
    exact Finset.subset_inter (Finset.mem_powerset.mp hT) (support_contains_nonzero c T hh)

end Essential

section BooleanCommon
variable {I : Type*} [Fintype I] [DecidableEq I]

def sameCoord (R : Set (Finset I)) (i j : I) := ∀ S∈R, (i∈S ↔ j∈S)

theorem sameCoord_refl (R : Set (Finset I)) (i : I) : sameCoord R i i := by
  intro S hS; rfl

theorem sameCoord_symm {R : Set (Finset I)} {i j : I} (h : sameCoord R i j) :
    sameCoord R j i := fun S hS=>(h S hS).symm

theorem sameCoord_trans {R : Set (Finset I)} {i j k : I}
    (h : sameCoord R i j) (h' : sameCoord R j k) :
    sameCoord R i k := fun S hS=>(h S hS).trans (h' S hS)

def finiteIntersection (F : Finset (Finset I)) : Finset I :=
  Finset.univ.filter (fun i=>∀S∈F,i∈S)

theorem finiteIntersection_empty :
    (finiteIntersection (I:=I) ∅)=Finset.univ := by simp [finiteIntersection]

theorem finiteIntersection_insert (F : Finset (Finset I)) (S : Finset I) :
    finiteIntersection (insert S F)=S∩finiteIntersection F := by
  ext i; simp [finiteIntersection,or_imp,forall_and]

theorem intersection_member (R : Set (Finset I)) (hU : Finset.univ∈R)
    (hI : ∀A∈R,∀B∈R,A∩B∈R) (F : Finset (Finset I))
    (hF : ∀S∈F,S∈R) : finiteIntersection F∈R := by
  induction F using Finset.induction_on with
  | empty => simpa [finiteIntersection_empty] using hU
  | @insert S F hn ih =>
    rw [finiteIntersection_insert]
    apply hI _ (hF _ (Finset.mem_insert_self _ _))
    exact ih (fun T hT=>hF _ (Finset.mem_insert_of_mem hT))

def atomClass (R : Set (Finset I)) (i : I) : Finset I :=
    Finset.univ.filter (sameCoord R i)

theorem atom_member (R : Set (Finset I)) (hU : Finset.univ∈R)
    (hI : ∀A∈R,∀B∈R,A∩B∈R) (hC : ∀S∈R,Sᶜ∈R) (i : I) :
    atomClass R i∈R := by
  let F : Finset (Finset I):=Finset.univ.filter (fun S=>S∈R ∧ i∈S)
  have hm : finiteIntersection F∈R :=
    intersection_member R hU hI F (fun S hS=>(Finset.mem_filter.mp hS).2.1)
  have he : atomClass R i=finiteIntersection F := by
    ext j
    simp only [atomClass,finiteIntersection,Finset.mem_filter,Finset.mem_univ,true_and,F]
    constructor
    · intro h S hS
      exact (h S hS.1).mp hS.2
    · intro h S hS
      constructor
      · intro hi; exact h S ⟨hS,hi⟩
      · intro hj
        by_contra hi
        have hn : i∈Sᶜ := Finset.mem_compl.mpr hi
        have hj' := h Sᶜ ⟨hC S hS,hn⟩
        exact (Finset.mem_compl.mp hj') hj
  rwa [he]

theorem finite_union_member (R : Set (Finset I)) (h0 : (∅:Finset I)∈R)
    (hU : ∀A∈R,∀B∈R,A∪B∈R) {J : Type*} (F : Finset J) (g : J→Finset I)
    (hF : ∀j∈F,g j∈R) : F.biUnion g∈R := by
  induction F using Finset.induction_on with
  | empty => simpa using h0
  | @insert j F hn ih =>
    rw [Finset.biUnion_insert]
    exact hU _ (hF _ (Finset.mem_insert_self _ _)) _
      (ih (fun k hk=>hF _ (Finset.mem_insert_of_mem hk)))

theorem boolean_blocks (R : Set (Finset I)) (h0 : (∅:Finset I)∈R)
    (h1 : Finset.univ∈R) (hi : ∀A∈R,∀B∈R,A∩B∈R)
    (hu : ∀A∈R,∀B∈R,A∪B∈R) (hc : ∀A∈R,Aᶜ∈R) (S : Finset I) :
    S∈R ↔ ∀i j,sameCoord R i j→(i∈S↔j∈S) := by
  constructor
  · intro h i j hij; exact hij S h
  · intro h
    have hm := finite_union_member R h0 hu S (atomClass R)
      (fun i _=>atom_member R h1 hi hc i)
    have he : S.biUnion (atomClass R)=S := by
      ext j
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨i,hi,hj⟩
        have hh := (Finset.mem_filter.mp hj).2
        exact (h i j hh).mp hi
      · intro hj
        exact ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sameCoord_refl R _⟩⟩
    rwa [he] at hm

end BooleanCommon

section Uncross
variable {I : Type*} [Fintype I] [DecidableEq I]

def atMass (A : Finset I) (r : ℚ) : Finset I→ℚ := fun S=>if S=A then r else 0

def weightEval (w f : Finset I→ℚ) : ℚ := ∑S,w S*f S

theorem weight_add (u w f : Finset I→ℚ) :
    weightEval (u+w) f=weightEval u f+weightEval w f := by
  unfold weightEval
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _; simp [Pi.add_apply,add_mul]

theorem weight_sub (u w f : Finset I→ℚ) :
    weightEval (u-w) f=weightEval u f-weightEval w f := by
  unfold weightEval
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _; simp [Pi.sub_apply,sub_mul]

theorem weight_single (A : Finset I) (r : ℚ) (f : Finset I→ℚ) :
    weightEval (atMass A r) f=r*f A := by
  unfold weightEval
  rw [Finset.sum_eq_single A]
  · simp [atMass]
  · intro B _ hb; simp [atMass,hb]
  · simp

def repairMass (w : Finset I→ℚ) (A B : Finset I) (r : ℚ) : Finset I→ℚ :=
    w+atMass (A∩B) r+atMass (A∪B) r-atMass A r-atMass B r

theorem repair_weight (w f : Finset I→ℚ) (A B : Finset I) (r : ℚ) :
    weightEval (repairMass w A B r) f=
      weightEval w f+r*(f (A∩B)+f (A∪B)-f A-f B) := by
  simp only [repairMass,weight_add,weight_sub,weight_single]
  ring

theorem repair_total (w : Finset I→ℚ) (A B : Finset I) (r : ℚ) :
    weightEval (repairMass w A B r) (fun _=>1)=weightEval w (fun _=>1) := by
  rw [repair_weight]; ring

theorem indicator_modular (A B : Finset I) (i : I) :
    (if i∈A∩B then 1 else 0 : ℚ)+(if i∈A∪B then 1 else 0) =
      (if i∈A then 1 else 0)+(if i∈B then 1 else 0) := by
  by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb]

theorem repair_marginal (w : Finset I→ℚ) (A B : Finset I) (r : ℚ) (i : I) :
    weightEval (repairMass w A B r) (fun S=>if i∈S then 1 else 0)=
      weightEval w (fun S=>if i∈S then 1 else 0) := by
  rw [repair_weight]
  rw [indicator_modular]
  ring

def Submodular (f : Finset I→ℚ) : Prop :=
    ∀A B, f (A∩B)+f (A∪B)≤f A+f B

theorem repair_cost (f w : Finset I→ℚ) (hf : Submodular f) (A B : Finset I) (r : ℚ)
    (hr : 0≤r) : weightEval (repairMass w A B r) f≤weightEval w f := by
  rw [repair_weight]
  have hh:=hf A B
  have hn : f (A∩B)+f (A∪B)-f A-f B≤0 := by linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hr hn]

theorem notComparable_distinct {A B : Finset I} (h1 : ¬A⊆B) (h2 : ¬B⊆A) : A≠B := by
  intro h; subst B; exact h1 (by rfl)

theorem repair_nonnegative (w : Finset I→ℚ) (hw : ∀S,0≤w S)
    (A B : Finset I) (r : ℚ) (hr : 0≤r) (hA : r≤w A) (hB : r≤w B) (hab:A≠B) :
    ∀S,0≤repairMass w A B r S := by
  intro S
  have hI : 0≤atMass (A∩B) r S := by unfold atMass; split <;> simp_all
  have hU : 0≤atMass (A∪B) r S := by unfold atMass; split <;> simp_all
  change 0≤w S+atMass (A∩B) r S+atMass (A∪B) r S-atMass A r S-atMass B r S
  by_cases ha:S=A
  · subst S
    rw [show atMass A r A=r by simp [atMass],show atMass B r A=0 by simp [atMass,hab]]
    linarith
  · by_cases hb:S=B
    · subst S
      rw [show atMass A r B=0 by simp [atMass,Ne.symm hab],show atMass B r B=r by simp [atMass]]
      linarith
    · rw [show atMass A r S=0 by simp [atMass,ha],show atMass B r S=0 by simp [atMass,hb]]
      linarith [hw S]

def squarePotential (S : Finset I) : ℚ := (S.card:ℚ)^2

theorem potential_strict (A B : Finset I) (hA : ¬A⊆B) (hB : ¬B⊆A) :
    squarePotential A+squarePotential B<
      squarePotential (A∩B)+squarePotential (A∪B) := by
  have ha : (A∩B).card<A.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro hh
    exact hA (hh ▸ Finset.inter_subset_right)
  have hb : (A∩B).card<B.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
    intro hh
    exact hB (hh ▸ Finset.inter_subset_left)
  have h := Finset.card_union_add_card_inter A B
  have hz : ((A∪B).card:ℚ)+((A∩B).card:ℚ)=A.card+B.card := by exact_mod_cast h
  have ha' : ((A∩B).card:ℚ)<A.card := by exact_mod_cast ha
  have hb' : ((A∩B).card:ℚ)<B.card := by exact_mod_cast hb
  have hh:0<2*((A.card:ℚ)-(A∩B).card)*((B.card:ℚ)-(A∩B).card) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha')) (sub_pos.mpr hb')
  unfold squarePotential
  nlinarith

theorem repair_potential_strict (w : Finset I→ℚ) (A B : Finset I) (r : ℚ)
    (hr:0<r) (hA:¬A⊆B) (hB:¬B⊆A) :
    weightEval w squarePotential<weightEval (repairMass w A B r) squarePotential := by
  rw [repair_weight]
  have h:=potential_strict A B hA hB
  have hh : 0<squarePotential (A∩B)+squarePotential (A∪B)-squarePotential A-squarePotential B := by linarith
  linarith [mul_pos hr hh]

end Uncross

section CutMoment
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def cut (s t : E→V) (U : Finset V) : Finset E :=
    Finset.univ.filter (fun e=>(s e∈U)≠(t e∈U))

theorem cut_empty (s t : E→V) : cut s t ∅=∅ := by ext e; simp [cut]

theorem cut_complement (s t : E→V) (U : Finset V) : cut s t Uᶜ=cut s t U := by
  ext e
  by_cases hs:s e∈U <;> by_cases ht:t e∈U <;> simp [cut,hs,ht]

theorem cut_xor (s t : E→V) (U W : Finset V) :
    cut s t (symmDiff U W)=symmDiff (cut s t U) (cut s t W) := by
  ext e
  by_cases h1:s e∈U <;> by_cases h2:t e∈U <;>
    by_cases h3:s e∈W <;> by_cases h4:t e∈W <;>
      simp [cut,Finset.mem_symmDiff,h1,h2,h3,h4]

theorem xor_card_le {I : Type*} [DecidableEq I] (A B : Finset I) :
    (symmDiff A B).card≤A.card+B.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le A B)

def ConnectedKernel (s t : E→V) := ∀ U:Finset V,cut s t U=∅→U=∅∨U=Finset.univ

theorem cut_small_unique (s t : E→V) (hc : ConnectedKernel s t)
    {U W : Finset V} (hu : 2*U.card<Fintype.card V) (hw : 2*W.card<Fintype.card V)
    (he : cut s t U=cut s t W) : U=W := by
  have hz : cut s t (symmDiff U W)=∅ := by rw [cut_xor,he,symmDiff_self]; rfl
  rcases hc _ hz with hh|hh
  · exact symmDiff_eq_bot.mp hh
  · have hcard:=xor_card_le U W
    rw [hh,Finset.card_univ] at hcard
    omega

theorem small_cut_bounded (s t : E→V) (D L : ℕ)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    {S : Finset E} (hS:S.card≤D) (hex:∃U:Finset V,cut s t U=S) :
    ∃U:Finset V, cut s t U=S ∧ U.card≤L := by
  obtain ⟨U,hU⟩:=hex
  by_cases h:2*U.card≤Fintype.card V
  · exact ⟨U,hU,hbound U h (hU ▸ hS)⟩
  · have hh:2*Uᶜ.card≤Fintype.card V := by
      rw [Finset.card_compl]
      have hc:=Finset.card_le_univ U
      omega
    have he:= (cut_complement s t U).trans hU
    exact ⟨Uᶜ,he,hbound _ hh (he ▸ hS)⟩

def phase (c : V→ℚ) (U : Finset V) : ℚ :=
    ∏ v,if v∈U then c v else 1

theorem phase_empty (c : V→ℚ) : phase c ∅=1 := by simp [phase]

theorem phase_singleton (c : V→ℚ) (v : V) : phase c {v}=c v := by
  unfold phase
  rw [Finset.prod_eq_single v]
  · simp
  · intro u _ hu; simp [hu]
  · simp

theorem phase_sq (c : V→ℚ) (hc : ∀v,c v*c v=1) (U : Finset V) :
    phase c U*phase c U=1 := by
  unfold phase
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v hv
  by_cases h:v∈U <;> simp [h,hc]

theorem phase_nonzero (c : V→ℚ) (hc : ∀v,c v*c v=1) (U : Finset V) : phase c U≠0 := by
  intro h; have hh:=phase_sq c hc U; rw [h,zero_mul] at hh; norm_num at hh

theorem phase_xor (c : V→ℚ) (hc : ∀v,c v*c v=1) (U W : Finset V) :
    phase c (symmDiff U W)=phase c U*phase c W := by
  unfold phase
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  by_cases hu:v∈U <;> by_cases hw:v∈W <;> simp [Finset.mem_symmDiff,hu,hw,hc]

def SmallRep (s t : E→V) (S : Finset E) :=
    ∃ U : Finset V, cut s t U=S ∧ 2*U.card<Fintype.card V

def moment (s t : E→V) (c : V→ℚ) (S : Finset E) : ℚ :=
    if h:SmallRep s t S then phase c (Classical.choose h) else 0

theorem moment_actual (s t : E→V) (hc : ConnectedKernel s t) (c : V→ℚ)
    (U : Finset V) (hU : 2*U.card<Fintype.card V) :
    moment s t c (cut s t U)=phase c U := by
  have h : SmallRep s t (cut s t U):=⟨U,rfl,hU⟩
  unfold moment
  rw [dif_pos h]
  have he:=Classical.choose_spec h
  rw [cut_small_unique s t hc he.2 hU he.1]

theorem moment_empty (s t : E→V) (hc:ConnectedKernel s t) (c : V→ℚ)
    (hn:0<Fintype.card V) : moment s t c ∅=1 := by
  have h := moment_actual s t hc c ∅ (by simpa using hn)
  simpa [cut_empty,phase_empty] using h

theorem moment_noncut (s t : E→V) (c : V→ℚ) (S : Finset E)
    (h:¬∃U:Finset V,cut s t U=S) : moment s t c S=0 := by
  have hh:¬SmallRep s t S:=fun ⟨U,hu,_⟩=>h ⟨U,hu⟩
  simp [moment,hh]

theorem moment_nonzero_cut (s t : E→V) (c : V→ℚ) (S : Finset E)
    (h:moment s t c S≠0) : ∃U:Finset V,cut s t U=S := by
  by_contra hh; exact h (moment_noncut s t c S hh)

theorem moment_small_value (s t : E→V) (hk:ConnectedKernel s t) (c : V→ℚ)
    (hc:∀v,c v*c v=1) (D L : ℕ) (hN:2*L<Fintype.card V)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    {S:Finset E} (hS:S.card≤D) (hex:∃U:Finset V,cut s t U=S) :
    moment s t c S≠0 := by
  obtain ⟨U,hu,hl⟩:=small_cut_bounded s t D L hbound hS hex
  have hsm : 2*U.card<Fintype.card V := by omega
  rw [←hu,moment_actual s t hk c U hsm]
  exact phase_nonzero c hc U

theorem moment_xor_of_cuts (s t : E→V) (hk:ConnectedKernel s t) (c : V→ℚ)
    (hc:∀v,c v*c v=1) (D L : ℕ) (hN:4*L<Fintype.card V)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    {A B:Finset E} (hA:A.card≤D) (hB:B.card≤D)
    (ha:∃U:Finset V,cut s t U=A) (hb:∃U:Finset V,cut s t U=B) :
    moment s t c (symmDiff A B)=moment s t c A*moment s t c B := by
  obtain ⟨U,hU,hUl⟩:=small_cut_bounded s t D L hbound hA ha
  obtain ⟨W,hW,hWl⟩:=small_cut_bounded s t D L hbound hB hb
  have hx:=xor_card_le U W
  have hu:2*U.card<Fintype.card V := by omega
  have hw:2*W.card<Fintype.card V := by omega
  have hq:2*(symmDiff U W).card<Fintype.card V := by omega
  rw [←hU,←hW,←cut_xor,moment_actual s t hk c _ hq,
    moment_actual s t hk c U hu,moment_actual s t hk c W hw,phase_xor c hc]

theorem moment_row_equation (s t : E→V) (hk:ConnectedKernel s t) (c : V→ℚ)
    (hc:∀v,c v*c v=1) (D L : ℕ) (hN:4*L<Fintype.card V)
    (hN1:2*(L+1)<Fintype.card V)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    (S:Finset E) (hS:S.card≤D) (v:V) :
    moment s t c (symmDiff S (cut s t {v}))=moment s t c S*c v := by
  by_cases hcut : ∃U:Finset V,cut s t U=S
  · obtain ⟨U,hU,hUl⟩:=small_cut_bounded s t D L hbound hS hcut
    have hu:2*U.card<Fintype.card V := by omega
    have hsing : ( {v}:Finset V).card=1 := by simp
    have hq:=xor_card_le U ({v}:Finset V)
    rw [hsing] at hq
    have hh:2*(symmDiff U ({v}:Finset V)).card<Fintype.card V := by omega
    rw [←hU,←cut_xor,moment_actual s t hk c _ hh,moment_actual s t hk c U hu,
      phase_xor c hc,phase_singleton]
  · have hh : ¬∃U:Finset V,cut s t U=symmDiff S (cut s t {v}) := by
      rintro ⟨U,hU⟩
      apply hcut
      refine ⟨symmDiff U {v},?_⟩
      rw [cut_xor,hU,symmDiff_assoc,symmDiff_self,symmDiff_bot]
    rw [moment_noncut s t c _ hh,moment_noncut s t c S hcut,zero_mul]

def CutRel (s t : E→V) (A B : Finset E) :=
    ∃U:Finset V,cut s t U=symmDiff A B

theorem cutRel_refl (s t : E→V) (A : Finset E) : CutRel s t A A := by
  refine ⟨∅,?_⟩
  rw [cut_empty,symmDiff_self]; rfl

theorem cutRel_symm (s t : E→V) {A B : Finset E} (h:CutRel s t A B) :
    CutRel s t B A := by
  obtain ⟨U,hU⟩:=h
  exact ⟨U,by rw [hU,symmDiff_comm]⟩

theorem cutRel_trans (s t : E→V) {A B C : Finset E}
    (ha:CutRel s t A B) (hb:CutRel s t B C) : CutRel s t A C := by
  obtain ⟨U,hU⟩:=ha
  obtain ⟨W,hW⟩:=hb
  refine ⟨symmDiff U W,?_⟩
  rw [cut_xor,hU,hW,symmDiff_assoc A B (symmDiff B C),←symmDiff_assoc B B C,
    symmDiff_self,bot_symmDiff]

end CutMoment

section PSD
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]

theorem gram_quadratic (g : J→K→ℚ) (a : J→ℚ) :
    (∑i,∑j,a i*a j*(∑k,g i k*g j k)) =
      ∑k,(∑i,a i*g i k)^2 := by
  classical
  simp_rw [Finset.mul_sum]
  calc
    (∑i,∑j,∑k,a i*a j*(g i k*g j k)) =
      ∑i,∑k,∑j,a i*a j*(g i k*g j k) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
    _ = ∑k,∑i,∑j,a i*a j*(g i k*g j k) := by rw [Finset.sum_comm]
    _ = ∑k,(∑i,a i*g i k)^2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_two,Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring

theorem gram_psd (g : J→K→ℚ) (a : J→ℚ) :
    0≤∑i,∑j,a i*a j*(∑k,g i k*g j k) := by
  rw [gram_quadratic]
  exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)

def classVector (cls : J→K) (sign : J→ℚ) (i:J) (k:K) : ℚ :=
    if cls i=k then sign i else 0

theorem class_gram (cls : J→K) (sign : J→ℚ) (i j:J) :
    (∑k,classVector cls sign i k*classVector cls sign j k)=
      if cls i=cls j then sign i*sign j else 0 := by
  unfold classVector
  rw [Finset.sum_eq_single (cls i)]
  · by_cases h:cls i=cls j
    · simp [h]
    · have hh:cls j≠cls i:=Ne.symm h
      simp [h,hh]
  · intro k hk h
    have hh:cls i≠k:=Ne.symm h
    simp [hh]
  · simp

theorem class_psd (cls : J→K) (sign : J→ℚ) (a:J→ℚ) :
    0≤∑i,∑j,a i*a j*(if cls i=cls j then sign i*sign j else 0) := by
  simpa only [class_gram] using gram_psd (classVector cls sign) a

end PSD

section CutPSD
variable {V E J K : Type*} [Fintype V] [Fintype E] [Fintype J] [Fintype K]
  [DecidableEq V] [DecidableEq E] [DecidableEq K]

theorem cut_moment_factor (s t : E→V) (hk:ConnectedKernel s t) (c:V→ℚ)
    (hc:∀v,c v*c v=1) (D L d : ℕ) (hN:4*L<Fintype.card V)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    (hD:2*d≤D) (idx:J→Finset E) (hidx:∀i,(idx i).card≤d)
    (cls:J→K) (rep:K→J) (hr:∀i,cls (rep (cls i))=cls i)
    (hcls:∀i j,cls i=cls j ↔ CutRel s t (idx i) (idx j)) (i j:J) :
    moment s t c (symmDiff (idx i) (idx j)) =
      if cls i=cls j then
        moment s t c (symmDiff (idx i) (idx (rep (cls i)))) *
        moment s t c (symmDiff (idx j) (idx (rep (cls j))))
      else 0 := by
  by_cases h:cls i=cls j
  · have h1 : CutRel s t (idx i) (idx (rep (cls i))) := (hcls _ _).mp (hr i).symm
    have h2 : CutRel s t (idx (rep (cls i))) (idx j) := (hcls _ _).mp ((hr i).trans h)
    have hcard1 : (symmDiff (idx i) (idx (rep (cls i)))).card≤D := by
      have hh:=xor_card_le (idx i) (idx (rep (cls i)))
      have ha:=hidx i
      have hb:=hidx (rep (cls i))
      omega
    have hcard2 : (symmDiff (idx (rep (cls i))) (idx j)).card≤D := by
      have hh:=xor_card_le (idx (rep (cls i))) (idx j)
      have ha:=hidx (rep (cls i))
      have hb:=hidx j
      omega
    have hh:=moment_xor_of_cuts s t hk c hc D L hN hbound hcard1 hcard2 h1 h2
    rw [symmDiff_assoc (idx i) (idx (rep (cls i))) _,
      ←symmDiff_assoc (idx (rep (cls i))) _ (idx j),symmDiff_self,bot_symmDiff] at hh
    rw [if_pos h,hh,←h,symmDiff_comm (idx j) _]
  · rw [if_neg h]
    apply moment_noncut
    exact fun hh=>h ((hcls _ _).mpr hh)

theorem cut_moment_psd (s t : E→V) (hk:ConnectedKernel s t) (c:V→ℚ)
    (hc:∀v,c v*c v=1) (D L d : ℕ) (hN:4*L<Fintype.card V)
    (hbound : ∀U:Finset V,2*U.card≤Fintype.card V→(cut s t U).card≤D→U.card≤L)
    (hD:2*d≤D) (idx:J→Finset E) (hidx:∀i,(idx i).card≤d)
    (cls:J→K) (rep:K→J) (hr:∀i,cls (rep (cls i))=cls i)
    (hcls:∀i j,cls i=cls j ↔ CutRel s t (idx i) (idx j)) (a:J→ℚ) :
    0≤ ∑i,∑j,a i*a j*moment s t c (symmDiff (idx i) (idx j)) := by
  let sign:=fun i=>moment s t c (symmDiff (idx i) (idx (rep (cls i))))
  have he : (∑i,∑j,a i*a j*moment s t c (symmDiff (idx i) (idx j))) =
       ∑i,∑j,a i*a j*(if cls i=cls j then sign i*sign j else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [cut_moment_factor s t hk c hc D L d hN hbound hD idx hidx cls rep hr hcls i j]
  rw [he]
  exact class_psd cls sign a

end CutPSD

end
end AffineSubmodularRecognition

-- fresh strict typed recognition and complexity verification
