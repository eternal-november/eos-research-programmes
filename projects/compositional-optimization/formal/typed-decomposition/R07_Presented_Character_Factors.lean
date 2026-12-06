import Mathlib
namespace PresentedNative
open Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

section Characters
variable {A J I : Type*} [AddCommGroup A]
variable (k : J → AddChar A ℂ)

def poly (s : Finset J) (a : J → ℂ) (x : A) : ℂ :=
  ∑ j ∈ s, a j * k j x

theorem char_separates (hi : Function.Injective k) {u v : J} (hne : u ≠ v) :
    ∃ t : A, k u t ≠ k v t := by
  by_contra h
  push_neg at h
  exact hne (hi (AddChar.ext _ _ h))

theorem poly_twist (s : Finset J) (a : J → ℂ) (x t : A) (c : ℂ) :
    poly k s a (x+t) - c * poly k s a x =
      poly k s (fun j => a j * (k j t-c)) x := by
  unfold poly
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddChar.map_add_eq_mul]
  ring

theorem independent_coefficients (hi : Function.Injective k)
    (s : Finset J) (a : J → ℂ) (hz : ∀ x, poly k s a x = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hiS ih =>
    have hr : ∀ j∈s, a j=0 := by
      intro j hj
      have hne : j≠i := fun e => hiS (e ▸ hj)
      obtain ⟨t,ht⟩ := char_separates k hi hne
      let b : J → ℂ := fun l => a l * (k l t - k i t)
      have hb (x : A) : poly k s b x = 0 := by
        have he := poly_twist k (insert i s) a x t (k i t)
        rw [hz,hz,mul_zero,sub_zero] at he
        change (0:ℂ) = poly k (insert i s) b x at he
        simpa [poly,Finset.sum_insert hiS,b] using he.symm
      have h0 := ih b hb j hj
      exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr ht)
    intro j hj
    rcases Finset.mem_insert.mp hj with hji|hj
    · subst j
      have h0 := hz 0
      unfold poly at h0
      rw [Finset.sum_insert hiS,Finset.sum_eq_zero (fun v hv => by rw [hr _ hv,zero_mul])] at h0
      simpa [AddChar.map_zero_eq_one] using h0
    · exact hr j hj

def Diff (t : A) (g : A→ℂ) : A→ℂ := fun x => g (x+t)-g x

theorem diff_poly (s : Finset J) (a : J→ℂ) (t : A) :
    Diff t (poly k s a) = poly k s (fun j => a j*(k j t-1)) := by
  funext x
  simpa [Diff] using poly_twist k s a x t (1:ℂ)

theorem diff_invariance (t u : A) (g : A→ℂ) (h : ∀ x, g (x+u)=g x) :
    ∀ x, Diff t g (x+u)=Diff t g x := by
  intro x
  unfold Diff
  rw [add_right_comm x u t,h,h]

theorem missing_coeff (hi : Function.Injective k) (s : Finset J) (T : Finset I)
    (a : J→ℂ) (g : I → A → ℂ) (trans : I → A)
    (hf : ∀ x, poly k s a x = ∑ i ∈ T, g i x)
    (hg : ∀ i ∈ T, ∀ x, g i (x+trans i)=g i x)
    (j : J) (hj : j∈s) (hn : ∀ i∈T, k j (trans i)≠1) :
    a j=0 := by
  classical
  induction T using Finset.induction_on generalizing a g with
  | empty =>
    apply independent_coefficients k hi s a _ j hj
    intro x
    simpa using hf x
  | @insert i T hnot ih =>
    let b := fun l => a l*(k l (trans i)-1)
    let gg := fun l => Diff (trans i) (g l)
    have he (x : A) : poly k s b x = ∑ l∈T, gg l x := by
      have hh := congrFun (diff_poly k s a (trans i)) x
      change poly k s a (x+trans i)-poly k s a x = poly k s b x at hh
      rw [hf,hf,Finset.sum_insert hnot,Finset.sum_insert hnot,hg i (Finset.mem_insert_self _ _) x] at hh
      rw [← hh]
      change _ = ∑ l ∈ T, (g l (x+trans i)-g l x)
      rw [Finset.sum_sub_distrib]
      ring
    have hhg l hl := diff_invariance (trans i) (trans l) (g l) (hg l (Finset.mem_insert_of_mem hl))
    have hz := ih b gg he (fun l hl => hhg l hl) (fun l hl => hn l (Finset.mem_insert_of_mem hl))
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hn i (Finset.mem_insert_self _ _)))

variable {M : Type*}
variable (elig : I → J → Prop) (kern : I → Set A)

def Local (i : I) (g : A→ℂ) : Prop := ∀ t ∈ kern i, ∀ x, g (x+t)=g x

theorem support_necessary (hi : Function.Injective k)
    (sep : ∀ i j, ¬elig i j → ∃ t∈kern i, k j t≠1)
    (s : Finset J) (T : Finset I) (a : J→ℂ) (g : I→A→ℂ)
    (hf : ∀ x, poly k s a x = ∑ i∈T, g i x)
    (hg : ∀ i∈T, Local kern i (g i)) :
    ∀ j∈s, a j ≠0 → ∃ i∈T, elig i j := by
  classical
  intro j hj ha
  by_contra he
  push_neg at he
  have hh (i : I) : ∃ t : A, i∈T → t∈kern i ∧ k j t≠1 := by
    by_cases h : i∈T
    · obtain ⟨t,ht,hk⟩ := sep i j (he i h)
      exact ⟨t,fun _ => ⟨ht,hk⟩⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose tr htr using hh
  exact ha (missing_coeff k hi s T a g tr hf
    (fun i h => hg i h _ (htr i h).1) j hj (fun i h => (htr i h).2))

theorem support_sufficient
    (visible : ∀ i j, elig i j → ∀ t∈kern i, k j t=1)
    (s : Finset J) (T : Finset I) (a : J→ℂ)
    (cover : ∀ j∈s, a j≠0 → ∃ i∈T, elig i j) :
    ∃ g : I→A→ℂ, (∀ i∈T, Local kern i (g i)) ∧
      ∀ x, poly k s a x = ∑ i∈T, g i x := by
  classical
  let owner (j : J) : Option I :=
    if h : j∈s ∧ a j≠0 then some ((cover j h.1 h.2).choose) else none
  have prop (j : J) (hj : j∈s) (hn : a j≠0) :
      ∃ i∈T, elig i j ∧ owner j=some i := by
    let h := cover j hj hn
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,by simp [owner,hj,hn]⟩
  let aa (i : I) (j : J) : ℂ := if owner j = some i then a j else 0
  refine ⟨fun i => poly k s (aa i),?_,?_⟩
  · intro i hi t ht x
    unfold poly
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hn : a j=0
    · simp [aa,hn]
    · obtain ⟨l,hl,hle,ho⟩ := prop j hj hn
      by_cases hli : l=i
      · subst l
        rw [AddChar.map_add_eq_mul,visible i j hle t ht,mul_one]
      · have hh : owner j ≠ some i := by rw [ho]; simp [hli]
        simp [aa,hh]
  · intro x
    unfold poly
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hn : a j=0
    · simp [aa,hn]
    · obtain ⟨i,hi,_,ho⟩ := prop j hj hn
      rw [Finset.sum_eq_single i]
      · simp [aa,ho]
      · intro l _ hli
        have hh : owner j ≠ some l := by rw [ho]; simp [Ne.symm hli]
        simp [aa,hh]
      · intro h; exact (h hi).elim

end Characters

section ProofFibres
variable {L H A : Type*} [AddCommGroup L] [AddCommGroup H] [AddCommGroup A]
variable (P : H→+A) (B : L→+A) (V : A→+L) (T : A→+H)
variable (sectionLaw : ∀ a, B (V a)-P (T a)=a)

def cert (a : A) := {u : H // P u=a}

include sectionLaw in
theorem push_cert {a : A} {u : H} (hu : P u=a) : P (u+T a)=B (V a) := by
  rw [map_add,hu]
  have h := sectionLaw a
  exact (sub_eq_iff_eq_add.mp h).symm

include sectionLaw in
theorem pull_cert {a : A} {v : H} (hv : P v=B (V a)) : P (v-T a)=a := by
  rw [map_sub,hv,sectionLaw]

def certificateEquiv (a : A) : cert P a ≃ cert P (B (V a)) where
  toFun u := ⟨u.val+T a,push_cert P B V T sectionLaw u.property⟩
  invFun h := ⟨h.val-T a,pull_cert P B V T sectionLaw h.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

theorem certificate_distinction {a : A} (u v : cert P a) :
    (certificateEquiv P B V T sectionLaw a u).val-
      (certificateEquiv P B V T sectionLaw a v).val = u.val-v.val := by
  change (u.val+T a)-(v.val+T a)=u.val-v.val
  abel

theorem certificate_add (a b : A) (u v : H) :
    (u+v)+T (a+b)=(u+T a)+(v+T b) := by
  rw [map_add]
  abel

theorem certificate_shift_change (a : A) (u : H) (T' : A→+H) :
    (u+T a)+(T' a-T a)=u+T' a := by abel

theorem certificate_shift_cocycle (a : A) (T' T'' : A→+H) :
    (T' a-T a)+(T'' a-T' a)=T'' a-T a := by abel

def syzygy (P : H→+A) := {u : H // P u=0}

def proofTorsor (a : A) (w : cert P a) : cert P a ≃ syzygy P where
  toFun u := ⟨u.val-w.val,by rw [map_sub,u.property,w.property,sub_self]⟩
  invFun v := ⟨v.val+w.val,by rw [map_add,v.property,w.property,zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

def crossingProof (P : H→+A) (B : L→+A) := {p : L×H // B p.1=P p.2}

def compatibleFormal (P : H→+A) (B : L→+A) := {z : L // ∃ h, B z=P h}

variable (l : compatibleFormal P B → H)
variable (hl : ∀ z, B z.val=P (l z))

def crossingEquiv : crossingProof P B ≃ compatibleFormal P B × syzygy P where
  toFun p :=
    let z : compatibleFormal P B := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
    (z,⟨p.val.2-l z,by rw [map_sub,← p.property,← hl z,sub_self]⟩)
  invFun p := ⟨(p.1.val,p.2.val+l p.1),by rw [map_add,p.2.property,zero_add,hl p.1]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact sub_add_cancel _ _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact add_sub_cancel_right _ _

end ProofFibres

section Graphs
variable {F T : Type*} [AddCommGroup F] [AddCommGroup T]
def graph (s : F→+T) : AddSubgroup (F×T) where
  carrier := {x | s x.1=x.2}
  zero_mem' := map_zero s
  add_mem' ha hb := by
    change s (_+_)=_+_
    rw [map_add,ha,hb]
  neg_mem' ha := by
    change s (-_) = -_
    rw [map_neg,ha]

def vert (F T : Type*) [AddCommGroup F] [AddCommGroup T] : AddSubgroup (F×T) where
  carrier := {x | x.1=0}
  zero_mem' := rfl
  add_mem' ha hb := by change _+_=0; rw [ha,hb,add_zero]
  neg_mem' ha := by change -_=0; rw [ha,neg_zero]

theorem graph_vertical_disjoint (s : F→+T) : Disjoint (graph s) (vert F T) := by
  apply AddSubgroup.disjoint_def.mpr
  intro x hx hy
  change s x.1=x.2 at hx
  change x.1=0 at hy
  rw [hy,map_zero] at hx
  exact Prod.ext hy hx.symm

theorem graph_vertical_span (s : F→+T) : graph s ⊔ vert F T=⊤ := by
  apply top_unique
  intro x _
  apply AddSubgroup.mem_sup.mpr
  refine ⟨(x.1,s x.1),rfl,(0,x.2-s x.1),rfl,?_⟩
  apply Prod.ext
  · simp
  · change s x.1+(x.2-s x.1)=x.2
    abel

theorem duplicate_lift_obstruction (U : AddSubgroup (F×T))
    (h : Disjoint U (vert F T)) (a : F) (b c : T)
    (hab : (a,b) ∈ U) (hac : (a,c) ∈ U) : b=c := by
  have hm : (a,b)-(a,c) ∈ U := U.sub_mem hab hac
  have hz : (a,b)-(a,c) ∈ vert F T := by change a-a=0; exact sub_self _
  have he := AddSubgroup.disjoint_def.mp h hm hz
  have eq := congrArg Prod.snd he
  exact sub_eq_zero.mp eq

theorem graph_membership (s : F→+T) (x : F×T) : x∈graph s ↔ s x.1=x.2 := Iff.rfl

theorem complement_graph (U : AddSubgroup (F×T)) (hd : Disjoint U (vert F T))
    (hs : U ⊔ vert F T=⊤) : ∃ s : F→+T, graph s=U := by
  have hex (a : F) : ∃ t : T, (a,t)∈U := by
    have hm : (a,(0:T))∈U ⊔ vert F T := by rw [hs]; trivial
    obtain ⟨u,hu,v,hv,he⟩ := AddSubgroup.mem_sup.mp hm
    have h1 : u.1=a := by
      have h2 := congrArg Prod.fst he
      change u.1+v.1=a at h2
      change v.1=0 at hv
      simpa [hv] using h2
    exact ⟨u.2,by rw [← h1]; simpa using hu⟩
  choose t ht using hex
  let s : F→+T := {
    toFun := t
    map_zero' := duplicate_lift_obstruction U hd 0 _ _ (ht 0) U.zero_mem
    map_add' := fun a b => duplicate_lift_obstruction U hd (a+b) _ _ (ht (a+b))
      (by exact U.add_mem (ht a) (ht b)) }
  refine ⟨s,?_⟩
  ext x
  change t x.1=x.2 ↔ x∈U
  constructor
  · intro h
    have he : (x.1,t x.1)=x := Prod.ext rfl h
    exact he ▸ ht x.1
  · intro hx
    exact duplicate_lift_obstruction U hd x.1 _ _ (ht x.1) hx

end Graphs

section DiagonalInterpolation
variable {I T : Type*} [Fintype I] [AddCommGroup T]

def basisUnit (i : I) : I→ℤ := fun j => if j=i then 1 else 0

def linearValues (v : I→T) : (I→ℤ)→+T where
  toFun a := ∑ i, a i • v i
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply,add_zsmul,Finset.sum_add_distrib]

omit [Fintype I] in
theorem diagonal_value (s : (I→ℤ)→+T) (d : ℤ) (i : I) :
    s (d • basisUnit i) = d • s (basisUnit i) := map_zsmul s _ _

theorem basis_value (v : I→T) (i : I) : linearValues v (basisUnit i)=v i := by
  change (∑ j, (basisUnit i j) • v j)=v i
  rw [Finset.sum_eq_single i]
  · simp [basisUnit]
  · intro b _ hb
    simp [basisUnit,hb]
  · simp

theorem diagonal_extension_iff (d : I→ℤ) (tv : I→T) :
    (∃ s : (I→ℤ)→+T, ∀ i, s (d i • basisUnit i)=tv i) ↔
      ∀ i, ∃ t : T, d i • t=tv i := by
  constructor
  · rintro ⟨s,hs⟩ i
    exact ⟨s (basisUnit i), (diagonal_value s (d i) i).symm.trans (hs i)⟩
  · intro h
    choose v hv using h
    refine ⟨linearValues v,?_⟩
    intro i
    rw [diagonal_value,basis_value,hv]


theorem source_basis_expansion (x : I→ℤ) : (∑ i, x i • basisUnit i)=x := by
  funext i
  simp only [Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp [basisUnit]
  · intro j _ hj
    simp [basisUnit,Ne.symm hj]
  · simp

theorem free_right_inverse {H : Type*} [AddCommGroup H] (f : H→+(I→ℤ))
    (hs : Function.Surjective f) :
    ∃ s : (I→ℤ)→+H, ∀ x, f (s x)=x := by
  have hh (i : I) := hs (basisUnit i)
  choose v hv using hh
  refine ⟨linearValues v,?_⟩
  intro x
  change f (∑ i, x i • v i)=x
  rw [map_sum]
  simp_rw [map_zsmul,hv]
  exact source_basis_expansion x

end DiagonalInterpolation

section CharacterQuotients
variable {A L I : Type*} [AddCommGroup A] [AddCommGroup L]
abbrev Char (A : Type*) [AddCommGroup A] := AddChar A ℂ

def Same (x y : Char A) : AddSubgroup A where
  carrier := {a | x a=y a}
  zero_mem' := by simp [AddChar.map_zero_eq_one]
  add_mem' := by
    intro a b ha hb
    change x a=y a at ha
    change x b=y b at hb
    change x (a+b)=y (a+b)
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,ha,hb]
  neg_mem' := by
    intro a ha
    change x a=y a at ha
    change x (-a)=y (-a)
    rw [AddChar.map_neg_eq_inv,AddChar.map_neg_eq_inv,ha]

theorem joint_agreement (U : I→AddSubgroup A) (x y : Char A) :
    (∀ i, ∀ a∈U i, x a=y a) ↔ ∀ a∈⨆ i,U i, x a=y a := by
  change (∀ i,U i≤Same x y) ↔ (⨆ i,U i)≤Same x y
  exact iSup_le_iff.symm

theorem joint_identity (U : I→AddSubgroup A) (h : (⨆ i,U i)=⊤)
    (x y : Char A) (he : ∀ i, ∀ a∈U i, x a=y a) : x=y := by
  apply AddChar.ext
  intro a
  exact (joint_agreement U x y).1 he a (by rw [h]; trivial)

theorem char_nonzero (x : Char A) (a : A) : x a≠0 := by
  have h := x.map_add_eq_mul a (-a)
  rw [add_neg_cancel,AddChar.map_zero_eq_one] at h
  intro he
  rw [he,zero_mul] at h
  exact one_ne_zero h

theorem quotient_char_fiber (f : L→+A) (x : Char L)
    (h : ∀ l∈f.ker,x l=1) {a b : L} (he : f a=f b) : x a=x b := by
  have hm : a-b∈f.ker := by simp [AddMonoidHom.mem_ker,he]
  have hh := h _ hm
  rw [AddChar.map_sub_eq_div] at hh
  exact (div_eq_one_iff_eq (char_nonzero x b)).1 hh

theorem quotient_char_descend (f : L→+A) (hs : Function.Surjective f) (x : Char L) :
    (∀ l∈f.ker,x l=1) ↔ ∃! y : Char A, x=y.compAddMonoidHom f := by
  constructor
  · intro hx
    let pick (a : A) : L := (hs a).choose
    have hp a : f (pick a)=a := (hs a).choose_spec
    let y : Char A := ⟨fun a => x (pick a),
      by have h : f (pick 0)=f 0 := by rw [hp,map_zero]
         change x (pick 0)=1
         rw [quotient_char_fiber f x hx h,AddChar.map_zero_eq_one],
      fun a b => by
        have h : f (pick (a+b))=f (pick a+pick b) := by rw [hp,map_add,hp,hp]
        change x (pick (a+b))=x (pick a)*x (pick b)
        rw [quotient_char_fiber f x hx h,AddChar.map_add_eq_mul]⟩
    have hxy : x=y.compAddMonoidHom f := by
      ext l
      change x l=x (pick (f l))
      exact quotient_char_fiber f x hx (hp _).symm
    refine ⟨y,hxy,?_⟩
    intro z hz
    apply AddChar.ext
    intro a
    obtain ⟨l,rfl⟩ := hs a
    have h := congrArg (fun c : Char L => c l) (hz.symm.trans hxy)
    exact h
  · rintro ⟨y,hy,_⟩ l hl
    rw [hy,AddChar.compAddMonoidHom_apply,AddMonoidHom.mem_ker.mp hl,AddChar.map_zero_eq_one]

end CharacterQuotients
end
end PresentedNative
