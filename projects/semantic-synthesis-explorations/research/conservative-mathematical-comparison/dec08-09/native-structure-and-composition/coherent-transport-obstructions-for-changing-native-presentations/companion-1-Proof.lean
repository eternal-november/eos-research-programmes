import Mathlib
open CategoryTheory

namespace ChangingGlue
section QuotientCorrection
variable {R P Q U : Type*} [Ring R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup U] [Module R U]

def correction (K : Submodule R P) (L : Submodule R Q)
    (c : (P ⧸ K) →ₗ[R] L) : P →ₗ[R] Q :=
  L.subtype.comp (c.comp K.mkQ)

@[simp] theorem correction_apply (K : Submodule R P) (L : Submodule R Q)
    (c : (P ⧸ K) →ₗ[R] L) (x:P) :
    correction K L c x = (c (K.mkQ x) : Q) := rfl

theorem correction_zero_on_kernel (K : Submodule R P) (L : Submodule R Q)
    (c : (P ⧸ K) →ₗ[R] L) (x:P) (hx:x∈K) :
    correction K L c x = 0 := by
  have hz:K.mkQ x=0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
  rw [correction_apply,hz,map_zero]
  rfl

theorem correction_in_kernel (K : Submodule R P) (L : Submodule R Q)
    (c : (P ⧸ K) →ₗ[R] L) (x:P) :
    correction K L c x ∈ L := (c (K.mkQ x)).property

theorem correction_injective (K : Submodule R P) (L : Submodule R Q) :
    Function.Injective (correction K L) := by
  intro c d h
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩:=K.mkQ_surjective z
  exact Subtype.ext (congrArg (fun f:P →ₗ[R] Q=>f x) h)

theorem correction_add (K : Submodule R P) (L : Submodule R Q)
    (c d : (P ⧸ K) →ₗ[R] L) :
    correction K L (c+d) = correction K L c + correction K L d := by
  ext x
  rfl

theorem correction_unique_factor (K : Submodule R P) (L : Submodule R Q)
    (F G:P→ₗ[R]Q)
    (hbase:∀x,L.mkQ (F x)=L.mkQ (G x))
    (hkernel:∀x∈K,F x=G x) :
    ∃!c:(P ⧸ K) →ₗ[R] L, F-G=correction K L c := by
  have hm:∀x,(F-G) x ∈ L := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (F x-G x)=0
    rw [map_sub,hbase x,sub_self]
  let d : P→ₗ[R]L := (F-G).codRestrict L hm
  have hd : K≤LinearMap.ker d := by
    intro x hx
    apply (LinearMap.mem_ker).mpr
    apply Subtype.ext
    change F x-G x=0
    rw [hkernel x hx,sub_self]
  let c := K.liftQ d hd
  have hc:F-G=correction K L c := by
    ext x
    simp only [correction_apply]
    change F x-G x=(K.liftQ d hd (K.mkQ x):L)
    rw [Submodule.mkQ_apply,Submodule.liftQ_apply]
    rfl
  refine ⟨c,hc,?_⟩
  intro y hy
  exact correction_injective K L (hy.symm.trans hc)

theorem corrections_square_zero (K : Submodule R P) (L : Submodule R Q) (M : Submodule R U)
    (c : (P ⧸ K)→ₗ[R]L) (d:(Q ⧸ L)→ₗ[R]M) :
    (correction L M d).comp (correction K L c)=0 := by
  ext x
  exact correction_zero_on_kernel L M d _ (correction_in_kernel K L c x)

theorem correction_keeps_base (K : Submodule R P) (L : Submodule R Q)
    (F:P→ₗ[R]Q) (c:(P ⧸ K)→ₗ[R]L) (x:P) :
    L.mkQ ((F+correction K L c) x)=L.mkQ (F x) := by
  change L.mkQ (F x+correction K L c x)=_
  have hz:L.mkQ (correction K L c x)=0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (correction_in_kernel K L c x)
  rw [map_add,hz,add_zero]

theorem correction_keeps_kernel (K : Submodule R P) (L : Submodule R Q)
    (F:P→ₗ[R]Q) (c:(P ⧸ K)→ₗ[R]L) (x:P) (hx:x∈K) :
    (F+correction K L c) x=F x := by
  change F x+correction K L c x=_
  rw [correction_zero_on_kernel K L c x hx,add_zero]

theorem left_whisker_correction (K : Submodule R P) (L : Submodule R Q) (M : Submodule R U)
    (G:Q→ₗ[R]U) (g:L→ₗ[R]M) (hg:∀y:L,G y=(g y:U))
    (c:(P ⧸ K)→ₗ[R]L) :
    G.comp (correction K L c)=correction K M (g.comp c) := by
  ext x
  exact hg (c (K.mkQ x))

theorem right_whisker_correction (K : Submodule R P) (L : Submodule R Q) (M : Submodule R U)
    (F:P→ₗ[R]Q) (f:(P ⧸ K)→ₗ[R](Q ⧸ L))
    (hf:∀x,L.mkQ (F x)=f (K.mkQ x))
    (d:(Q ⧸ L)→ₗ[R]M) :
    (correction L M d).comp F=correction K M (d.comp f) := by
  ext x
  change (d (L.mkQ (F x)):U)=(d (f (K.mkQ x)):U)
  rw [hf]

theorem composite_corrected (K : Submodule R P) (L : Submodule R Q) (M : Submodule R U)
    (F:P→ₗ[R]Q) (G:Q→ₗ[R]U) (f:(P ⧸ K)→ₗ[R](Q ⧸ L))
    (g:L→ₗ[R]M) (hf:∀x,L.mkQ (F x)=f (K.mkQ x))
    (hg:∀y:L,G y=(g y:U))
    (c:(P ⧸ K)→ₗ[R]L) (d:(Q ⧸ L)→ₗ[R]M) :
    (G+correction L M d).comp (F+correction K L c)=
      G.comp F+correction K M (g.comp c+d.comp f) := by
  rw [LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add,
    left_whisker_correction K L M G g hg c,right_whisker_correction K L M F f hf d,
    corrections_square_zero K L M c d,add_zero,correction_add]
  abel

end QuotientCorrection
end ChangingGlue
namespace ChangingGlue
open CategoryTheory
section Diagrams
variable {R I : Type*} [Ring R] [Category I]
variable (P : I→Type*) [∀i,AddCommGroup (P i)] [∀i,Module R (P i)]
variable (K : ∀i,Submodule R (P i))

structure EdgeData where
  base : ∀ {i j:I}, (i⟶j) → (P i ⧸ K i) →ₗ[R] (P j ⧸ K j)
  seam : ∀ {i j:I}, (i⟶j) → K i →ₗ[R] K j
  lift : ∀ {i j:I}, (i⟶j) → P i →ₗ[R] P j
  base_comp : ∀ {i j k:I} (f:i⟶j) (g:j⟶k),
    base (f≫g)=(base g).comp (base f)
  seam_comp : ∀ {i j k:I} (f:i⟶j) (g:j⟶k),
    seam (f≫g)=(seam g).comp (seam f)
  lift_id : ∀ i:I,lift (𝟙 i)=LinearMap.id
  lift_base : ∀ {i j:I} (f:i⟶j) (x:P i), (K j).mkQ (lift f x)=base f ((K i).mkQ x)
  lift_seam : ∀ {i j:I} (f:i⟶j) (x:K i),lift f x=(seam f x:P j)

variable {P K} (D:EdgeData P K)

abbrev C1 := ∀ {i j:I}, (i⟶j) → (P i ⧸ K i) →ₗ[R] K j

theorem composite_difference_unique {i j k:I} (f:i⟶j) (g:j⟶k) :
    ∃!d:(P i ⧸ K i)→ₗ[R] K k,
      (D.lift g).comp (D.lift f)-D.lift (f≫g)=correction (K i) (K k) d := by
  apply correction_unique_factor
  · intro x
    change (K k).mkQ (D.lift g (D.lift f x))=(K k).mkQ (D.lift (f≫g) x)
    rw [D.lift_base,D.lift_base,D.lift_base,D.base_comp]
    rfl
  · intro x hx
    let y:K i:=⟨x,hx⟩
    change D.lift g (D.lift f y)=D.lift (f≫g) y
    rw [D.lift_seam,D.lift_seam,D.lift_seam,D.seam_comp]
    rfl

noncomputable def defect {i j k:I} (f:i⟶j) (g:j⟶k) :=
  Classical.choose (ExistsUnique.exists (composite_difference_unique D f g))

theorem defect_spec {i j k:I} (f:i⟶j) (g:j⟶k) :
    (D.lift g).comp (D.lift f)-D.lift (f≫g)=
      correction (K i) (K k) (defect D f g) :=
  Classical.choose_spec (ExistsUnique.exists (composite_difference_unique D f g))

theorem lift_composite {i j k:I} (f:i⟶j) (g:j⟶k) :
    (D.lift g).comp (D.lift f)=
      D.lift (f≫g)+correction (K i) (K k) (defect D f g) := by
  have e:=sub_eq_iff_eq_add.mp (defect_spec D f g)
  rw [add_comm] at e
  exact e

def corrected (c:C1 (P:=P) (K:=K)) {i j:I} (f:i⟶j) :=
  D.lift f+correction (K i) (K j) (c f)

def coboundary (c:C1 (P:=P) (K:=K)) {i j k:I} (f:i⟶j) (g:j⟶k) :=
  (D.seam g).comp (c f)+(c g).comp (D.base f)-c (f≫g)

theorem corrected_composition_iff (c:C1 (P:=P) (K:=K)) {i j k:I}
    (f:i⟶j) (g:j⟶k) :
    (corrected D c g).comp (corrected D c f)=corrected D c (f≫g) ↔
      defect D f g+coboundary D c f g=0 := by
  unfold corrected coboundary
  rw [composite_corrected (K i) (K j) (K k) (D.lift f) (D.lift g)
        (D.base f) (D.seam g) (D.lift_base f) (D.lift_seam g),
      lift_composite D f g,add_assoc,←correction_add]
  constructor
  · intro he
    have h:=correction_injective (K i) (K k) (add_left_cancel he)
    rw [←sub_eq_zero] at h
    convert h using 1; abel
  · intro he
    have h:defect D f g+((D.seam g).comp (c f)+(c g).comp (D.base f))=c (f≫g) := by
      apply sub_eq_zero.mp
      convert he using 1; abel
    rw [h]

theorem defect_cocycle {i j k l:I} (f:i⟶j) (g:j⟶k) (h:k⟶l) :
    defect D (f≫g) h+(D.seam h).comp (defect D f g)=
      defect D f (g≫h)+(defect D g h).comp (D.base f) := by
  have lhs : (D.lift h).comp ((D.lift g).comp (D.lift f))=
      D.lift ((f≫g)≫h)+correction (K i) (K l)
        (defect D (f≫g) h+(D.seam h).comp (defect D f g)) := by
    rw [lift_composite D f g,LinearMap.comp_add,lift_composite D (f≫g) h,
      left_whisker_correction (K i) (K k) (K l) (D.lift h) (D.seam h) (D.lift_seam h),
      add_assoc,←correction_add]
  have rhs : ((D.lift h).comp (D.lift g)).comp (D.lift f)=
      D.lift (f≫(g≫h))+correction (K i) (K l)
        (defect D f (g≫h)+(defect D g h).comp (D.base f)) := by
    rw [lift_composite D g h,LinearMap.add_comp,lift_composite D f (g≫h),
      right_whisker_correction (K i) (K j) (K l) (D.lift f) (D.base f) (D.lift_base f),
      add_assoc,←correction_add]
  rw [LinearMap.comp_assoc] at rhs
  rw [Category.assoc] at lhs
  exact correction_injective (K i) (K l) (add_left_cancel (lhs.symm.trans rhs))

theorem corrected_identity_iff (c:C1 (P:=P) (K:=K)) (i:I) :
    corrected D c (𝟙 i)=LinearMap.id ↔ c (𝟙 i)=0 := by
  unfold corrected
  rw [D.lift_id]
  constructor
  · intro h
    have hh:LinearMap.id+correction (K i) (K i) (c (𝟙 i))=
          LinearMap.id+correction (K i) (K i) 0 := by
      rw [h]
      simp [correction]
    exact correction_injective (K i) (K i) (add_left_cancel hh)
  · intro h
    change LinearMap.id+correction (K i) (K i) (c (𝟙 i))=LinearMap.id
    rw [h]
    simp [correction]

theorem exact_coherence_criterion (c:C1 (P:=P) (K:=K)) :
    ((∀i:I, corrected D c (𝟙 i)=LinearMap.id) ∧
      (∀ {i j k:I} (f:i⟶j) (g:j⟶k),
        (corrected D c g).comp (corrected D c f)=corrected D c (f≫g))) ↔
    ((∀i:I,c (𝟙 i)=0) ∧
      (∀ {i j k:I} (f:i⟶j) (g:j⟶k),defect D f g+coboundary D c f g=0)) := by
  constructor
  · rintro ⟨hi,hc⟩
    exact ⟨fun i=>(corrected_identity_iff D c i).mp (hi i),
      fun f g=>(corrected_composition_iff D c f g).mp (hc f g)⟩
  · rintro ⟨hi,hc⟩
    exact ⟨fun i=>(corrected_identity_iff D c i).mpr (hi i),
      fun f g=>(corrected_composition_iff D c f g).mpr (hc f g)⟩

end Diagrams
end ChangingGlue
namespace ChangingGlue
section GaugeMarks
variable {R P Q W Z : Type*} [Ring R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup W] [Module R W] [AddCommGroup Z] [Module R Z]

theorem correction_zero (K:Submodule R P) (L:Submodule R Q) :
    correction K L 0=0 := by simp [correction]

theorem correction_neg (K:Submodule R P) (L:Submodule R Q)
    (c:(P⧸K)→ₗ[R]L) :
    correction K L (-c) = -correction K L c := by
  ext x
  rfl

theorem vertical_gauge_inverse (K:Submodule R P) (b:(P⧸K)→ₗ[R]K) :
    (LinearMap.id+correction K K b).comp (LinearMap.id-correction K K b)=LinearMap.id ∧
    (LinearMap.id-correction K K b).comp (LinearMap.id+correction K K b)=LinearMap.id := by
  have hs:=corrections_square_zero K K K b b
  constructor
  · rw [LinearMap.add_comp,LinearMap.comp_sub,LinearMap.comp_sub,
      LinearMap.id_comp,LinearMap.comp_id,hs,sub_zero]
    simp only [LinearMap.id_comp]
    abel
  · rw [LinearMap.sub_comp,LinearMap.comp_add,LinearMap.comp_add,
      LinearMap.id_comp,LinearMap.comp_id,hs,add_zero]
    simp only [LinearMap.id_comp]
    abel

theorem gauge_conjugation (K:Submodule R P) (L:Submodule R Q)
    (F:P→ₗ[R]Q) (f:(P⧸K)→ₗ[R](Q⧸L)) (k:K→ₗ[R]L)
    (hf:∀x,L.mkQ (F x)=f (K.mkQ x)) (hk:∀x:K,F x=(k x:Q))
    (a:(P⧸K)→ₗ[R]K) (b:(Q⧸L)→ₗ[R] L) :
    (LinearMap.id+correction L L b).comp (F.comp (LinearMap.id-correction K K a))=
      F+correction K L (b.comp f-k.comp a) := by
  have hh : correction K L (b.comp f-k.comp a)=
      correction K L (b.comp f)-correction K L (k.comp a) := by
    ext x
    rfl
  rw [LinearMap.comp_sub,LinearMap.comp_id,left_whisker_correction K K L F k hk,
      LinearMap.add_comp,LinearMap.comp_sub,LinearMap.comp_sub,LinearMap.id_comp,
      right_whisker_correction K L L F f hf,corrections_square_zero K L L (k.comp a) b,
      sub_zero,hh]
  simp only [LinearMap.id_comp]
  abel

theorem mark_preservation_iff (K:Submodule R P) (L:Submodule R Q)
    (F:P→ₗ[R]Q) (c:(P⧸K)→ₗ[R]L) (r:W→ₗ[R]P) :
    (F+correction K L c).comp r=F.comp r ↔ c.comp (K.mkQ.comp r)=0 := by
  rw [LinearMap.add_comp]
  constructor
  · intro h
    have he: (correction K L c).comp r=0 := by
      apply add_left_cancel (a:=F.comp r)
      rw [h,add_zero]
    ext x
    exact congrArg (fun f:W→ₗ[R]Q=>f x) he
  · intro h
    have he:(correction K L c).comp r=0 := by
      ext x
      exact congrArg Subtype.val (congrArg (fun f:W→ₗ[R]L=>f x) h)
    rw [he,add_zero]

theorem readout_preservation_iff (K:Submodule R P) (L:Submodule R Q)
    (F:P→ₗ[R]Q) (c:(P⧸K)→ₗ[R]L) (v:Q→ₗ[R]Z) :
    v.comp (F+correction K L c)=v.comp F ↔ (v.comp L.subtype).comp c=0 := by
  rw [LinearMap.comp_add]
  constructor
  · intro h
    have he:v.comp (correction K L c)=0 := by
      apply add_left_cancel (a:=v.comp F)
      rw [h,add_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩:=K.mkQ_surjective z
    exact congrArg (fun f:P→ₗ[R] Z=>f x) he
  · intro h
    have he:v.comp (correction K L c)=0 := by
      ext x
      exact congrArg (fun f:(P⧸K)→ₗ[R]Z=>f (K.mkQ x)) h
    rw [he,add_zero]

end GaugeMarks
end ChangingGlue
namespace ChangingGlue
section FiniteObstructions

def reduceFour : ZMod 4→+* ZMod 2 := ZMod.castHom (by decide : 2∣4) (ZMod 2)

theorem four_odd_from_base (x:ZMod 4) :
    reduceFour x=1→x=1∨x=3 := by
  exact (by decide : ∀y:ZMod 4,reduceFour y=1→y=1∨y=3) x

theorem four_odd_from_kernel (x:ZMod 4) :
    x+x=2→x=1∨x=3 := by
  exact (by decide : ∀y:ZMod 4,y+y=2→y=1∨y=3) x

theorem odd_composite_from_fixed_ends (f g:ZMod 4→+ZMod 4)
    (hf:∀x,reduceFour (f x)=reduceFour x)
    (hg:g 2=2) :
    g (f 1)=1∨g (f 1)=3 := by
  have hf1:reduceFour (f 1)=1 := by
    rw [hf]
    decide
  have hg1:g 1+g 1=2 := by
    calc g 1+g 1=g (1+1) := (map_add g 1 1).symm
      _=g 2 := by congr 1
      _=2 := hg
  have hg3:g 3=g 1+g 1+g 1 := by
    calc g 3=g (1+1+1) := by congr 1
      _=_ := by rw [map_add,map_add]
  rcases four_odd_from_base (f 1) hf1 with h|h
  · rw [h]
    exact four_odd_from_kernel (g 1) hg1
  · rw [h,hg3]
    rcases four_odd_from_kernel (g 1) hg1 with e|e
    · rw [e]
      decide
    · rw [e]
      decide

theorem actual_diamond_no_lift (f g:ZMod 4→+ZMod 4)
    (hf:∀x,reduceFour (f x)=reduceFour x)
    (hg:g 2=2) :
    g.comp f≠0 := by
  intro h
  have hz:g (f 1)=0 := congrArg (fun t:ZMod 4→+ZMod 4=>t 1) h
  rcases odd_composite_from_fixed_ends f g hf hg with he|he
  · rw [hz] at he
    exact (by decide : (0:ZMod 4)≠1) he
  · rw [hz] at he
    exact (by decide : (0:ZMod 4)≠3) he

theorem actual_diamond_individual_lifts :
    (∃f:ZMod 4→+ZMod 4,∀x,reduceFour (f x)=reduceFour x)∧
    (∃g:ZMod 4→+ZMod 4,g 2=2) := by
  exact ⟨⟨AddMonoidHom.id _,fun _=>rfl⟩,⟨AddMonoidHom.id _,rfl⟩⟩

def reduceNine : ZMod 27→+* ZMod 9 := ZMod.castHom (by decide : 9∣27) (ZMod 9)

def reduceThree : ZMod 9→+* ZMod 3 := ZMod.castHom (by decide : 3∣9) (ZMod 3)

theorem first_order_group_action_lift :
    reduceThree (4:ZMod 9)=1∧(4:ZMod 9)^3=1 := by decide

theorem no_second_order_lift_of_pinned_action :
    ¬∃x:ZMod 27,reduceNine x=4∧x^3=1 := by decide

theorem every_pinned_action_candidate_defect :
    ∀x:ZMod 27,reduceNine x=4→x^3=10 := by decide

theorem alternative_first_lift_extends :
    ∃x:ZMod 27,reduceNine x=1∧x^3=1 := by
  refine ⟨1,?_⟩
  decide

end FiniteObstructions
end ChangingGlue
namespace ChangingGlue
section Stabilization
variable {R P Q U C B D E : Type*} [Ring R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup U] [Module R U] [AddCommGroup C] [Module R C]
  [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]

def diagonal3 (K:Submodule R P) : Submodule R (P×P×P) where
  carrier := {x|x.1∈K ∧ x.2.1=x.1 ∧ x.2.2=x.1}
  zero_mem' := ⟨K.zero_mem,rfl,rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨K.add_mem hx.1 hy.1,congrArg₂ (·+·) hx.2.1 hy.2.1,
      congrArg₂ (·+·) hx.2.2 hy.2.2⟩
  smul_mem' := by
    intro a x hx
    exact ⟨K.smul_mem a hx.1,congrArg (a • ·) hx.2.1,congrArg (a • ·) hx.2.2⟩

def commonDiagonal (K:Submodule R P) : Submodule R (C×(P×P×P)) :=
  (⊥:Submodule R C).prod (diagonal3 K)

theorem diagonal_avoids_two_axes (K:Submodule R P) (x:P×P×P)
    (hx:x∈diagonal3 K) (hz:x.1=0∨x.2.1=0∨x.2.2=0) : x=0 := by
  change x.1∈K∧x.2.1=x.1∧x.2.2=x.1 at hx
  have h:x.1=0 := by
    rcases hz with h|h|h
    · exact h
    · exact hx.2.1.symm.trans h
    · exact hx.2.2.symm.trans h
  apply Prod.ext h
  exact Prod.ext (hx.2.1.trans h) (hx.2.2.trans h)

theorem common_diagonal_avoids_proper_scope (K:Submodule R P) (x:C×(P×P×P))
    (hx:x∈commonDiagonal K) (hz:x.2.1=0∨x.2.2.1=0∨x.2.2.2=0) : x=0 := by
  change x.1∈(⊥:Submodule R C) ∧ x.2∈diagonal3 K at hx
  exact Prod.ext ((Submodule.mem_bot R).mp hx.1) (diagonal_avoids_two_axes K x.2 hx.2 hz)

def splitDiagonal : (P×P×P) ≃ₗ[R] (P×P×P) where
  toFun x := (x.1,x.2.1-x.1,x.2.2-x.1)
  invFun x := (x.1,x.2.1+x.1,x.2.2+x.1)
  left_inv x := by
    rcases x with ⟨a,b,c⟩
    simp
  right_inv x := by
    rcases x with ⟨a,b,c⟩
    simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp <;> abel
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp [smul_sub]

theorem diagonal_splits (K:Submodule R P) (x:P×P×P) :
    x∈diagonal3 K ↔
      ((splitDiagonal (R:=R) x).1∈K ∧
        (splitDiagonal (R:=R) x).2.1=0 ∧
        (splitDiagonal (R:=R) x).2.2=0) := by
  change (x.1∈K∧x.2.1=x.1∧x.2.2=x.1)↔
       (x.1∈K∧x.2.1-x.1=0∧x.2.2-x.1=0)
  simp [sub_eq_zero]

def originalPart (F:(P×B)→ₗ[R](Q×D)) : P→ₗ[R]Q :=
  (LinearMap.fst R Q D).comp (F.comp (LinearMap.inl R P B))

theorem stabilized_preserves_original_comp
    (F:(P×B)→ₗ[R](Q×D)) (G:(Q×D)→ₗ[R](U×E))
    (h:∀x:P,(F (x,0)).2=0) :
    originalPart (G.comp F)=(originalPart G).comp (originalPart F) := by
  apply LinearMap.ext
  intro x
  change (G (F (x,0))).1=(G ((F (x,0)).1,0)).1
  have hh: F (x,0)=((F (x,0)).1,0) := Prod.ext rfl (h x)
  rw [←hh]

end Stabilization
end ChangingGlue
namespace ChangingGlue
open Set
section FiberTransport
variable {R P Q : Type*} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

def actualFiber (K:Submodule R P) (a:P⧸K) : Set P :=
  {x|K.mkQ x=a}

theorem fiber_eq_translate (K:Submodule R P) (x0:P) :
    actualFiber K (K.mkQ x0)=Set.range (fun k:K=>x0+(k:P)) := by
  ext x
  constructor
  · intro h
    have hk:x-x0∈K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change K.mkQ (x-x0)=0
      rw [map_sub]
      exact sub_eq_zero.mpr h
    refine ⟨⟨x-x0,hk⟩,?_⟩
    change x0+(x-x0)=x
    abel
  · rintro ⟨k,rfl⟩
    change K.mkQ (x0+(k:P))=K.mkQ x0
    have h:K.mkQ (k:P)=0 := (Submodule.Quotient.mk_eq_zero K).mpr k.property
    rw [map_add,h,add_zero]

theorem fiber_image_exact (K:Submodule R P) (L:Submodule R Q) (F:P→ₗ[R]Q)
    (k:K→ₗ[R]L) (hk:∀z:K,F z=(k z:Q)) (x0:P) :
    F '' actualFiber K (K.mkQ x0)=Set.range (fun z:K=>F x0+(k z:Q)) := by
  rw [fiber_eq_translate]
  ext y
  constructor
  · rintro ⟨x,⟨z,rfl⟩,rfl⟩
    exact ⟨z,by rw [map_add,hk]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨x0+z,⟨z,rfl⟩,by rw [map_add,hk]⟩

theorem fiber_onto_iff (K:Submodule R P) (L:Submodule R Q) (F:P→ₗ[R]Q)
    (k:K→ₗ[R]L) (hk:∀z:K,F z=(k z:Q)) (x0:P) :
    F '' actualFiber K (K.mkQ x0)=actualFiber L (L.mkQ (F x0)) ↔
      Function.Surjective k := by
  rw [fiber_image_exact K L F k hk,fiber_eq_translate L]
  constructor
  · intro h z
    have hz:F x0+(z:Q)∈Set.range (fun k:L=>F x0+(k:Q)) := ⟨z,rfl⟩
    rw [←h] at hz
    obtain ⟨w,hw⟩:=hz
    exact ⟨w,Subtype.ext (add_left_cancel hw)⟩
  · intro h
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨k z,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨z,rfl⟩:=h w
      exact ⟨z,rfl⟩

theorem fiber_injective_iff (K:Submodule R P) (L:Submodule R Q) (F:P→ₗ[R]Q)
    (k:K→ₗ[R]L) (hk:∀z:K,F z=(k z:Q)) (x0:P) :
    Set.InjOn F (actualFiber K (K.mkQ x0)) ↔ Function.Injective k := by
  rw [fiber_eq_translate]
  constructor
  · intro h a b hab
    have he:F (x0+(a:P))=F (x0+(b:P)) := by
      rw [map_add,map_add,hk,hk,hab]
    have hh:=h (show x0+(a:P)∈Set.range (fun z:K=>x0+(z:P)) from ⟨a,rfl⟩)
      (show x0+(b:P)∈Set.range (fun z:K=>x0+(z:P)) from ⟨b,rfl⟩) he
    exact Subtype.ext (add_left_cancel hh)
  · intro h a ha b hb hab
    obtain ⟨z,rfl⟩:=ha
    obtain ⟨w,rfl⟩:=hb
    rw [map_add,map_add,hk,hk] at hab
    have he:k z=k w:=Subtype.ext (add_left_cancel hab)
    rw [h he]

def winners {X:Type*} (F:Set X) (R:X→X→Prop) : Set X :=
  {x|x∈F ∧ ∀y∈F,R x y}

theorem optimizer_transport_exact {X Y:Type*} (F:Set X) (G:Set Y)
    (R:X→X→Prop) (S:Y→Y→Prop) (f:X→Y)
    (himage:f '' F=G)
    (hgrade:∀x∈F,∀y∈F,R x y↔S (f x) (f y)) :
    f '' winners F R=winners G S ∧
      ∀x∈F,(x∈winners F R↔f x∈winners G S) := by
  have hfg:∀x∈F,f x∈G:=by
    intro x hx
    rw [←himage]
    exact ⟨x,hx,rfl⟩
  have hiff:∀x∈F,(x∈winners F R↔f x∈winners G S) := by
    intro x hx
    constructor
    · rintro ⟨_,hr⟩
      refine ⟨hfg x hx,?_⟩
      intro y hy
      rw [←himage] at hy
      obtain ⟨z,hz,rfl⟩:=hy
      exact (hgrade x hx z hz).mp (hr z hz)
    · rintro ⟨_,hr⟩
      exact ⟨hx,fun y hy=>(hgrade x hx y hy).mpr (hr (f y) (hfg y hy))⟩
  refine ⟨?_,hiff⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hiff x hx.1).mp hx
  · intro hy
    have hg:y∈G:=hy.1
    rw [←himage] at hg
    obtain ⟨x,hx,rfl⟩:=hg
    exact ⟨x,(hiff x hx).mpr hy,rfl⟩

end FiberTransport
end ChangingGlue
namespace ChangingGlue
open CategoryTheory
section FamilyClassification
variable {R I : Type*} [Ring R] [Category I]
variable {P : I→Type*} [∀i,AddCommGroup (P i)] [∀i,Module R (P i)]
variable {K : ∀i,Submodule R (P i)}
variable (D:EdgeData P K)

abbrev WholeFamily := ∀{i j:I},(i⟶j)→P i→ₗ[R]P j

theorem all_lifts_factored (L:WholeFamily (R:=R) (P:=P))
    (hb:∀{i j:I}(f:i⟶j)(x:P i),(K j).mkQ (L f x)=D.base f ((K i).mkQ x))
    (hk:∀{i j:I}(f:i⟶j)(x:K i),L f x=(D.seam f x:P j)) :
    ∃c:C1 (P:=P) (K:=K),∀{i j:I}(f:i⟶j),L f=corrected D c f := by
  classical
  have he : ∀ {i j:I}(f:i⟶j), ∃!c:(P i⧸K i)→ₗ[R]K j,
      L f-D.lift f=correction (K i) (K j) c := by
    intro i j f
    apply correction_unique_factor
    · intro x
      rw [hb f,D.lift_base]
    · intro x hx
      exact (hk f ⟨x,hx⟩).trans (D.lift_seam f ⟨x,hx⟩).symm
  refine ⟨fun {i j} f=>Classical.choose (ExistsUnique.exists (he f)),?_⟩
  intro i j f
  have hh := sub_eq_iff_eq_add.mp (Classical.choose_spec (ExistsUnique.exists (he f)))
  rw [add_comm] at hh
  exact hh

theorem coherent_family_parameter_injective (c e:C1 (P:=P) (K:=K))
    (he:∀{i j:I}(f:i⟶j),corrected D c f=corrected D e f) :
    ∀{i j:I}(f:i⟶j),c f=e f := by
  intro i j f
  exact correction_injective (K i) (K j) (add_left_cancel (he f))

theorem corrected_maintains_end_maps (c:C1 (P:=P) (K:=K)) :
    (∀{i j:I}(f:i⟶j)(x:P i),
      (K j).mkQ (corrected D c f x)=D.base f ((K i).mkQ x))∧
    (∀{i j:I}(f:i⟶j)(x:K i),corrected D c f x=(D.seam f x:P j)) := by
  constructor
  · intro i j f x
    exact (correction_keeps_base (K i) (K j) (D.lift f) (c f) x).trans (D.lift_base f x)
  · intro i j f x
    exact (correction_keeps_kernel (K i) (K j) (D.lift f) (c f) x x.property).trans
      (D.lift_seam f x)

theorem whole_lift_exists_iff :
    (∃L:WholeFamily (R:=R) (P:=P),
      (∀{i j:I}(f:i⟶j)(x:P i),(K j).mkQ (L f x)=D.base f ((K i).mkQ x))∧
      (∀{i j:I}(f:i⟶j)(x:K i),L f x=(D.seam f x:P j))∧
      (∀i:I,L (𝟙 i)=LinearMap.id)∧
      (∀{i j k:I}(f:i⟶j)(g:j⟶k),(L g).comp (L f)=L (f≫g))) ↔
    (∃c:C1 (P:=P) (K:=K),(∀i:I,c (𝟙 i)=0)∧
      (∀{i j k:I}(f:i⟶j)(g:j⟶k),defect D f g+coboundary D c f g=0)) := by
  constructor
  · rintro ⟨L,hb,hk,hi,hc⟩
    obtain ⟨c,he⟩:=all_lifts_factored D L hb hk
    refine ⟨c,(exact_coherence_criterion D c).mp ⟨?_,?_⟩⟩
    · intro i
      rw [←he]
      exact hi i
    · intro i j k f g
      rw [←he,←he,←he]
      exact hc f g
  · rintro ⟨c,hi,hc⟩
    have hEnds:=corrected_maintains_end_maps D c
    have hWhole:=(exact_coherence_criterion D c).mpr ⟨hi,hc⟩
    exact ⟨corrected D c,hEnds.1,hEnds.2,hWhole.1,hWhole.2⟩

end FamilyClassification
end ChangingGlue
