import Mathlib
open CategoryTheory CategoryTheory.Idempotents
namespace ComparisonDescent
universe u v w u' v' w' u'' v'' w'' i j k l
section Local
structure PS (C : Type u) [Category.{v} C] where
  obj : C → Type w
  act : {x y : C} → (x ⟶ y) → obj y → obj x
  act_id : ∀ x p, act (𝟙 x) p = p
  act_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (p : obj z),
    act (f ≫ g) p = act f (act g p)
variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]
structure Family (P : PS C) (I : Type i) where
  grade : I → C
  record : ∀ b, P.obj (grade b)
  complete : ∀ x, Function.Bijective
    (fun t : Σ b : I, x ⟶ grade b => P.act t.2 (record t.1))
noncomputable def Family.decode {P : PS C} {I : Type i} (F : Family P I) (x : C) :
    P.obj x ≃ (Σ b : I, x ⟶ F.grade b) :=
  (Equiv.ofBijective _ (F.complete x)).symm
theorem decode_eval {P : PS C} {I : Type i} (F : Family P I) {x : C}
    (b : I) (f : x ⟶ F.grade b) :
    F.decode x (P.act f (F.record b)) = ⟨b,f⟩ :=
by
  change (Equiv.ofBijective (fun t : Σ b : I, x ⟶ F.grade b => P.act t.2 (F.record t.1)) (F.complete x)).symm
    ((Equiv.ofBijective _ (F.complete x)) ⟨b,f⟩) = _
  exact Equiv.symm_apply_apply _ _
theorem eval_decode {P : PS C} {I : Type i} (F : Family P I) (x : C) (p : P.obj x) :
    P.act (F.decode x p).2 (F.record (F.decode x p).1) = p :=
  (Equiv.ofBijective _ (F.complete x)).apply_symm_apply _
theorem decode_record {P : PS C} {I : Type i} (F : Family P I) (b : I) :
    F.decode (F.grade b) (F.record b) = ⟨b,𝟙 _⟩ := by
  have h := decode_eval F b (𝟙 (F.grade b))
  rw [P.act_id] at h
  exact h
theorem decode_natural {P : PS C} {I : Type i} (F : Family P I)
    {x y : C} (f : x ⟶ y) (p : P.obj y) :
    F.decode x (P.act f p) = ⟨(F.decode y p).1, f ≫ (F.decode y p).2⟩ := by
  apply (F.decode x).symm.injective
  change P.act (F.decode x (P.act f p)).2 (F.record (F.decode x (P.act f p)).1) =
    P.act (f ≫ (F.decode y p).2) (F.record (F.decode y p).1)
  rw [eval_decode,P.act_comp,eval_decode]
structure Transport (U : C ⥤ D) (P : PS C) (R : PS D) where
  on : ∀ x, P.obj x → R.obj (U.obj x)
  natural : ∀ {x y : C} (f : x ⟶ y) (p : P.obj y),
    on x (P.act f p) = R.act (U.map f) (on y p)
section BranchMaps
variable {U : C ⥤ D} {P : PS C} {R : PS D} {I : Type i} {K : Type j}
variable (F : Family P I) (G : Family R K) (t : Transport U P R)
noncomputable def branchMap (b : I) : K :=
  (G.decode (U.obj (F.grade b)) (t.on (F.grade b) (F.record b))).1
noncomputable def branchTransition (b : I) : U.obj (F.grade b) ⟶ G.grade (branchMap F G t b) :=
  (G.decode (U.obj (F.grade b)) (t.on (F.grade b) (F.record b))).2
theorem branch_record_transport (b : I) :
    R.act (branchTransition F G t b) (G.record (branchMap F G t b)) =
      t.on (F.grade b) (F.record b) :=
  eval_decode G _ _
theorem branch_factorization {x : C} (b : I) (f : x ⟶ F.grade b) :
    G.decode (U.obj x) (t.on x (P.act f (F.record b))) =
      ⟨branchMap F G t b, U.map f ≫ branchTransition F G t b⟩ := by
  rw [t.natural,decode_natural]
  rfl
theorem local_principal_edge {x : C} (b : I) (f : x ⟶ F.grade b) :
    t.on x (P.act f (F.record b)) =
      R.act (U.map f ≫ branchTransition F G t b) (G.record (branchMap F G t b)) := by
  rw [t.natural,R.act_comp,branch_record_transport]
theorem actual_edge_compatibility {x : C} {y : D}
    (a : U.obj x ⟶ y) (b : I) (d : K)
    (f : x ⟶ F.grade b) (g : y ⟶ G.grade d) :
    t.on x (P.act f (F.record b)) = R.act a (R.act g (G.record d)) ↔
      (⟨branchMap F G t b, U.map f ≫ branchTransition F G t b⟩ :
        Σ e : K, U.obj x ⟶ G.grade e) = ⟨d,a ≫ g⟩ := by
  rw [← R.act_comp, ← (G.decode (U.obj x)).injective.eq_iff]
  rw [branch_factorization,decode_eval]
theorem actual_edge_forces_tags {x : C} {y : D}
    (a : U.obj x ⟶ y) (b : I) (d : K)
    (f : x ⟶ F.grade b) (g : y ⟶ G.grade d)
    (h : t.on x (P.act f (F.record b)) = R.act a (R.act g (G.record d))) :
    branchMap F G t b = d :=
  congrArg Sigma.fst ((actual_edge_compatibility F G t a b d f g).mp h)
theorem actual_edge_same_tag {x : C} {y : D}
    (a : U.obj x ⟶ y) (b : I)
    (f : x ⟶ F.grade b) (g : y ⟶ G.grade (branchMap F G t b)) :
    t.on x (P.act f (F.record b)) = R.act a (R.act g (G.record _)) ↔
      U.map f ≫ branchTransition F G t b = a ≫ g := by
  rw [actual_edge_compatibility]
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · intro h
    rw [h]
end BranchMaps
def transTransport {U : C ⥤ D} {V : D ⥤ E} {P : PS C} {R : PS D} {S : PS E}
    (t : Transport U P R) (s : Transport V R S) : Transport (U ⋙ V) P S where
  on x p := s.on (U.obj x) (t.on x p)
  natural f p := by rw [t.natural,s.natural]; rfl
section Composition
variable {U : C ⥤ D} {V : D ⥤ E} {P : PS C} {R : PS D} {S : PS E}
  {I : Type i} {K : Type j} {L : Type k}
variable (F : Family P I) (G : Family R K) (H : Family S L)
  (t : Transport U P R) (s : Transport V R S)
theorem composed_family_record (b : I) :
    H.decode ((U ⋙ V).obj (F.grade b)) ((transTransport t s).on (F.grade b) (F.record b)) =
      ⟨branchMap G H s (branchMap F G t b),
        V.map (branchTransition F G t b) ≫ branchTransition G H s (branchMap F G t b)⟩ := by
  change H.decode (V.obj (U.obj (F.grade b))) (s.on _ (t.on _ (F.record b))) = _
  rw [← branch_record_transport F G t b]
  exact branch_factorization G H s _ _
theorem composed_branch_map (b : I) :
    branchMap F H (transTransport t s) b = branchMap G H s (branchMap F G t b) :=
  congrArg Sigma.fst (composed_family_record F G H t s b)
theorem composed_transition_heq (b : I) :
    HEq (branchTransition F H (transTransport t s) b)
      (V.map (branchTransition F G t b) ≫ branchTransition G H s (branchMap F G t b)) :=
  (Sigma.mk.inj_iff.mp (composed_family_record F G H t s b)).2
end Composition
end Local

section Global
variable {S : Type u} {E : Type v} (src dst : E → S)
variable (A : S → Type w) (I : S → Type u') (F : ∀ s, I s → Type v')
  (K : ∀ e : E, I (dst e) → Type w')
variable (d : ∀ s, A s ≃ (Σ i : I s, F s i))
  (lb : ∀ e : E, I (src e) → I (dst e))
  (L : ∀ (e : E) (i : I (src e)), F (src e) i → K e (lb e i))
  (R : ∀ (e : E) (i : I (dst e)), F (dst e) i → K e i)
def GlobalRecords :=
  {p : ∀ s, A s //
    ∀ e, (⟨lb e ((d (src e) (p (src e))).1),
      L e _ (d _ (p (src e))).2⟩ : Σ i, K e i) =
      ⟨(d (dst e) (p (dst e))).1,R e _ (d _ (p (dst e))).2⟩}
def CoherentTags :=
  {b : ∀ s, I s // ∀ e, lb e (b (src e)) = b (dst e)}
def GlobalFactors (b : CoherentTags src dst I lb) :=
  {f : ∀ s, F s (b.1 s) //
    ∀ e, (⟨lb e (b.1 (src e)),L e _ (f (src e))⟩ : Σ i,K e i) =
      ⟨b.1 (dst e),R e _ (f (dst e))⟩}
def recordTags (p : GlobalRecords src dst A I F K d lb L R) : CoherentTags src dst I lb :=
  ⟨fun s => (d s (p.1 s)).1,fun e => congrArg Sigma.fst (p.2 e)⟩
def recordFactors (p : GlobalRecords src dst A I F K d lb L R) :
    GlobalFactors src dst I F K lb L R (recordTags src dst A I F K d lb L R p) :=
  ⟨fun s => (d s (p.1 s)).2,p.2⟩
def globalAssemble (q : Σ b : CoherentTags src dst I lb, GlobalFactors src dst I F K lb L R b) :
    GlobalRecords src dst A I F K d lb L R :=
  ⟨fun s => (d s).symm ⟨q.1.1 s,q.2.1 s⟩,by
    intro e
    rw [(d (src e)).apply_symm_apply, (d (dst e)).apply_symm_apply]
    exact q.2.2 e⟩
theorem global_assemble_extract (p : GlobalRecords src dst A I F K d lb L R) :
    globalAssemble src dst A I F K d lb L R
      ⟨recordTags src dst A I F K d lb L R p,recordFactors src dst A I F K d lb L R p⟩ = p := by
  apply Subtype.ext
  funext s
  simp [globalAssemble,recordTags,recordFactors]
def flattenFactors
    (q : Σ b : CoherentTags src dst I lb, GlobalFactors src dst I F K lb L R b) :
    ∀ s, Σ b : I s, F s b := fun s => ⟨q.1.1 s,q.2.1 s⟩
theorem flattenFactors_injective :
    Function.Injective (flattenFactors src dst I F K lb L R) := by
  rintro ⟨⟨b,hb⟩,⟨f,hf⟩⟩ ⟨⟨b',hb'⟩,⟨f',hf'⟩⟩ hh
  have he : b = b' := funext fun s => congrArg Sigma.fst (congrFun hh s)
  subst b'
  have he' : f = f' := funext fun s => eq_of_heq ((Sigma.mk.inj_iff.mp (congrFun hh s)).2)
  subst f'
  rfl
theorem global_extract_assemble
    (q : Σ b : CoherentTags src dst I lb, GlobalFactors src dst I F K lb L R b) :
    (⟨recordTags src dst A I F K d lb L R (globalAssemble src dst A I F K d lb L R q),
      recordFactors src dst A I F K d lb L R (globalAssemble src dst A I F K d lb L R q)⟩ :
      Σ b : CoherentTags src dst I lb,GlobalFactors src dst I F K lb L R b) = q := by
  apply flattenFactors_injective src dst I F K lb L R
  funext s
  change d s ((d s).symm ⟨q.1.1 s,q.2.1 s⟩) = ⟨q.1.1 s,q.2.1 s⟩
  exact (d s).apply_symm_apply _
def globalEquiv :
    GlobalRecords src dst A I F K d lb L R ≃
      (Σ b : CoherentTags src dst I lb,GlobalFactors src dst I F K lb L R b) where
  toFun p := ⟨recordTags src dst A I F K d lb L R p,recordFactors src dst A I F K d lb L R p⟩
  invFun := globalAssemble src dst A I F K d lb L R
  left_inv := global_assemble_extract src dst A I F K d lb L R
  right_inv := global_extract_assemble src dst A I F K d lb L R
theorem no_tags_no_records (h : IsEmpty (CoherentTags src dst I lb)) :
    IsEmpty (GlobalRecords src dst A I F K d lb L R) :=
  ⟨fun p => h.false (recordTags src dst A I F K d lb L R p)⟩
end Global
section KaroubiLift
variable {J : Type u} {C : Type u'} [Category.{v} J] [Category.{v'} C]
def IdentityArrow {x y : J} (f : x ⟶ y) : Prop :=
  ∃ h : x = y, f = eqToHom h
def IdentitySafe (J : Type u) [Category.{v} J] : Prop :=
  ∀ {x y z : J} (f : x ⟶ y) (g : y ⟶ z),
    ¬ IdentityArrow f → ¬ IdentityArrow g → ¬ IdentityArrow (f ≫ g)
theorem real_id_is_identity (x : J) : IdentityArrow (𝟙 x) := ⟨rfl,rfl⟩
noncomputable def liftMap (F : J ⥤ Karoubi C) {x y : J} (f : x ⟶ y) :
    (F.obj x).X ⟶ (F.obj y).X := by
  classical
  exact if h : IdentityArrow f then eqToHom (congrArg (fun z => (F.obj z).X) (Classical.choose h))
    else (F.map f).f
theorem liftMap_nonidentity (F : J ⥤ Karoubi C) {x y : J} (f : x ⟶ y)
    (h : ¬ IdentityArrow f) : liftMap F f = (F.map f).f := by
  classical
  simp [liftMap,h]
theorem liftMap_identity (F : J ⥤ Karoubi C) (x : J) :
    liftMap F (𝟙 x) = 𝟙 (F.obj x).X := by
  classical
  simp [liftMap,real_id_is_identity]
theorem liftMap_comp_safe (F : J ⥤ Karoubi C) (h : IdentitySafe J)
    {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    liftMap F (f ≫ g) = liftMap F f ≫ liftMap F g := by
  classical
  by_cases hf : IdentityArrow f
  · obtain ⟨hxy,he⟩ := hf
    subst y
    rw [eqToHom_refl] at he
    subst f
    rw [Category.id_comp,liftMap_identity,Category.id_comp]
  by_cases hg : IdentityArrow g
  · obtain ⟨hyz,he⟩ := hg
    subst z
    rw [eqToHom_refl] at he
    subst g
    rw [Category.comp_id,liftMap_identity,Category.comp_id]
  rw [liftMap_nonidentity F f hf,liftMap_nonidentity F g hg,
    liftMap_nonidentity F _ (h f g hf hg),F.map_comp,Karoubi.comp_f]
noncomputable def liftFunctor (F : J ⥤ Karoubi C) (h : IdentitySafe J) : J ⥤ C where
  obj x := (F.obj x).X
  map f := liftMap F f
  map_id := liftMap_identity F
  map_comp := liftMap_comp_safe F h
theorem liftMap_comm (F : J ⥤ Karoubi C) {x y : J} (f : x ⟶ y) :
    liftMap F f ≫ (F.obj y).p = (F.obj x).p ≫ liftMap F f := by
  classical
  by_cases hf : IdentityArrow f
  · obtain ⟨he,hh⟩ := hf
    subst y
    rw [eqToHom_refl] at hh
    subst f
    rw [liftMap_identity,Category.id_comp,Category.comp_id]
  · rw [liftMap_nonidentity F f hf]
    exact (Karoubi.p_comm (F.map f)).symm
noncomputable def liftIdempotent (F : J ⥤ Karoubi C) (h : IdentitySafe J) :
    liftFunctor F h ⟶ liftFunctor F h where
  app x := (F.obj x).p
  naturality := by
    intro x y f
    exact liftMap_comm F f
theorem liftIdempotent_idem (F : J ⥤ Karoubi C) (h : IdentitySafe J) :
    liftIdempotent F h ≫ liftIdempotent F h = liftIdempotent F h := by
  ext x
  change (F.obj x).p ≫ (F.obj x).p = (F.obj x).p
  exact (F.obj x).idem
noncomputable def liftKaroubi (F : J ⥤ Karoubi C) (h : IdentitySafe J) : Karoubi (J ⥤ C) :=
  ⟨liftFunctor F h,liftIdempotent F h,liftIdempotent_idem F h⟩
theorem compress_liftMap (F : J ⥤ Karoubi C) {x y : J} (f : x ⟶ y) :
    (F.obj x).p ≫ liftMap F f = (F.map f).f := by
  classical
  by_cases hf : IdentityArrow f
  · obtain ⟨he,hh⟩ := hf
    subst y
    rw [eqToHom_refl] at hh
    subst f
    rw [liftMap_identity,Category.comp_id,F.map_id,Karoubi.id_f]
  · rw [liftMap_nonidentity F f hf,Karoubi.p_comp]
theorem strict_lift_compress (F : J ⥤ Karoubi C) (h : IdentitySafe J) :
    (karoubiFunctorCategoryEmbedding J C).obj (liftKaroubi F h) = F := by
  refine CategoryTheory.Functor.ext (F := (karoubiFunctorCategoryEmbedding J C).obj (liftKaroubi F h)) (G := F) (fun x => ?_) ?_
  · rfl
  intro x y f
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  apply Karoubi.hom_ext
  exact compress_liftMap F f
theorem constant_safe_surjective (h : IdentitySafe J) :
    Function.Surjective (karoubiFunctorCategoryEmbedding J C).obj :=
  fun F => ⟨liftKaroubi F h,strict_lift_compress F h⟩
end KaroubiLift
section Unitization
variable (J : Type u) [Category.{v} J]
structure UnitObj where
  val : J
abbrev UnitHom (a b : UnitObj J) := (a.val ⟶ b.val) ⊕ PLift (a = b)
def unitComp {a b c : UnitObj J} : UnitHom J a b → UnitHom J b c → UnitHom J a c
  | Sum.inl f, Sum.inl g => Sum.inl (f ≫ g)
  | Sum.inl f, Sum.inr ⟨h⟩ => by subst c; exact Sum.inl f
  | Sum.inr ⟨h⟩, Sum.inl g => by subst b; exact Sum.inl g
  | Sum.inr ⟨h⟩, Sum.inr ⟨k⟩ => Sum.inr ⟨h.trans k⟩
instance : Category.{v} (UnitObj J) where
  Hom a b := UnitHom J a b
  id a := Sum.inr ⟨rfl⟩
  comp f g := unitComp J f g
  id_comp := by
    rintro a b (f|⟨h⟩)
    · rfl
    · cases h; rfl
  comp_id := by
    rintro a b (f|⟨h⟩)
    · rfl
    · cases h; rfl
  assoc := by
    intro a b c d f g h
    cases f with
    | inl f =>
      cases g with
      | inl g =>
        cases h with
        | inl h => change Sum.inl ((f ≫ g) ≫ h) = Sum.inl (f ≫ g ≫ h); rw [Category.assoc]
        | inr h =>
          cases h with
          | up h => cases h; rfl
      | inr g =>
        cases g with
        | up g =>
          cases g
          cases h with
          | inl h => rfl
          | inr h =>
            cases h with
            | up h => cases h; rfl
    | inr f =>
      cases f with
      | up f =>
        cases f
        cases g with
        | inl g =>
          cases h with
          | inl h => rfl
          | inr h =>
            cases h with
            | up h => cases h; rfl
        | inr g =>
          cases g with
          | up g =>
            cases g
            cases h with
            | inl h => rfl
            | inr h =>
              cases h with
              | up h => cases h; rfl
def oldObj (x : J) : UnitObj J := ⟨x⟩
def oldArrow {x y : J} (f : x ⟶ y) : oldObj J x ⟶ oldObj J y := Sum.inl f
theorem oldArrow_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    oldArrow J f ≫ oldArrow J g = oldArrow J (f ≫ g) := rfl
theorem oldArrow_injective {x y : J} : Function.Injective (oldArrow J (x := x) (y := y)) := by
  intro f g h
  exact Sum.inl.inj h
theorem old_identity_idem (x : J) :
    oldArrow J (𝟙 x) ≫ oldArrow J (𝟙 x) = oldArrow J (𝟙 x) := by
  rw [oldArrow_comp,Category.id_comp]
def oldKarObj (x : J) : Karoubi (UnitObj J) := ⟨oldObj J x,oldArrow J (𝟙 x),old_identity_idem J x⟩
def oldKarMap {x y : J} (f : x ⟶ y) : oldKarObj J x ⟶ oldKarObj J y :=
  ⟨oldArrow J f,by
    change oldArrow J (𝟙 x) ≫ oldArrow J f ≫ oldArrow J (𝟙 y) = oldArrow J f
    rw [oldArrow_comp,oldArrow_comp,Category.comp_id,Category.id_comp]⟩
def oldKarFunctor : J ⥤ Karoubi (UnitObj J) where
  obj := oldKarObj J
  map f := oldKarMap J f
  map_id x := by
    apply Karoubi.hom_ext
    rfl
  map_comp f g := by
    apply Karoubi.hom_ext
    rfl
theorem oldKarMap_inj {x y : J} : Function.Injective (fun f : x ⟶ y => (oldKarFunctor J).map f) := by
  intro f g h
  exact Sum.inl.inj (congrArg Karoubi.Hom.f h)
theorem oldKarMap_surj {x y : J} : Function.Surjective (fun f : x ⟶ y => (oldKarFunctor J).map f) := by
  intro f
  generalize h : f.f = u
  change UnitHom J (oldObj J x) (oldObj J y) at u
  rcases u with a|⟨hxy⟩
  · refine ⟨a,?_⟩
    apply Karoubi.hom_ext
    exact h.symm
  · have hh := Karoubi.p_comp f
    rw [h] at hh
    change unitComp J (Sum.inl (𝟙 x)) (Sum.inr hxy) = Sum.inr hxy at hh
    have hxy' : x = y := congrArg UnitObj.val hxy.down
    subst y
    contradiction
theorem split_in_unitized {a b : UnitObj J} (f : a ⟶ b) (g : b ⟶ a)
    (h : f ≫ g = 𝟙 a) : g ≫ f = 𝟙 b := by
  change UnitHom J a b at f
  change UnitHom J b a at g
  cases f with
  | inl f =>
    cases g with
    | inl g => contradiction
    | inr g =>
      cases g with
      | up g => cases g; contradiction
  | inr f =>
    cases f with
    | up f =>
      cases f
      cases g with
      | inl g => contradiction
      | inr g =>
        cases g with
        | up g => rfl
theorem endo_split_is_external {a : UnitObj J} (f g : a ⟶ a)
    (h : f ≫ g = 𝟙 a) : f = 𝟙 a := by
  change UnitHom J a a at f g
  cases f with
  | inl f =>
    cases g with
    | inl g => contradiction
    | inr g =>
      cases g with
      | up g => have hh : g = rfl := Subsingleton.elim _ _; rw [hh] at h; contradiction
  | inr f =>
    cases f with
    | up f => rfl
end Unitization
section Obstructions
variable {J : Type u} {C : Type u'} [Category.{v} J] [Category.{v'} C]
def compressed (P : Karoubi (J ⥤ C)) : J ⥤ Karoubi C :=
  (karoubiFunctorCategoryEmbedding J C).obj P
theorem compressed_parent_comp (P : Karoubi (J ⥤ C)) {x y : J}
    (f : x ⟶ y) (g : y ⟶ x) (h : P.X.map f ≫ P.X.map g = 𝟙 (P.X.obj x)) :
    (compressed P).map f ≫ (compressed P).map g = 𝟙 ((compressed P).obj x) := by
  apply Karoubi.hom_ext
  change (P.p.app x ≫ P.X.map f) ≫ (P.p.app y ≫ P.X.map g) = P.p.app x
  have hp : P.p.app x ≫ P.p.app x = P.p.app x :=
    congrArg (fun k : P.X ⟶ P.X => k.app x) P.idem
  have hn := P.p.naturality f
  change P.X.map f ≫ P.p.app y = P.p.app x ≫ P.X.map f at hn
  calc
    _ = P.p.app x ≫ (P.p.app x ≫ P.X.map f) ≫ P.X.map g := by
      simp only [Category.assoc, ← Category.assoc (P.X.map f), hn]
    _ = P.p.app x ≫ P.p.app x ≫ (P.X.map f ≫ P.X.map g) := by simp only [Category.assoc]
    _ = P.p.app x := by rw [h,Category.comp_id,hp]
theorem compressed_parent_iso (P : Karoubi (J ⥤ C)) {x y : J}
    (f : x ⟶ y) (g : y ⟶ x)
    (h1 : P.X.map f ≫ P.X.map g = 𝟙 (P.X.obj x))
    (h2 : P.X.map g ≫ P.X.map f = 𝟙 (P.X.obj y)) :
    IsIso ((compressed P).map f) :=
  ⟨⟨(compressed P).map g,compressed_parent_comp P f g h1,compressed_parent_comp P g f h2⟩⟩
theorem compressed_parent_identity (P : Karoubi (J ⥤ C)) {x : J}
    (f : x ⟶ x) (h : P.X.map f = 𝟙 (P.X.obj x)) :
    (compressed P).map f = 𝟙 ((compressed P).obj x) := by
  apply Karoubi.hom_ext
  change P.p.app x ≫ P.X.map f = P.p.app x
  rw [h,Category.comp_id]
theorem oldKar_reflect_iso (J : Type u) [Category.{v} J] {x y : J}
    (f : x ⟶ y) (h : IsIso ((oldKarFunctor J).map f)) : IsIso f := by
  letI := h
  obtain ⟨g,hg⟩ := oldKarMap_surj J (inv ((oldKarFunctor J).map f))
  change (oldKarFunctor J).map g = inv ((oldKarFunctor J).map f) at hg
  have h1 : f ≫ g = 𝟙 x := by
    apply oldKarMap_inj J
    change (oldKarFunctor J).map (f ≫ g) = (oldKarFunctor J).map (𝟙 x)
    rw [CategoryTheory.Functor.map_comp,hg,CategoryTheory.Functor.map_id,IsIso.hom_inv_id]
  have h2 : g ≫ f = 𝟙 y := by
    apply oldKarMap_inj J
    change (oldKarFunctor J).map (g ≫ f) = (oldKarFunctor J).map (𝟙 y)
    rw [CategoryTheory.Functor.map_comp,hg,CategoryTheory.Functor.map_id,IsIso.inv_hom_id]
  exact ⟨⟨g,h1,h2⟩⟩
theorem proper_split_obstructs (J : Type u) [Category.{v} J]
    {x y : J} (f : x ⟶ y) (g : y ⟶ x) (hs : f ≫ g = 𝟙 x) (hn : ¬ IsIso f) :
    ¬ ∃ P : Karoubi (J ⥤ UnitObj J), Nonempty (compressed P ≅ oldKarFunctor J) := by
  rintro ⟨P,⟨e⟩⟩
  have h1 : P.X.map f ≫ P.X.map g = 𝟙 (P.X.obj x) := by
    rw [← CategoryTheory.Functor.map_comp,hs,CategoryTheory.Functor.map_id]
  have h2 := split_in_unitized J _ _ h1
  have hi := (NatIso.isIso_map_iff e f).mp (compressed_parent_iso P f g h1 h2)
  exact hn (oldKar_reflect_iso J f hi)
theorem automorphism_obstructs (J : Type u) [Category.{v} J]
    {x : J} (f g : x ⟶ x) (hs : f ≫ g = 𝟙 x) (hn : f ≠ 𝟙 x) :
    ¬ ∃ P : Karoubi (J ⥤ UnitObj J), Nonempty (compressed P ≅ oldKarFunctor J) := by
  rintro ⟨P,⟨e⟩⟩
  have h1 : P.X.map f ≫ P.X.map g = 𝟙 (P.X.obj x) := by
    rw [← CategoryTheory.Functor.map_comp,hs,CategoryTheory.Functor.map_id]
  have he := endo_split_is_external J _ _ h1
  have hm := compressed_parent_identity P f he
  have hnat := e.hom.naturality f
  rw [hm,Category.id_comp] at hnat
  have hoff : (oldKarFunctor J).map f = 𝟙 ((oldKarFunctor J).obj x) := by
    apply (cancel_mono (inv (e.hom.app x))).mp
    have he' := congrArg (fun t => inv (e.hom.app x) ≫ t) hnat
    simpa [Category.assoc] using he'.symm
  apply hn
  apply oldKarMap_inj J
  change (oldKarFunctor J).map f = (oldKarFunctor J).map (𝟙 x)
  rw [CategoryTheory.Functor.map_id,hoff]
end Obstructions
end ComparisonDescent
