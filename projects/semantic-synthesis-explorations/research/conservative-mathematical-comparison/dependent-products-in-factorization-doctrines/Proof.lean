import Mathlib
namespace HigherDependentDoctrine

section NativeContexts
variable {AX AY BZ BY M : Type*} (F : AX → AY) (G : BZ → BY)
variable (L : AX → BY → M) (R : AY → BZ → M)
variable (K : AY → BY → M) (m : M)

abbrev LeftRec := {p : AX × BY // L p.1 p.2 = m}
abbrev RightRec := {p : AY × BZ // R p.1 p.2 = m}
abbrev LongRec := {p : AX × BZ // K (F p.1) (G p.2) = m}
abbrev MidRec := {p : AY × BY // K p.1 p.2 = m}

def leftRestriction (hL : ∀ a b, L a b=K (F a) b)
    (x : LeftRec L m) : MidRec K m :=
  ⟨(F x.1.1,x.1.2),(hL _ _).symm.trans x.2⟩

def rightRestriction (hR : ∀ a b, R a b=K a (G b))
    (x : RightRec R m) : MidRec K m :=
  ⟨(x.1.1,G x.1.2),(hR _ _).symm.trans x.2⟩

abbrev Matched (hL : ∀ a b, L a b=K (F a) b)
      (hR : ∀ a b, R a b=K a (G b)) :=
  {q : LeftRec L m × RightRec R m //
    leftRestriction F L K m hL q.1 = rightRestriction G R K m hR q.2}

def seamForward (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b)) (x : LongRec F G K m) :
    Matched F G L R K m hL hR :=
  ⟨(⟨(x.1.1,G x.1.2),(hL _ _).trans x.2⟩,
    ⟨(F x.1.1,x.1.2),(hR _ _).trans x.2⟩),Subtype.ext rfl⟩

theorem actual_middle_coordinates (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b))
    (q : Matched F G L R K m hL hR) :
    F q.1.1.1.1 = q.1.2.1.1 ∧ q.1.1.1.2 = G q.1.2.1.2 :=
  ⟨congrArg (fun t : MidRec K m => t.1.1) q.2,
   congrArg (fun t : MidRec K m => t.1.2) q.2⟩

def seamBackward (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b))
    (q : Matched F G L R K m hL hR) : LongRec F G K m := by
  have h := actual_middle_coordinates F G L R K m hL hR q
  refine ⟨(q.1.1.1.1,q.1.2.1.2),?_⟩
  rw [← h.2,← hL]
  exact q.1.1.2

theorem native_seam_left_inverse (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b)) (x : LongRec F G K m) :
    seamBackward F G L R K m hL hR (seamForward F G L R K m hL hR x)=x :=
  Subtype.ext (by cases x with | mk v hv => cases v; rfl)

theorem native_seam_right_inverse (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b)) (x : Matched F G L R K m hL hR) :
    seamForward F G L R K m hL hR (seamBackward F G L R K m hL hR x)=x := by
  have hs := actual_middle_coordinates F G L R K m hL hR x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext rfl hs.2.symm
  · apply Subtype.ext
    exact Prod.ext hs.1 rfl

theorem native_seam_bij (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b)) :
    Function.Bijective (seamForward F G L R K m hL hR) :=
  ⟨Function.LeftInverse.injective (native_seam_left_inverse F G L R K m hL hR),
    Function.RightInverse.surjective (native_seam_right_inverse F G L R K m hL hR)⟩

theorem original_outer_contexts (hL : ∀ a b, L a b=K (F a) b)
    (hR : ∀ a b, R a b=K a (G b)) (q : Matched F G L R K m hL hR) :
    (seamBackward F G L R K m hL hR q).1 =
      (q.1.1.1.1,q.1.2.1.2) := rfl

theorem native_endpoint_inj :
    Function.Injective (fun x : LongRec F G K m =>
      ((x.1.1,G x.1.2),(F x.1.1,x.1.2))) := by
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h)
    (congrArg (fun p => p.2.2) h))

end NativeContexts

section ConvexGrade
variable {P : Type*} [PartialOrder P]

def Convex (U : Set P) : Prop :=
  ∀ a b c : P, a∈U → c∈U → a≤b → b≤c → b∈U

theorem singleton_convex (x : P) : Convex ({x} : Set P) := by
  intro a b c ha hc hab hbc
  simp only [Set.mem_singleton_iff] at ha hc ⊢
  subst a c
  exact le_antisymm hbc hab

theorem all_convex_iff_no_three :
    (∀ U : Set P, Convex U) ↔ ¬ ∃ x y z : P, x<y ∧ y<z := by
  constructor
  · intro h
    rintro ⟨x,y,z,hxy,hyz⟩
    have hc := h ({x,z} : Set P) x y z (by simp) (by simp) hxy.le hyz.le
    rcases hc with e|e
    · exact hxy.ne' e
    · have e' : y=z := e
      exact hyz.ne e'
  · intro h U a b c ha hc hab hbc
    by_cases h₁ : a=b
    · exact h₁ ▸ ha
    · by_cases h₂ : b=c
      · exact h₂.symm ▸ hc
      · exact False.elim (h ⟨a,b,c,lt_of_le_of_ne hab h₁,lt_of_le_of_ne hbc h₂⟩)

def Allowed (B E Q X : Set P) : Prop := Convex X ∧ X ⊆ B ∧ X ∩ E ⊆ Q

def Complement (B E Q : Set P) := B \ (E\Q)

theorem allowed_subset_complement {B E Q X : Set P} (h : Allowed B E Q X) :
    X ⊆ Complement B E Q := by
  intro x hx
  exact ⟨h.2.1 hx,fun hN=>hN.2 (h.2.2 ⟨hx,hN.1⟩)⟩

theorem allowed_iff_subset_complement (B E Q X : Set P) :
    Allowed B E Q X ↔ Convex X ∧ X ⊆ Complement B E Q := by
  constructor
  · intro h
    exact ⟨h.1,allowed_subset_complement h⟩
  · rintro ⟨hc,hs⟩
    refine ⟨hc,fun _ hx=>(hs hx).1,?_⟩
    intro x hx
    by_contra hn
    exact (hs hx.1).2 ⟨hx.2,hn⟩

theorem allowed_singleton {B E Q : Set P} {x : P} (hx : x ∈ Complement B E Q) :
    Allowed B E Q {x} :=
  (allowed_iff_subset_complement B E Q {x}).2
    ⟨singleton_convex x,by intro z hz; simp only [Set.mem_singleton_iff] at hz; subst z; exact hx⟩

theorem all_allowed_cover (B E Q : Set P) (x : P) :
    x∈Complement B E Q ↔ ∃ X, Allowed B E Q X ∧ x∈X := by
  constructor
  · intro h
    exact ⟨{x},allowed_singleton h,by simp⟩
  · rintro ⟨X,h,hx⟩
    exact allowed_subset_complement h hx

def Greatest (B E Q R : Set P) : Prop :=
  Allowed B E Q R ∧ ∀ X, Allowed B E Q X → X ⊆ R

theorem greatest_eq_complement {B E Q R : Set P} (h : Greatest B E Q R) :
    R=Complement B E Q := by
  apply Set.Subset.antisymm (allowed_subset_complement h.1)
  intro x hx
  exact h.2 {x} (allowed_singleton hx) (by simp)

theorem complement_greatest (B E Q : Set P) (h : Convex (Complement B E Q)) :
    Greatest B E Q (Complement B E Q) :=
  ⟨(allowed_iff_subset_complement _ _ _ _).2 ⟨h,fun _ hx=>hx⟩,
    fun _ hX=>allowed_subset_complement hX⟩

theorem greatest_exists_iff (B E Q : Set P) :
    (∃ R, Greatest B E Q R) ↔ Convex (Complement B E Q) := by
  constructor
  · rintro ⟨R,h⟩
    rw [← greatest_eq_complement h]
    exact h.1.1
  · intro h
    exact ⟨_,complement_greatest _ _ _ h⟩

theorem no_representative_on_forbidden_middle {B E Q : Set P}
    (a b c : P) (ha : a∈Complement B E Q) (hc : c∈Complement B E Q)
    (hb : b∈E\Q) (hab : a≤b) (hbc : b≤c) : ¬ ∃ R, Greatest B E Q R := by
  intro h
  have h' := (greatest_exists_iff B E Q).1 h a b c ha hc hab hbc
  exact h'.2 hb

theorem middle_chain_obstruction (a b c : P) (hab : a<b) (hbc : b<c) :
    ¬ ∃ R, Greatest Set.univ {b} ∅ R := by
  apply no_representative_on_forbidden_middle a b c
  · exact ⟨Set.mem_univ _,by simp [hab.ne]⟩
  · exact ⟨Set.mem_univ _,by simp [hbc.ne']⟩
  · simp
  · exact hab.le
  · exact hbc.le

theorem universal_greatest_iff_no_three :
    (∀ B E Q : Set P, Convex B → Convex E → Convex Q →
      Q ⊆ E → E ⊆ B → ∃ R, Greatest B E Q R) ↔
       ¬ ∃ a b c : P, a<b ∧ b<c := by
  constructor
  · intro h
    rintro ⟨a,b,c,hab,hbc⟩
    exact middle_chain_obstruction a b c hab hbc
      (h Set.univ {b} ∅ (by intro a b c ha hc hab hbc; trivial)
       (singleton_convex b) (by intro a b c ha; exact ha.elim)
       (by simp) (by simp))
  · intro h B E Q hB hE hQ hQE hEB
    exact (greatest_exists_iff B E Q).2 ((all_convex_iff_no_three).2 h _)

end ConvexGrade


section Interval
variable {P : Type*} [PartialOrder P]

def Between (x z t : P) : Prop := x≤t ∧ t≤z

def LinearIntervals : Prop :=
  ∀ x z a b : P, Between x z a → Between x z b → a≤b ∨ b≤a

def Subinterval (x z a b : P) : Prop := x≤a ∧ a≤b ∧ b≤z

def CutCover (x y z a b : P) : Prop :=
  Subinterval x y a b ∨ Subinterval y z a b

theorem singleton_in_interval (x z a : P) :
    Subinterval x z a a ↔ Between x z a :=
  ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,le_rfl,h.2⟩⟩

theorem left_contained (x y z a b : P) (h : y≤z)
    (h' : Subinterval x y a b) : Subinterval x z a b :=
  ⟨h'.1,h'.2.1,h'.2.2.trans h⟩

theorem right_contained (x y z a b : P) (h : x≤y)
    (h' : Subinterval y z a b) : Subinterval x z a b :=
  ⟨h.trans h'.1,h'.2.1,h'.2.2⟩

theorem cut_cover_subinterval (x y z a b : P) (hxy : x≤y) (hyz : y≤z)
    (hc : CutCover x y z a b) : Subinterval x z a b :=
  hc.elim (left_contained x y z a b hyz) (right_contained x y z a b hxy)

theorem cut_overlap_only_mid (x y z a b : P) :
    Subinterval x y a b → Subinterval y z a b → a=y ∧ b=y := by
  intro hl hr
  exact ⟨le_antisymm (hl.2.1.trans hl.2.2) hr.1,
    le_antisymm hl.2.2 (hr.1.trans hl.2.1)⟩

theorem cut_left_pull (x y z a b r s : P)
    (ht : Subinterval x y a b) (hs : Subinterval a b r s) :
    CutCover x y z r s :=
  Or.inl ⟨ht.1.trans hs.1,hs.2.1,hs.2.2.trans ht.2.2⟩

theorem cut_right_pull (x y z a b r s : P)
    (ht : Subinterval y z a b) (hs : Subinterval a b r s) :
    CutCover x y z r s :=
  Or.inr ⟨ht.1.trans hs.1,hs.2.1,hs.2.2.trans ht.2.2⟩

theorem cut_cross_pull (x y z a b r s : P) (ht : Subinterval x z a b)
    (_hc : Between a b y) (hs : Subinterval a b r s) :
    CutCover x y z r s ↔ CutCover a y b r s := by
  constructor
  · rintro (hl|hr)
    · exact Or.inl ⟨hs.1,hs.2.1,hl.2.2⟩
    · exact Or.inr ⟨hr.1,hs.2.1,hs.2.2⟩
  · rintro (hl|hr)
    · exact Or.inl ⟨ht.1.trans hl.1,hl.2.1,hl.2.2⟩
    · exact Or.inr ⟨hr.1,hr.2.1,hr.2.2.trans ht.2.2⟩

theorem linear_cut_cases (H : LinearIntervals (P:=P)) (x y z a b : P)
    (hxy : x≤y) (hyz : y≤z) (ht : Subinterval x z a b) :
    Subinterval x y a b ∨ Subinterval y z a b ∨ Between a b y := by
  have hm : Between x z y := ⟨hxy,hyz⟩
  have ha : Between x z a := ⟨ht.1,ht.2.1.trans ht.2.2⟩
  have hb : Between x z b := ⟨ht.1.trans ht.2.1,ht.2.2⟩
  rcases H x z b y hb hm with hb'|hb'
  · exact Or.inl ⟨ht.1,ht.2.1,hb'⟩
  · rcases H x z a y ha hm with ha'|ha'
    · exact Or.inr (Or.inr ⟨ha',hb'⟩)
    · exact Or.inr (Or.inl ⟨ha',ht.2.1,ht.2.2⟩)

theorem incomparable_singleton_missing (x y z b : P)
    (h₁ : ¬ b≤y) (h₂ : ¬ y≤b) : ¬ CutCover x y z b b := by
  rintro (hl|hr)
  · exact h₁ hl.2.2
  · exact h₂ hr.1

theorem no_three_short_interval (H : ¬ ∃ a b c : P, a<b ∧ b<c)
    (a b c : P) (hab : a≤b) (hbc : b≤c) : a=b ∨ b=c := by
  by_contra h
  push_neg at h
  exact H ⟨a,b,c,lt_of_le_of_ne hab h.1,lt_of_le_of_ne hbc h.2⟩

theorem no_three_subintervals (H : ¬ ∃ a b c : P, a<b ∧ b<c)
    (x z a b : P) (ht : Subinterval x z a b) :
    (a=x ∧ b=x) ∨ (a=z ∧ b=z) ∨ (a=x ∧ b=z) := by
  rcases no_three_short_interval H x a z ht.1 (ht.2.1.trans ht.2.2) with ha|ha
  · rcases no_three_short_interval H x b z (ht.1.trans ht.2.1) ht.2.2 with hb|hb
    · exact Or.inl ⟨ha.symm,hb.symm⟩
    · exact Or.inr (Or.inr ⟨ha.symm,hb⟩)
  · have hb := le_antisymm ht.2.2 (ha.symm ▸ ht.2.1)
    exact Or.inr (Or.inl ⟨ha,hb⟩)

theorem no_three_linear (H : ¬ ∃ a b c : P, a<b ∧ b<c) :
    LinearIntervals (P:=P) := by
  intro x z a b ha hb
  rcases no_three_short_interval H x a z ha.1 ha.2 with ha'|ha'
  · exact Or.inl (ha' ▸ hb.1)
  · exact Or.inr (ha' ▸ hb.2)

def AvoidFactors (x z : P) (E Q : Set P) : Prop :=
  ∀ a b, Subinterval x z a b → a∈E → b∈E → a∈Q ∧ b∈Q

theorem avoid_iff_no_forbidden (x z : P) (E Q : Set P) :
    AvoidFactors x z E Q ↔ ∀ w, Between x z w → w∈E → w∈Q := by
  constructor
  · intro h w hw he
    exact (h w w ⟨hw.1,le_rfl,hw.2⟩ he he).1
  · intro h a b hab ha hb
    exact ⟨h a ⟨hab.1, hab.2.1.trans hab.2.2⟩ ha,
      h b ⟨hab.1.trans hab.2.1,hab.2.2⟩ hb⟩

theorem avoid_identity_iff (x : P) (E Q : Set P) :
    AvoidFactors x x E Q ↔ (x∈E → x∈Q) := by
  rw [avoid_iff_no_forbidden]
  constructor
  · intro h hx
    exact h x ⟨le_rfl,le_rfl⟩ hx
  · intro h w hw he
    have e : w=x := le_antisymm hw.2 hw.1
    subst w
    exact h he

theorem avoid_convex_allowed (U E Q : Set P)
    (hc : Convex (U \ (E\Q))) {x z : P}
    (hx : x∈U\(E\Q)) (hz : z∈U\(E\Q)) :
    AvoidFactors x z E Q := by
  apply (avoid_iff_no_forbidden x z E Q).2
  intro b hb he
  by_contra hn
  exact (hc x b z hx hz hb.1 hb.2).2 ⟨he,hn⟩

end Interval

section EndpointObstruction
variable {L R X Z : Type*}
theorem endpoint_fixed_inj_subsingleton (f : R → X×Z) (hf : Function.Injective f)
    (a : L → R) (e : R → L) (hr : ∀ l, e (a l)=l)
    (x : X) (z : Z) (hc : ∀ l, f (a l)=(x,z)) : Subsingleton L := by
  refine ⟨fun l l' => ?_⟩
  have h := hf ((hc l).trans (hc l').symm)
  exact (hr l).symm.trans ((congrArg e h).trans (hr l'))

theorem no_retention_fixed_endpoint (f : R → X×Z) (hf : Function.Injective f)
    (a : L → R) (e : R → L) (hr : ∀ l, e (a l)=l)
    (x : X) (z : Z) (hc : ∀ l, f (a l)=(x,z)) (h : ∃ a b : L, a≠b) : False := by
  obtain ⟨u,v,hne⟩ := h
  apply hne
  exact (endpoint_fixed_inj_subsingleton f hf a e hr x z hc).elim u v

theorem fixed_endpoint_retract_fibre (f : R → X×Z) (a : L → R) (e : R → L)
    (hr : ∀ l, e (a l)=l) (x : X) (z : Z)
    (hc : ∀ l, f (a l)=(x,z)) :
    ∃ i : L → {r : R // f r=(x,z)}, ∃ j : {r : R // f r=(x,z)} → L,
      ∀ l, j (i l)=l :=
  ⟨fun l => ⟨a l,hc l⟩,fun r=>e r.1,hr⟩

theorem section_space_subsingleton {U : Type*} {F : U→Type*}
    (h : ∀ u, Subsingleton (F u)) : Subsingleton ((u : U) → F u) := by
  exact ⟨fun f g=>funext fun u=>(h u).elim (f u) (g u)⟩

theorem section_injection {U : Type*} {F G : U→Type*} (m : ∀ u, F u → G u)
    (h : ∀ u, Function.Injective (m u)) :
    Function.Injective (fun (f : (u : U)→F u) u => m u (f u)) := by
  intro f g eq
  funext u
  exact h u (congrFun eq u)

end EndpointObstruction


section FactorRecords
variable {A F : Type*}
variable (R : F → F → Prop) (q : F→A)

def FactorSetoid : Setoid F where
  r:=Relation.EqvGen R
  iseqv:=⟨fun x=>Relation.EqvGen.refl x,fun h=>Relation.EqvGen.symm _ _ h,
    fun h h'=>Relation.EqvGen.trans _ _ _ h h'⟩

theorem connected_preserves (hc : ∀ x y, R x y → q x=q y)
    {x y : F} (h : Relation.EqvGen R x y) : q x=q y := by
  induction h with
  | rel x y h => exact hc x y h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂

def factorQuot (hc : ∀ x y, R x y → q x=q y) :
    Quotient (FactorSetoid R) → A :=
  Quotient.lift q (fun _ _ h=>connected_preserves R q hc h)

theorem factorQuot_mk (hc : ∀ x y, R x y → q x=q y) (x : F) :
    factorQuot R q hc (Quotient.mk _ x)=q x := rfl

theorem factor_surj_iff (hc : ∀ x y, R x y → q x=q y) :
    Function.Surjective (factorQuot R q hc) ↔ Function.Surjective q := by
  constructor
  · intro h a
    obtain ⟨x,hx⟩ := h a
    induction x using Quotient.inductionOn with
    | _ x => exact ⟨x,hx⟩
  · intro h a
    obtain ⟨x,hx⟩ := h a
    exact ⟨Quotient.mk _ x,hx⟩

theorem factor_inj_iff (hc : ∀ x y, R x y → q x=q y) :
    Function.Injective (factorQuot R q hc) ↔
      ∀ x y, q x=q y → Relation.EqvGen R x y := by
  constructor
  · intro h x y he
    apply Quotient.exact (s:=FactorSetoid R)
    exact h he
  · intro h p q'
    induction p using Quotient.inductionOn
    induction q' using Quotient.inductionOn
    intro he
    exact Quotient.sound (h _ _ he)

theorem factor_bij_iff (hc : ∀ x y, R x y → q x=q y) :
    Function.Bijective (factorQuot R q hc) ↔
      (∀ a, ∃ x, q x=a) ∧ ∀ x y, q x=q y → Relation.EqvGen R x y := by
  rw [Function.Bijective,factor_inj_iff R q hc,factor_surj_iff R q hc]
  exact and_comm

theorem factor_nonexistence_obstruction (hc : ∀ x y, R x y → q x=q y)
    (a : A) (h : ¬ ∃ x, q x=a) :
    ¬ Function.Surjective (factorQuot R q hc) := by
  intro H
  exact h ((factor_surj_iff R q hc).1 H a)

theorem factor_disconnected_obstruction (hc : ∀ x y, R x y → q x=q y)
    (x y : F) (h : q x=q y) (hn : ¬ Relation.EqvGen R x y) :
    ¬ Function.Injective (factorQuot R q hc) := by
  intro H
  exact hn ((factor_inj_iff R q hc).1 H x y h)

def FactorRetraction (α : F→A) (β : A→F) : Prop :=
  ∀ a, α (β a)=a

theorem actual_id_factors_iff_split (α : F→A) :
    (∃ β : A→F, FactorRetraction α β) ↔ Function.Surjective α := by
  constructor
  · rintro ⟨β,hβ⟩ a
    exact ⟨β a,hβ a⟩
  · intro h
    classical
    exact ⟨fun a=>Classical.choose (h a),fun a=>Classical.choose_spec (h a)⟩

end FactorRecords

section RetractWitness
variable {X Y U V : Type*}
theorem retract_arrow_equiv_injection (i : X→U) (r : U→X)
    (j : Y→V) (_s : V→Y) (f : X→Y) (g : U→V)
    (hi : ∀ x, r (i x)=x) (hfi : ∀ x, g (i x)=j (f x))
    (hg : Function.Injective g) : Function.Injective f := by
  intro x x' he
  have h : g (i x)=g (i x') := by rw [hfi,hfi,he]
  exact (hi x).symm.trans ((congrArg r (hg h)).trans (hi x'))

theorem retract_arrow_equiv_surjection (_i : X→U) (r : U→X)
    (j : Y→V) (s : V→Y) (f : X→Y) (g : U→V)
    (hj : ∀ y, s (j y)=y) (hfs : ∀ u, f (r u)=s (g u))
    (hg : Function.Surjective g) : Function.Surjective f := by
  intro y
  obtain ⟨u,hu⟩ := hg (j y)
  exact ⟨r u,by rw [hfs,hu,hj]⟩

theorem retract_arrow_equiv_bij (i : X→U) (r : U→X) (j : Y→V) (s : V→Y)
    (f : X→Y) (g : U→V) (hi : ∀ x, r (i x)=x) (hj : ∀ y, s (j y)=y)
    (hfi : ∀ x, g (i x)=j (f x)) (hfs : ∀ u, f (r u)=s (g u))
    (hg : Function.Bijective g) : Function.Bijective f :=
  ⟨retract_arrow_equiv_injection i r j s f g hi hfi hg.1,
    retract_arrow_equiv_surjection i r j s f g hj hfs hg.2⟩

theorem actual_marks_injective_of_iso (f : X→Y) (hf : Function.Bijective f)
    (m : U→X) (hm : Function.Injective m) : Function.Injective (f ∘ m) :=
  hf.1.comp hm

theorem actual_mark_return_unique (f : X→Y) (hf : Function.Bijective f)
    (y : Y) : ∃! x, f x=y := by
  obtain ⟨x,hx⟩ := hf.2 y
  exact ⟨x,hx,fun z hz=>hf.1 (hz.trans hx.symm)⟩

theorem actual_mark_composed (f : X→Y) (g : Y→U)
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (g ∘ f) := hg.comp hf

def labelled_section_restriction {I : Type*} {A B : I→Type*}
    (e : ∀ i, A i ≃ B i) : (∀ i,A i) ≃ (∀ i,B i) where
  toFun x i:=e i (x i)
  invFun x i:=(e i).symm (x i)
  left_inv _x:=funext fun i=>(e i).symm_apply_apply _
  right_inv _x:=funext fun i=>(e i).apply_symm_apply _

end RetractWitness

section ProbeTests
variable {A B Q : Type*} (f : A→B)

def precomp (h : B→Q) : A→Q := h ∘ f

theorem precomp_inj_of_surj (hf : Function.Surjective f) :
    Function.Injective (precomp (Q:=Q) f) := by
  intro g h e
  funext b
  obtain ⟨a,rfl⟩ := hf b
  exact congrFun e a

theorem precomp_surj_of_inj [Nonempty Q] (hf : Function.Injective f) :
    Function.Surjective (precomp (Q:=Q) f) := by
  classical
  intro g
  let h : B→Q := fun b=>if hb : ∃ a, f a=b then g (Classical.choose hb) else Classical.choice inferInstance
  refine ⟨h,?_⟩
  funext a
  change h (f a)=g a
  dsimp [h]
  have ha : ∃ x, f x=f a := ⟨a,rfl⟩
  simp only [dif_pos ha]
  exact congrArg g (hf (Classical.choose_spec ha))

theorem bij_precomp (hf : Function.Bijective f) :
    Function.Bijective (precomp (Q:=Q) f) := by
  classical
  have H : ∀ b, ∃ a, f a=b := hf.2
  refine ⟨precomp_inj_of_surj f hf.2,?_⟩
  intro g
  let h : B→Q := fun b=>g (Classical.choose (H b))
  exact ⟨h,funext fun a=>congrArg g (hf.1 (Classical.choose_spec (H (f a))))⟩

end ProbeTests
end HigherDependentDoctrine
