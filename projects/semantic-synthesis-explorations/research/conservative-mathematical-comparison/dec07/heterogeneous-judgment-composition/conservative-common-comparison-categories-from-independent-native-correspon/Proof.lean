import Mathlib
set_option autoImplicit false
namespace NativeCollage

section Rewrite
variable {X : Type*} (R : X → X → Prop) (len : X → ℕ)

inductive Reach : X → X → Prop
  | refl (x : X) : Reach x x
  | snoc {x y z : X} : Reach x y → R y z → Reach x z

theorem reach_step {x y : X} (h : R x y) : Reach R x y :=
  Reach.snoc (Reach.refl _) h
theorem reach_trans {x y z : X} (h : Reach R x y) (k : Reach R y z) : Reach R x z := by
  induction k with
  | refl => exact h
  | snoc _ hstep ih => exact Reach.snoc ih hstep

theorem reach_head {x y : X} (h : Reach R x y) :
    x = y ∨ ∃ z, R x z ∧ Reach R z y := by
  induction h with
  | refl => exact Or.inl rfl
  | snoc h hx ih =>
    rcases ih with he | ⟨z,hxz,hzy⟩
    · exact Or.inr ⟨_,he.symm ▸ hx,Reach.refl _⟩
    · exact Or.inr ⟨z,hxz,Reach.snoc hzy hx⟩

def Normal (x : X) : Prop := ∀ y, ¬ R x y
def Joinable (x y : X) : Prop := ∃ z, Reach R x z ∧ Reach R y z
def Confluent : Prop := ∀ x y z, Reach R x y → Reach R x z → Joinable R y z
def LocalConfluent : Prop := ∀ x y z, R x y → R x z → Joinable R y z

theorem normal_reach_eq {x y : X} (hn : Normal R x) (h : Reach R x y) : x = y := by
  rcases reach_head R h with hxy | ⟨z,hz,_⟩
  · exact hxy
  · exact (hn z hz).elim

theorem joined_normals_equal {x y : X} (hx : Normal R x) (hy : Normal R y)
    (h : Joinable R x y) : x=y := by
  obtain ⟨z,h1,h2⟩ := h
  exact (normal_reach_eq R hx h1).trans (normal_reach_eq R hy h2).symm

variable (decreases : ∀ {x y : X}, R x y → len y < len x)

include decreases in
theorem reach_length {x y : X} (h : Reach R x y) : len y ≤ len x := by
  induction h with
  | refl => exact le_rfl
  | snoc _ hh ih => exact (Nat.le_of_lt (decreases hh)).trans ih

include decreases in
theorem step_then_reach_length {x y z : X} (h : R x y) (k : Reach R y z) :
    len z < len x := (reach_length R len decreases k).trans_lt (decreases h)

include decreases in
theorem has_normal (x : X) : ∃ y, Reach R x y ∧ Normal R y := by
  classical
  induction hlen : len x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hh : Normal R x
    · exact ⟨x,Reach.refl _,hh⟩
    · have he : ∃ y, R x y := by
        simpa [Normal] using hh
      obtain ⟨y,hy⟩ := he
      obtain ⟨z,hr,hn⟩ := ih (len y) (hlen ▸ decreases hy) y rfl
      exact ⟨z,reach_trans R (reach_step R hy) hr,hn⟩

theorem confluence_implies_local (h : Confluent R) : LocalConfluent R :=
  fun x y z hy hz => h x y z (reach_step R hy) (reach_step R hz)

include decreases in
theorem local_implies_confluent (hlocal : LocalConfluent R) : Confluent R := by
  intro x
  induction hlen : len x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    intro y z hxy hxz
    rcases reach_head R hxy with hxy | ⟨a,hxa,hay⟩
    · subst y
      exact ⟨z,hxz,Reach.refl _⟩
    rcases reach_head R hxz with hxz | ⟨b,hxb,hbz⟩
    · subst z
      exact ⟨y,Reach.refl _,hxy⟩
    obtain ⟨c,hac,hbc⟩ := hlocal x a b hxa hxb
    have hla : len a < n := hlen ▸ decreases hxa
    have hlb : len b < n := hlen ▸ decreases hxb
    have hlc : len c < n := (reach_length R len decreases hac).trans_lt hla
    obtain ⟨d,hyd,hcd⟩ := ih (len a) hla a rfl y c hay hac
    obtain ⟨e,hze,hce⟩ := ih (len b) hlb b rfl z c hbz hbc
    obtain ⟨f,hdf,hef⟩ := ih (len c) hlc c rfl d e hcd hce
    exact ⟨f,reach_trans R hyd hdf,reach_trans R hze hef⟩

include decreases in
theorem local_iff_confluent : LocalConfluent R ↔ Confluent R :=
  ⟨local_implies_confluent R len decreases,confluence_implies_local R⟩

theorem confluent_unique_normal (h : Confluent R) {x y z : X}
    (hy : Reach R x y) (hz : Reach R x z) (hny : Normal R y) (hnz : Normal R z) :
    y=z := joined_normals_equal R hny hnz (h x y z hy hz)

inductive Eqv : X → X → Prop
  | step {x y : X} : R x y → Eqv x y
  | refl (x : X) : Eqv x x
  | symm {x y : X} : Eqv x y → Eqv y x
  | trans {x y z : X} : Eqv x y → Eqv y z → Eqv x z

def reductionSetoid : Setoid X :=
  ⟨Eqv R,⟨Eqv.refl,Eqv.symm,Eqv.trans⟩⟩

theorem reach_eqv {x y : X} (h : Reach R x y) : Eqv R x y := by
  induction h with
  | refl => exact Eqv.refl _
  | snoc _ hxy ih => exact Eqv.trans ih (Eqv.step hxy)

theorem common_reduct_eqv {x y : X} (h : Joinable R x y) : Eqv R x y := by
  obtain ⟨z,hxz,hyz⟩ := h
  exact Eqv.trans (reach_eqv R hxz) (Eqv.symm (reach_eqv R hyz))

theorem joinable_symm {x y : X} (h : Joinable R x y) : Joinable R y x := by
  obtain ⟨z,h1,h2⟩ := h
  exact ⟨z,h2,h1⟩
theorem joinable_trans (hc : Confluent R) {x y z : X}
    (h1 : Joinable R x y) (h2 : Joinable R y z) : Joinable R x z := by
  obtain ⟨u,hxu,hyu⟩ := h1
  obtain ⟨v,hyv,hzv⟩ := h2
  obtain ⟨w,huv,hvv⟩ := hc y u v hyu hyv
  exact ⟨w,reach_trans R hxu huv,reach_trans R hzv hvv⟩

theorem eqv_joinable (hc : Confluent R) {x y : X} (h : Eqv R x y) :
    Joinable R x y := by
  induction h with
  | step h => exact ⟨_,reach_step R h,Reach.refl _⟩
  | refl x => exact ⟨x,Reach.refl _,Reach.refl _⟩
  | symm _ ih => exact joinable_symm R ih
  | trans _ _ ih1 ih2 => exact joinable_trans R hc ih1 ih2

theorem normal_eqv_equal (hc : Confluent R) {x y : X} (hx : Normal R x)
    (hy : Normal R y) (he : Eqv R x y) : x=y :=
  joined_normals_equal R hx hy (eqv_joinable R hc he)

theorem quotient_eq_iff (x y : X) :
    Quotient.mk (reductionSetoid R) x = Quotient.mk (reductionSetoid R) y ↔ Eqv R x y :=
  ⟨fun h => @Quotient.exact X (reductionSetoid R) _ _ h,
   fun h => @Quotient.sound X (reductionSetoid R) _ _ h⟩



theorem eval_respects_eqv {Y : Type*} (f : X → Y)
    (hf : ∀ x y, R x y → f x = f y) {x y : X} (h : Eqv R x y) :
    f x = f y := by
  induction h with
  | step h => exact hf _ _ h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

include decreases in
theorem confluent_iff_normal_conservative :
    Confluent R ↔ Function.Injective
       (fun x : {x : X // Normal R x} => Quotient.mk (reductionSetoid R) x.1) := by
  constructor
  · intro h x y he
    apply Subtype.ext
    exact normal_eqv_equal R h x.2 y.2 ((quotient_eq_iff R _ _).mp he)
  · intro h x y z hxy hxz
    obtain ⟨a,hya,ha⟩ := has_normal R len decreases y
    obtain ⟨b,hzb,hb⟩ := has_normal R len decreases z
    have he : Eqv R a b := Eqv.trans
      (Eqv.symm (reach_eqv R (reach_trans R hxy hya)))
      (reach_eqv R (reach_trans R hxz hzb))
    have hab : (⟨a,ha⟩ : {x : X // Normal R x}) = ⟨b,hb⟩ :=
      h ((quotient_eq_iff R _ _).mpr he)
    have hab' : a=b := congrArg Subtype.val hab
    subst b
    exact ⟨a,hya,hzb⟩

include decreases in
theorem normal_quotient_surj :
    Function.Surjective
      (fun x : {x : X // Normal R x} => Quotient.mk (reductionSetoid R) x.1) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨y,hxy,hy⟩ := has_normal R len decreases x
  exact ⟨⟨y,hy⟩,(quotient_eq_iff R _ _).mpr (Eqv.symm (reach_eqv R hxy))⟩

include decreases in
theorem normal_forms_exact_iff :
    Confluent R ↔ Function.Bijective
      (fun x : {x : X // Normal R x} => Quotient.mk (reductionSetoid R) x.1) :=
  ⟨fun h => ⟨(confluent_iff_normal_conservative R len decreases).mp h,
      normal_quotient_surj R len decreases⟩,
    fun h => (confluent_iff_normal_conservative R len decreases).mpr h.1⟩

section Contexts
def Contextual (f : X → X) : Prop := ∀ ⦃x y⦄, R x y → R (f x) (f y)

theorem reach_context (f : X → X) (hf : Contextual R f)
    {x y : X} (h : Reach R x y) : Reach R (f x) (f y) := by
  induction h with
  | refl => exact Reach.refl _
  | snoc _ hh ih => exact Reach.snoc ih (hf hh)

theorem join_context (f : X → X) (hf : Contextual R f)
    {x y : X} (h : Joinable R x y) : Joinable R (f x) (f y) := by
  obtain ⟨z,h1,h2⟩ := h
  exact ⟨f z,reach_context R f hf h1,reach_context R f hf h2⟩

theorem critical_peak_sufficient (Critical : X → X → Prop)
    (overlap : ∀ a b, Critical a b → Joinable R a b)
    (classify : ∀ x y z, R x y → R x z →
      Joinable R y z ∨ ∃ a b, ∃ f : X → X,
        Critical a b ∧ Contextual R f ∧ y=f a ∧ z=f b) :
    LocalConfluent R := by
  intro x y z hxy hxz
  rcases classify x y z hxy hxz with h | ⟨a,b,f,hc,hf,rfl,rfl⟩
  · exact h
  · exact join_context R f hf (overlap a b hc)

theorem disjoint_square_join {x y z : X} (_hy : R x y) (_hz : R x z)
    (w : X) (hyw : R y w) (hzw : R z w) : Joinable R y z :=
  ⟨w,reach_step R hyw,reach_step R hzw⟩

theorem positive_overlap_bound (N a b common : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hp : 0 < common) :
    a+b-common ≤ 2*N-1 := by omega
end Contexts

section Closed
variable {W : Type*} (closed : X → Prop) (old : W → X)
variable (preserves : ∀ {x y : X}, R x y → (closed x ↔ closed y))

include preserves in
theorem reach_closed {x y : X} (h : Reach R x y) : closed x ↔ closed y := by
  induction h with
  | refl => exact Iff.rfl
  | snoc _ hstep ih => exact ih.trans (preserves hstep)
include preserves in
theorem eqv_closed {x y : X} (h : Eqv R x y) : closed x ↔ closed y := by
  induction h with
  | step hh => exact preserves hh
  | refl x => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def ClosedUnique : Prop := ∀ x, closed x → ∀ a b : W,
  Reach R x (old a) → Reach R x (old b) → a=b
variable (hasOld : ∀ x, closed x → ∃ w, Reach R x (old w))

theorem step_respects_old (hu : ClosedUnique R closed old) {x y : X}
    (h : R x y) (hx : closed x) (a b : W)
    (ha : Reach R x (old a)) (hb : Reach R y (old b)) : a=b :=
  hu x hx a b ha (reach_trans R (reach_step R h) hb)

include preserves hasOld in
theorem eqv_respects_old (hu : ClosedUnique R closed old) {x y : X}
    (he : Eqv R x y) (hx : closed x) :
    ∀ a b : W, Reach R x (old a) → Reach R y (old b) → a=b := by
  induction he with
  | step h => exact fun a b ha hb => step_respects_old R closed old hu h hx a b ha hb
  | refl x => exact hu x hx
  | symm h ih =>
    intro a b ha hb
    exact (ih ((eqv_closed R closed preserves h).mpr hx) b a hb ha).symm
  | trans h1 h2 ih1 ih2 =>
    intro a b ha hb
    have hy := (eqv_closed R closed preserves h1).mp hx
    obtain ⟨c,hc⟩ := hasOld _ hy
    exact (ih1 hx a c ha hc).trans (ih2 hy c b hc hb)

include preserves hasOld in
theorem closed_conservation_iff (hOld : ∀ a, closed (old a)) :
    Function.Injective (fun a : W => Quotient.mk (reductionSetoid R) (old a)) ↔
      ClosedUnique R closed old := by
  constructor
  · intro h x hx a b ha hb
    apply h
    apply (quotient_eq_iff R _ _).mpr
    exact Eqv.trans (Eqv.symm (reach_eqv R ha)) (reach_eqv R hb)
  · intro h a b he
    have hh := (quotient_eq_iff R _ _).mp he
    exact eqv_respects_old R closed old preserves hasOld h hh (hOld a) a b
      (Reach.refl _) (Reach.refl _)

include decreases preserves in
theorem closed_has_old (hN : ∀ x, closed x → Normal R x → ∃ a, x=old a) :
    ∀ x, closed x → ∃ a, Reach R x (old a) := by
  intro x hx
  obtain ⟨y,hxy,hn⟩ := has_normal R len decreases x
  obtain ⟨a,rfl⟩ := hN y ((reach_closed R closed preserves hxy).mp hx) hn
  exact ⟨a,hxy⟩

include preserves hasOld in
theorem closed_unique_implies_join (hu : ClosedUnique R closed old)
    {x y z : X} (hx : closed x) (hy : Reach R x y) (hz : Reach R x z) :
    Joinable R y z := by
  obtain ⟨a,ha⟩ := hasOld y ((reach_closed R closed preserves hy).mp hx)
  obtain ⟨b,hb⟩ := hasOld z ((reach_closed R closed preserves hz).mp hx)
  have he := hu x hx a b (reach_trans R hy ha) (reach_trans R hz hb)
  subst b
  exact ⟨old a,ha,hb⟩

theorem common_realization_forces_closed_unique {Y : Type*} (f : X → Y)
    (hf : ∀ x y, R x y → f x = f y)
    (hinj : Function.Injective (f ∘ old)) : ClosedUnique R closed old := by
  intro x hx a b ha hb
  apply hinj
  exact (eval_respects_eqv R f hf (reach_eqv R ha)).symm.trans
    (eval_respects_eqv R f hf (reach_eqv R hb))

include preserves hasOld in
theorem protected_image_faithful (hOld : ∀ a, closed (old a))
    (hu : ClosedUnique R closed old) :
    Function.Injective (fun a : W => Quotient.mk (reductionSetoid R) (old a)) :=
  (closed_conservation_iff R closed old preserves hasOld hOld).mpr hu
end Closed
end Rewrite

section GradeClosure
variable {V : Type*} {X : V → Type*}
variable (native : (v : V) → X v → X v → Prop)
variable (cross : Sigma X → Sigma X → Prop)
def Step (a b : Sigma X) : Prop :=
  cross a b ∨ ∃ v, ∃ x y : X v, a = ⟨v,x⟩ ∧ b = ⟨v,y⟩ ∧ native v x y
abbrev Common := Reach (Step native cross)

theorem common_contains_native (v : V) {x y : X v} (h : native v x y) :
    Common native cross ⟨v,x⟩ ⟨v,y⟩ :=
  reach_step _ (Or.inr ⟨v,x,y,rfl,rfl,h⟩)
theorem common_contains_cross {a b : Sigma X} (h : cross a b) :
    Common native cross a b := reach_step _ (Or.inl h)
theorem common_reflexive (a : Sigma X) : Common native cross a a := Reach.refl _
theorem common_transitive {a b c : Sigma X} (h : Common native cross a b)
    (k : Common native cross b c) : Common native cross a c :=
  reach_trans _ h k
theorem least_common (L : Sigma X → Sigma X → Prop)
    (hrefl : Reflexive L) (htrans : Transitive L)
    (hn : ∀ v x y, native v x y → L ⟨v,x⟩ ⟨v,y⟩)
    (hc : ∀ a b, cross a b → L a b) {a b : Sigma X}
    (h : Common native cross a b) : L a b := by
  induction h with
  | refl => exact hrefl _
  | snoc _ hs ih =>
    apply htrans ih
    rcases hs with hh | ⟨v,x,y,rfl,rfl,hh⟩
    · exact hc _ _ hh
    · exact hn _ _ _ hh

theorem common_reflection_iff :
    (∃ L : Sigma X → Sigma X → Prop, Reflexive L ∧ Transitive L ∧
      (∀ a b, cross a b → L a b) ∧
      (∀ v x y, L ⟨v,x⟩ ⟨v,y⟩ ↔ native v x y)) ↔
    (∀ v x y, Common native cross ⟨v,x⟩ ⟨v,y⟩ → native v x y) := by
  constructor
  · rintro ⟨L,hr,ht,hc,hn⟩ v x y h
    exact (hn v x y).mp (least_common native cross L hr ht
      (fun a b c h => (hn a b c).mpr h) hc h)
  · intro h
    refine ⟨Common native cross,common_reflexive _ _,(by intro a b c h k; exact common_transitive _ _ h k),
      fun _ _ h => common_contains_cross _ _ h,?_⟩
    exact fun v x y => ⟨h v x y,common_contains_native _ _ _⟩

theorem common_antisym_iff :
    (∃ L : Sigma X → Sigma X → Prop, Reflexive L ∧ Transitive L ∧
      (∀ a b, L a b → L b a → a=b) ∧
      (∀ a b, cross a b → L a b) ∧
      (∀ v x y, native v x y → L ⟨v,x⟩ ⟨v,y⟩)) ↔
    (∀ a b, Common native cross a b → Common native cross b a → a=b) := by
  constructor
  · rintro ⟨L,hr,ht,ha,hc,hn⟩ a b hab hba
    exact ha _ _ (least_common _ _ _ hr ht hn hc hab)
      (least_common _ _ _ hr ht hn hc hba)
  · intro h
    exact ⟨Common native cross,common_reflexive _ _,(by intro a b c h k; exact common_transitive _ _ h k),h,
      fun _ _ h => common_contains_cross _ _ h,
      fun v _ _ h => common_contains_native _ _ v h⟩
end GradeClosure

section MoritaRegular
variable {G : Type*} [CommGroup G]
def pairing (a x y : G) := a*x*y

theorem mixed_first (a b x y z : G) :
    pairing a x y * z = x * pairing b y z ↔ a=b := by
  unfold pairing
  constructor
  · intro h
    have h' : a*(x*y*z) = b*(x*y*z) := by
      calc
        a*(x*y*z) = a*x*y*z := by ac_rfl
        _ = x*(b*y*z) := h
        _ = b*(x*y*z) := by ac_rfl
    exact mul_right_cancel h'
  · rintro rfl
    ac_rfl

theorem mixed_second (a b x y z : G) :
    pairing b y x * z = y * pairing a x z ↔ a=b := by
  rw [mixed_first b a y x z,eq_comm]

theorem loop_first (a x y z w : G) :
    pairing a (pairing a x y * z) w = a*a*x*y*z*w := by
  unfold pairing
  ac_rfl
theorem loop_second (a b x y z w : G) :
    pairing a (x * pairing b y z) w = a*b*x*y*z*w := by
  unfold pairing
  ac_rfl
theorem conflicting_closed_loop_iff (a b x y z w : G) :
    pairing a (pairing a x y * z) w =
      pairing a (x * pairing b y z) w ↔ a=b := by
  rw [loop_first,loop_second]
  constructor
  · intro h
    have h1 := mul_right_cancel (mul_right_cancel (mul_right_cancel (mul_right_cancel h)))
    exact mul_left_cancel h1
  · rintro rfl
    rfl

theorem unknown_pairing_forced (a b : G)
    (h : ∀ x y z : G, pairing a x y * z = x * pairing b y z) : a=b :=
  (mixed_first a b 1 1 1).mp (h 1 1 1)

theorem one_pairing_enough (a b : G) :
    (∀ x y z : G, pairing a x y * z = x * pairing b y z) ↔
    (∀ x y z w : G, pairing a (pairing a x y*z) w =
      pairing a (x*pairing b y z) w) := by
  constructor
  · intro h x y z w
    rw [h]
  · intro h x y z
    exact (mixed_first a b x y z).mpr
      ((conflicting_closed_loop_iff a b 1 1 1 1).mp (h 1 1 1 1))
end MoritaRegular
end NativeCollage
