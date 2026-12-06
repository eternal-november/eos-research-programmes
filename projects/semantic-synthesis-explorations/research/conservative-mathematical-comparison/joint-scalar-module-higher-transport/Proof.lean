import Mathlib
open CategoryTheory
universe u
namespace HigherRecord
section Diagrams
variable {C : Type u} [Category.{u} C]
structure Dgm (C : Type u) [Category.{u} C] where
  obj : C → Type u
  act : ∀ {c d : C}, (c ⟶ d) → obj c → obj d
  act_id : ∀ (c : C) (x : obj c), act (𝟙 c) x = x
  act_comp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) (x : obj c),
    act (f ≫ g) x = act g (act f x)
structure Mor (D E : Dgm C) where
  app : ∀ c, D.obj c → E.obj c
  nat : ∀ {c d} (f : c ⟶ d) (x : D.obj c), app d (D.act f x) = E.act f (app c x)
def mid (D : Dgm C) : Mor D D := ⟨fun _ x => x, fun _ _ => rfl⟩
def mcomp {D E F : Dgm C} (f : Mor D E) (g : Mor E F) : Mor D F :=
  ⟨fun c x => g.app c (f.app c x), by intro c d a x; change g.app d (f.app d (D.act a x)) = F.act a (g.app c (f.app c x)); rw [f.nat, g.nat]⟩
def PSurj {D E : Dgm C} (p : Mor D E) : Prop := ∀ c, Function.Surjective (p.app c)
def PInj {D E : Dgm C} (p : Mor D E) : Prop := ∀ c, Function.Injective (p.app c)
def Lift {D E F : Dgm C} (f : Mor D F) (p : Mor E F) (s : Mor D E) : Prop :=
  ∀ c x, p.app c (s.app c x) = f.app c x
def Proj (D : Dgm C) : Prop :=
  ∀ (E F : Dgm C) (p : Mor E F), PSurj p →
    ∀ f : Mor D F, ∃ s : Mor D E, Lift f p s
def Retract {D E : Dgm C} (s : Mor D E) (r : Mor E D) : Prop :=
  ∀ c x, r.app c (s.app c x) = x
theorem retract_proj {D E : Dgm C} (s : Mor D E) (r : Mor E D)
    (h : Retract s r) (hp : Proj E) : Proj D := by
  intro X Y p hs f
  obtain ⟨l, hl⟩ := hp X Y p hs (mcomp r f)
  refine ⟨mcomp s l, ?_⟩
  intro c x
  change p.app c (l.app c (s.app c x)) = _
  rw [hl]
  change f.app c (r.app c (s.app c x)) = _
  rw [h]
theorem retract_inj {D E : Dgm C} (s : Mor D E) (r : Mor E D)
    (h : Retract s r) : PInj s := by
  intro c a b hab
  have hh := congrArg (r.app c) hab
  rwa [h, h] at hh
def free (D : Dgm C) : Dgm C where
  obj x := Σ c : C, D.obj c × (c ⟶ x)
  act g x := ⟨x.1, x.2.1, x.2.2 ≫ g⟩
  act_id := by intro c x; obtain ⟨a,b,f⟩ := x; simp
  act_comp := by intro c d e f g x; obtain ⟨a,b,h⟩ := x; simp [Category.assoc]
def cover (D : Dgm C) : Mor (free D) D where
  app c x := D.act x.2.2 x.2.1
  nat := by intro c d f x; exact D.act_comp x.2.2 f x.2.1
theorem free_cover_surj (D : Dgm C) : PSurj (cover D) := by
  intro c x
  exact ⟨⟨c,x,𝟙 c⟩, D.act_id c x⟩
theorem free_projective (D : Dgm C) : Proj (free D) := by
  classical
  intro E F p hp f
  let l : ∀ c, D.obj c → E.obj c :=
    fun c x => Classical.choose (hp c (f.app c ⟨c,x,𝟙 c⟩))
  have hl : ∀ c x, p.app c (l c x) = f.app c ⟨c,x,𝟙 c⟩ :=
    fun c x => Classical.choose_spec (hp c (f.app c ⟨c,x,𝟙 c⟩))
  refine ⟨⟨fun _ x => E.act x.2.2 (l x.1 x.2.1), ?_⟩, ?_⟩
  · intro c d g x
    exact E.act_comp x.2.2 g (l x.1 x.2.1)
  · intro c x
    obtain ⟨a,b,g⟩ := x
    change p.app c (E.act g (l a b)) = _
    rw [p.nat, hl, ← f.nat]
    congr 1
    change (⟨a,b,𝟙 a ≫ g⟩ : (free D).obj c) = ⟨a,b,g⟩
    simp
theorem projective_iff_free_section (D : Dgm C) :
    Proj D ↔ ∃ s : Mor D (free D), Retract s (cover D) := by
  constructor
  · intro hp
    exact hp (free D) D (cover D) (free_cover_surj D) (mid D)
  · rintro ⟨s,hs⟩
    exact retract_proj s (cover D) hs (free_projective D)
def sumD (D E : Dgm C) : Dgm C where
  obj c := D.obj c ⊕ E.obj c
  act f := Sum.map (D.act f) (E.act f)
  act_id := by intro c x; cases x with | inl a => simp [D.act_id] | inr b => simp [E.act_id]
  act_comp := by
    intro c d e f g x
    cases x with
    | inl a => simp [D.act_comp]
    | inr b => simp [E.act_comp]
def inL (D E : Dgm C) : Mor D (sumD D E) :=
  ⟨fun _ x => Sum.inl x, by intros; rfl⟩
def inR (D E : Dgm C) : Mor E (sumD D E) :=
  ⟨fun _ x => Sum.inr x, by intros; rfl⟩
def sumMor {D E X Y : Dgm C} (f : Mor D X) (g : Mor E Y) :
    Mor (sumD D E) (sumD X Y) :=
  ⟨fun c => Sum.map (f.app c) (g.app c), by intro c d a x; cases x <;> simp [sumD, f.nat, g.nat]⟩
theorem sum_surj {D E X Y : Dgm C} (f : Mor D X) (g : Mor E Y)
    (hf : PSurj f) (hg : PSurj g) : PSurj (sumMor f g) := by
  intro c x
  cases x with
  | inl a =>
    obtain ⟨b,hb⟩ := hf c a
    exact ⟨Sum.inl b, by simp [sumMor,hb]⟩
  | inr a =>
    obtain ⟨b,hb⟩ := hg c a
    exact ⟨Sum.inr b, by simp [sumMor,hb]⟩
theorem sum_proj (D E : Dgm C) (hD : Proj D) (hE : Proj E) : Proj (sumD D E) := by
  intro X Y p hs f
  obtain ⟨l,hl⟩ := hD X Y p hs (mcomp (inL D E) f)
  obtain ⟨r,hr⟩ := hE X Y p hs (mcomp (inR D E) f)
  refine ⟨⟨fun c => Sum.elim (l.app c) (r.app c), ?_⟩, ?_⟩
  · intro c d a x
    cases x with
    | inl x => exact l.nat a x
    | inr x => exact r.nat a x
  · intro c x
    cases x with
    | inl x => exact hl c x
    | inr x => exact hr c x
theorem sum_proj_left (D E : Dgm C) (h : Proj (sumD D E)) : Proj D := by
  classical
  intro X Y p hp f
  obtain ⟨l,hl⟩ := h (sumD X E) (sumD Y E) (sumMor p (mid E))
    (sum_surj p (mid E) hp (fun c => Function.surjective_id)) (sumMor f (mid E))
  have hex : ∀ c (x : D.obj c), ∃ z : X.obj c, l.app c (Sum.inl x) = Sum.inl z := by
    intro c x
    specialize hl c (Sum.inl x)
    cases hval : l.app c (Sum.inl x) with
    | inl z => exact ⟨z,rfl⟩
    | inr z => rw [hval] at hl; cases hl
  let z := fun c x => Classical.choose (hex c x)
  have hz : ∀ c x, l.app c (Sum.inl x) = Sum.inl (z c x) :=
    fun c x => Classical.choose_spec (hex c x)
  refine ⟨⟨z, ?_⟩, ?_⟩
  · intro c d a x
    have hv := l.nat a (Sum.inl x)
    change l.app d (Sum.inl (D.act a x)) =
      Sum.map (X.act a) (E.act a) (l.app c (Sum.inl x)) at hv
    rw [hz,hz] at hv
    exact Sum.inl.inj hv
  · intro c x
    have hv := hl c (Sum.inl x)
    change Sum.map (p.app c) (id) (l.app c (Sum.inl x)) = Sum.inl (f.app c x) at hv
    rw [hz] at hv
    exact Sum.inl.inj hv
def fiberD (D : Dgm C) (P : ∀ c, D.obj c → Prop)
    (h : ∀ {c d} (f : c ⟶ d) x, P c x → P d (D.act f x)) : Dgm C where
  obj c := {x : D.obj c // P c x}
  act f x := ⟨D.act f x.val,h f x.val x.property⟩
  act_id := by intro c x; apply Subtype.ext; exact D.act_id c x.val
  act_comp := by intro c d e f g x; apply Subtype.ext; exact D.act_comp f g x.val
def fibIncl (D : Dgm C) (P : ∀ c, D.obj c → Prop)
    (h : ∀ {c d} (f : c ⟶ d) x, P c x → P d (D.act f x)) : Mor (fiberD D P h) D :=
  ⟨fun _ x => x.val,by intros; rfl⟩
def FiberStable (D : Dgm C) (P : ∀ c, D.obj c → Prop) :=
  ∀ {c d} (f : c ⟶ d) x, P c x ↔ P d (D.act f x)
def stableYes {D : Dgm C} {P : ∀ c, D.obj c → Prop} (h : FiberStable D P) :
    ∀ {c d} (f : c ⟶ d) x, P c x → P d (D.act f x) := fun f x => (h f x).mp
def stableNo {D : Dgm C} {P : ∀ c, D.obj c → Prop} (h : FiberStable D P) :
    ∀ {c d} (f : c ⟶ d) x, ¬ P c x → ¬ P d (D.act f x) :=
  fun f x nx px => nx ((h f x).mpr px)
noncomputable def splitFib (D : Dgm C) (P : ∀ c, D.obj c → Prop) (h : FiberStable D P) :
    Mor (sumD (fiberD D P (stableYes h)) (fiberD D (fun c x => ¬P c x) (stableNo h))) D :=
  ⟨fun _ => Sum.elim Subtype.val Subtype.val,by intro c d a x; cases x <;> rfl⟩
noncomputable def splitFibInv (D : Dgm C) (P : ∀ c, D.obj c → Prop) (h : FiberStable D P) :
    Mor D (sumD (fiberD D P (stableYes h)) (fiberD D (fun c x => ¬P c x) (stableNo h))) := by
  classical
  refine ⟨fun c x => if hx:P c x then Sum.inl ⟨x,hx⟩ else Sum.inr ⟨x,hx⟩, ?_⟩
  intro c d a x
  by_cases hx : P c x
  · have hy := (h a x).mp hx
    simp [hx,hy,sumD,fiberD]
  · have hy := stableNo h a x hx
    simp [hx,hy,sumD,fiberD]
theorem splitFib_retract (D : Dgm C) (P : ∀ c, D.obj c → Prop) (h : FiberStable D P) :
    Retract (splitFib D P h) (splitFibInv D P h) := by
  classical
  intro c x
  cases x with
  | inl a => simp [splitFib,splitFibInv,a.property]
  | inr a => simp [splitFib,splitFibInv,a.property]
theorem stable_fiber_projective (D : Dgm C) (P : ∀ c, D.obj c → Prop)
    (h : FiberStable D P) (hp : Proj D) : Proj (fiberD D P (stableYes h)) := by
  have hsum := retract_proj (splitFib D P h) (splitFibInv D P h) (splitFib_retract D P h) hp
  exact sum_proj_left _ _ hsum
def InOld {A B : Dgm C} (i : Mor A B) (c : C) (b : B.obj c) :=
  ∃ a, i.app c a = b
theorem old_forward {A B : Dgm C} (i : Mor A B) {c d : C} (f : c ⟶ d)
    {x : B.obj c} (hx : InOld i c x) : InOld i d (B.act f x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨A.act f a, by rw [i.nat,ha]⟩
structure ArrowRet {A B X P : Dgm C} (i : Mor A B) where
  sA : Mor A X
  rA : Mor X A
  sB : Mor B (sumD X P)
  rB : Mor (sumD X P) B
  sComm : ∀ c a, sB.app c (i.app c a) = Sum.inl (sA.app c a)
  rComm : ∀ c x, rB.app c (Sum.inl x) = i.app c (rA.app c x)
  retA : Retract sA rA
  retB : Retract sB rB
theorem arrow_retract_inj {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    PInj i := by
  intro c a b eq
  have eq' := congrArg (h.sB.app c) eq
  rw [h.sComm,h.sComm] at eq'
  exact retract_inj h.sA h.rA h.retA c (Sum.inl.inj eq')
theorem arrow_retract_outside {A B X P : Dgm C} {i : Mor A B}
    (h : ArrowRet (X:=X) (P:=P) i) {c : C} (x : B.obj c) (hx : ¬ InOld i c x) :
    ∃ p : P.obj c, h.sB.app c x = Sum.inr p := by
  cases he : h.sB.app c x with
  | inl a =>
    exfalso
    apply hx
    refine ⟨h.rA.app c a, ?_⟩
    rw [←h.rComm,←he,h.retB]
  | inr p => exact ⟨p,rfl⟩
theorem arrow_retract_stable {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    FiberStable B (fun c b => ¬ InOld i c b) := by
  intro c d f x
  constructor
  · intro hx hy
    obtain ⟨a,ha⟩ := hy
    obtain ⟨p,hp⟩ := arrow_retract_outside h x hx
    have hn := h.sB.nat f x
    rw [hp,←ha,h.sComm] at hn
    cases hn
  · intro hy hx
    exact hy (old_forward i f hx)
def Good {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i)
    (c : C) (p : P.obj c) := ¬ InOld i c (h.rB.app c (Sum.inr p))
theorem good_stable {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    FiberStable P (Good h) := by
  intro c d f p
  have hh := arrow_retract_stable h f (h.rB.app c (Sum.inr p))
  have hn := h.rB.nat f (Sum.inr p)
  change h.rB.app d (Sum.inr (P.act f p)) = B.act f (h.rB.app c (Sum.inr p)) at hn
  simpa only [Good,hn] using hh
noncomputable def newToGood {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    Mor (fiberD B (fun c b => ¬ InOld i c b) (stableYes (arrow_retract_stable h)))
      (fiberD P (Good h) (stableYes (good_stable h))) := by
  classical
  let p := fun c (x : {x : B.obj c // ¬ InOld i c x}) =>
    Classical.choose (arrow_retract_outside h x.val x.property)
  have hp : ∀ c (x : {x : B.obj c // ¬ InOld i c x}),
      h.sB.app c x.val = Sum.inr (p c x) :=
    fun c x => Classical.choose_spec (arrow_retract_outside h x.val x.property)
  have hg : ∀ c x, Good h c (p c x) := by
    intro c x
    dsimp [Good]
    rw [←hp,h.retB]
    exact x.property
  refine ⟨fun c x => ⟨p c x,hg c x⟩, ?_⟩
  intro c d f x
  apply Subtype.ext
  have hn := h.sB.nat f x.val
  rw [hp] at hn
  change h.sB.app d (B.act f x.val) = Sum.inr (P.act f (p c x)) at hn
  have hpd := hp d ((fiberD B (fun c b => ¬ InOld i c b) (stableYes (arrow_retract_stable h))).act f x)
  change h.sB.app d (B.act f x.val) = _ at hpd
  rw [hpd] at hn
  exact Sum.inr.inj hn
def goodToNew {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    Mor (fiberD P (Good h) (stableYes (good_stable h)))
      (fiberD B (fun c b => ¬InOld i c b) (stableYes (arrow_retract_stable h))) :=
  ⟨fun c x => ⟨h.rB.app c (Sum.inr x.val),x.property⟩,by
    intro c d f x
    apply Subtype.ext
    exact h.rB.nat f (Sum.inr x.val)⟩
theorem new_good_retract {A B X P : Dgm C} {i : Mor A B} (h : ArrowRet (X:=X) (P:=P) i) :
    Retract (newToGood h) (goodToNew h) := by
  classical
  intro c x
  apply Subtype.ext
  unfold goodToNew newToGood
  dsimp
  rw [←Classical.choose_spec (arrow_retract_outside h x.val x.property), h.retB]
theorem arrow_retract_complement_projective {A B X P : Dgm C} {i : Mor A B}
    (h : ArrowRet (X:=X) (P:=P) i) (hp : Proj P) :
    Proj (fiberD B (fun c b => ¬InOld i c b) (stableYes (arrow_retract_stable h))) :=
  retract_proj (newToGood h) (goodToNew h) (new_good_retract h)
    (stable_fiber_projective P (Good h) (good_stable h) hp)

def joinMor {D E F : Dgm C} (f : Mor D F) (g : Mor E F) : Mor (sumD D E) F :=
  ⟨fun c => Sum.elim (f.app c) (g.app c),by intro c d a x; cases x with
    | inl x => exact f.nat a x
    | inr x => exact g.nat a x⟩
def RLP {A B : Dgm C} (i : Mor A B) :=
  ∀ (X Y : Dgm C) (p : Mor X Y), PSurj p →
    ∀ (u : Mor A X) (v : Mor B Y),
      (∀ c a, p.app c (u.app c a) = v.app c (i.app c a)) →
      ∃ l : Mor B X, Lift v p l ∧ ∀ c a, l.app c (i.app c a) = u.app c a
theorem inOld_iff_of_stable {A B : Dgm C} {i : Mor A B}
    (h : FiberStable B (fun c b => ¬ InOld i c b)) {c d : C} (f : c⟶d) x :
    InOld i c x ↔ InOld i d (B.act f x) := by
  exact not_congr (h f x) |> fun he => by simpa only [not_not] using he
theorem old_choice_natural {A B : Dgm C} {i : Mor A B}
    (hi : PInj i) {c d : C} (f : c⟶d) (x : B.obj c) (hx : InOld i c x)
    (hy : InOld i d (B.act f x)) :
    Classical.choose hy = A.act f (Classical.choose hx) := by
  apply hi d
  rw [Classical.choose_spec hy,i.nat,Classical.choose_spec hx]
theorem rlp_necessity {A B : Dgm C} {i : Mor A B} (h : RLP i) :
    ∃ (hs : FiberStable B (fun c b => ¬ InOld i c b)),
      PInj i ∧ Proj (fiberD B (fun c b => ¬ InOld i c b) (stableYes hs)) := by
  let p := joinMor i (cover B)
  have hp : PSurj p := by
    intro c b
    obtain ⟨x,hx⟩ := free_cover_surj B c b
    exact ⟨Sum.inr x,hx⟩
  obtain ⟨l,hl,hc⟩ := h (sumD A (free B)) B p hp (inL A (free B)) (mid B)
    (by intros; rfl)
  let ar : ArrowRet (X:=A) (P:=free B) i :=
    ⟨mid A,mid A,l,p,hc,by intros; rfl,fun c a => rfl,hl⟩
  exact ⟨arrow_retract_stable ar,arrow_retract_inj ar,
    arrow_retract_complement_projective ar (free_projective B)⟩
theorem rlp_sufficiency {A B : Dgm C} {i : Mor A B}
    (hs : FiberStable B (fun c b => ¬InOld i c b))
    (hi : PInj i) (hj : Proj (fiberD B (fun c b => ¬ InOld i c b) (stableYes hs))) :
    RLP i := by
  classical
  intro X Y p hp u v h
  obtain ⟨l,hl⟩ := hj X Y p hp
    (mcomp (fibIncl B (fun c b => ¬InOld i c b) (stableYes hs)) v)
  let fn : ∀ c, B.obj c → X.obj c := fun c b =>
    if hb : InOld i c b then u.app c (Classical.choose hb)
    else l.app c ⟨b,hb⟩
  have hn : ∀ {c d : C} (f : c⟶d) (b : B.obj c),
      fn d (B.act f b) = X.act f (fn c b) := by
    intro c d f b
    by_cases hb:InOld i c b
    · have hy := old_forward i f hb
      simp only [fn,dif_pos hb,dif_pos hy]
      rw [old_choice_natural hi f b hb hy,u.nat]
    · have hy := (hs f b).mp hb
      simp only [fn,dif_neg hb,dif_neg hy]
      exact l.nat f ⟨b,hb⟩
  refine ⟨⟨fn,hn⟩,?_ ,?_⟩
  · intro c b
    change p.app c (fn c b) = v.app c b
    by_cases hb : InOld i c b
    · simp only [fn,dif_pos hb]
      rw [h, Classical.choose_spec hb]
    · simp only [fn,dif_neg hb]
      exact hl c ⟨b,hb⟩
  · intro c a
    change fn c (i.app c a) = u.app c a
    have hb : InOld i c (i.app c a) := ⟨a,rfl⟩
    simp only [fn,dif_pos hb]
    congr 1
    exact hi c (Classical.choose_spec hb)
theorem relative_lift_iff {A B : Dgm C} (i : Mor A B) :
    RLP i ↔ ∃ hs : FiberStable B (fun c b => ¬InOld i c b),
      PInj i ∧ Proj (fiberD B (fun c b => ¬ InOld i c b) (stableYes hs)) := by
  constructor
  · exact rlp_necessity
  · rintro ⟨hs,hi,hj⟩
    exact rlp_sufficiency hs hi hj
theorem canonical_relative_test {A B : Dgm C} (i : Mor A B) :
    RLP i ↔ ∃ l : Mor B (sumD A (free B)),
      (∀ c b, (joinMor i (cover B)).app c (l.app c b) = b) ∧
      (∀ c a, l.app c (i.app c a) = Sum.inl a) := by
  constructor
  · intro h
    have hp : PSurj (joinMor i (cover B)) := by
      intro c b
      obtain ⟨x,hx⟩ := free_cover_surj B c b
      exact ⟨Sum.inr x,hx⟩
    exact h _ _ _ hp (inL A (free B)) (mid B) (by intros; rfl)
  · rintro ⟨l,hl,hc⟩
    let ar : ArrowRet (X:=A) (P:=free B) i :=
      ⟨mid A,mid A,l,joinMor i (cover B),hc,by intros; rfl,fun c a => rfl,hl⟩
    exact rlp_sufficiency (arrow_retract_stable ar) (arrow_retract_inj ar)
      (arrow_retract_complement_projective ar (free_projective B))
theorem no_natural_lift_of_nonprojective {A B : Dgm C} (i : Mor A B)
    (hs : FiberStable B (fun c b => ¬InOld i c b))
    (hn : ¬ Proj (fiberD B (fun c b => ¬ InOld i c b) (stableYes hs))) :
    ¬ ∃ l : Mor B (sumD A (free B)),
      (∀ c b, (joinMor i (cover B)).app c (l.app c b) = b) ∧
      (∀ c a, l.app c (i.app c a) = Sum.inl a) := by
  intro h
  obtain ⟨ht,_,hp⟩ := rlp_necessity ((canonical_relative_test i).mpr h)
  exact hn hp
theorem exact_marks_imply_injective {A B : Dgm C} (i : Mor A B) (h : RLP i) : PInj i := by
  obtain ⟨_,hi,_⟩ := rlp_necessity h
  exact hi
theorem exact_marks_reflect_old {A B : Dgm C} (i : Mor A B) (h : RLP i)
    {c d : C} (f : c⟶d) (b : B.obj c) : InOld i c b ↔ InOld i d (B.act f b) := by
  obtain ⟨hs,_,_⟩ := rlp_necessity h
  exact inOld_iff_of_stable hs f b



end Diagrams

section Graded
variable {C : Type u} [Category.{u} C] {V : C → Type u} [∀ c, PartialOrder (V c)]
structure Transfer (C : Type u) [Category.{u} C] (V : C → Type u)
    [∀ c, PartialOrder (V c)] where
  act : ∀ {c d : C}, (c⟶d) → V c → V d
  mono : ∀ {c d : C} (f : c⟶d), Monotone (act f)
  aid : ∀ c (v : V c), act (𝟙 c) v = v
  acomp : ∀ {c d e : C} (f : c⟶d) (g : d⟶e) (v : V c),
    act (f≫g) v = act g (act f v)
structure GrD (T : Transfer C V) where
  toDgm : Dgm C
  gr : ∀ c, toDgm.obj c → V c
  law : ∀ {c d : C} (f : c⟶d) (x : toDgm.obj c), T.act f (gr c x) ≤ gr d (toDgm.act f x)
variable {T : Transfer C V}
structure GrM (A B : GrD T) where
  base : Mor A.toDgm B.toDgm
  law : ∀ c x, A.gr c x ≤ B.gr c (base.app c x)
def gst (A : GrD T) : Prop :=
  ∀ {c d : C} (f : c⟶d) x, A.gr d (A.toDgm.act f x) = T.act f (A.gr c x)
def gmid (A : GrD T) : GrM A A := ⟨mid A.toDgm,fun _ _ => le_rfl⟩
def gcomp {A B D : GrD T} (f : GrM A B) (g : GrM B D) : GrM A D :=
  ⟨mcomp f.base g.base,fun c x => (f.law c x).trans (g.law c (f.base.app c x))⟩
def GSurj {A B : GrD T} (p : GrM A B) :=
  ∀ c (y : B.toDgm.obj c), ∃ x : A.toDgm.obj c,
    p.base.app c x = y ∧ A.gr c x = B.gr c y
def ThresholdSurj {A B : GrD T} (p : GrM A B) :=
  ∀ c (y : B.toDgm.obj c) (m : V c), m ≤ B.gr c y →
    ∃ x : A.toDgm.obj c, p.base.app c x = y ∧ m ≤ A.gr c x
theorem graded_surj_iff_threshold {A B : GrD T} (p : GrM A B) :
    GSurj p ↔ ThresholdSurj p := by
  constructor
  · intro h c y m hm
    obtain ⟨x,hp,hg⟩ := h c y
    exact ⟨x,hp,hg ▸ hm⟩
  · intro h c y
    obtain ⟨x,hp,hg⟩ := h c y (B.gr c y) le_rfl
    exact ⟨x,hp,le_antisymm (hp ▸ p.law c x) hg⟩
theorem graded_surj_underlying {A B : GrD T} (p : GrM A B) (h : GSurj p) :
    PSurj p.base := by
  intro c y
  obtain ⟨x,hp,_⟩ := h c y
  exact ⟨x,hp⟩
def GProj (A : GrD T) :=
  ∀ (B D : GrD T) (p : GrM B D), GSurj p →
    ∀ f : GrM A D, ∃ s : GrM A B, Lift f.base p.base s.base
def gfree (A : GrD T) : GrD T where
  toDgm := free A.toDgm
  gr _ x := T.act x.2.2 (A.gr x.1 x.2.1)
  law := by
    intro c d f x
    change T.act f (T.act x.2.2 (A.gr x.1 x.2.1)) ≤
      T.act (x.2.2≫f) (A.gr x.1 x.2.1)
    rw [T.acomp]
theorem gfree_strict (A : GrD T) : gst (gfree A) := by
  intro c d f x
  exact T.acomp x.2.2 f (A.gr x.1 x.2.1)
def gcover (A : GrD T) : GrM (gfree A) A :=
  ⟨cover A.toDgm, fun _ x => A.law x.2.2 x.2.1⟩
theorem gcover_surj (A : GrD T) : GSurj (gcover A) := by
  intro c x
  refine ⟨⟨c,x,𝟙 c⟩,A.toDgm.act_id c x,?_⟩
  exact T.aid c (A.gr c x)
theorem gfree_projective (A : GrD T) : GProj (gfree A) := by
  classical
  intro B D p hp f
  let s : ∀ c, A.toDgm.obj c → B.toDgm.obj c := fun c x =>
    Classical.choose (hp c (f.base.app c ⟨c,x,𝟙 c⟩))
  have hs : ∀ c x, p.base.app c (s c x) = f.base.app c ⟨c,x,𝟙 c⟩ ∧
      B.gr c (s c x) = D.gr c (f.base.app c ⟨c,x,𝟙 c⟩) :=
    fun c x => Classical.choose_spec (hp c (f.base.app c ⟨c,x,𝟙 c⟩))
  have hsgr : ∀ c x, A.gr c x ≤ B.gr c (s c x) := by
    intro c x
    rw [(hs c x).2]
    have hh := f.law c (⟨c,x,𝟙 c⟩ : (gfree A).toDgm.obj c)
    change T.act (𝟙 c) (A.gr c x) ≤ _ at hh
    rwa [T.aid] at hh
  let l : Mor (gfree A).toDgm B.toDgm :=
    ⟨fun _ x => B.toDgm.act x.2.2 (s x.1 x.2.1),by
      intro c d g x
      exact B.toDgm.act_comp x.2.2 g (s x.1 x.2.1)⟩
  have hlg : ∀ c x, (gfree A).gr c x ≤ B.gr c (l.app c x) :=
    fun c x => (T.mono _ (hsgr x.1 x.2.1)).trans (B.law x.2.2 (s x.1 x.2.1))
  refine ⟨⟨l,hlg⟩,?_⟩
  intro c x
  obtain ⟨d,b,g⟩ := x
  change p.base.app c (B.toDgm.act g (s d b)) = _
  rw [p.base.nat,(hs d b).1,← f.base.nat]
  change f.base.app c ⟨d,b,𝟙 d≫g⟩ = f.base.app c ⟨d,b,g⟩
  simp
theorem graded_retract_proj {A B : GrD T} (s : GrM A B) (r : GrM B A)
    (h : Retract s.base r.base) (hp : GProj B) : GProj A := by
  intro X Y p hs f
  obtain ⟨l,hl⟩ := hp X Y p hs (gcomp r f)
  refine ⟨gcomp s l,?_⟩
  intro c x
  change p.base.app c (l.base.app c (s.base.app c x)) = _
  rw [hl]
  change f.base.app c (r.base.app c (s.base.app c x)) = _
  rw [h]
theorem graded_retract_exact {A B : GrD T} (s : GrM A B) (r : GrM B A)
    (h : Retract s.base r.base) (c : C) (x : A.toDgm.obj c) :
    A.gr c x = B.gr c (s.base.app c x) := by
  apply le_antisymm (s.law c x)
  have hh := r.law c (s.base.app c x)
  rwa [h] at hh
theorem graded_retract_strict {A B : GrD T} (s : GrM A B) (r : GrM B A)
    (h : Retract s.base r.base) (hb : gst B) : gst A := by
  intro c d f x
  rw [graded_retract_exact s r h d (A.toDgm.act f x),s.base.nat,hb,
    ← graded_retract_exact s r h c x]
theorem graded_projective_necessity (A : GrD T) (h : GProj A) :
    Proj A.toDgm ∧ gst A := by
  obtain ⟨s,hs⟩ := h (gfree A) A (gcover A) (gcover_surj A) (gmid A)
  exact ⟨retract_proj s.base (gcover A).base hs (free_projective A.toDgm),
    graded_retract_strict s (gcover A) hs (gfree_strict A)⟩
theorem graded_projective_sufficiency (A : GrD T) (h : Proj A.toDgm) (hg : gst A) :
    GProj A := by
  obtain ⟨s,hs⟩ := (projective_iff_free_section A.toDgm).mp h
  have hsg : ∀ c x, A.gr c x ≤ (gfree A).gr c (s.app c x) := by
    intro c x
    have he := hs c x
    -- use the section equation without destructing its dependent tuple
    have he' : A.toDgm.act (s.app c x).2.2 (s.app c x).2.1 = x := he
    calc
      A.gr c x = A.gr c (A.toDgm.act (s.app c x).2.2 (s.app c x).2.1) :=
        congrArg (A.gr c) he'.symm
      _ = T.act (s.app c x).2.2 (A.gr (s.app c x).1 (s.app c x).2.1) := hg _ _
      _ ≤ (gfree A).gr c (s.app c x) := le_rfl
  exact graded_retract_proj ⟨s,hsg⟩ (gcover A) hs (gfree_projective A)
theorem graded_projective_iff (A : GrD T) : GProj A ↔ Proj A.toDgm ∧ gst A := by
  constructor
  · exact graded_projective_necessity A
  · rintro ⟨h,hg⟩
    exact graded_projective_sufficiency A h hg

def gsum (A B : GrD T) : GrD T where
  toDgm := sumD A.toDgm B.toDgm
  gr c := Sum.elim (A.gr c) (B.gr c)
  law := by intro c d f x; cases x with
    | inl a => exact A.law f a
    | inr b => exact B.law f b
def ginL (A B : GrD T) : GrM A (gsum A B) :=
  ⟨inL A.toDgm B.toDgm,fun _ _ => le_rfl⟩
def gjoin {A B D : GrD T} (f : GrM A D) (g : GrM B D) : GrM (gsum A B) D :=
  ⟨joinMor f.base g.base,by intro c x; cases x with
    | inl a => exact f.law c a
    | inr b => exact g.law c b⟩
def MarkExact {A B : GrD T} (i : GrM A B) :=
  ∀ c a, B.gr c (i.base.app c a) = A.gr c a
def NewStrict {A B : GrD T} (i : GrM A B) :=
  ∀ {c d : C} (f : c⟶d) (x : B.toDgm.obj c), ¬ InOld i.base c x →
    B.gr d (B.toDgm.act f x) = T.act f (B.gr c x)
def GrRLP {A B : GrD T} (i : GrM A B) :=
  ∀ (X Y : GrD T) (p : GrM X Y), GSurj p →
    ∀ (a : GrM A X) (b : GrM B Y),
      (∀ c x, p.base.app c (a.base.app c x) = b.base.app c (i.base.app c x)) →
      ∃ l : GrM B X, Lift b.base p.base l.base ∧
         ∀ c x, l.base.app c (i.base.app c x) = a.base.app c x
theorem canonical_grelative_surj {A B : GrD T} (i : GrM A B) :
    GSurj (gjoin i (gcover B)) := by
  intro c x
  obtain ⟨y,hy,hg⟩ := gcover_surj B c x
  exact ⟨Sum.inr y,hy,hg⟩
theorem graded_relative_necessity {A B : GrD T} (i : GrM A B) (h : GrRLP i) :
    RLP i.base ∧ MarkExact i ∧ NewStrict i := by
  let p := gjoin i (gcover B)
  obtain ⟨s,hs,hc⟩ := h (gsum A (gfree B)) B p (canonical_grelative_surj i)
    (ginL A (gfree B)) (gmid B) (by intros; rfl)
  have hb : RLP i.base := (canonical_relative_test i.base).mpr ⟨s.base,hs,hc⟩
  have he := graded_retract_exact s p hs
  refine ⟨hb,?_,?_⟩
  · intro c a
    have hh := he c (i.base.app c a)
    rw [hc] at hh
    exact hh
  · intro c d f x hx
    let ar : ArrowRet (X:=A.toDgm) (P:=(gfree B).toDgm) i.base :=
      ⟨mid A.toDgm,mid A.toDgm,s.base,p.base,hc,by intro c y; rfl,fun _ _ => rfl,hs⟩
    obtain ⟨y,hy⟩ := arrow_retract_outside ar x hx
    have hy' : s.base.app c x = Sum.inr y := hy
    have hn := s.base.nat f x
    rw [hy'] at hn
    change s.base.app d (B.toDgm.act f x) = Sum.inr ((gfree B).toDgm.act f y) at hn
    have hfirst := he d (B.toDgm.act f x)
    rw [hn] at hfirst
    have hlast := he c x
    rw [hy'] at hlast
    calc
      B.gr d (B.toDgm.act f x) = (gfree B).gr d ((gfree B).toDgm.act f y) := hfirst
      _ = T.act f ((gfree B).gr c y) := gfree_strict B f y
      _ = T.act f (B.gr c x) := congrArg (T.act f) hlast.symm
def gnew {A B : GrD T} (i : GrM A B)
    (hs : FiberStable B.toDgm (fun c b=> ¬InOld i.base c b)) : GrD T where
  toDgm := fiberD B.toDgm (fun c b => ¬InOld i.base c b) (stableYes hs)
  gr c x := B.gr c x.val
  law := by intro c d f x; exact B.law f x.val
def gnewIncl {A B : GrD T} (i : GrM A B)
    (hs : FiberStable B.toDgm (fun c b=> ¬InOld i.base c b)) : GrM (gnew i hs) B :=
  ⟨fibIncl B.toDgm _ (stableYes hs),fun _ _ => le_rfl⟩
theorem new_strict_iff {A B : GrD T} (i : GrM A B)
    (hs : FiberStable B.toDgm (fun c b=> ¬InOld i.base c b)) :
    gst (gnew i hs) ↔ NewStrict i := by
  constructor
  · intro h c d f x hx
    exact h f ⟨x,hx⟩
  · intro h c d f x
    exact h f x.val x.property
theorem graded_relative_sufficiency {A B : GrD T} (i : GrM A B)
    (hb : RLP i.base) (he : MarkExact i) (hn : NewStrict i) : GrRLP i := by
  classical
  obtain ⟨hs,hi,hp⟩ := rlp_necessity hb
  have hg : GProj (gnew i hs) := (graded_projective_iff (gnew i hs)).mpr
    ⟨hp,(new_strict_iff i hs).mpr hn⟩
  intro X Y p hsP a b hc
  obtain ⟨l,hl⟩ := hg X Y p hsP (gcomp (gnewIncl i hs) b)
  let fn : ∀ c, B.toDgm.obj c → X.toDgm.obj c := fun c x =>
    if hx : InOld i.base c x then a.base.app c (Classical.choose hx)
    else l.base.app c ⟨x,hx⟩
  have hnat : ∀ {c d : C} (f : c⟶d) (x : B.toDgm.obj c),
    fn d (B.toDgm.act f x) = X.toDgm.act f (fn c x) := by
    intro c d f x
    by_cases hx : InOld i.base c x
    · have hy := old_forward i.base f hx
      simp only [fn,dif_pos hx,dif_pos hy]
      rw [old_choice_natural hi f x hx hy,a.base.nat]
    · have hy := (hs f x).mp hx
      simp only [fn,dif_neg hx,dif_neg hy]
      exact l.base.nat f ⟨x,hx⟩
  have hgrade : ∀ c x, B.gr c x ≤ X.gr c (fn c x) := by
    intro c x
    by_cases hx : InOld i.base c x
    · simp only [fn,dif_pos hx]
      have hh := he c (Classical.choose hx)
      rw [Classical.choose_spec hx] at hh
      rw [hh]
      exact a.law c (Classical.choose hx)
    · simp only [fn,dif_neg hx]
      exact l.law c ⟨x,hx⟩
  refine ⟨⟨⟨fn,hnat⟩,hgrade⟩,?_,?_⟩
  · intro c x
    change p.base.app c (fn c x) = b.base.app c x
    by_cases hx : InOld i.base c x
    · simp only [fn,dif_pos hx]
      rw [hc,Classical.choose_spec hx]
    · simp only [fn,dif_neg hx]
      exact hl c ⟨x,hx⟩
  · intro c x
    change fn c (i.base.app c x) = a.base.app c x
    have hx : InOld i.base c (i.base.app c x) := ⟨x,rfl⟩
    simp only [fn,dif_pos hx]
    congr 1
    exact hi c (Classical.choose_spec hx)
theorem graded_relative_lift_iff {A B : GrD T} (i : GrM A B) :
    GrRLP i ↔ RLP i.base ∧ MarkExact i ∧ NewStrict i := by
  constructor
  · exact graded_relative_necessity i
  · rintro ⟨h,he,hn⟩
    exact graded_relative_sufficiency i h he hn
theorem graded_slack_blocks_relative {A B : GrD T} (i : GrM A B)
    {c d : C} (f : c⟶d) (x : B.toDgm.obj c) (hn : ¬InOld i.base c x)
    (hslack : T.act f (B.gr c x) < B.gr d (B.toDgm.act f x)) :
    ¬ GrRLP i := by
  intro h
  have he := (graded_relative_necessity i h).2.2 f x hn
  exact (ne_of_lt hslack) he.symm
theorem graded_mark_strict_blocks_relative {A B : GrD T} (i : GrM A B)
    (c : C) (a : A.toDgm.obj c) (hn : A.gr c a < B.gr c (i.base.app c a)) :
    ¬ GrRLP i := by
  intro h
  exact (ne_of_lt hn) ((graded_relative_necessity i h).2.1 c a).symm
theorem exact_target_forces_exact_lift {A B X : GrD T} (p : GrM X B)
    (b : GrM A B) (l : GrM A X)
    (hl : Lift b.base p.base l.base)
    (h : ∀ c x, B.gr c (b.base.app c x) = A.gr c x) :
    ∀ c x, X.gr c (l.base.app c x) = A.gr c x := by
  intro c x
  apply le_antisymm _ (l.law c x)
  have hh := p.law c (l.base.app c x)
  rw [hl,h] at hh
  exact hh

end Graded

section GeneratedGrades
variable {V : Type u} [CompleteLattice V]
theorem forced_grade_from_one_exact (g : V) (S : Set V)
    (hbound : ∀ t ∈ S, t ≤ g) (hex : g ∈ S) : sSup S = g := by
  exact le_antisymm (sSup_le hbound) (le_sSup hex)
theorem forced_grade_iSup {I : Type u} (g : V) (f : I → V)
    (hbound : ∀ i, f i ≤ g) (hex : ∃ i, f i = g) : (⨆ i, f i) = g := by
  obtain ⟨i,hi⟩ := hex
  exact le_antisymm (iSup_le hbound) (hi ▸ le_iSup f i)
theorem exact_grade_retract_action {A B : Type u} (f : A → B) (r : B → A)
    (v : A → V) (w : B → V) (hf : ∀ a, v a ≤ w (f a))
    (hr : ∀ b, w b ≤ v (r b)) (h : ∀ a, r (f a) = a) (a : A) :
    w (f a) = v a := by
  apply le_antisymm _ (hf a)
  have hh := hr (f a)
  rwa [h] at hh
theorem lower_generated_grade_exact {A B D : Type u} {V' : Type u} [CompleteLattice V']
    (v : A → V) (w : B → V) (z : D → V') (degen : A→B) (face : B→A)
    (act : B→D) (T : V→V') (S : Set V')
    (hdeg : ∀ a, v a≤w (degen a)) (hface : ∀ b, w b≤v (face b))
    (hret : ∀ a, face (degen a)=a)
    (a : A) (hact : z (act (degen a)) = T (w (degen a)))
    (hterm : T (v a) ∈ S) (hbound : ∀ s∈S,s≤z (act (degen a))) :
    sSup S = z (act (degen a)) := by
  have he := exact_grade_retract_action degen face v w hdeg hface hret a
  apply forced_grade_from_one_exact _ S hbound
  rwa [hact,he]
theorem natural_sections_grade_independent
    {C : Type u} [Category.{u} C] {L : C → Type u} [∀ c, PartialOrder (L c)]
    {T : Transfer C L} (A : GrD T)
    (s₁ s₂ : Mor A.toDgm (free A.toDgm))
    (h₁ : Retract s₁ (cover A.toDgm)) (h₂ : Retract s₂ (cover A.toDgm))
    (hg : ∀ c x, A.gr c x = (gfree A).gr c (s₁.app c x)) :
    ∀ c x, A.gr c x = (gfree A).gr c (s₂.app c x) := by
  let hmor : GrM A (gfree A) := ⟨s₁,fun c x => le_of_eq (hg c x)⟩
  have hst : gst A := graded_retract_strict hmor (gcover A) h₁ (gfree_strict A)
  intro c x
  have rhs : A.toDgm.act (s₂.app c x).2.2 (s₂.app c x).2.1 = x := h₂ c x
  calc
    A.gr c x = A.gr c (A.toDgm.act (s₂.app c x).2.2 (s₂.app c x).2.1) :=
      congrArg (A.gr c) rhs.symm
    _ = (gfree A).gr c (s₂.app c x) := hst _ _
variable {V' : Type u} [CompleteLattice V']
theorem join_maps_determined_on_generators (G : Set V) (f g : V → V')
    (hgen : ∀ x : V, ∃ S : Set V, S⊆G ∧ sSup S=x)
    (hf : ∀ S : Set V, f (sSup S)=sSup (f '' S))
    (hg : ∀ S : Set V, g (sSup S)=sSup (g '' S))
    (he : ∀ x∈G,f x=g x) : f=g := by
  funext x
  obtain ⟨S,hS,hx⟩ := hgen x
  have hIm : f '' S = g '' S := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,(he a (hS ha)).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,he a (hS ha)⟩
  rw [←hx,hf,hg,hIm]
theorem generated_actions_identify_composition (G : Set V)
    (T1 T2 T12 : V→V)
    (hgen : ∀ x : V, ∃ S : Set V,S⊆G∧sSup S=x)
    (h1 : ∀ S : Set V,T1 (sSup S)=sSup (T1 '' S))
    (h2 : ∀ S : Set V,T2 (sSup S)=sSup (T2 '' S))
    (h12 : ∀ S : Set V,T12 (sSup S)=sSup (T12 '' S))
    (h : ∀ m∈G,T12 m=T2 (T1 m)) :
    T12 = T2 ∘ T1 := by
  apply join_maps_determined_on_generators G T12 (T2 ∘ T1) hgen h12 _ h
  intro S
  simp only [Function.comp_apply,h1,h2,Set.image_image]
theorem generated_action_identity (G : Set V) (T : V→V)
    (hgen : ∀ x : V,∃ S : Set V,S⊆G∧sSup S=x)
    (hT : ∀ S : Set V,T (sSup S)=sSup (T '' S))
    (h : ∀ m∈G,T m=m) : T=id := by
  apply join_maps_determined_on_generators G T id hgen hT _ h
  intro S
  simp
end GeneratedGrades
section MixedBridge
variable {S M : Type u} [PartialOrder S] [PartialOrder M]
variable (act : S→M→M) (H : M→M→S)
variable (hspec : ∀ p x y, act p x≤y ↔ p≤H x y)
omit [PartialOrder S] [PartialOrder M] in
theorem grade_transport_forces_native_scalar_eq {x y y' : M} {p h h' : S}
    (htransport : y=act p x) (hold : y'=act p x)
    (hn : H x y=h) (hn' : H x y'=h') : h=h' := by
  rw [←hn,←hn',htransport,hold]
omit [PartialOrder M] in
theorem grade_transport_violates_native_noncomparison {x y y' : M} {p h h' : S}
    (htransport : y=act p x) (hold : y'=act p x)
    (hn : H x y=h) (hn' : H x y'=h') (hne : ¬h≤h') : False := by
  have he := grade_transport_forces_native_scalar_eq act H htransport hold hn hn'
  exact hne (he ▸ le_rfl)
include hspec in
theorem grade_transport_equation_from_two_bounds {x y : M} {p g : S}
    (hn : H x y = g) (h : y = act p x) : p≤g := by
  rw [←hn,←hspec]
  exact h.symm.le
include hspec in
theorem exact_native_grade_forces_scalar_after_new_element_eq {x y y' : M} {p q : S}
    (hp : H x y=p) (hq : H x y'=q) (he : y=y') : p=q := by
  apply le_antisymm
  · have h₁ : act p x≤y := (hspec p x y).mpr (hp.symm ▸ le_rfl)
    rw [he] at h₁
    exact hq ▸ (hspec p x y').mp h₁
  · have h₂ : act q x≤y' := (hspec q x y').mpr (hq.symm ▸ le_rfl)
    rw [←he] at h₂
    exact hp ▸ (hspec q x y).mp h₂
end MixedBridge

end HigherRecord
