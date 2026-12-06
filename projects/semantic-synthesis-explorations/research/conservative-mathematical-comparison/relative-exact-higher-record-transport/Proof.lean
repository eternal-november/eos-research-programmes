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


def repr (c : C) : Dgm C where
  obj d := c ⟶ d
  act f g := g ≫ f
  act_id := by intro d f; simp
  act_comp := by intros; simp [Category.assoc]
theorem repr_projective (c : C) : Proj (repr c) := by
  intro X Y p hp f
  obtain ⟨x,hx⟩ := hp c (f.app c (𝟙 c))
  refine ⟨⟨fun _ a => X.act a x,?_⟩,?_⟩
  · intro a b g h
    exact X.act_comp h g x
  · intro d a
    change p.app d (X.act a x) = f.app d a
    rw [p.nat,hx,← f.nat]
    change f.app d (𝟙 c ≫ a) = f.app d a
    simp
variable {K : Type u} [Category.{u} K]
def restr (F : K⥤C) (D : Dgm C) : Dgm K where
  obj c := D.obj (F.obj c)
  act f := D.act (F.map f)
  act_id := by intro c x; rw [F.map_id,D.act_id]
  act_comp := by intro c d e f g x; rw [F.map_comp,D.act_comp]
def restrMap (F : K⥤C) {D E : Dgm C} (f : Mor D E) : Mor (restr F D) (restr F E) :=
  ⟨fun c => f.app (F.obj c),by intro c d a x; exact f.nat (F.map a) x⟩
theorem restr_retract (F : K⥤C) {D E : Dgm C} (s : Mor D E) (r : Mor E D)
    (h : Retract s r) : Retract (restrMap F s) (restrMap F r) :=
  fun c x => h (F.obj c) x
def reprInFree (D : Dgm C) (c : C) (x : D.obj c) : Mor (repr c) (free D) :=
  ⟨fun _ f => ⟨c,x,f⟩,by intros; rfl⟩
theorem restr_free_projective (F : K⥤C) (D : Dgm C)
    (h : ∀ c : C, Proj (restr F (repr c))) :
    Proj (restr F (free D)) := by
  classical
  intro X Y p hp f
  have he : ∀ c (x : D.obj c), ∃ l : Mor (restr F (repr c)) X,
      Lift (mcomp (restrMap F (reprInFree D c x)) f) p l :=
    fun c x => h c X Y p hp (mcomp (restrMap F (reprInFree D c x)) f)
  choose l hl using he
  refine ⟨⟨fun k a => (l a.1 a.2.1).app k a.2.2,?_⟩,?_⟩
  · intro k m g a
    exact (l a.1 a.2.1).nat g a.2.2
  · intro k a
    exact hl a.1 a.2.1 k a.2.2
theorem restriction_projective_iff (F : K⥤C) :
    (∀ D : Dgm C, Proj D → Proj (restr F D)) ↔
      (∀ c : C, Proj (restr F (repr c))) := by
  constructor
  · intro h c
    exact h (repr c) (repr_projective c)
  · intro h D hp
    obtain ⟨s,hs⟩ := (projective_iff_free_section D).mp hp
    exact retract_proj (restrMap F s) (restrMap F (cover D))
      (restr_retract F s (cover D) hs) (restr_free_projective F D h)

end Diagrams
section GroupDefects
variable {G A B : Type u} [Group G] [MulAction G A]
theorem free_coordinate_no_stabilizer (s : A → G × B)
    (hs : ∀ g x, (s (g • x)).1 = g * (s x).1)
    {g : G} {x : A} (hg : g • x = x) : g = 1 := by
  have he := hs g x
  rw [hg] at he
  have hh : 1 * (s x).1 = g * (s x).1 := by simpa using he
  exact (mul_right_cancel hh).symm
theorem no_free_coordinate_for_fixed (s : A → G × B)
    (hs : ∀ g x, (s (g • x)).1 = g * (s x).1)
    (x : A) (g : G) (hne : g ≠ 1) (hfix : ∀ a : G, a • x = x) : False :=
  hne (free_coordinate_no_stabilizer s hs (hfix g))
def actFresh (g : G) : A ⊕ (G × B) → A ⊕ (G × B) :=
  Sum.map (fun x => g • x) (fun x => (g*x.1,x.2))
theorem fresh_fixed_iff (g : G) (hne : g ≠ 1) (x : A ⊕ (G × B)) :
    actFresh g x = x ↔ ∃ a : A, x = Sum.inl a ∧ g • a = a := by
  cases x with
  | inl a =>
    simp [actFresh]
  | inr z =>
    constructor
    · intro h
      exfalso
      apply hne
      have he : g*z.1 = z.1 := congrArg Prod.fst (Sum.inr.inj h)
      exact mul_right_cancel (show g*z.1 = 1*z.1 by simpa using he)
    · rintro ⟨a,h,_⟩
      cases h
theorem common_fixed_old (g : G) (hne : g ≠ 1) (x : A ⊕ (G × B))
    (h : ∀ a : G, actFresh a x = x) :
    ∃ a : A, x = Sum.inl a ∧ ∀ k : G, k • a = a := by
  obtain ⟨a,ha,_⟩ := (fresh_fixed_iff g hne x).mp (h g)
  refine ⟨a,ha,?_⟩
  intro k
  have hk := h k
  rw [ha] at hk
  exact Sum.inl.inj hk
end GroupDefects
section DegreeLaw
theorem product_nondegenerate_bound (r n k : Nat)
    (a : Fin (r+1) → Fin (n+1)) (b : Fin (r+1) → Fin (k+1))
    (ha : Monotone a) (hb : Monotone b) (h : Function.Injective (fun i => (a i,b i))) :
    r ≤ n+k := by
  let f : Fin (r+1) → Fin (n+k+1) := fun i =>
    ⟨(a i).val+(b i).val,by have t := (a i).isLt; have u := (b i).isLt; omega⟩
  have hm : StrictMono f := by
    intro i j hij
    have hai : (a i).val ≤ (a j).val := ha hij.le
    have hbi : (b i).val ≤ (b j).val := hb hij.le
    have hne : ¬ ((a i).val = (a j).val ∧ (b i).val = (b j).val) := by
      rintro ⟨h1,h2⟩
      exact (ne_of_lt hij) (h (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    change (a i).val+(b i).val < (a j).val+(b j).val
    omega
  have hh := Fintype.card_le_of_injective f hm.injective
  simpa using hh
def pathA (n k : Nat) (i : Fin (n+k+1)) : Fin (n+1) :=
  ⟨min i.val n,by omega⟩
def pathB (n k : Nat) (i : Fin (n+k+1)) : Fin (k+1) :=
  ⟨i.val-n,by have hh := i.isLt; omega⟩
theorem path_projection_sum (n k : Nat) (i : Fin (n+k+1)) :
    (pathA n k i).val+(pathB n k i).val = i.val := by
  simp [pathA,pathB]
  omega
theorem path_pair_injective (n k : Nat) :
    Function.Injective (fun i => (pathA n k i,pathB n k i)) := by
  intro i j h
  apply Fin.ext
  rw [←path_projection_sum n k i,←path_projection_sum n k j]
  exact congrArg (fun p : Fin (n+1) × Fin (k+1) => p.1.val+p.2.val) h
theorem pathA_monotone (n k : Nat) : Monotone (pathA n k) := by
  intro i j h
  change min i.val n ≤ min j.val n
  exact min_le_min h le_rfl
theorem pathB_monotone (n k : Nat) : Monotone (pathB n k) := by
  intro i j h
  change i.val-n ≤ j.val-n
  exact Nat.sub_le_sub_right h n
theorem finite_grade_choices (n : Nat) : ∃ k : Nat, n ≤ k := ⟨n,le_rfl⟩
theorem no_compatible_infinite_grade_choices :
    ¬ ∃ a : Nat → Nat, (∀ n, n ≤ a n) ∧ (∀ n, a (n+1) = a n) := by
  rintro ⟨a,ha,hc⟩
  have hh : ∀ n, a n = a 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hc,ih]
  have hh' := ha (a 0+1)
  rw [hh (a 0+1)] at hh'
  omega
end DegreeLaw
end HigherRecord