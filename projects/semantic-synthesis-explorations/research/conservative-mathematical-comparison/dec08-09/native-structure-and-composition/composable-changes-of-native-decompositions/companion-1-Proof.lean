import Mathlib
open CategoryTheory
universe u v w
namespace Change
structure ScopeSys (C : Type u) [Category.{v} C] (I : Type w) [Preorder I] where
  obj : I → C
  inc : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j)
  inc_id : ∀ i, inc (le_refl i) = 𝟙 (obj i)
  inc_comp : ∀ {i j k : I} (h : i ≤ j) (k' : j ≤ k),
    inc h ≫ inc k' = inc (le_trans h k')

structure Cert {C : Type u} [Category.{v} C]
    {I J : Type w} [Preorder I] [Preorder J]
    (D : ScopeSys C I) (E : ScopeSys C J) where
  scope : I → J
  mono : Monotone scope
  map : ∀ i, D.obj i ⟶ E.obj (scope i)
  natural : ∀ {i j : I} (h : i ≤ j),
    map i ≫ E.inc (mono h) = D.inc h ≫ map j

variable {C : Type u} [Category.{v} C]
variable {I J K L : Type w} [Preorder I] [Preorder J] [Preorder K] [Preorder L]
variable {D : ScopeSys C I} {E : ScopeSys C J} {H : ScopeSys C K} {P : ScopeSys C L}

def Cert.id (D : ScopeSys C I) : Cert D D where
  scope := fun i => i
  mono := fun _ _ h => h
  map := fun _ => 𝟙 _
  natural := by intro i j h; simp

def Cert.comp (f : Cert D E) (g : Cert E H) : Cert D H where
  scope := g.scope ∘ f.scope
  mono := g.mono.comp f.mono
  map := fun i => f.map i ≫ g.map (f.scope i)
  natural := by
    intro i j h
    change (f.map i ≫ g.map (f.scope i)) ≫ H.inc (g.mono (f.mono h)) =
      D.inc h ≫ (f.map j ≫ g.map (f.scope j))
    rw [Category.assoc, g.natural (f.mono h), ← Category.assoc, f.natural h, Category.assoc]

theorem cert_ext (f g : Cert D E) (hs : f.scope = g.scope)
    (hm : ∀ i, HEq (f.map i) (g.map i)) : f = g := by
  cases f with
  | mk fs fp fm fn =>
    cases g with
    | mk gs gp gm gn =>
      cases hs
      have h : fm = gm := by
        funext i
        exact eq_of_heq (hm i)
      subst gm
      rfl

theorem id_comp (f : Cert D E) : (Cert.id D).comp f = f := by
  apply cert_ext
  · rfl
  · intro i
    apply heq_of_eq
    change 𝟙 (D.obj i) ≫ f.map i = f.map i
    simp

theorem comp_id (f : Cert D E) : f.comp (Cert.id E) = f := by
  apply cert_ext
  · rfl
  · intro i
    apply heq_of_eq
    change f.map i ≫ 𝟙 (E.obj (f.scope i)) = f.map i
    simp

theorem comp_assoc (f : Cert D E) (g : Cert E H) (h : Cert H P) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply cert_ext
  · rfl
  · intro i
    apply heq_of_eq
    change (f.map i ≫ g.map (f.scope i)) ≫ h.map (g.scope (f.scope i)) =
      f.map i ≫ (g.map (f.scope i) ≫ h.map (g.scope (f.scope i)))
    rw [Category.assoc]

def Enlarges (f g : Cert D E) : Prop :=
  ∃ h : ∀ i, f.scope i ≤ g.scope i, ∀ i, f.map i ≫ E.inc (h i) = g.map i

theorem enlarges_refl (f : Cert D E) : Enlarges f f := by
  refine ⟨fun i => le_refl _, ?_⟩
  intro i
  rw [E.inc_id, Category.comp_id]

theorem enlarges_trans {f g h : Cert D E}
    (hfg : Enlarges f g) (hgh : Enlarges g h) : Enlarges f h := by
  obtain ⟨p, hp⟩ := hfg
  obtain ⟨q, hq⟩ := hgh
  refine ⟨fun i => le_trans (p i) (q i), ?_⟩
  intro i
  rw [← E.inc_comp (p i) (q i), ← Category.assoc, hp, hq]

theorem enlarges_comp_right {f f' : Cert D E} (hf : Enlarges f f') (g : Cert E H) :
    Enlarges (f.comp g) (f'.comp g) := by
  obtain ⟨leS, heq⟩ := hf
  refine ⟨fun i => g.mono (leS i), ?_⟩
  intro i
  change (f.map i ≫ g.map (f.scope i)) ≫ H.inc (g.mono (leS i)) =
    f'.map i ≫ g.map (f'.scope i)
  rw [Category.assoc, g.natural (leS i), ← Category.assoc, heq]

theorem enlarges_comp_left (f : Cert D E) {g g' : Cert E H} (hg : Enlarges g g') :
    Enlarges (f.comp g) (f.comp g') := by
  obtain ⟨leS, heq⟩ := hg
  refine ⟨fun i => leS (f.scope i), ?_⟩
  intro i
  change (f.map i ≫ g.map (f.scope i)) ≫ H.inc (leS (f.scope i)) =
    f.map i ≫ g'.map (f.scope i)
  rw [Category.assoc, heq]

theorem enlarges_comp {f f' : Cert D E} {g g' : Cert E H}
    (hf : Enlarges f f') (hg : Enlarges g g') : Enlarges (f.comp g) (f'.comp g') :=
  enlarges_trans (enlarges_comp_right hf g) (enlarges_comp_left f' hg)

structure Global (D : ScopeSys C I) where
  obj : C
  leg : ∀ i, D.obj i ⟶ obj
  compatible : ∀ {i j} (h : i ≤ j), D.inc h ≫ leg j = leg i
  desc : ∀ {A : C} (m : ∀ i, D.obj i ⟶ A),
    (∀ {i j} (h : i ≤ j), D.inc h ≫ m j = m i) → (obj ⟶ A)
  fac : ∀ {A : C} (m : ∀ i, D.obj i ⟶ A)
    (h : ∀ {i j} (l : i ≤ j), D.inc l ≫ m j = m i) (i : I),
    leg i ≫ desc m h = m i
  unique : ∀ {A : C} {f g : obj ⟶ A}, (∀ i, leg i ≫ f = leg i ≫ g) → f = g

def realize (d : Global D) (e : Global E) (f : Cert D E) : d.obj ⟶ e.obj :=
  d.desc (fun i => f.map i ≫ e.leg (f.scope i)) (by
    intro i j h
    rw [← Category.assoc, ← f.natural h, Category.assoc, e.compatible])

theorem realize_fac (d : Global D) (e : Global E) (f : Cert D E) (i : I) :
    d.leg i ≫ realize d e f = f.map i ≫ e.leg (f.scope i) := by
  apply d.fac
  intro i j h
  rw [← Category.assoc, ← f.natural h, Category.assoc, e.compatible]

theorem realize_id (d : Global D) : realize d d (Cert.id D) = 𝟙 d.obj := by
  apply d.unique
  intro i
  rw [realize_fac]
  change 𝟙 (D.obj i) ≫ d.leg i = d.leg i ≫ 𝟙 d.obj
  simp

theorem realize_comp (d : Global D) (e : Global E) (h : Global H)
    (f : Cert D E) (g : Cert E H) :
    realize d h (f.comp g) = realize d e f ≫ realize e h g := by
  apply d.unique
  intro i
  rw [realize_fac, ← Category.assoc, realize_fac, Category.assoc, realize_fac]
  change (f.map i ≫ g.map (f.scope i)) ≫ h.leg (g.scope (f.scope i)) =
      f.map i ≫ (g.map (f.scope i) ≫ h.leg (g.scope (f.scope i)))
  rw [Category.assoc]

theorem enlarged_realization (d : Global D) (e : Global E) {f g : Cert D E}
    (h : Enlarges f g) : realize d e f = realize d e g := by
  obtain ⟨s, hs⟩ := h
  apply d.unique; intro i
  rw [realize_fac, realize_fac, ← hs i, Category.assoc, e.compatible]

end Change

namespace Change
open CategoryTheory
variable {C : Type u} [Category.{v} C]

structure Diagram (C : Type u) [Category.{v} C] where
  V : Type w
  E : Type w
  chart : V → C
  seam : E → C
  left : E → V
  right : E → V
  s : ∀ e, seam e ⟶ chart (left e)
  t : ∀ e, seam e ⟶ chart (right e)

structure Region (d : Diagram.{u,v,w} C) where
  V : Set d.V
  E : Set d.E
  left_mem : ∀ e ∈ E, d.left e ∈ V
  right_mem : ∀ e ∈ E, d.right e ∈ V

def Region.Fits {d : Diagram.{u,v,w} C} (R S : Region d) : Prop :=
  R.V ⊆ S.V ∧ R.E ⊆ S.E

def Region.union {d : Diagram.{u,v,w} C} (R S : Region d) : Region d where
  V := R.V ∪ S.V
  E := R.E ∪ S.E
  left_mem := by
    intro e h
    rcases h with h|h
    · exact Or.inl (R.left_mem e h)
    · exact Or.inr (S.left_mem e h)
  right_mem := by
    intro e h
    rcases h with h|h
    · exact Or.inl (R.right_mem e h)
    · exact Or.inr (S.right_mem e h)

def Region.inter {d : Diagram.{u,v,w} C} (R S : Region d) : Region d where
  V := R.V ∩ S.V
  E := R.E ∩ S.E
  left_mem := fun e h => ⟨R.left_mem e h.1, S.left_mem e h.2⟩
  right_mem := fun e h => ⟨R.right_mem e h.1, S.right_mem e h.2⟩

def Region.all (d : Diagram.{u,v,w} C) : Region d where
  V := Set.univ
  E := Set.univ
  left_mem := fun _ _ => Set.mem_univ _
  right_mem := fun _ _ => Set.mem_univ _

structure Records {d : Diagram.{u,v,w} C} (R : Region d) (T : C) where
  leg : ∀ i : R.V, d.chart i.1 ⟶ T
  compatible : ∀ e : R.E,
    d.s e.1 ≫ leg ⟨d.left e.1, R.left_mem e.1 e.2⟩ =
    d.t e.1 ≫ leg ⟨d.right e.1, R.right_mem e.1 e.2⟩

theorem record_ext {d : Diagram.{u,v,w} C} {R : Region d} {T : C}
    (a b : Records R T) (h : ∀ i, a.leg i = b.leg i) : a = b := by
  cases a with
  | mk al ac =>
    cases b with
    | mk bl bc =>
      have eq : al = bl := funext h
      subst bl
      rfl

def Records.restrict {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records S T) (h : R.Fits S) : Records R T where
  leg := fun i => a.leg ⟨i.1, h.1 i.2⟩
  compatible := fun e => a.compatible ⟨e.1, h.2 e.2⟩

def Records.post {d : Diagram.{u,v,w} C} {R : Region d} {T U : C}
    (a : Records R T) (f : T ⟶ U) : Records R U where
  leg := fun i => a.leg i ≫ f
  compatible := by
    intro e
    simp only [← Category.assoc, a.compatible e]

structure Assembly {d : Diagram.{u,v,w} C} (R : Region d) where
  obj : C
  cone : Records R obj
  desc : ∀ {T : C}, Records R T → (obj ⟶ T)
  fac : ∀ {T : C} (a : Records R T) (i : R.V), cone.leg i ≫ desc a = a.leg i
  unique : ∀ {T : C} {f g : obj ⟶ T}, (∀ i, cone.leg i ≫ f = cone.leg i ≫ g) → f = g

def Assembly.inc {d : Diagram.{u,v,w} C} {R S : Region d}
    (a : Assembly R) (b : Assembly S) (h : R.Fits S) : a.obj ⟶ b.obj :=
  a.desc (b.cone.restrict h)

theorem inc_fac {d : Diagram.{u,v,w} C} {R S : Region d}
    (a : Assembly R) (b : Assembly S) (h : R.Fits S) (i : R.V) :
    a.cone.leg i ≫ a.inc b h = b.cone.leg ⟨i.1, h.1 i.2⟩ :=
  a.fac _ _

theorem assembly_records {d : Diagram.{u,v,w} C} {R : Region d}
    (a : Assembly R) (T : C) : Nonempty ((a.obj ⟶ T) ≃ Records R T) := by
  refine ⟨{ toFun := fun f => a.cone.post f
            invFun := a.desc
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro f
    apply a.unique
    intro i
    exact a.fac (a.cone.post f) i
  · intro r
    apply record_ext
    intro i
    exact a.fac r i

def Region.inl {d : Diagram.{u,v,w} C} (R S : Region d) : R.Fits (R.union S) :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

def Region.inr {d : Diagram.{u,v,w} C} (R S : Region d) : S.Fits (R.union S) :=
  ⟨fun _ h => Or.inr h, fun _ h => Or.inr h⟩

def Region.il {d : Diagram.{u,v,w} C} (R S : Region d) : (R.inter S).Fits R :=
  ⟨fun _ h => h.1, fun _ h => h.1⟩

def Region.ir {d : Diagram.{u,v,w} C} (R S : Region d) : (R.inter S).Fits S :=
  ⟨fun _ h => h.2, fun _ h => h.2⟩

noncomputable def unionLeg {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T) (i : (R.union S).V) :
    d.chart i.1 ⟶ T := by
  classical
  exact if h : i.1 ∈ R.V then a.leg ⟨i.1, h⟩ else
    b.leg ⟨i.1, i.2.resolve_left h⟩

theorem unionLeg_l {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T) (i : (R.union S).V) (h : i.1 ∈ R.V) :
    unionLeg a b i = a.leg ⟨i.1,h⟩ := by
  unfold unionLeg
  rw [dif_pos h]

theorem unionLeg_r {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T)
    (h : a.restrict (R.il S) = b.restrict (R.ir S))
    (i : (R.union S).V) (hr : i.1 ∈ S.V) :
    unionLeg a b i = b.leg ⟨i.1,hr⟩ := by
  classical
  unfold unionLeg
  split
  · rename_i hl
    exact congrArg (fun r : Records (R.inter S) T => r.leg ⟨i.1,hl,hr⟩) h
  · rfl

noncomputable def unionRecord {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T)
    (h : a.restrict (R.il S) = b.restrict (R.ir S)) : Records (R.union S) T where
  leg := unionLeg a b
  compatible := by
    intro e
    rcases e.2 with el|er
    · rw [unionLeg_l _ _ _ (R.left_mem e.1 el), unionLeg_l _ _ _ (R.right_mem e.1 el)]
      exact a.compatible ⟨e.1,el⟩
    · rw [unionLeg_r _ _ h _ (S.left_mem e.1 er), unionLeg_r _ _ h _ (S.right_mem e.1 er)]
      exact b.compatible ⟨e.1,er⟩

theorem unionRecord_l {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T)
    (h : a.restrict (R.il S) = b.restrict (R.ir S)) :
    (unionRecord a b h).restrict (R.inl S) = a := by
  apply record_ext
  intro i
  exact unionLeg_l a b _ i.2

theorem unionRecord_r {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T)
    (h : a.restrict (R.il S) = b.restrict (R.ir S)) :
    (unionRecord a b h).restrict (R.inr S) = b := by
  apply record_ext
  intro i
  exact unionLeg_r a b h _ i.2

theorem unionRecord_unique {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a b : Records (R.union S) T)
    (hl : a.restrict (R.inl S) = b.restrict (R.inl S))
    (hr : a.restrict (R.inr S) = b.restrict (R.inr S)) : a = b := by
  apply record_ext
  intro i
  rcases i.2 with h|h
  · exact congrArg (fun r : Records R T => r.leg ⟨i.1,h⟩) hl
  · exact congrArg (fun r : Records S T => r.leg ⟨i.1,h⟩) hr

theorem union_gluing {d : Diagram.{u,v,w} C} {R S : Region d} {T : C}
    (a : Records R T) (b : Records S T) :
    (∃! r : Records (R.union S) T, r.restrict (R.inl S) = a ∧ r.restrict (R.inr S) = b) ↔
    a.restrict (R.il S) = b.restrict (R.ir S) := by
  constructor
  · rintro ⟨r, ⟨hl,hr⟩, _⟩
    rw [← hl, ← hr]
    rfl
  · intro h
    refine ⟨unionRecord a b h, ⟨unionRecord_l a b h,unionRecord_r a b h⟩,?_⟩
    intro c hc
    exact unionRecord_unique c _ (hc.1.trans (unionRecord_l a b h).symm)
      (hc.2.trans (unionRecord_r a b h).symm)

end Change

namespace Change
open CategoryTheory
variable {C : Type u} [Category.{v} C]
variable {J : Type w} [SemilatticeSup J]
variable {E : ScopeSys C J} {d : Diagram.{u,v,w} C}

structure LocalCert (d : Diagram.{u,v,w} C) (E : ScopeSys C J) where
  node : d.V → J
  edge : d.E → J
  uMap : ∀ i, d.chart i ⟶ E.obj (node i)
  ls : ∀ e, node (d.left e) ≤ edge e
  rs : ∀ e, node (d.right e) ≤ edge e
  eq : ∀ e,
    (d.s e ≫ uMap (d.left e)) ≫ E.inc (ls e) =
    (d.t e ≫ uMap (d.right e)) ≫ E.inc (rs e)

theorem LocalCert.edgeAt (F : LocalCert d E) (e : d.E) (k : J) (h : F.edge e ≤ k) :
    (d.s e ≫ F.uMap (d.left e)) ≫ E.inc (le_trans (F.ls e) h) =
    (d.t e ≫ F.uMap (d.right e)) ≫ E.inc (le_trans (F.rs e) h) := by
  rw [← E.inc_comp (F.ls e) h, ← Category.assoc, F.eq e, Category.assoc, E.inc_comp]

def LocalCert.record (F : LocalCert d E) (R : Region d) (j : J)
    (hN : ∀ i ∈ R.V, F.node i ≤ j) (hE : ∀ e ∈ R.E, F.edge e ≤ j) :
    Records R (E.obj j) where
  leg := fun i => F.uMap i.1 ≫ E.inc (hN i.1 i.2)
  compatible := by
    intro e
    simp only [← Category.assoc]
    exact F.edgeAt e.1 j (hE e.1 e.2)

def LocalCert.localMap (F : LocalCert d E) {R : Region d} (A : Assembly R) (j : J)
    (hN : ∀ i ∈ R.V, F.node i ≤ j) (hE : ∀ e ∈ R.E, F.edge e ≤ j) :
    A.obj ⟶ E.obj j := A.desc (F.record R j hN hE)

theorem LocalCert.mapFac (F : LocalCert d E) {R : Region d} (A : Assembly R) (j : J)
    (hN : ∀ i ∈ R.V, F.node i ≤ j) (hE : ∀ e ∈ R.E, F.edge e ≤ j) (i : R.V) :
    A.cone.leg i ≫ F.localMap A j hN hE = F.uMap i.1 ≫ E.inc (hN i.1 i.2) :=
  A.fac _ i

theorem LocalCert.mapNatural (F : LocalCert d E) {R S : Region d}
    (A : Assembly R) (B : Assembly S) (r : R.Fits S) {j k : J} (h : j ≤ k)
    (hN : ∀ i ∈ R.V, F.node i ≤ j) (hE : ∀ e ∈ R.E, F.edge e ≤ j)
    (hN' : ∀ i ∈ S.V, F.node i ≤ k) (hE' : ∀ e ∈ S.E, F.edge e ≤ k) :
    F.localMap A j hN hE ≫ E.inc h = A.inc B r ≫ F.localMap B k hN' hE' := by
  apply A.unique
  intro i
  rw [← Category.assoc, F.mapFac, Category.assoc, E.inc_comp]
  rw [← Category.assoc, inc_fac, F.mapFac]

def LocalEnlarge (F G : LocalCert d E) : Prop :=
  (∀ e, F.edge e ≤ G.edge e) ∧
  ∃ h : ∀ i, F.node i ≤ G.node i, ∀ i, F.uMap i ≫ E.inc (h i) = G.uMap i

theorem LocalCert.commonEnlarge (F G : LocalCert d E)
    (h : ∀ i, ∃ k : J, ∃ a : F.node i ≤ k, ∃ b : G.node i ≤ k,
      F.uMap i ≫ E.inc a = G.uMap i ≫ E.inc b) :
    ∃ H : LocalCert d E, LocalEnlarge F H ∧ LocalEnlarge G H := by
  classical
  let n (i : d.V) : J := Classical.choose (h i)
  have h' (i : d.V) : ∃ a : F.node i ≤ n i, ∃ b : G.node i ≤ n i,
      F.uMap i ≫ E.inc a = G.uMap i ≫ E.inc b := Classical.choose_spec (h i)
  have hF (i : d.V) : F.node i ≤ n i := Classical.choose (h' i)
  have h'' (i : d.V) : ∃ b : G.node i ≤ n i,
      F.uMap i ≫ E.inc (hF i) = G.uMap i ≫ E.inc b := Classical.choose_spec (h' i)
  have hG (i : d.V) : G.node i ≤ n i := Classical.choose (h'' i)
  have heq (i : d.V) : F.uMap i ≫ E.inc (hF i) = G.uMap i ≫ E.inc (hG i) :=
    Classical.choose_spec (h'' i)
  let m (e : d.E) : J := (F.edge e ⊔ G.edge e) ⊔ (n (d.left e) ⊔ n (d.right e))
  have hnL (e : d.E) : n (d.left e) ≤ m e := le_trans le_sup_left le_sup_right
  have hnR (e : d.E) : n (d.right e) ≤ m e := le_trans le_sup_right le_sup_right
  have hmF (e : d.E) : F.edge e ≤ m e := le_trans le_sup_left le_sup_left
  have hmG (e : d.E) : G.edge e ≤ m e := le_trans le_sup_right le_sup_left
  let H : LocalCert d E := {
    node := n
    edge := m
    uMap := fun i => F.uMap i ≫ E.inc (hF i)
    ls := hnL
    rs := hnR
    eq := by
      intro e
      simp only [← Category.assoc]
      have leftEq : ((d.s e ≫ F.uMap (d.left e)) ≫ E.inc (hF (d.left e))) ≫ E.inc (hnL e) =
          (d.s e ≫ F.uMap (d.left e)) ≫ E.inc (le_trans (F.ls e) (hmF e)) := by
        rw [Category.assoc, E.inc_comp]
      have rightEq : ((d.t e ≫ F.uMap (d.right e)) ≫ E.inc (hF (d.right e))) ≫ E.inc (hnR e) =
          (d.t e ≫ F.uMap (d.right e)) ≫ E.inc (le_trans (F.rs e) (hmF e)) := by
        rw [Category.assoc, E.inc_comp]
      rw [leftEq, rightEq]
      exact F.edgeAt e (m e) (hmF e) }
  exact ⟨H, ⟨hmF, hF, fun _ => rfl⟩, ⟨hmG, hG, fun i => (heq i).symm⟩⟩

theorem LocalCert.commonEnlarge_iff (F G : LocalCert d E) :
    (∃ H : LocalCert d E, LocalEnlarge F H ∧ LocalEnlarge G H) ↔
    (∀ i, ∃ k : J, ∃ a : F.node i ≤ k, ∃ b : G.node i ≤ k,
      F.uMap i ≫ E.inc a = G.uMap i ≫ E.inc b) := by
  constructor
  · rintro ⟨H, hF, hG⟩ i
    obtain ⟨_, h1, h2⟩ := hF
    obtain ⟨_, h3, h4⟩ := hG
    exact ⟨H.node i, h1 i, h3 i, (h2 i).trans (h4 i).symm⟩
  · exact F.commonEnlarge G

theorem LocalCert.ofRelativeFactor (g : Global E) (A : Assembly (Region.all d))
    (f : A.obj ⟶ g.obj)
    (factor : ∀ i : d.V, ∃ k : J, ∃ m : d.chart i ⟶ E.obj k,
      m ≫ g.leg k = A.cone.leg ⟨i, Set.mem_univ _⟩ ≫ f)
    (eqLocal : ∀ (e : d.E) (j k : J)
      (a : d.seam e ⟶ E.obj j) (b : d.seam e ⟶ E.obj k),
      a ≫ g.leg j = b ≫ g.leg k →
      ∃ t : J, ∃ hj : j ≤ t, ∃ hk : k ≤ t, a ≫ E.inc hj = b ≫ E.inc hk) :
    ∃ F : LocalCert d E, ∀ i : d.V,
      F.uMap i ≫ g.leg (F.node i) = A.cone.leg ⟨i, Set.mem_univ _⟩ ≫ f := by
  classical
  choose n m hm using factor
  have hE (e : d.E) :
      (d.s e ≫ m (d.left e)) ≫ g.leg (n (d.left e)) =
      (d.t e ≫ m (d.right e)) ≫ g.leg (n (d.right e)) := by
    simp only [Category.assoc, hm]
    simpa only [Category.assoc] using congrArg (fun x => x ≫ f) (A.cone.compatible ⟨e,Set.mem_univ _⟩)
  have h' (e : d.E) := eqLocal e _ _ _ _ (hE e)
  choose k a b hk using h'
  exact ⟨⟨n,k,m,a,b,hk⟩, hm⟩

end Change

namespace Change
open CategoryTheory
variable {C : Type u} [Category.{v} C]

theorem alias_unique_ext {d : Diagram.{u,v,w} C} {R S : Region d}
    (A : Assembly R) (r : R.Fits S) {T : C} (c : Records S T) :
    ∃! f : A.obj ⟶ T, ∀ i, A.cone.leg i ≫ f = c.leg ⟨i.1,r.1 i.2⟩ := by
  refine ⟨A.desc (c.restrict r), fun i => A.fac _ i, ?_⟩
  intro g hg
  apply A.unique
  intro i
  exact (hg i).trans (A.fac (c.restrict r) i).symm

theorem inherited_iff {d : Diagram.{u,v,w} C} {R : Region d}
    (A : Assembly R) {X Y T : C} (f : A.obj ⟶ X) (g : A.obj ⟶ Y)
    (l : X ⟶ T) (r : Y ⟶ T) :
    f ≫ l = g ≫ r ↔ ∀ p, (A.cone.leg p ≫ f) ≫ l = (A.cone.leg p ≫ g) ≫ r := by
  constructor
  · intro h p
    simpa only [Category.assoc] using congrArg (fun x => A.cone.leg p ≫ x) h
  · intro h
    apply A.unique
    intro p
    simpa only [Category.assoc] using h p

structure FlatAliasRecords {d : Diagram.{u,v,w} C} {R : Region d} (A : Assembly R)
    {X Y : C} (f : A.obj ⟶ X) (g : A.obj ⟶ Y) (T : C)
    (U V : R.V → C) (u : ∀ i, d.chart i.1 ⟶ U i) (v' : ∀ i, d.chart i.1 ⟶ V i)
    (a : ∀ i, U i ⟶ X) (b : ∀ i, V i ⟶ Y) where
  l : X ⟶ T
  r : Y ⟶ T
  aliasL : ∀ i, U i ⟶ T
  aliasR : ∀ i, V i ⟶ T
  anchorL : ∀ i, aliasL i = a i ≫ l
  anchorR : ∀ i, aliasR i = b i ≫ r
  seam : ∀ i, u i ≫ aliasL i = v' i ≫ aliasR i

theorem flat_alias_equiv {d : Diagram.{u,v,w} C} {R : Region d} (A : Assembly R)
    {X Y T : C} (f : A.obj ⟶ X) (g : A.obj ⟶ Y)
    (U V : R.V → C) (u : ∀ i, d.chart i.1 ⟶ U i) (v' : ∀ i, d.chart i.1 ⟶ V i)
    (a : ∀ i, U i ⟶ X) (b : ∀ i, V i ⟶ Y)
    (ha : ∀ i, u i ≫ a i = A.cone.leg i ≫ f)
    (hb : ∀ i, v' i ≫ b i = A.cone.leg i ≫ g) :
    Nonempty (FlatAliasRecords A f g T U V u v' a b ≃
      {p : (X ⟶ T) × (Y ⟶ T) // f ≫ p.1 = g ≫ p.2}) := by
  refine ⟨{ toFun := fun q => ⟨(q.l,q.r), ?_⟩
            invFun := fun p => ⟨p.1.1,p.1.2,fun i => a i ≫ p.1.1,fun i => b i ≫ p.1.2,
              fun _ => rfl,fun _ => rfl,?_⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · apply (inherited_iff A f g q.l q.r).mpr
    intro i
    rw [← ha i, ← hb i, Category.assoc, Category.assoc, ← q.anchorL i, ← q.anchorR i]
    exact q.seam i
  · intro i
    change u i ≫ (a i ≫ p.1.1) = v' i ≫ (b i ≫ p.1.2)
    simp only [← Category.assoc, ha, hb]
    simpa only [Category.assoc] using congrArg (fun x => A.cone.leg i ≫ x) p.2
  · intro q
    cases q with
    | mk l r al ar hL hR hS =>
      have hl : al = fun i => a i ≫ l := funext hL
      have hr : ar = fun i => b i ≫ r := funext hR
      subst al
      subst ar
      rfl
  · intro p
    rfl

theorem local_interchange_seam {d : Diagram.{u,v,w} C} {R : Region d}
    (A : Assembly R) {B T : C} (m : B ⟶ A.obj) (l r : A.obj ⟶ T)
    (leftRight : ∀ i, A.cone.leg i ≫ l = A.cone.leg i ≫ r)
    (oldLeft oldRight : B ⟶ T)
    (hL : m ≫ l = oldLeft) (hR : m ≫ r = oldRight) :
    oldLeft = oldRight := by
  rw [← hL, ← hR, A.unique leftRight]

structure SpanAssembly {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y) where
  obj : C
  i : X ⟶ obj
  j : Y ⟶ obj
  matchLeg : f ≫ i = g ≫ j
  desc : ∀ {T : C} (l : X ⟶ T) (r : Y ⟶ T), f ≫ l = g ≫ r → (obj ⟶ T)
  facL : ∀ {T} (l : X ⟶ T) (r : Y ⟶ T) (h : f ≫ l = g ≫ r), i ≫ desc l r h = l
  facR : ∀ {T} (l : X ⟶ T) (r : Y ⟶ T) (h : f ≫ l = g ≫ r), j ≫ desc l r h = r
  unique : ∀ {T} {l r : obj ⟶ T}, i ≫ l = i ≫ r → j ≫ l = j ≫ r → l = r

theorem pushout_actual_records {X Y Z T : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    (A : SpanAssembly f g) :
    Nonempty ((A.obj ⟶ T) ≃ {p : (X ⟶ T) × (Y ⟶ T) // f ≫ p.1 = g ≫ p.2}) := by
  refine ⟨{ toFun := fun k => ⟨(A.i ≫ k,A.j ≫ k),?_⟩
            invFun := fun p => A.desc p.1.1 p.1.2 p.2
            left_inv := ?_
            right_inv := ?_ }⟩
  · simp only [← Category.assoc, A.matchLeg]
  · intro k
    exact A.unique (A.facL _ _ _) (A.facR _ _ _)
  · intro p
    apply Subtype.ext
    exact Prod.ext (A.facL _ _ _) (A.facR _ _ _)

def pushMap {X Y Z X' Y' Z' : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    {f' : Z' ⟶ X'} {g' : Z' ⟶ Y'}
    (A : SpanAssembly f g) (B : SpanAssembly f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hL : f ≫ a = c ≫ f') (hR : g ≫ b = c ≫ g') : A.obj ⟶ B.obj :=
  A.desc (a ≫ B.i) (b ≫ B.j) (by rw [← Category.assoc, hL, Category.assoc, B.matchLeg,
    ← Category.assoc, ← hR, Category.assoc])

theorem pushMap_l {X Y Z X' Y' Z' : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    {f' : Z' ⟶ X'} {g' : Z' ⟶ Y'} (A : SpanAssembly f g) (B : SpanAssembly f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hL : f ≫ a = c ≫ f') (hR : g ≫ b = c ≫ g') :
    A.i ≫ pushMap A B a b c hL hR = a ≫ B.i := by
  apply A.facL

theorem pushMap_r {X Y Z X' Y' Z' : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    {f' : Z' ⟶ X'} {g' : Z' ⟶ Y'} (A : SpanAssembly f g) (B : SpanAssembly f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hL : f ≫ a = c ≫ f') (hR : g ≫ b = c ≫ g') :
    A.j ≫ pushMap A B a b c hL hR = b ≫ B.j := by
  apply A.facR

theorem pushout_interchange {X Y Z X' Y' Z' X'' Y'' Z'' : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {f' : Z' ⟶ X'} {g' : Z' ⟶ Y'}
    {f'' : Z'' ⟶ X''} {g'' : Z'' ⟶ Y''}
    (A : SpanAssembly f g) (B : SpanAssembly f' g') (P : SpanAssembly f'' g'')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hl : f ≫ a = c ≫ f') (hr : g ≫ b = c ≫ g')
    (hl' : f' ≫ a' = c' ≫ f'') (hr' : g' ≫ b' = c' ≫ g'')
    (hL : f ≫ (a ≫ a') = (c ≫ c') ≫ f'')
    (hR : g ≫ (b ≫ b') = (c ≫ c') ≫ g'') :
    pushMap A B a b c hl hr ≫ pushMap B P a' b' c' hl' hr' =
      pushMap A P (a ≫ a') (b ≫ b') (c ≫ c') hL hR := by
  apply A.unique
  · rw [← Category.assoc, pushMap_l, Category.assoc, pushMap_l, pushMap_l, Category.assoc]
  · rw [← Category.assoc, pushMap_r, Category.assoc, pushMap_r, pushMap_r, Category.assoc]

end Change

namespace Change
open CategoryTheory
variable {C : Type u} [Category.{v} C]

theorem split_mono_record_test {A B : C} (f : A ⟶ B) :
    (∀ T : C, Function.Surjective (fun g : B ⟶ T => f ≫ g)) ↔
      ∃ r : B ⟶ A, f ≫ r = 𝟙 A := by
  constructor
  · intro h
    exact h A (𝟙 A)
  · rintro ⟨r,hr⟩ T g
    exact ⟨r ≫ g, by change f ≫ (r ≫ g) = g; rw [← Category.assoc, hr, Category.id_comp]⟩

theorem iso_record_test {A B : C} (f : A ⟶ B) :
    (∀ T : C, Function.Bijective (fun g : B ⟶ T => f ≫ g)) ↔
      ∃ r : B ⟶ A, f ≫ r = 𝟙 A ∧ r ≫ f = 𝟙 B := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (split_mono_record_test f).mp (fun T => (h T).2)
    refine ⟨r,hr,?_⟩
    apply (h B).1
    change f ≫ (r ≫ f) = f ≫ 𝟙 B
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  · rintro ⟨r,hl,hr⟩ T
    refine ⟨?_, (split_mono_record_test f).mpr ⟨r,hl⟩ T⟩
    intro a b h
    have he := congrArg (fun k => r ≫ k) h
    simp only [← Category.assoc, hr, Category.id_comp] at he
    exact he

theorem split_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (u' : B ⟶ A) (v' : D ⟶ B)
    (hf : f ≫ u' = 𝟙 A) (hg : g ≫ v' = 𝟙 B) :
    (f ≫ g) ≫ (v' ≫ u') = 𝟙 A := by
  rw [Category.assoc, ← Category.assoc g, hg, Category.id_comp, hf]

theorem local_fold_surjective : ∀ b : Bool, ∃ f : Unit → Bool, f () = b := by
  intro b
  exact ⟨fun _ => b,rfl⟩

theorem global_fold_not_surjective :
    ¬ Function.Surjective (fun (f : Unit → Bool) (_b : Bool) => f ()) := by
  intro h
  obtain ⟨f,hf⟩ := h (fun b => b)
  have hp := congrFun hf true
  have hn := congrFun hf false
  exact Bool.noConfusion (hp.symm.trans hn)

def suppImage {A B : Type*} [DecidableEq B] (f : A → Finset B) (S : Finset A) : Finset B :=
  S.biUnion f

theorem suppImage_mem {A B : Type*} [DecidableEq B] (f : A → Finset B) (S : Finset A) (b : B) :
    b ∈ suppImage f S ↔ ∃ a ∈ S, b ∈ f a := by simp [suppImage]

theorem suppImage_comp {A B D : Type*} [DecidableEq B] [DecidableEq D]
    (f : A → Finset B) (g : B → Finset D) (S : Finset A) :
    suppImage g (suppImage f S) = suppImage (fun a => suppImage g (f a)) S := by
  ext c
  simp only [suppImage_mem]
  constructor
  · rintro ⟨b,⟨a,ha,hb⟩,hc⟩
    exact ⟨a,ha,b,hb,hc⟩
  · rintro ⟨a,ha,b,hb,hc⟩
    exact ⟨b,⟨a,ha,hb⟩,hc⟩

theorem suppImage_union {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → Finset B) (S T : Finset A) :
    suppImage f (S ∪ T) = suppImage f S ∪ suppImage f T := by
  ext b
  simp only [suppImage_mem, Finset.mem_union]
  aesop

theorem suppImage_monotone {A B : Type*} [DecidableEq B] (f : A → Finset B) :
    Monotone (suppImage f) := by
  intro S T h b hb
  obtain ⟨a,ha,hb'⟩ := (suppImage_mem f S b).mp hb
  exact (suppImage_mem f T b).mpr ⟨a,h ha,hb'⟩

theorem suppImage_not_inter : ∃ (f : Bool → Finset Unit) (S T : Finset Bool),
    suppImage f (S ∩ T) ≠ suppImage f S ∩ suppImage f T := by
  refine ⟨fun _ => {()}, {true},{false}, ?_⟩
  decide

theorem no_finite_id_factor (S : Finset ℕ) :
    ¬ ∃ (f : ℕ → S), ∀ n, (f n).1 = n := by
  rintro ⟨f,h⟩
  have ex : ∃ n : ℕ, n ∉ S := by
    exact Finset.exists_notMem S
  obtain ⟨n,hn⟩ := ex
  apply hn
  rw [← h n]
  exact (f n).2

def PartialIdentify (S : Finset ℕ) (x y : ℕ × Bool) : Prop :=
  x.1 = y.1 ∧ (x.2 = y.2 ∨ x.1 ∈ S)

theorem partialIdentify_equivalence (S : Finset ℕ) : Equivalence (PartialIdentify S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨rfl,Or.inl rfl⟩
  · rintro x y ⟨he,h⟩
    refine ⟨he.symm, ?_⟩
    rcases h with h|h
    · exact Or.inl h.symm
    · exact Or.inr (he ▸ h)
  · rintro x y z ⟨he,h⟩ ⟨he',h'⟩
    refine ⟨he.trans he', ?_⟩
    rcases h with h|h
    · rcases h' with h'|h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (he.symm ▸ h')
    · exact Or.inr h

theorem global_equalization_each (n : ℕ) :
    ∃ S : Finset ℕ, PartialIdentify S (n,false) (n,true) := by
  refine ⟨{n},rfl,Or.inr (by simp)⟩

theorem no_finite_joint_equalization (S : Finset ℕ) :
    ¬ ∀ n : ℕ, PartialIdentify S (n,false) (n,true) := by
  intro h
  obtain ⟨n,hn⟩ := Finset.exists_notMem S
  rcases (h n).2 with hbad|hm
  · contradiction
  · exact hn hm

def BestIn {A : Type*} (R : A → A → Prop) (S : Set A) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, R x y

theorem best_preimage {A B : Type*} (q : A → B) (hs : Function.Surjective q)
    (R : B → B → Prop) (S : Set B) (x : A) :
    BestIn (fun a b => R (q a) (q b)) (q ⁻¹' S) x ↔ BestIn R S (q x) := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro b hb
    obtain ⟨a,ha⟩ := hs b
    rw [← ha]
    exact h a (by simpa only [Set.mem_preimage,ha] using hb)
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun y hy => h (q y) hy⟩

theorem best_image {A B : Type*} (q : A → B) (hs : Function.Surjective q)
    (R : B → B → Prop) (S : Set B) :
    q '' {x | BestIn (fun a b => R (q a) (q b)) (q ⁻¹' S) x} =
      {y | BestIn R S y} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (best_preimage q hs R S x).mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨x,(best_preimage q hs R S x).mpr hy,rfl⟩
end Change
