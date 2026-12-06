import Mathlib
namespace InverseStatic
universe u v w x
section Closure
variable {F : Type u} [CompleteLattice F]
variable {Q : Type v} [Monoid Q]
def MeetClosed (D : Set F) : Prop :=
  ∀ s : Set F, s ⊆ D → sInf s ∈ D
def ResClosed (res : Q → F → F) (D : Set F) : Prop :=
  ∀ q z, z ∈ D → res q z ∈ D
def Closed (res : Q → F → F) (D : Set F) : Prop :=
  MeetClosed D ∧ ResClosed res D
def j (D : Set F) (u : F) : F := sInf {z | z ∈ D ∧ u ≤ z}
theorem j_extensive (D : Set F) (u : F) : u ≤ j D u := by
  exact le_sInf (fun z hz => hz.2)
theorem j_below {D : Set F} {u z : F} (hz : z ∈ D) (huz : u ≤ z) :
    j D u ≤ z := sInf_le ⟨hz,huz⟩
theorem j_mono (D : Set F) : Monotone (j D) := by
  intro a b hab
  apply le_sInf
  intro z hz
  exact j_below hz.1 (hab.trans hz.2)
theorem j_mem {D : Set F} (hD : MeetClosed D) (u : F) : j D u ∈ D :=
  hD _ (fun _ hz => hz.1)
theorem j_fixed {D : Set F} {z : F} (hz : z ∈ D) : j D z = z :=
  le_antisymm (j_below hz le_rfl) (j_extensive D z)
theorem j_idem {D : Set F} (hD : MeetClosed D) (u : F) : j D (j D u) = j D u :=
  j_fixed (j_mem hD u)
theorem j_grade_refine {D E : Set F} (h : D ⊆ E) (u : F) : j E u ≤ j D u := by
  apply le_sInf
  intro z hz
  exact j_below (h hz.1) hz.2
theorem j_le_fixed_iff {D : Set F} {u z : F} (hz : z ∈ D) :
    j D u ≤ z ↔ u ≤ z := ⟨fun h => (j_extensive D u).trans h, j_below hz⟩
theorem j_comp {D E : Set F} (hDE : E ⊆ D) (hE : MeetClosed E) (u : F) :
    j E (j D u) = j E u := by
  apply le_antisymm
  · exact j_below (j_mem hE u) (j_grade_refine hDE u)
  · exact j_mono E (j_extensive D u)

def Lower (D : Set F) (u v : F) : Prop := ∀ z ∈ D, v ≤ z → u ≤ z
def Sep (u v : F) : Set F := {z | v ≤ z ∧ ¬ u ≤ z}
theorem lower_iff_j {D : Set F} (hD : MeetClosed D) (u v : F) :
    Lower D u v ↔ j D u ≤ j D v := by
  constructor
  · intro h
    exact j_below (j_mem hD v) (h _ (j_mem hD v) (j_extensive D v))
  · intro h z hz hv
    exact (j_extensive D u).trans (h.trans (j_below hz hv))
theorem negative_separator (D : Set F) (u v : F) :
    ¬ Lower D u v ↔ ∃ z ∈ D, z ∈ Sep u v := by
  simp [Lower, Sep]
theorem literal_distinction {D : Set F} (hD : MeetClosed D) (u v : F) :
    j D u ≠ j D v ↔ ∃ z ∈ D, z ∈ Sep u v ∪ Sep v u := by
  constructor
  · intro h
    by_cases huv : j D u ≤ j D v
    · have hvu : ¬ j D v ≤ j D u := fun h' => h (le_antisymm huv h')
      have hn : ¬ Lower D v u := fun h' => hvu ((lower_iff_j hD v u).1 h')
      obtain ⟨z,hz,hs⟩ := (negative_separator D v u).1 hn
      exact ⟨z,hz,Or.inr hs⟩
    · have hn : ¬ Lower D u v := fun h' => huv ((lower_iff_j hD u v).1 h')
      obtain ⟨z,hz,hs⟩ := (negative_separator D u v).1 hn
      exact ⟨z,hz,Or.inl hs⟩
  · rintro ⟨z,hz,hs⟩ he
    rcases hs with hs|hs
    · exact hs.2 ((lower_iff_j hD u v).2 he.le z hz hs.1)
    · exact hs.2 ((lower_iff_j hD v u).2 he.ge z hz hs.1)

variable (act res : Q → F → F)
def Scaled (q : Q) (u v : F) : Set F :=
  {z | ∀ a : Q, act a v ≤ z → act a (act q u) ≤ z}
theorem scaled_meet_closed (q : Q) (u v : F) : MeetClosed (Scaled act q u v) := by
  intro s hs a hav
  apply le_sInf
  intro z hz
  exact hs hz a (hav.trans (sInf_le hz))
theorem scaled_res_closed
    (hAdj : ∀ a : Q, GaloisConnection (act a) (res a))
    (hAssoc : ∀ a b : Q, ∀ z : F, act a (act b z) = act (a*b) z)
    (q : Q) (u v : F) : ResClosed res (Scaled act q u v) := by
  intro b z hz a ha
  have hv := (hAdj b (act a v) z).2 ha
  rw [hAssoc] at hv
  have hu := hz (b*a) hv
  apply (hAdj b (act a (act q u)) z).1
  rw [hAssoc b a (act q u)]
  exact hu
theorem scaled_closed
    (hAdj : ∀ a : Q, GaloisConnection (act a) (res a))
    (hAssoc : ∀ a b : Q, ∀ z : F, act a (act b z) = act (a*b) z)
    (q : Q) (u v : F) : Closed res (Scaled act q u v) :=
  ⟨scaled_meet_closed act q u v, scaled_res_closed act res hAdj hAssoc q u v⟩
theorem scaled_iff_lower {D : Set F} (hD : ResClosed res D)
    (hAdj : ∀ a : Q, GaloisConnection (act a) (res a))
    (hUnit : ∀ z : F, act 1 z = z) (q : Q) (u v : F) :
    D ⊆ Scaled act q u v ↔ Lower D (act q u) v := by
  constructor
  · intro h z hz hv
    simpa only [hUnit] using h hz 1 (by simpa only [hUnit] using hv)
  · intro h z hz a hv
    apply (hAdj a (act q u) z).2
    exact h _ (hD a z hz) ((hAdj a v z).1 hv)
theorem j_action_exact (hAdj : ∀ a : Q, GaloisConnection (act a) (res a))
    {D : Set F} (hD : Closed res D) (q : Q) (u : F) :
    j D (act q (j D u)) = j D (act q u) := by
  apply le_antisymm
  · apply j_below (j_mem hD.1 _) 
    apply (hAdj q _ _).2
    apply j_below (hD.2 q _ (j_mem hD.1 _))
    exact (hAdj q _ _).1 (j_extensive D _)
  · exact j_mono D ((hAdj q).monotone_l (j_extensive D u))

def Cl (X : Set F) : Set F := {z | ∀ D : Set F, Closed res D → X ⊆ D → z ∈ D}
theorem cl_extensive (X : Set F) : X ⊆ Cl res X := by
  intro z hz D _ hXD
  exact hXD hz
theorem cl_least {X D : Set F} (hD : Closed res D) (hXD : X ⊆ D) :
    Cl res X ⊆ D := fun _ hz => hz D hD hXD
theorem cl_closed (X : Set F) : Closed res (Cl res X) := by
  constructor
  · intro s hs D hD hXD
    exact hD.1 s (fun z hz => hs hz D hD hXD)
  · intro q z hz D hD hXD
    exact hD.2 q z (hz D hD hXD)
theorem cl_mono {X Y : Set F} (h : X ⊆ Y) : Cl res X ⊆ Cl res Y :=
  cl_least res (cl_closed res Y) (h.trans (cl_extensive res Y))
theorem cl_idem (X : Set F) : Cl res (Cl res X) = Cl res X :=
  Set.Subset.antisymm (cl_least res (cl_closed res X) (by rfl)) (cl_extensive res _)
theorem closed_iInter {I : Type w} (D : I → Set F) (h : ∀ i, Closed res (D i)) :
    Closed res (⋂ i, D i) := by
  constructor
  · intro s hs
    apply Set.mem_iInter.mpr
    intro i
    apply (h i).1 s
    intro z hz
    exact Set.mem_iInter.mp (hs hz) i
  · intro q z hz
    exact Set.mem_iInter.mpr (fun i => (h i).2 q z (Set.mem_iInter.mp hz i))
end Closure

section Inverse
variable {F : Type u} [CompleteLattice F]
variable {Q : Type v} [Monoid Q]
variable (res : Q → F → F)
variable {I : Type w} {J : Type x}
def Hits (K : J → Set F) (D : Set F) : Prop :=
  ∀ j, ∃ z ∈ D, z ∈ K j
def Admissible (D0 Dplus : Set F) (K : J → Set F) (D : Set F) : Prop :=
  Closed res D ∧ D0 ⊆ D ∧ D ⊆ Dplus ∧ Hits K D
theorem hits_mono {K : J → Set F} {D E : Set F} (h : D ⊆ E) :
    Hits K D → Hits K E := by
  intro hh i
  obtain ⟨z,hz,hk⟩ := hh i
  exact ⟨z,h hz,hk⟩
theorem exact_feasibility {D0 Dplus : Set F} {K : J → Set F}
    (hplus : Closed res Dplus) :
    (∃ D, Admissible res D0 Dplus K D) ↔
    D0 ⊆ Dplus ∧ Hits K Dplus := by
  constructor
  · rintro ⟨D,hD,h0,hp,hk⟩
    exact ⟨h0.trans hp, hits_mono hp hk⟩
  · rintro ⟨h0,hk⟩
    exact ⟨Dplus,hplus,h0,Set.Subset.rfl,hk⟩
theorem finest_admissible {D0 Dplus : Set F} {K : J → Set F}
    (hplus : Closed res Dplus) (h : ∃ D, Admissible res D0 Dplus K D) :
    Admissible res D0 Dplus K Dplus ∧
      ∀ D, Admissible res D0 Dplus K D → D ⊆ Dplus := by
  obtain ⟨h0,hk⟩ := (exact_feasibility res hplus).1 h
  exact ⟨⟨hplus,h0,Set.Subset.rfl,hk⟩,fun _ hd => hd.2.2.1⟩
theorem force_positive {D0 Dplus S : Set F} {K : J → Set F}
    (hplus : Admissible res D0 Dplus K Dplus) :
    (∀ D, Admissible res D0 Dplus K D → D ⊆ S) ↔ Dplus ⊆ S := by
  exact ⟨fun h => h _ hplus, fun h _ hD => hD.2.2.1.trans h⟩
theorem possible_positive {D0 Dplus S : Set F} {K : J → Set F}
    (hp : Closed res Dplus) (hs : Closed res S) :
    (∃ D, Admissible res D0 Dplus K D ∧ D ⊆ S) ↔
      D0 ⊆ Dplus ∩ S ∧ Hits K (Dplus ∩ S) := by
  have hcl : Closed res (Dplus ∩ S) := by
    constructor
    · intro s h
      exact ⟨hp.1 s (fun _ hz => (h hz).1),hs.1 s (fun _ hz => (h hz).2)⟩
    · intro q z hz
      exact ⟨hp.2 q z hz.1, hs.2 q z hz.2⟩
  constructor
  · rintro ⟨D,hd,hds⟩
    have hsub : D ⊆ Dplus ∩ S := fun _ hz => ⟨hd.2.2.1 hz,hds hz⟩
    exact ⟨hd.2.1.trans hsub, hits_mono hsub hd.2.2.2⟩
  · rintro ⟨h0,hk⟩
    exact ⟨Dplus ∩ S,⟨hcl,h0,Set.inter_subset_left,hk⟩,Set.inter_subset_right⟩
theorem union_cl_admissible {D0 Dplus : Set F} {K : J → Set F}
    (hplus : Closed res Dplus) (D : I → Set F) [Nonempty I]
    (h : ∀ i, Admissible res D0 Dplus K (D i)) :
    Admissible res D0 Dplus K (Cl res (⋃ i, D i)) := by
  let i := Classical.choice (inferInstance : Nonempty I)
  have hi : D i ⊆ Cl res (⋃ i, D i) :=
    (Set.subset_iUnion D i).trans (cl_extensive res _)
  exact ⟨cl_closed res _, (h i).2.1.trans hi,
    cl_least res hplus (Set.iUnion_subset (fun i => (h i).2.2.1)),
    hits_mono hi (h i).2.2.2⟩
theorem union_cl_comparison {S : Set F} (hS : Closed res S) (D : I → Set F) :
    Cl res (⋃ i, D i) ⊆ S ↔ ∀ i, D i ⊆ S := by
  constructor
  · intro h i
    exact (Set.subset_iUnion D i).trans ((cl_extensive res _).trans h)
  · intro h
    exact cl_least res hS (Set.iUnion_subset h)
theorem least_iff_intersection {D0 Dplus : Set F} {K : J → Set F} :
    (∃ E, Admissible res D0 Dplus K E ∧
       ∀ D, Admissible res D0 Dplus K D → E ⊆ D) ↔
    Admissible res D0 Dplus K (⋂ D : {D // Admissible res D0 Dplus K D}, D.val) := by
  constructor
  · rintro ⟨E,hE,hleast⟩
    have he : E = ⋂ D : {D // Admissible res D0 Dplus K D}, D.val := by
      apply Set.Subset.antisymm
      · intro z hz
        exact Set.mem_iInter.mpr (fun D => hleast D.val D.property hz)
      · intro z hz
        exact Set.mem_iInter.mp hz ⟨E,hE⟩
    rwa [← he]
  · intro h
    exact ⟨_,h,fun D hd z hz => Set.mem_iInter.mp hz ⟨D,hd⟩⟩
theorem chosen_separators_branch {D0 Dplus : Set F} {K : J → Set F}
    (hplus : Closed res Dplus) (h0 : D0 ⊆ Dplus)
    (s : J → F) (hs : ∀ i, s i ∈ Dplus ∧ s i ∈ K i) :
    Admissible res D0 Dplus K (Cl res (D0 ∪ Set.range s)) := by
  refine ⟨cl_closed res _,?_,?_,?_⟩
  · exact Set.subset_union_left.trans (cl_extensive res _)
  · apply cl_least res hplus
    intro z hz
    rcases hz with hz|hz
    · exact h0 hz
    · obtain ⟨i,rfl⟩ := hz
      exact (hs i).1
  · intro i
    exact ⟨s i,cl_extensive res _ (Or.inr ⟨i,rfl⟩),(hs i).2⟩
theorem every_model_has_branch {D0 Dplus : Set F} {K : J → Set F} {D : Set F}
    (hD : Admissible res D0 Dplus K D) :
    ∃ s : J → F, (∀ i, s i ∈ Dplus ∧ s i ∈ K i) ∧
      Cl res (D0 ∪ Set.range s) ⊆ D := by
  choose s hs hk using hD.2.2.2
  refine ⟨s,fun i => ⟨hD.2.2.1 (hs i),hk i⟩,?_⟩
  apply cl_least res hD.1
  intro z hz
  rcases hz with hz|hz
  · exact hD.2.1 hz
  · obtain ⟨i,rfl⟩ := hz
    exact hs i

structure Horn (F : Type u) where
  premise : Set (Set F)
  conclusion : Set F
def Satisfies (r : Horn F) (D : Set F) : Prop :=
  (∀ S ∈ r.premise, D ⊆ S) → D ⊆ r.conclusion
theorem horn_propagate {D E : Set F} {r : Horn F} (hDE : D ⊆ E)
    (hD : Satisfies r D) (hE : ∀ S ∈ r.premise, E ⊆ S) :
    D ⊆ r.conclusion := hD (fun S hs => hDE.trans (hE S hs))
theorem horn_union_cl {r : Horn F} (hC : Closed res r.conclusion)
    (D : I → Set F) (h : ∀ i, Satisfies r (D i)) :
    Satisfies r (Cl res (⋃ i, D i)) := by
  intro hp
  apply (union_cl_comparison res hC D).2
  intro i
  apply h i
  intro S hS
  exact (Set.subset_iUnion D i).trans ((cl_extensive res _).trans (hp S hS))
theorem horn_branch {r : Horn F} {D : Set F} :
    Satisfies r D ↔
      D ⊆ r.conclusion ∨ ∃ S ∈ r.premise, ∃ z ∈ D, z ∉ S := by
  classical
  unfold Satisfies
  constructor
  · intro h
    by_cases hc : D ⊆ r.conclusion
    · exact Or.inl hc
    · right
      have hneg : ¬ ∀ S ∈ r.premise, D ⊆ S := fun hp => hc (h hp)
      push_neg at hneg
      obtain ⟨S,hS,hns⟩ := hneg
      change ¬ ∀ z, z ∈ D → z ∈ S at hns
      push_neg at hns
      exact ⟨S,hS,hns⟩
  · rintro (hc|⟨S,hS,z,hz,hn⟩) hp
    · exact hc
    · exact False.elim (hn (hp S hS hz))
theorem greatest_horn {Dplus : Set F} (hp : Closed res Dplus)
    (R : Set (Horn F)) (hr : ∀ r ∈ R, Closed res r.conclusion) :
    ∃ G : Set F, Closed res G ∧ G ⊆ Dplus ∧ (∀ r ∈ R, Satisfies r G) ∧
      ∀ D : Set F, Closed res D → D ⊆ Dplus →
        (∀ r ∈ R, Satisfies r D) → D ⊆ G := by
  let I := {D : Set F // Closed res D ∧ D ⊆ Dplus ∧ ∀ r ∈ R, Satisfies r D}
  let DS : I → Set F := fun i => i.val
  let G := Cl res (⋃ i, DS i)
  refine ⟨G,cl_closed res _,cl_least res hp (Set.iUnion_subset (fun i => i.property.2.1)),?_,?_⟩
  · intro r hrR
    exact horn_union_cl res (hr r hrR) DS (fun i => i.property.2.2 r hrR)
  · intro D hd hsub hl
    exact (Set.subset_iUnion DS ⟨D,hd,hsub,hl⟩).trans (cl_extensive res _)
end Inverse

section Profiles
variable {P : Type u} {T : Type v} {X : Type w}
variable (R : P → T → Prop)
def up (A : Set P) : Set T := {t | ∀ p ∈ A, R p t}
def down (B : Set T) : Set P := {p | ∀ t ∈ B, R p t}
theorem polarity (A : Set P) (B : Set T) :
    A ⊆ down R B ↔ B ⊆ up R A := by
  constructor <;> intro h z hz w hw
  · exact h hw z hz
  · exact h hw z hz
theorem up_anti : Antitone (up R) := by
  intro A B h t ht p hp
  exact ht p (h hp)
theorem down_anti : Antitone (down R) := by
  intro A B h p hp t ht
  exact hp t (h ht)
theorem polarity_extensive (A : Set P) : A ⊆ down R (up R A) :=
  (polarity R A (up R A)).2 Set.Subset.rfl
theorem polar_stable_down (B : Set T) :
    down R (up R (down R B)) = down R B := by
  apply Set.Subset.antisymm
  · exact down_anti R ((polarity R (down R B) B).1 Set.Subset.rfl)
  · exact polarity_extensive R _
theorem polar_interval (A c : Set P) (B : Set T) (hc : down R (up R c) = c) :
    (A ⊆ c ∧ B ⊆ up R c) ↔
      (down R (up R A) ⊆ c ∧ c ⊆ down R B) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hc ▸ down_anti R (up_anti R ha),(polarity R c B).2 hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨(polarity_extensive R A).trans ha,(polarity R c B).1 hb⟩
theorem latent_upper_nonempty (A : Set P) (B : Set T) (h : A ⊆ down R B) :
    down R (up R A) ⊆ down R B :=
  down_anti R ((polarity R A B).1 h)
variable (A : X → Set P) (B : X → Set T)
def U (x y : X) : Prop := A x ⊆ A y ∧ B y ⊆ B x
theorem U_refl (x : X) : U A B x x := ⟨Set.Subset.rfl,Set.Subset.rfl⟩
theorem U_trans {x y z : X} (hxy : U A B x y) (hyz : U A B y z) : U A B x z :=
  ⟨hxy.1.trans hyz.1,hyz.2.trans hxy.2⟩
theorem profile_mutual (x y : X) :
    U A B x y ∧ U A B y x ↔ A x = A y ∧ B x = B y := by
  constructor
  · rintro ⟨hxy,hyx⟩
    exact ⟨Set.Subset.antisymm hxy.1 hyx.1,Set.Subset.antisymm hyx.2 hxy.2⟩
  · rintro ⟨ha,hb⟩
    simp [U,ha,hb]
theorem U_separated_iff :
    (∀ x y, U A B x y → U A B y x → x = y) ↔
      Function.Injective (fun x => (A x,B x)) := by
  constructor
  · intro h x y hxy
    have a := congrArg Prod.fst hxy
    have b := congrArg Prod.snd hxy
    exact h x y ((profile_mutual A B x y).2 ⟨a,b⟩).1 ((profile_mutual A B x y).2 ⟨a,b⟩).2
  · intro h x y hxy hyx
    obtain ⟨ha,hb⟩ := (profile_mutual A B x y).1 ⟨hxy,hyx⟩
    exact h (Prod.ext ha hb)
def oneEdge (a b : X) (x y : X) : Prop := x = y ∨ (x = a ∧ y = b)
theorem oneEdge_trans (a b : X) {x y z : X}
    (hxy : oneEdge a b x y) (hyz : oneEdge a b y z) : oneEdge a b x z := by
  rcases hxy with h|⟨hxa,hyb⟩
  · subst y
    exact hyz
  · rcases hyz with h|⟨hya,hzb⟩
    · subst z
      exact Or.inr ⟨hxa,hyb⟩
    · exact Or.inr ⟨hxa,hzb⟩
theorem oneEdge_anti (a b : X) {x y : X}
    (hxy : oneEdge a b x y) (hyx : oneEdge a b y x) : x = y := by
  rcases hxy with h|⟨hxa,hyb⟩
  · exact h
  · rcases hyx with h|⟨hya,hxb⟩
    · exact h.symm
    · exact hxa.trans hya.symm
theorem oneEdge_under (a b : X) (hab : U A B a b) (x y : X)
    (h : oneEdge a b x y) : U A B x y := by
  rcases h with e|⟨ha,hb⟩
  · subst y
    exact U_refl A B x
  · simpa only [ha,hb] using hab
theorem no_greatest_if_equal_profiles {a b : X} (hne : a ≠ b)
    (ha : A a = A b) (hb : B a = B b)
    (H : X → X → Prop)
    (hanti : ∀ x y, H x y → H y x → x = y)
    (hgreat : ∀ G : X → X → Prop,
       (∀ x, G x x) →
       (∀ x y z, G x y → G y z → G x z) →
       (∀ x y, G x y → G y x → x = y) →
       (∀ x y, G x y → U A B x y) → ∀ x y, G x y → H x y) : False := by
  obtain ⟨hab,hba⟩ := (profile_mutual A B a b).2 ⟨ha,hb⟩
  apply hne
  exact hanti a b
    (hgreat (oneEdge a b) (fun _ => Or.inl rfl) (fun _ _ _ => oneEdge_trans a b) (fun _ _ => oneEdge_anti a b) (oneEdge_under A B a b hab) a b (Or.inr ⟨rfl,rfl⟩))
    (hgreat (oneEdge b a) (fun _ => Or.inl rfl) (fun _ _ _ => oneEdge_trans b a) (fun _ _ => oneEdge_anti b a) (oneEdge_under A B b a hba) b a (Or.inr ⟨rfl,rfl⟩))
end Profiles

section Fibers
variable {M : Type u} {A : Type v} {B : Type w}
variable [PartialOrder M] [PartialOrder A] [PartialOrder B]
variable (left : M → A) (right : M → B)
variable (hl : Monotone left) (hr : Antitone right)
include hl hr in
theorem fiber_convex {x y z : M} (hxy : x ≤ y) (hyz : y ≤ z)
    (ha : left x = left z) (hb : right x = right z) :
    left y = left x ∧ right y = right x := by
  constructor
  · exact le_antisymm (ha ▸ hl hyz) (hl hxy)
  · exact le_antisymm (hr hxy) (hb ▸ hr hyz)
include hl hr in
theorem saturated_fiber_interval (l u : M) (a : A) (b : B)
    (hlu : l ≤ u) (hla : left l = a) (hua : left u = a)
    (hlb : right l = b) (hub : right u = b)
    (hbound : ∀ x, left x = a → right x = b → l ≤ x ∧ x ≤ u) :
    ∀ x, (left x = a ∧ right x = b) ↔ (l ≤ x ∧ x ≤ u) := by
  intro x
  constructor
  · rintro ⟨ha,hb⟩
    exact hbound x ha hb
  · rintro ⟨hlx,hxu⟩
    have h := fiber_convex left right hl hr hlx hxu (hla.trans hua.symm) (hlb.trans hub.symm)
    exact ⟨h.1.trans hla,h.2.trans hlb⟩
theorem singleton_interval_iff {l u : M} (hlu : l ≤ u) :
    (∀ x y : M, l ≤ x → x ≤ u → l ≤ y → y ≤ u → x = y) ↔ l = u := by
  constructor
  · intro h
    exact h l u le_rfl hlu hlu le_rfl
  · rintro rfl x y hlx hxl hly hyl
    exact (le_antisymm hxl hlx).trans (le_antisymm hyl hly).symm
end Fibers

section Word
variable {W : Type u} {Q : Type v} [CompleteLattice Q]
variable (eqfine eqcoarse : W → W → Prop) (weight : W → Q)
def envelope (eq : W → W → Prop) (w : W) : Q :=
  sSup {q | ∃ w', eq w w' ∧ q = weight w'}
theorem raw_below_envelope (p p' : W) (h : eqfine p p') :
    weight p' ≤ envelope weight eqfine p :=
  le_sSup ⟨p',h,rfl⟩
theorem envelope_mono (h : ∀ p p', eqfine p p' → eqcoarse p p') (p : W) :
    envelope weight eqfine p ≤ envelope weight eqcoarse p := by
  apply sSup_le
  rintro q ⟨p',hp',rfl⟩
  exact le_sSup ⟨p',h p p' hp',rfl⟩
theorem envelope_upper_iff (p : W) (r : Q) :
    envelope weight eqfine p ≤ r ↔ ∀ p', eqfine p p' → weight p' ≤ r := by
  constructor
  · intro h p' hp'
    exact (raw_below_envelope eqfine weight p p' hp').trans h
  · intro h
    apply sSup_le
    rintro q ⟨p',hp',rfl⟩
    exact h p' hp'
theorem protected_word_refines (h : ∀ p p', eqfine p p' → eqcoarse p p')
    {p p' : W} (hdiff : ¬ eqcoarse p p') : ¬ eqfine p p' :=
  fun he => hdiff (h p p' he)
theorem protected_bound_refines (h : ∀ p p', eqfine p p' → eqcoarse p p')
    (p : W) (r : Q) (hb : envelope weight eqcoarse p ≤ r) :
    envelope weight eqfine p ≤ r := (envelope_mono eqfine eqcoarse weight h p).trans hb
end Word
end InverseStatic