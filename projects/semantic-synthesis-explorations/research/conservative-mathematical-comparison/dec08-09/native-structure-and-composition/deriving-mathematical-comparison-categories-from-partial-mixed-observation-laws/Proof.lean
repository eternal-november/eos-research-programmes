import Mathlib
set_option maxHeartbeats 0

namespace MixedLawRecognition

section MixedEdges
variable {X U V : Type*}
structure Candidate (X U V : Type*) where
  src : X
  tgt : X
  up : U → U
  down : V → V

def catComp (f g : Candidate X U V) : Candidate X U V :=
  ⟨f.src,g.tgt,g.up ∘ f.up,f.down ∘ g.down⟩

def catId (x : X) : Candidate X U V := ⟨x,x,id,id⟩

def CellEdge (f : Candidate X U V) (s t : X × U × V) : Prop :=
  ∃ u v, s = (f.src,u,f.down v) ∧ t = (f.tgt,f.up u,v)

theorem mixed_edge_identity (x : X) (u : U) (v : V) :
    CellEdge (catId x) (x,u,v) (x,u,v) := ⟨u,v,rfl,rfl⟩

theorem mixed_edge_comp_forward {f g : Candidate X U V} {s t r : X × U × V}
    (hf : CellEdge f s t) (hg : CellEdge g t r) :
    CellEdge (catComp f g) s r := by
  obtain ⟨u,v,hs,ht⟩ := hf
  obtain ⟨u',v',ht',hr⟩ := hg
  have hm := ht.symm.trans ht'
  have hu : f.up u = u' := congrArg (fun p => p.2.1) hm
  have hv : v = g.down v' := congrArg (fun p => p.2.2) hm
  exact ⟨u,v',by simp [hs,hv,catComp],by simp [hr,←hu,catComp]⟩

theorem mixed_edge_comp_backward {f g : Candidate X U V} {s r : X × U × V}
    (h : f.tgt = g.src) (he : CellEdge (catComp f g) s r) :
    ∃ t, CellEdge f s t ∧ CellEdge g t r := by
  obtain ⟨u,v,hs,hr⟩ := he
  refine ⟨(f.tgt,f.up u,g.down v),⟨u,g.down v,hs,rfl⟩,⟨f.up u,v,?_ ,hr⟩⟩
  rw [h]

theorem mixed_edge_comp_iff {f g : Candidate X U V} {s r : X × U × V}
    (h : f.tgt = g.src) :
    CellEdge (catComp f g) s r ↔ ∃ t, CellEdge f s t ∧ CellEdge g t r := by
  constructor
  · exact mixed_edge_comp_backward h
  · rintro ⟨t,hf,hg⟩
    exact mixed_edge_comp_forward hf hg

def WideLaw (K : Set (Candidate X U V)) : Prop :=
  (∀ x, catId x ∈ K) ∧
  ∀ f g, f ∈ K → g ∈ K → f.tgt = g.src → catComp f g ∈ K

def Reach (K : Set (Candidate X U V)) (s t : X × U × V) : Prop :=
  ∃ f ∈ K, CellEdge f s t

theorem reach_refl {K : Set (Candidate X U V)} (h : WideLaw K) (s : X × U × V) :
    Reach K s s := by
  rcases s with ⟨x,u,v⟩
  exact ⟨catId x,h.1 x,mixed_edge_identity x u v⟩

theorem reach_trans {K : Set (Candidate X U V)} (h : WideLaw K)
    {s t r : X × U × V} (hs : Reach K s t) (ht : Reach K t r) :
    Reach K s r := by
  obtain ⟨f,hf,ef⟩ := hs
  obtain ⟨g,hg,eg⟩ := ht
  have hm : f.tgt = g.src := by
    obtain ⟨u,v,_,hft⟩ := ef
    obtain ⟨u',v',hgt,_⟩ := eg
    exact congrArg Prod.fst (hft.symm.trans hgt)
  exact ⟨catComp f g,h.2 f g hf hg hm,mixed_edge_comp_forward ef eg⟩

theorem mixed_interpolation_iff {K : Set (Candidate X U V)}
    (f : Candidate X U V) (u : U) (v : V) :
    Reach K (f.src,u,f.down v) (f.tgt,f.up u,v) ↔
    ∃ g ∈ K, g.src = f.src ∧ g.tgt = f.tgt ∧
      g.up u = f.up u ∧ g.down v = f.down v := by
  constructor
  · rintro ⟨g,hg,a,b,hs,ht⟩
    have ha : u = a := congrArg (fun p => p.2.1) hs
    have hb : v = b := congrArg (fun p => p.2.2) ht
    subst a
    subst b
    exact ⟨g,hg,(congrArg Prod.fst hs).symm,(congrArg Prod.fst ht).symm,
      (congrArg (fun p => p.2.1) ht).symm,(congrArg (fun p => p.2.2) hs).symm⟩
  · rintro ⟨g,hg,hs,ht,hu,hv⟩
    exact ⟨g,hg,u,v,by simp [hs,hv],by simp [ht,hu]⟩

end MixedEdges

section BooleanInvariants
variable {X A : Type*} (R : X → X → Prop)
def Stable (S : Set X) : Prop := ∀ a b, R a b → a ∈ S → b ∈ S

def Up (P : Set X) : Set X := {b | ∃ a ∈ P, R a b}

theorem up_contains (hrefl : ∀ x, R x x) (P : Set X) : P ⊆ Up R P :=
  fun a ha => ⟨a,ha,hrefl a⟩

theorem up_stable (htrans : ∀ a b c, R a b → R b c → R a c) (P : Set X) :
    Stable R (Up R P) := by
  rintro b c hbc ⟨a,ha,hab⟩
  exact ⟨a,ha,htrans a b c hab hbc⟩

theorem up_least {P S : Set X} (hs : Stable R S) (hPS : P ⊆ S) : Up R P ⊆ S := by
  rintro b ⟨a,ha,hab⟩
  exact hs a b hab (hPS ha)

theorem stable_iff_eq_up (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (S : Set X) :
    Stable R S ↔ Up R S = S := by
  constructor
  · intro hs
    exact Set.Subset.antisymm (up_least R hs Set.Subset.rfl) (up_contains R hrefl S)
  · intro h
    rw [← h]
    exact up_stable R htrans S

theorem reachable_iff_all_invariants (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (a b : X) :
    R a b ↔ ∀ S : Set X, Stable R S → a ∈ S → b ∈ S := by
  constructor
  · intro hab S hs ha
    exact hs a b hab ha
  · intro h
    obtain ⟨x,hx,hxb⟩ := h (Up R {a}) (up_stable R htrans {a})
      (up_contains R hrefl {a} (Set.mem_singleton a))
    have hxa : x = a := Set.mem_singleton_iff.mp hx
    simpa [hxa] using hxb

def PresBy (E : A → X → X → Prop) (S : Set X) (f : A) : Prop :=
  ∀ a b, E f a b → a ∈ S → b ∈ S

theorem preserve_all_iff_edge_inclusion (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (E : A → X → X → Prop) (f : A) :
    (∀ S : Set X, Stable R S → PresBy E S f) ↔
    ∀ a b, E f a b → R a b := by
  constructor
  · intro h a b he
    apply (reachable_iff_all_invariants R hrefl htrans a b).mpr
    exact fun S hs ha => h S hs a b he ha
  · intro h S hs a b he ha
    exact hs a b (h a b he) ha

theorem stable_bounds_iff (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (P N : Set X) :
    (∃ S : Set X, Stable R S ∧ P ⊆ S ∧ ∀ b ∈ N, b ∉ S) ↔
    ∀ a ∈ P, ∀ b ∈ N, ¬ R a b := by
  constructor
  · rintro ⟨S,hs,hp,hn⟩ a ha b hb hab
    exact hn b hb (hs a b hab (hp ha))
  · intro h
    refine ⟨Up R P, up_stable R htrans P, up_contains R hrefl P, ?_⟩
    rintro b hb ⟨a,ha,hab⟩
    exact h a ha b hb hab

theorem stable_one_forbidden_iff (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (P N : Set X) (s t : X) :
    (∃ S : Set X, Stable R S ∧ P ⊆ S ∧ (∀ b ∈ N, b ∉ S) ∧ s ∈ S ∧ t ∉ S) ↔
    (∀ a ∈ P, ∀ b ∈ N, ¬ R a b) ∧ (∀ a ∈ P, ¬ R a t) ∧
    (∀ b ∈ N, ¬ R s b) ∧ ¬ R s t := by
  constructor
  · rintro ⟨S,hs,hp,hn,hs',ht'⟩
    exact ⟨fun a ha b hb hab => hn b hb (hs a b hab (hp ha)),
      fun a ha hat => ht' (hs a t hat (hp ha)),
      fun b hb hsb => hn b hb (hs s b hsb hs'),
      fun hst => ht' (hs s t hst hs')⟩
  · rintro ⟨hold,hpt,hsn,hst⟩
    have h : ∀ a ∈ P ∪ {s}, ∀ b ∈ N ∪ {t}, ¬ R a b := by
      intro a ha b hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hold a ha b hb
      · have hbt : b = t := Set.mem_singleton_iff.mp hb
        subst b
        exact hpt a ha
      · have has : a = s := Set.mem_singleton_iff.mp ha
        subst a
        exact hsn b hb
      · have has : a = s := Set.mem_singleton_iff.mp ha
        have hbt : b = t := Set.mem_singleton_iff.mp hb
        subst a
        subst b
        exact hst
    obtain ⟨S,hs,hp,hn⟩ := (stable_bounds_iff R hrefl htrans (P ∪ {s}) (N ∪ {t})).mpr h
    exact ⟨S,hs,fun a ha => hp (Or.inl ha),fun b hb => hn b (Or.inl hb),
      hp (Or.inr (Set.mem_singleton s)),hn t (Or.inr (Set.mem_singleton t))⟩

theorem stable_joint_forbidden_iff {I : Type*} (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (P N : Set X) (s t : I → X) :
    (∃ S : Set X, Stable R S ∧ P ⊆ S ∧ (∀ b ∈ N, b ∉ S) ∧
      ∀ i, s i ∈ S ∧ t i ∉ S) ↔
    (∀ a ∈ P, ∀ b ∈ N, ¬ R a b) ∧
    (∀ a ∈ P, ∀ i, ¬ R a (t i)) ∧
    (∀ i, ∀ b ∈ N, ¬ R (s i) b) ∧
    (∀ i j, ¬ R (s i) (t j)) := by
  constructor
  · rintro ⟨S,hs,hp,hn,hst⟩
    exact ⟨fun a ha b hb hab => hn b hb (hs a b hab (hp ha)),
      fun a ha i hat => (hst i).2 (hs a _ hat (hp ha)),
      fun i b hb hsb => hn b hb (hs _ b hsb (hst i).1),
      fun i j hij => (hst j).2 (hs _ _ hij (hst i).1)⟩
  · rintro ⟨hold,hpt,hsn,hst⟩
    have h : ∀ a ∈ P ∪ Set.range s, ∀ b ∈ N ∪ Set.range t, ¬ R a b := by
      intro a ha b hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hold a ha b hb
      · obtain ⟨j,rfl⟩ := hb
        exact hpt a ha j
      · obtain ⟨i,rfl⟩ := ha
        exact hsn i b hb
      · obtain ⟨i,rfl⟩ := ha
        obtain ⟨j,rfl⟩ := hb
        exact hst i j
    obtain ⟨S,hs,hp,hn⟩ :=
      (stable_bounds_iff R hrefl htrans (P ∪ Set.range s) (N ∪ Set.range t)).mpr h
    exact ⟨S,hs,fun a ha => hp (Or.inl ha),fun b hb => hn b (Or.inl hb),
      fun i => ⟨hp (Or.inr ⟨i,rfl⟩),hn _ (Or.inr ⟨i,rfl⟩)⟩⟩

theorem shared_pin_conflict {I : Type*} (P N : Set X) (s t : I → X)
    (i j : I) (h : R (s i) (t j)) :
    ¬ ∃ S : Set X, Stable R S ∧ P ⊆ S ∧
      (∀ a ∈ N, a ∉ S) ∧ ∀ k, s k ∈ S ∧ t k ∉ S := by
  rintro ⟨S,hs,_,_,hp⟩
  exact (hp j).2 (hs _ _ h (hp i).1)

end BooleanInvariants
section LatticeBounds
variable {X L : Type*} [CompleteLattice L] (R : X → X → Prop)

def IsotoneR (r : X → L) : Prop := ∀ a b, R a b → r a ≤ r b

def Low (ell : X → L) (x : X) : L :=
  ⨆ a : {a : X // R a x}, ell a.val

def High (u : X → L) (x : X) : L :=
  ⨅ b : {b : X // R x b}, u b.val

def Compatible (ell u : X → L) : Prop :=
  ∀ a b, R a b → ell a ≤ u b

def Completion (ell u r : X → L) : Prop :=
  IsotoneR R r ∧ (∀ a, ell a ≤ r a) ∧ ∀ a, r a ≤ u a

theorem low_above {ell : X → L} {a b : X} (hab : R a b) :
    ell a ≤ Low R ell b := le_iSup_of_le ⟨a,hab⟩ le_rfl

theorem high_below {u : X → L} {a b : X} (hab : R a b) :
    High R u a ≤ u b := iInf_le_of_le ⟨b,hab⟩ le_rfl

theorem low_isotone (htrans : ∀ a b c, R a b → R b c → R a c) (ell : X → L) :
    IsotoneR R (Low R ell) := by
  intro a b hab
  apply iSup_le
  intro z
  exact low_above R (htrans _ _ _ z.property hab)

theorem high_isotone (htrans : ∀ a b c, R a b → R b c → R a c) (u : X → L) :
    IsotoneR R (High R u) := by
  intro a b hab
  apply le_iInf
  intro z
  exact high_below R (htrans _ _ _ hab z.property)

theorem low_lower_bound (hrefl : ∀ x, R x x) (ell : X → L) (a : X) :
    ell a ≤ Low R ell a := low_above R (hrefl a)

theorem high_upper_bound (hrefl : ∀ x, R x x) (u : X → L) (a : X) :
    High R u a ≤ u a := high_below R (hrefl a)

theorem envelopes_order (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) (a : X) :
    Low R ell a ≤ High R u a := by
  apply iSup_le
  intro x
  apply le_iInf
  intro y
  exact h _ _ (htrans _ _ _ x.property y.property)

theorem low_completes (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) :
    Completion R ell u (Low R ell) :=
  ⟨low_isotone R htrans ell,low_lower_bound R hrefl ell,
    fun a => (envelopes_order R htrans h a).trans (high_upper_bound R hrefl u a)⟩

theorem high_completes (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) :
    Completion R ell u (High R u) :=
  ⟨high_isotone R htrans u,fun a => (low_lower_bound R hrefl ell a).trans
    (envelopes_order R htrans h a),high_upper_bound R hrefl u⟩

theorem completion_compatible {ell u r : X → L} (h : Completion R ell u r) :
    Compatible R ell u := by
  intro a b hab
  exact (h.2.1 a).trans ((h.1 a b hab).trans (h.2.2 b))

theorem completion_exists_iff (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (ell u : X → L) :
    (∃ r, Completion R ell u r) ↔ Compatible R ell u := by
  constructor
  · rintro ⟨r,hr⟩
    exact completion_compatible R hr
  · intro h
    exact ⟨Low R ell,low_completes R hrefl htrans h⟩

theorem compatible_iff_envelopes (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c) (ell u : X → L) :
    Compatible R ell u ↔ ∀ a, Low R ell a ≤ High R u a := by
  constructor
  · exact envelopes_order R htrans
  · intro h a b hab
    exact (low_above R hab).trans ((h b).trans (high_upper_bound R hrefl u b))

theorem low_le_completion {ell u r : X → L} (h : Completion R ell u r) (a : X) :
    Low R ell a ≤ r a := by
  apply iSup_le
  intro z
  exact (h.2.1 _).trans (h.1 _ _ z.property)

theorem completion_le_high {ell u r : X → L} (h : Completion R ell u r) (a : X) :
    r a ≤ High R u a := by
  apply le_iInf
  intro z
  exact (h.1 _ _ z.property).trans (h.2.2 _)

theorem completion_iff_enveloped (hrefl : ∀ x, R x x) (ell u r : X → L) :
    Completion R ell u r ↔
    IsotoneR R r ∧ (∀ a, Low R ell a ≤ r a) ∧ ∀ a, r a ≤ High R u a := by
  constructor
  · intro h
    exact ⟨h.1,low_le_completion R h,completion_le_high R h⟩
  · rintro ⟨hr,hl,hu⟩
    exact ⟨hr,fun a => (low_lower_bound R hrefl ell a).trans (hl a),
      fun a => (hu a).trans (high_upper_bound R hrefl u a)⟩

noncomputable def Spike (s : X) (c : L) (x : X) : L := by
  classical
  exact if R s x then c else ⊥

theorem spike_on {s x : X} (c : L) (h : R s x) : Spike R s c x = c := by
  classical
  simp [Spike,h]

theorem spike_off {s x : X} (c : L) (h : ¬ R s x) : Spike R s c x = ⊥ := by
  classical
  simp [Spike,h]

theorem spike_isotone (htrans : ∀ a b c, R a b → R b c → R a c) (s : X) (c : L) :
    IsotoneR R (Spike R s c) := by
  classical
  intro a b hab
  by_cases ha : R s a
  · rw [spike_on R c ha,spike_on R c (htrans _ _ _ ha hab)]
  · rw [spike_off R c ha]
    exact bot_le

noncomputable def WitnessLaw (ell u : X → L) (s : X) (x : X) : L :=
  Low R ell x ⊔ Spike R s (High R u s) x

theorem witness_law_completes (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) (s : X) :
    Completion R ell u (WitnessLaw R ell u s) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b hab
    exact sup_le_sup (low_isotone R htrans ell a b hab)
      (spike_isotone R htrans s (High R u s) a b hab)
  · intro a
    exact (low_lower_bound R hrefl ell a).trans le_sup_left
  · intro a
    apply sup_le
    · exact (low_completes R hrefl htrans h).2.2 a
    · by_cases ha : R s a
      · rw [spike_on R _ ha]
        exact high_below R ha
      · rw [spike_off R _ ha]
        exact bot_le

theorem witness_at_source (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) (s : X) :
    WitnessLaw R ell u s s = High R u s := by
  unfold WitnessLaw
  rw [spike_on R _ (hrefl s),sup_eq_right.mpr (envelopes_order R htrans h s)]

theorem witness_off_cone (ell u : X → L) (s t : X) (h : ¬ R s t) :
    WitnessLaw R ell u s t = Low R ell t := by
  unfold WitnessLaw
  rw [spike_off R _ h,sup_bot_eq]

theorem forced_pair_iff (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) (s t : X) :
    (∀ r, Completion R ell u r → r s ≤ r t) ↔
    R s t ∨ High R u s ≤ Low R ell t := by
  constructor
  · intro hall
    by_cases hr : R s t
    · exact Or.inl hr
    · right
      have hv := hall (WitnessLaw R ell u s) (witness_law_completes R hrefl htrans h s)
      rw [witness_at_source R hrefl htrans h s,witness_off_cone R ell u s t hr] at hv
      exact hv
  · rintro (hr|hb) r hcomp
    · exact hcomp.1 s t hr
    · exact (completion_le_high R hcomp s).trans (hb.trans (low_le_completion R hcomp t))

theorem incompatible_pair_has_witness (hrefl : ∀ x, R x x)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {ell u : X → L} (h : Compatible R ell u) (s t : X)
    (hs : ¬ R s t) (hb : ¬ High R u s ≤ Low R ell t) :
    ∃ r, Completion R ell u r ∧ ¬ r s ≤ r t := by
  refine ⟨WitnessLaw R ell u s,witness_law_completes R hrefl htrans h s,?_⟩
  rw [witness_at_source R hrefl htrans h s,witness_off_cone R ell u s t hs]
  exact hb

end LatticeBounds


section IndexedPins
variable {X L I J : Type*} [CompleteLattice L] (R : X → X → Prop)
variable (a : I → X) (la : I → L) (b : J → X) (ub : J → L)

def PinLaw (r : X → L) : Prop :=
  IsotoneR R r ∧ (∀ i, la i ≤ r (a i)) ∧ ∀ j, r (b j) ≤ ub j

def PinLow (z : X) : L :=
  ⨆ i : {i : I // R (a i) z}, la i.val

theorem pin_low_isotone (htrans : ∀ x y z, R x y → R y z → R x z) :
    IsotoneR R (PinLow R a la) := by
  intro x y hxy
  apply iSup_le
  intro i
  exact le_iSup_of_le ⟨i.val,htrans _ _ _ i.property hxy⟩ le_rfl

theorem pin_low_lower (hrefl : ∀ x, R x x) (i : I) :
    la i ≤ PinLow R a la (a i) :=
  le_iSup_of_le ⟨i,hrefl _⟩ le_rfl

theorem pin_low_upper (h : ∀ i j, R (a i) (b j) → la i ≤ ub j) (j : J) :
    PinLow R a la (b j) ≤ ub j := by
  apply iSup_le
  intro i
  exact h i.val j i.property

theorem pins_complete_iff (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) :
    (∃ r : X → L, PinLaw R a la b ub r) ↔
    ∀ i j, R (a i) (b j) → la i ≤ ub j := by
  constructor
  · rintro ⟨r,hr⟩ i j hij
    exact (hr.2.1 i).trans ((hr.1 _ _ hij).trans (hr.2.2 j))
  · intro h
    exact ⟨PinLow R a la,pin_low_isotone R a la htrans,
      pin_low_lower R a la hrefl,pin_low_upper R a la b ub h⟩

theorem pins_least {r : X → L} (hr : PinLaw R a la b ub r) (z : X) :
    PinLow R a la z ≤ r z := by
  apply iSup_le
  intro i
  exact (hr.2.1 i.val).trans (hr.1 _ _ i.property)

theorem conflicting_exact_pins {x y : X} {r : X → L} (hr : IsotoneR R r)
    (hxy : R x y) (u v : L) (hu : r x = u) (hv : r y = v) : u ≤ v := by
  rw [←hu,←hv]
  exact hr _ _ hxy

end IndexedPins

section NamedWitnesses
variable {X J I : Type*} (R : J → X → X → Prop)
variable (P N : J → Set X) (E : I → J → X → X → Prop)

def NamedLaw (S : J → Set X) : Prop :=
  (∀ j, Stable (R j) (S j) ∧ P j ⊆ S j ∧ ∀ b ∈ N j, b ∉ S j) ∧
  ∀ i, ∃ j x y, E i j x y ∧ x ∈ S j ∧ y ∉ S j

def CompatibleChoices (j : I → J) (s t : I → X) : Prop :=
  (∀ i, E i (j i) (s i) (t i)) ∧
  (∀ k a, a ∈ P k → ∀ b, b ∈ N k → ¬ R k a b) ∧
  (∀ i a, a ∈ P (j i) → ¬ R (j i) a (t i)) ∧
  (∀ i b, b ∈ N (j i) → ¬ R (j i) (s i) b) ∧
  (∀ i l, j i = j l → ¬ R (j i) (s i) (t l))

theorem named_choices_necessary (S : J → Set X) (hS : NamedLaw R P N E S) :
    ∃ j s t, CompatibleChoices R P N E j s t := by
  classical
  choose j s t he hs ht using hS.2
  refine ⟨j,s,t,he,?_,?_,?_,?_⟩
  · intro k a ha b hb hab
    exact (hS.1 k).2.2 b hb ((hS.1 k).1 a b hab ((hS.1 k).2.1 ha))
  · intro i a ha hat
    exact ht i ((hS.1 (j i)).1 a _ hat ((hS.1 (j i)).2.1 ha))
  · intro i b hb hsb
    exact (hS.1 (j i)).2.2 b hb ((hS.1 (j i)).1 _ b hsb (hs i))
  · intro i l hj hst
    have hh := (hS.1 (j i)).1 _ _ hst (hs i)
    rw [hj] at hh
    exact ht l hh

def AddedPos (j : I → J) (s : I → X) (k : J) : Set X :=
  P k ∪ {a | ∃ i, j i = k ∧ s i = a}

def AddedNeg (j : I → J) (t : I → X) (k : J) : Set X :=
  N k ∪ {b | ∃ i, j i = k ∧ t i = b}

theorem named_choices_no_conflict (j : I → J) (s t : I → X)
    (h : CompatibleChoices R P N E j s t)
    (k : J) (a b : X) (ha : a ∈ AddedPos P j s k) (hb : b ∈ AddedNeg N j t k) :
    ¬ R k a b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h.2.1 k a ha b hb
  · obtain ⟨l,hjl,rfl⟩ := hb
    rw [←hjl] at ha ⊢
    exact h.2.2.1 l a ha
  · obtain ⟨i,hji,rfl⟩ := ha
    rw [←hji] at hb ⊢
    exact h.2.2.2.1 i b hb
  · obtain ⟨i,hji,rfl⟩ := ha
    obtain ⟨l,hjl,rfl⟩ := hb
    rw [←hji]
    exact h.2.2.2.2 i l (hji.trans hjl.symm)

theorem named_choice_realizes (hrefl : ∀ k x, R k x x)
    (htrans : ∀ k x y z, R k x y → R k y z → R k x z)
    (j : I → J) (s t : I → X) (h : CompatibleChoices R P N E j s t) :
    NamedLaw R P N E (fun k => Up (R k) (AddedPos P j s k)) := by
  refine ⟨?_,?_⟩
  · intro k
    refine ⟨up_stable (R k) (htrans k) _,?_,?_⟩
    · intro a ha
      exact up_contains (R k) (hrefl k) _ (Or.inl ha)
    · rintro b hb ⟨a,ha,hab⟩
      exact named_choices_no_conflict R P N E j s t h k a b ha (Or.inl hb) hab
  · intro i
    refine ⟨j i,s i,t i,h.1 i,?_,?_⟩
    · exact up_contains (R (j i)) (hrefl _) _ (Or.inr ⟨i,rfl,rfl⟩)
    · rintro ⟨a,ha,hab⟩
      exact named_choices_no_conflict R P N E j s t h (j i) a (t i)
        ha (Or.inr ⟨i,rfl,rfl⟩) hab

theorem named_realization_iff (hrefl : ∀ k x, R k x x)
    (htrans : ∀ k x y z, R k x y → R k y z → R k x z) :
    (∃ S, NamedLaw R P N E S) ↔ ∃ j s t, CompatibleChoices R P N E j s t := by
  constructor
  · rintro ⟨S,hS⟩
    exact named_choices_necessary R P N E S hS
  · rintro ⟨j,s,t,h⟩
    exact ⟨_,named_choice_realizes R P N E hrefl htrans j s t h⟩

end NamedWitnesses

section Groups
variable {G H : Type*} [Group G] [Group H]

def GroupTest (K : Subgroup (G × H)) (u : G) (v : H) : Prop :=
  (u,v⁻¹) ∈ K

def GroupPreserves (K : Subgroup (G × H)) (a : G) (b : H) : Prop :=
  ∀ u v, GroupTest K u (v*b) → GroupTest K (a*u) v

theorem group_member_preserves (K : Subgroup (G × H)) (a : G) (b : H)
    (h : (a,b) ∈ K) : GroupPreserves K a b := by
  intro u v huv
  change (u,(v*b)⁻¹) ∈ K at huv
  change (a*u,v⁻¹) ∈ K
  have hh := K.mul_mem h huv
  simpa [Prod.mk_mul_mk,mul_inv_rev,←mul_assoc] using hh

theorem group_preserves_member (K : Subgroup (G × H)) (a : G) (b : H)
    (h : GroupPreserves K a b) : (a,b) ∈ K := by
  have h1 : GroupTest K 1 (b⁻¹*b) := by
    change ((1 : G),(b⁻¹*b)⁻¹) ∈ K
    rw [inv_mul_cancel, inv_one]
    exact K.one_mem
  have h2 := h 1 b⁻¹ h1
  change (a*1,(b⁻¹)⁻¹) ∈ K at h2
  simpa using h2

theorem group_preserves_iff (K : Subgroup (G × H)) (a : G) (b : H) :
    GroupPreserves K a b ↔ (a,b) ∈ K :=
  ⟨group_preserves_member K a b,group_member_preserves K a b⟩

variable {Q : Type*} [Group Q]

theorem diagonal_difference_iff (L : Subgroup (Q × Q)) (hd : ∀ q, (q,q) ∈ L)
    (a b : Q) : (a,b) ∈ L ↔ (a*b⁻¹,1) ∈ L := by
  constructor
  · intro h
    have hh := L.mul_mem h (L.inv_mem (hd b))
    simpa using hh
  · intro h
    have hh := L.mul_mem h (hd b)
    simpa [mul_assoc] using hh

def Axis (L : Subgroup (Q × Q)) : Subgroup Q where
  carrier := {q | (q,1) ∈ L}
  one_mem' := L.one_mem
  mul_mem' := by
    intro a b ha hb
    have h := L.mul_mem ha hb
    simpa using h
  inv_mem' := by
    intro a ha
    have h := L.inv_mem ha
    simpa using h

theorem axis_conjugate (L : Subgroup (Q × Q)) (hd : ∀ q, (q,q) ∈ L)
    {d : Q} (h : d ∈ Axis L) (q : Q) : q*d*q⁻¹ ∈ Axis L := by
  change (d,1) ∈ L at h
  change (q*d*q⁻¹,1) ∈ L
  have hh := L.mul_mem (L.mul_mem (hd q) h) (L.inv_mem (hd q))
  simpa using hh

theorem axis_recovers (L : Subgroup (Q × Q)) (hd : ∀ q, (q,q) ∈ L)
    (a b : Q) : (a,b) ∈ L ↔ a*b⁻¹ ∈ Axis L :=
  diagonal_difference_iff L hd a b

theorem axis_injective_on_diagonal {L M : Subgroup (Q × Q)}
    (hl : ∀ q, (q,q) ∈ L) (hm : ∀ q, (q,q) ∈ M)
    (h : Axis L = Axis M) : L = M := by
  ext p
  rcases p with ⟨a,b⟩
  rw [axis_recovers L hl,axis_recovers M hm,h]

end Groups

section IdentityFiber
variable {A G : Type*} [Inhabited G]

theorem hidden_projection_surjective : Function.Surjective (Prod.fst : A × G → A) :=
  fun a => ⟨(a,default),rfl⟩

omit [Inhabited G] in
theorem hidden_projection_not_injective [Nonempty A] (g h : G) (hne : g ≠ h) :
    ¬ Function.Injective (Prod.fst : A × G → A) := by
  intro hi
  obtain ⟨a⟩ := ‹Nonempty A›
  have he : (a,g) = (a,h) := hi rfl
  exact hne (congrArg Prod.snd he)

end IdentityFiber
end MixedLawRecognition
