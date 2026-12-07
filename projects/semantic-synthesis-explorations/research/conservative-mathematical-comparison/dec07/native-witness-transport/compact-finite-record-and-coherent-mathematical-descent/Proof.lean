import Mathlib

namespace NativeCompactGrades
open Set Filter
open scoped Topology

section CompactWitness
variable {X I E : Type*} [TopologicalSpace X]

theorem compact_exact_test (s : Set X) (hs : IsCompact s)
    (C : I → Set X) (hc : ∀ i, IsClosed (C i)) :
    (∃ x ∈ s, ∀ i, x ∈ C i) ↔
      (∀ F : Finset I, ∃ x ∈ s, ∀ i ∈ F, x ∈ C i) := by
  classical
  constructor
  · rintro ⟨x,hx,h⟩ F
    exact ⟨x,hx,fun i _ => h i⟩
  · intro h
    have hh : ∀ F : Finset I, (s ∩ ⋂ i ∈ F, C i).Nonempty := by
      intro F
      rcases h F with ⟨x,hx,hxC⟩
      exact ⟨x, hx, by simpa only [mem_iInter] using hxC⟩
    rcases hs.inter_iInter_nonempty C hc hh with ⟨x,hx,hxC⟩
    exact ⟨x,hx,by simpa only [mem_iInter] using hxC⟩

theorem finite_exclusion (s : Set X) (hs : IsCompact s)
    (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    (h : ¬ ∃ x ∈ s, ∀ i, x ∈ C i) :
    ∃ F : Finset I, ¬ ∃ x ∈ s, ∀ i ∈ F, x ∈ C i := by
  classical
  rw [compact_exact_test s hs C hc] at h
  push_neg at h ⊢
  exact h

theorem fibre_test_iff {Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (y : Y) (hs : IsCompact (f ⁻¹' {y}))
    (C : I → Set X) (hc : ∀ i, IsClosed (C i)) :
    (∃ x, f x = y ∧ ∀ i, x ∈ C i) ↔
      (∀ F : Finset I, ∃ x, f x = y ∧ ∀ i ∈ F, x ∈ C i) := by
  simpa only [mem_preimage,mem_singleton_iff] using
    compact_exact_test (f ⁻¹' {y}) hs C hc

theorem closed_existential_projection {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [CompactSpace X] [T2Space P]
    (R : Set (P × X)) (h : IsClosed R) :
    IsClosed {p : P | ∃ x : X, (p,x) ∈ R} := by
  have he : {p : P | ∃ x : X, (p,x) ∈ R} = Prod.fst '' R := by
    ext p
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(p,x),hx,rfl⟩
    · rintro ⟨⟨a,x⟩,hx,rfl⟩
      exact ⟨x,hx⟩
  rw [he]
  exact (h.isCompact.image continuous_fst).isClosed

theorem compactDirectedWitness (s : Set X) (hs : IsCompact s)
    (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    (hne : ∀ i, (s ∩ C i).Nonempty)
    (hsne : s.Nonempty)
    (hd : ∀ i j, ∃ k, C k ⊆ C i ∩ C j) :
    ∃ x ∈ s, ∀ i, x ∈ C i := by
  classical
  rw [compact_exact_test s hs C hc]
  intro F
  induction F using Finset.induction_on with
  | empty =>
    rcases hsne with ⟨x,hx⟩
    exact ⟨x,hx,by simp⟩
  | insert i F hi ih =>
    by_cases hf : F.Nonempty
    · have bound : ∀ G : Finset I, G.Nonempty → ∃ k, ∀ j ∈ G, C k ⊆ C j := by
        intro G
        induction G using Finset.induction_on with
        | empty => simp
        | insert a G ha hG =>
          intro hn
          by_cases hneG : G.Nonempty
          · rcases hG hneG with ⟨b,hb⟩
            rcases hd a b with ⟨k,hk⟩
            refine ⟨k,?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact fun x hx => (hk hx).1
            · exact fun x hx => hb j hj (hk hx).2
          · have hG0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneG
            subst G
            exact ⟨a,by simp⟩
      rcases bound (insert i F) (by simp) with ⟨k,hk⟩
      rcases hne k with ⟨x,hxs,hxk⟩
      exact ⟨x,hxs,fun j hj => hk j hj hxk⟩
    · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
      subst F
      rcases hne i with ⟨x,hxs,hxi⟩
      exact ⟨x,hxs,by simpa using hxi⟩

end CompactWitness

section DiagramRecords
variable {I E : Type*} {X : I → Type*}
variable [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
variable (src dst : E → I) (move : ∀ e, X (src e) → X (dst e))

def Record (x : ∀ i, X i) : Prop := ∀ e, move e (x (src e)) = x (dst e)

def edgeSet (e : E) : Set (∀ i, X i) := {x | move e (x (src e)) = x (dst e)}

theorem record_closed (h : ∀ e, Continuous (move e)) :
    IsClosed {x | Record src dst move x} := by
  have hh : {x | Record src dst move x} = ⋂ e, edgeSet src dst move e := by
    ext x
    simp only [mem_setOf_eq,Record,mem_iInter,edgeSet]
  rw [hh]
  apply isClosed_iInter
  intro e
  exact isClosed_eq ((h e).comp (continuous_apply (src e))) (continuous_apply (dst e))

theorem exact_compatible_record (K : Set (∀ i, X i)) (hK : IsCompact K)
    (h : ∀ e, Continuous (move e))
    (hfin : ∀ F : Finset E, ∃ x ∈ K, ∀ e ∈ F,
      move e (x (src e)) = x (dst e)) :
    ∃ x ∈ K, Record src dst move x := by
  have he : ∀ e, IsClosed (edgeSet src dst move e) := by
    intro e
    exact isClosed_eq ((h e).comp (continuous_apply (src e))) (continuous_apply (dst e))
  exact (compact_exact_test K hK (edgeSet src dst move) he).mpr hfin

theorem finite_diagram_conflict (K : Set (∀ i, X i)) (hK : IsCompact K)
    (h : ∀ e, Continuous (move e)) (hn : ¬ ∃ x ∈ K, Record src dst move x) :
    ∃ F : Finset E, ¬ ∃ x ∈ K, ∀ e ∈ F,
      move e (x (src e)) = x (dst e) := by
  have he : ∀ e, IsClosed (edgeSet src dst move e) := by
    intro e
    exact isClosed_eq ((h e).comp (continuous_apply (src e))) (continuous_apply (dst e))
  exact finite_exclusion K hK (edgeSet src dst move) he hn

theorem record_with_literal_mark [∀ i, CompactSpace (X i)]
    (h : ∀ e, Continuous (move e)) (i₀ : I) (m : X i₀)
    (hfin : ∀ F : Finset E, ∃ x : ∀ i, X i, x i₀ = m ∧
        ∀ e ∈ F, move e (x (src e)) = x (dst e)) :
    ∃ x : ∀ i, X i, x i₀ = m ∧ Record src dst move x := by
  let K : Set (∀ i, X i) := {x | x i₀ = m}
  have hc : IsClosed K := isClosed_eq (continuous_apply i₀) continuous_const
  exact exact_compatible_record src dst move K hc.isCompact h hfin

theorem record_with_all_closed_marks [∀ i, CompactSpace (X i)]
    (C : ∀ i, Set (X i)) (hc : ∀ i, IsClosed (C i))
    (h : ∀ e, Continuous (move e))
    (hfin : ∀ F : Finset E, ∃ x : ∀ i, X i, (∀ i, x i ∈ C i) ∧
        ∀ e ∈ F, move e (x (src e)) = x (dst e)) :
    ∃ x : ∀ i, X i, (∀ i, x i ∈ C i) ∧ Record src dst move x := by
  let K : Set (∀ i, X i) := ⋂ i, {x | x i ∈ C i}
  have hK : IsClosed K := isClosed_iInter (fun i =>
    (hc i).preimage (continuous_apply i))
  have hh : ∀ F : Finset E, ∃ x ∈ K, ∀ e ∈ F,
        move e (x (src e)) = x (dst e) := by
    intro F
    rcases hfin F with ⟨x,hx,hf⟩
    exact ⟨x,by simpa [K] using hx,hf⟩
  rcases exact_compatible_record src dst move K hK.isCompact h hh with ⟨x,hx,hrec⟩
  exact ⟨x,by simpa [K] using hx,hrec⟩

end DiagramRecords

section DirectedDiagram
variable {I : Type*} [Preorder I] {X : I → Type*}
variable [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)]
variable (restrict : ∀ {i j : I}, i ≤ j → X j → X i)
variable (comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
  restrict hij (restrict hjk x) = restrict (le_trans hij hjk) x)

def NativeCompatible (x : ∀ i, X i) : Prop :=
  ∀ (i j : I) (h : i ≤ j), restrict h (x j) = x i

include comp

theorem directed_finite_lifts
    (bound : ∀ F : Finset I, ∃ k, ∀ i ∈ F, i ≤ k)
    (inh : ∀ i, Nonempty (X i))
    (F : Finset {p : I × I // p.1 ≤ p.2}) :
    ∃ x : ∀ i, X i, ∀ e ∈ F, restrict e.property (x e.val.2) = x e.val.1 := by
  classical
  rcases bound (F.image (fun e => e.val.1) ∪ F.image (fun e => e.val.2)) with ⟨k,hk⟩
  let z : X k := Classical.choice (inh k)
  let x : ∀ i, X i := fun i => if h : i ≤ k then restrict h z else Classical.choice (inh i)
  refine ⟨x,?_⟩
  intro e he
  have hs : e.val.1 ≤ k := hk _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have ht : e.val.2 ≤ k := hk _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  simp only [x,dif_pos hs,dif_pos ht]
  exact comp e.property ht z

theorem directed_actual_limit_exists
    (bound : ∀ F : Finset I, ∃ k, ∀ i ∈ F, i ≤ k)
    (inh : ∀ i, Nonempty (X i)) (hc : ∀ {i j} (h : i ≤ j), Continuous (restrict h)) :
    ∃ x : ∀ i, X i, NativeCompatible restrict x := by
  classical
  let E := { p : I × I // p.1 ≤ p.2 }
  have hfin := directed_finite_lifts restrict comp bound inh
  obtain ⟨x,_,hx⟩ := exact_compatible_record (X:=X)
    (E:=E) (fun e => e.val.2) (fun e => e.val.1) (fun e => restrict e.property)
    Set.univ isCompact_univ (fun e => hc e.property) (by
      intro F
      obtain ⟨a,ha⟩ := hfin F
      exact ⟨a,Set.mem_univ _,ha⟩)
  refine ⟨x,?_⟩
  intro i j h
  exact hx (⟨(i,j),h⟩ : E)

theorem ancestor_actual_record_iff
    (bound : ∀ F : Finset I, ∃ k, ∀ i ∈ F, i ≤ k)
    (inh : ∀ i, Nonempty (X i)) (hc : ∀ {i j} (h : i ≤ j), Continuous (restrict h))
    (i₀ : I) (a : X i₀) :
    (∃ x : ∀ i, X i, x i₀ = a ∧ NativeCompatible restrict x) ↔
      (∀ j (h : i₀ ≤ j), ∃ b : X j, restrict h b = a) := by
  classical
  constructor
  · rintro ⟨x,he,hx⟩ j h
    exact ⟨x j,(hx i₀ j h).trans he⟩
  · intro ha
    let E := {p : I × I // p.1 ≤ p.2}
    have hfin : ∀ F : Finset E, ∃ x : ∀ i, X i, x i₀ = a ∧
          ∀ e ∈ F, restrict e.property (x e.val.2) = x e.val.1 := by
      intro F
      rcases bound (insert i₀
        (F.image (fun e => e.val.1) ∪ F.image (fun e => e.val.2))) with ⟨k,hk⟩
      have h0 : i₀ ≤ k := hk _ (Finset.mem_insert_self _ _)
      rcases ha k h0 with ⟨z,hz⟩
      let x : ∀ i, X i := fun i => if h : i ≤ k then restrict h z else Classical.choice (inh i)
      refine ⟨x,by simpa [x,h0] using hz,?_⟩
      intro e he
      have hs : e.val.1 ≤ k := hk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
      have ht : e.val.2 ≤ k := hk _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))
      simp only [x,dif_pos hs,dif_pos ht]
      exact comp e.property ht z
    obtain ⟨x,hx,hrec⟩ := record_with_literal_mark (X:=X) (E:=E)
      (fun e => e.val.2) (fun e => e.val.1) (fun e => restrict e.property)
      (fun e => hc e.property) i₀ a hfin
    exact ⟨x,hx,fun i j h => hrec (⟨(i,j),h⟩ : E)⟩

theorem ancestor_exclusion_one_stage
    (bound : ∀ F : Finset I, ∃ k, ∀ i ∈ F, i ≤ k)
    (inh : ∀ i, Nonempty (X i)) (hc : ∀ {i j} (h : i ≤ j), Continuous (restrict h))
    (i₀ : I) (a : X i₀)
    (hn : ¬ ∃ x : ∀ i, X i, x i₀ = a ∧ NativeCompatible restrict x) :
    ∃ (j : I) (h : i₀ ≤ j), ¬ ∃ b : X j, restrict h b = a := by
  classical
  rw [ancestor_actual_record_iff restrict comp bound inh hc i₀ a] at hn
  push_neg at hn ⊢
  exact hn

end DirectedDiagram

section FiniteAlternatives
variable {I B : Type*} [Preorder I] [Fintype B]

theorem finite_branch_survives
    (bound : ∀ F : Finset I, ∃ j, ∀ i ∈ F, i ≤ j)
    (P : I → B → Prop) (mono : ∀ i j, i ≤ j → ∀ b, P j b → P i b)
    (hlocal : ∀ i, ∃ b, P i b) :
    ∃ b, ∀ i, P i b := by
  classical
  by_contra hn
  push_neg at hn
  choose stage hs using hn
  rcases bound (Finset.univ.image stage) with ⟨j,hj⟩
  rcases hlocal j with ⟨b,hb⟩
  exact hs b (mono (stage b) j (hj _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))) b hb)

end FiniteAlternatives

section Ultralimit

variable {A X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

noncomputable def uLim (U : Ultrafilter A) (f : A → X) : X := (U.map f).lim

theorem uLim_tendsto (U : Ultrafilter A) (f : A → X) :
    Tendsto f (U : Filter A) (𝓝 (uLim U f)) := by
  unfold uLim
  have h := (U.map f).le_nhds_lim
  simpa only [Ultrafilter.coe_map] using h

theorem uLim_unique (U : Ultrafilter A) (f : A → X) (x : X)
    (h : Tendsto f (U : Filter A) (𝓝 x)) :
    uLim U f = x := tendsto_nhds_unique (uLim_tendsto U f) h

theorem uLim_eventually_same (U : Ultrafilter A) (f g : A → X)
    (h : f =ᶠ[(U : Filter A)] g) :
    uLim U f = uLim U g := by
  exact tendsto_nhds_unique ((uLim_tendsto U f).congr' h) (uLim_tendsto U g)

theorem uLim_constant (U : Ultrafilter A) (x : X) :
    uLim U (fun _ => x) = x :=
  uLim_unique U _ x tendsto_const_nhds

theorem uLim_natural (U : Ultrafilter A) (f : A → X) (g : X → Y)
    (hg : Continuous g) :
    uLim U (g ∘ f) = g (uLim U f) :=
  uLim_unique U _ _ ((hg.tendsto _).comp (uLim_tendsto U f))

theorem uLim_natural_eventual (U : Ultrafilter A) (f : A → X) (g : A → Y)
    (h : X → Y) (hc : Continuous h)
    (he : h ∘ f =ᶠ[(U : Filter A)] g) :
    h (uLim U f) = uLim U g := by
  rw [← uLim_natural U f h hc]
  exact uLim_eventually_same U _ _ he

theorem uLim_closed_constraint (U : Ultrafilter A) (f : A → X)
    (s : Set X) (hs : IsClosed s) (h : ∀ᶠ a in (U : Filter A), f a ∈ s) :
    uLim U f ∈ s := hs.mem_of_tendsto (uLim_tendsto U f) h

theorem uLim_fixed_mark (U : Ultrafilter A) (f : A → X)
    (h : X → Y) (hc : Continuous h) (y : Y)
    (he : ∀ᶠ a in (U : Filter A), h (f a) = y) :
    h (uLim U f) = y := by
  have he' : h ∘ f =ᶠ[(U : Filter A)] (fun _ => y) := he
  rw [uLim_natural_eventual U f _ h hc he',uLim_constant]

theorem uLim_binary (U : Ultrafilter A) (f : A → X) (g : A → Y) :
    uLim U (fun a => (f a,g a)) = (uLim U f,uLim U g) := by
  apply Prod.ext
  · exact (uLim_natural U (fun a => (f a,g a)) Prod.fst continuous_fst).symm
  · exact (uLim_natural U (fun a => (f a,g a)) Prod.snd continuous_snd).symm

theorem uLim_closed_relation (U : Ultrafilter A) (f : A → X) (g : A → Y)
    (R : Set (X × Y)) (hR : IsClosed R)
    (h : ∀ᶠ a in (U : Filter A), (f a,g a) ∈ R) :
    (uLim U f,uLim U g) ∈ R := by
  rw [← uLim_binary U f g]
  exact uLim_closed_constraint U _ R hR h

end Ultralimit

section ManyActualCoordinates
variable {A I E : Type*} {X : I → Type*}
variable [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
variable [∀ i, CompactSpace (X i)]
variable (U : Ultrafilter A)

theorem finite_cone_ultralimit (f : ∀ i, A → X i)
    (src dst : E → I) (move : ∀ e, X (src e) → X (dst e))
    (hc : ∀ e, Continuous (move e))
    (he : ∀ e, move e ∘ f (src e) =ᶠ[(U : Filter A)] f (dst e)) :
    ∃ x : ∀ i, X i, (∀ i, x i = uLim U (f i)) ∧ Record src dst move x := by
  refine ⟨fun i => uLim U (f i),fun _ => rfl,?_⟩
  intro e
  exact uLim_natural_eventual U (f (src e)) (f (dst e)) (move e) (hc e) (he e)

theorem finite_cone_retains_all_actual_marks {Y : I → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, CompactSpace (Y i)]
    (f : ∀ i, A → X i) (readout : ∀ i, X i → Y i)
    (hc : ∀ i, Continuous (readout i)) (y : ∀ i, Y i)
    (he : ∀ i, ∀ᶠ a in (U : Filter A), readout i (f i a) = y i) :
    ∀ i, readout i (uLim U (f i)) = y i := by
  intro i
  exact uLim_fixed_mark U _ _ (hc i) _ (he i)

theorem finite_cone_retains_strict_tuple (f : ∀ i, A → X i) (x : ∀ i, X i)
    (h : ∀ i, f i =ᶠ[(U : Filter A)] (fun _ => x i)) :
    (fun i => uLim U (f i)) = x := by
  funext i
  rw [uLim_eventually_same U _ _ (h i),uLim_constant]

theorem finite_cone_commutes_native_maps {Y : I → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, CompactSpace (Y i)]
    (f : ∀ i, A → X i) (g : ∀ i, A → Y i)
    (φ : ∀ i, X i → Y i) (hc : ∀ i, Continuous (φ i))
    (he : ∀ i, φ i ∘ f i =ᶠ[(U : Filter A)] g i) :
    (fun i => φ i (uLim U (f i))) = (fun i => uLim U (g i)) := by
  funext i
  exact uLim_natural_eventual U (f i) (g i) (φ i) (hc i) (he i)

end ManyActualCoordinates

section AlgebraicDefects
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable (D : AddSubgroup G) (f : G →+ H) (hD : D ≤ f.ker)

noncomputable def gradeMap : G ⧸ D →+ H := QuotientAddGroup.lift D f hD

theorem gradeMap_representative (g : G) :
    gradeMap D f hD (↑g) = f g := by
  exact QuotientAddGroup.lift_mk D hD g

theorem identity_defect_criterion :
    Function.Injective (gradeMap D f hD) ↔ f.ker ≤ D := by
  constructor
  · intro h g hg
    have h0 : gradeMap D f hD (↑g) = gradeMap D f hD 0 := by
      rw [gradeMap_representative,map_zero]
      exact hg
    exact (QuotientAddGroup.eq_zero_iff g).mp (h h0)
  · intro h
    apply (AddMonoidHom.ker_eq_bot_iff _).mp
    ext q
    refine QuotientAddGroup.induction_on q ?_
    intro g
    rw [AddMonoidHom.mem_ker,gradeMap_representative,AddSubgroup.mem_bot,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨fun hg => h hg,fun hg => hD hg⟩

theorem representative_defect_criterion :
    Function.Surjective (gradeMap D f hD) ↔ Function.Surjective f := by
  constructor
  · intro h y
    rcases h y with ⟨q,hq⟩
    rcases QuotientAddGroup.mk_surjective q with ⟨g,rfl⟩
    exact ⟨g,(gradeMap_representative D f hD g).symm.trans hq⟩
  · intro h y
    rcases h y with ⟨g,hg⟩
    exact ⟨↑g,(gradeMap_representative D f hD g).trans hg⟩

theorem both_defect_criterion :
    Function.Bijective (gradeMap D f hD) ↔ f.ker = D ∧ Function.Surjective f := by
  rw [Function.Bijective,identity_defect_criterion,representative_defect_criterion]
  exact ⟨fun ⟨h1,h2⟩ => ⟨le_antisymm h1 hD,h2⟩,
    fun ⟨h1,h2⟩ => ⟨le_of_eq h1,h2⟩⟩

noncomputable def identityKernel : AddSubgroup (G ⧸ D) := (gradeMap D f hD).ker

theorem actual_local_boundary_defect (g : G) :
    (↑g : G ⧸ D) ∈ identityKernel D f hD ∧ (↑g : G ⧸ D) ≠ 0 ↔
      g ∈ f.ker ∧ g ∉ D := by
  rw [identityKernel,AddMonoidHom.mem_ker,gradeMap_representative,ne_eq,
    QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_ker]

theorem every_identity_defect_has_old_cycle (q : G ⧸ D)
    (hq : q ∈ identityKernel D f hD) (hn : q ≠ 0) :
    ∃ g : G, (↑g : G ⧸ D) = q ∧ g ∈ f.ker ∧ g ∉ D := by
  rcases QuotientAddGroup.mk_surjective q with ⟨g,rfl⟩
  exact ⟨g,rfl,(actual_local_boundary_defect D f hD g).mp ⟨hq,hn⟩⟩

theorem missing_native_representative (y : H) :
    (¬ ∃ q, gradeMap D f hD q = y) ↔ y ∉ f.range := by
  constructor
  · intro h hy
    rcases hy with ⟨g,hg⟩
    exact h ⟨↑g,(gradeMap_representative D f hD g).trans hg⟩
  · intro h
    rintro ⟨q,hq⟩
    rcases QuotientAddGroup.mk_surjective q with ⟨g,rfl⟩
    exact h ⟨g,(gradeMap_representative D f hD g).symm.trans hq⟩

end AlgebraicDefects

section SharpTowers

theorem integer_tower_iterate (q : ℤ) (x : ℕ → ℤ)
    (h : ∀ i, x i = q * x (i+1)) (i k : ℕ) :
    x i = q^k * x (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    rw [← Nat.add_assoc, ← h (i+k)]
    exact ih

theorem integer_tower_divisible (q : ℤ) (x : ℕ → ℤ)
    (h : ∀ i, x i = q * x (i+1)) (i k : ℕ) :
    q^k ∣ x i :=
  ⟨x (i+k),integer_tower_iterate q x h i k⟩

theorem integer_tower_zero (q : ℤ) (hq : 2 ≤ q.natAbs)
    (x : ℕ → ℤ) (h : ∀ i, x i = q * x (i+1)) : ∀ i, x i = 0 := by
  intro i
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr (integer_tower_divisible q x h i (x i).natAbs)
  rw [Int.natAbs_pow] at hd
  have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have h2 := Nat.pow_le_pow_left hq (x i).natAbs
  have ht := Nat.lt_two_pow_self (n := (x i).natAbs)
  omega

theorem affine_step_transform (x y : ℤ) (h : x = 4*y+1) :
    3*x+1 = 4*(3*y+1) := by rw [h]; ring

theorem affine_tower_no_point (x : ℕ → ℤ) :
    ¬ ∀ i, x i = 4 * x (i+1) + 1 := by
  intro h
  let z : ℕ → ℤ := fun i => 3*x i+1
  have hz : ∀ i, z i = 4 * z (i+1) := fun i => affine_step_transform _ _ (h i)
  have hz0 := integer_tower_zero 4 (by norm_num) z hz 0
  dsimp [z] at hz0
  omega

theorem alternating_groupoid_no_joint_arrow (x : ℕ → ℤ)
    (hEven : ∀ i, x (2*i) = 2*x (2*i+1)+1)
    (hOdd : ∀ i, x (2*i+1) = 2*x (2*i+2)) : False := by
  apply affine_tower_no_point (fun i => x (2*i))
  intro i
  have h1 := hEven i
  have h2 := hOdd i
  rw [show 2*(i+1)=2*i+2 by omega]
  linarith

theorem groupoid_transition_comp (d : ℕ → ℤ) (a b c : ℕ) (m n : ℤ) :
    2*(m+n)+d c-d a = (2*m+d b-d a)+(2*n+d c-d b) := by ring

theorem groupoid_transition_identity (d : ℕ → ℤ) (a : ℕ) :
    2*0 + d a-d a = 0 := by ring

theorem groupoid_transition_inverse (d : ℕ → ℤ) (a b : ℕ) (m : ℤ) :
    2*(-m)+d a-d b = -(2*m+d b-d a) := by ring

theorem affine_step_finite_local (a : ℕ → ℤ) (n : ℕ) :
    ∃ x : ℕ → ℤ, ∀ i < n, x i = 2*x (i+1)+a i := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ n ih =>
    -- Any finite block lifts backwards from the chosen final value.
    let b : ℕ → ℤ := fun i =>
      ∑ j ∈ Finset.range (n+1-i), 2^j * a (i+j)
    refine ⟨b,?_⟩
    intro i hi
    have hn : n+1-i = (n+1-(i+1))+1 := by omega
    unfold b
    rw [hn,Finset.sum_range_succ']
    simp only [pow_zero,one_mul,add_zero]
    rw [Finset.mul_sum]
    apply congrArg₂ (·+·) ?_ rfl
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ']
    rw [show i+(j+1)=i+1+j by omega]
    ring

theorem mod_three_transition_identity (z : ℤ) :
    ((4*z : ℤ) : ZMod 3) = (z : ZMod 3) := by
  push_cast
  have h : (4 : ZMod 3) = 1 := by decide
  rw [h,one_mul]

theorem local_mod_three_lifts (a : ZMod 3) : ∃ z : ℤ, (z : ZMod 3) = a :=
  ZMod.intCast_surjective a

theorem compatible_integer_mod_three_constant_zero (z : ℕ → ℤ)
    (h : ∀ i, z i = 4*z (i+1)) : ∀ i, (z i : ZMod 3) = 0 := by
  intro i
  rw [integer_tower_zero 4 (by norm_num) z h i]
  simp

theorem mod_three_nonzero_class_lost :
    ¬ ∃ z : ℕ → ℤ, (∀ i, z i = 4*z (i+1)) ∧
      (∀ i, (z i : ZMod 3) = 1) := by
  rintro ⟨z,h,h'⟩
  have he := compatible_integer_mod_three_constant_zero z h 0
  rw [h' 0] at he
  exact one_ne_zero he

theorem decreasing_natural_tails_no_record :
    ¬ ∃ x : ℕ, ∀ i : ℕ, i ≤ x := by
  rintro ⟨x,h⟩
  have t := h (x+1)
  omega

end SharpTowers
end NativeCompactGrades
