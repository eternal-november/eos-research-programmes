import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace NativeCommon
universe u v w
section Fibres
variable {D : Type u} {W : Type v} {I : Type w}
def Fibre (pre : W → D) (d : D) := {w : W // pre w = d}
def returns (pre : W → D) (d : D) (lab : I → W) (h : ∀ i, pre (lab i) = d) :
    I → Fibre pre d := fun i => ⟨lab i, h i⟩

theorem return_injective (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) :
    Function.Injective (returns pre d lab h) ↔ Function.Injective lab := by
  constructor
  · intro hj i j e
    exact hj (Subtype.ext e)
  · intro hj i j e
    exact hj (congrArg Subtype.val e)

theorem return_surjective (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) :
    Function.Surjective (returns pre d lab h) ↔ ∀ w, pre w = d → ∃ i, lab i = w := by
  constructor
  · intro hs w hw
    obtain ⟨i, hi⟩ := hs ⟨w, hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro hs w
    obtain ⟨i, hi⟩ := hs w.val w.property
    exact ⟨i, Subtype.ext hi⟩

theorem exact_returns (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) :
    Function.Bijective (returns pre d lab h) ↔
      Function.Injective lab ∧ (∀ w, pre w = d → ∃ i, lab i = w) := by
  exact and_congr (return_injective pre d lab h) (return_surjective pre d lab h)

theorem empty_returns (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) [IsEmpty I] :
    Function.Bijective (returns pre d lab h) ↔ ∀ w, pre w ≠ d := by
  rw [exact_returns]
  constructor
  · intro hx w hw
    obtain ⟨i, _⟩ := hx.2 w hw
    exact isEmptyElim i
  · intro hx
    exact ⟨fun i => isEmptyElim i, fun w hw => False.elim (hx w hw)⟩

theorem exact_old_retains_label (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) (he : Function.Bijective (returns pre d lab h)) :
    ∀ w, pre w = d → ∃! i, lab i = w := by
  have hh := (exact_returns pre d lab h).mp he
  intro w hw
  obtain ⟨i, hi⟩ := hh.2 w hw
  exact ⟨i, hi, fun j hj => hh.1 (hj.trans hi.symm)⟩

theorem new_return_excluded (pre : W → D) (d : D) (lab : I → W)
    (h : ∀ i, pre (lab i) = d) (he : Function.Surjective (returns pre d lab h))
    (w : W) (hw : pre w = d) (hn : ∀ i, lab i ≠ w) : False := by
  obtain ⟨i, hi⟩ := (return_surjective pre d lab h).mp he w hw
  exact hn i hi

theorem cross_tag_conflict {V : I → Type v} (f : (Σ i, V i) → D)
    (hf : Function.Injective f) {i j : I} (hi : V i) (hj : V j)
    (h : f ⟨i,hi⟩ = f ⟨j,hj⟩) : i=j := by
  exact congrArg Sigma.fst (hf h)

theorem same_tag_conflict {V : I → Type v} (f : (Σ i, V i) → D)
    (hf : Function.Injective f) {i : I} (hi hj : V i)
    (h : f ⟨i,hi⟩ = f ⟨i,hj⟩) : hi=hj := by
  cases hf h
  rfl

theorem no_ordinary_free_nonempty (A : Type u) [Nonempty A] :
    ¬ Subsingleton (A → Bool) := by
  intro hs
  obtain ⟨a⟩ := ‹Nonempty A›
  have h : (fun _ : A => true) = (fun _ : A => false) := hs.elim _ _
  exact Bool.noConfusion (congrFun h a)

theorem exact_finite_exclusions [Infinite I] (s : Finset I) :
    ∃ i, i ∉ s := by
  classical
  obtain ⟨a, _, ha⟩ := Set.infinite_univ.exists_notMem_finset s
  exact ⟨a,ha⟩

theorem no_all_exclusions (lab : I → W) (h : ∀ w, ∃ i, lab i = w)
    (w : W) : ¬ ∀ i, lab i ≠ w := by
  intro hn
  obtain ⟨i, hi⟩ := h w
  exact hn i hi
end Fibres

section Pushouts
variable {C : Type u} [Category.{v} C] {A X B M : C}
variable (a : A ⟶ X) (s : A ⟶ B) [HasPushout a s] (m : X ⟶ M)
noncomputable def boundaryFibre :
    {k : pushout a s ⟶ M // pushout.inl a s ≫ k = m}
      ≃ {b : B ⟶ M // s ≫ b = a ≫ m} where
  toFun k := ⟨pushout.inr a s ≫ k.val, by
    rw [← Category.assoc, ← pushout.condition, Category.assoc, k.property]⟩
  invFun b := ⟨pushout.desc m b.val b.property.symm, by simp⟩
  left_inv k := by
    apply Subtype.ext
    apply pushout.hom_ext
    · simpa using k.property.symm
    · simp
  right_inv b := by
    apply Subtype.ext
    simp

theorem boundary_fibre_injective : Function.Injective (boundaryFibre a s m) :=
  (boundaryFibre a s m).injective

theorem boundary_fibre_surjective : Function.Surjective (boundaryFibre a s m) :=
  (boundaryFibre a s m).surjective

theorem boundary_empty_iff :
    IsEmpty {k : pushout a s ⟶ M // pushout.inl a s ≫ k = m} ↔
    IsEmpty {b : B ⟶ M // s ≫ b = a ≫ m} := by
  constructor
  · intro h
    exact ⟨fun b => h.false ((boundaryFibre a s m).symm b)⟩
  · intro h
    exact ⟨fun k => h.false ((boundaryFibre a s m) k)⟩
variable {I : Type w} (lab : I → (B ⟶ X)) (hl : ∀ i, s ≫ lab i = a)

noncomputable def oldExtension (i : I) :
    {b : B ⟶ M // s ≫ b = a ≫ m} :=
  ⟨lab i ≫ m, by rw [← Category.assoc,hl]⟩

noncomputable def oldPushoutReturn (i : I) :
    {k : pushout a s ⟶ M // pushout.inl a s ≫ k = m} :=
  (boundaryFibre a s m).symm (oldExtension a s m lab hl i)

theorem old_return_equivalence :
    Function.Bijective (oldPushoutReturn a s m lab hl) ↔
    Function.Bijective (oldExtension a s m lab hl) := by
  unfold oldPushoutReturn
  constructor
  · intro h
    have hh := (boundaryFibre a s m).bijective.comp h
    simpa [Function.comp_def] using hh
  · intro h
    exact (boundaryFibre a s m).symm.bijective.comp h

theorem old_return_exact_native :
    Function.Bijective (oldPushoutReturn a s m lab hl) ↔
      Function.Injective (fun i => lab i ≫ m) ∧
        (∀ b : B ⟶ M, s ≫ b = a ≫ m → ∃ i, lab i ≫ m = b) := by
  rw [old_return_equivalence]
  exact exact_returns (fun b : B ⟶ M => s ≫ b) (a ≫ m)
    (fun i => lab i ≫ m) (fun i => (oldExtension a s m lab hl i).property)

section Equalities
variable {T : C} (u v : T ⟶ X) [HasCoequalizer u v]
theorem forced_old_equality :
    (∃ k : coequalizer u v ⟶ M, coequalizer.π u v ≫ k = m) ↔ u ≫ m = v ≫ m := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← hk,← Category.assoc,coequalizer.condition,Category.assoc]
  · intro h
    exact ⟨coequalizer.desc m h, by simp⟩

theorem forced_old_equality_unique (h : u ≫ m = v ≫ m) :
    ∃! k : coequalizer u v ⟶ M, coequalizer.π u v ≫ k = m := by
  refine ⟨coequalizer.desc m h, by simp, ?_⟩
  intro k hk
  apply coequalizer.hom_ext
  simpa using hk
end Equalities
end Pushouts

section Ideals
variable {A : Type u} [SemilatticeSup A] [OrderBot A]
def Ideal (S : Set A) : Prop :=
  ⊥ ∈ S ∧ (∀ ⦃x y⦄, y ∈ S → x ≤ y → x ∈ S) ∧
    (∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S)

noncomputable def gen (S : Set A) : Set A :=
  {x | ∃ F : Finset A, (∀ y ∈ F, y ∈ S) ∧ x ≤ F.sup id}

theorem gen_contains (S : Set A) : S ⊆ gen S := by
  intro x hx
  exact ⟨{x}, by simpa using hx, by simp⟩

theorem gen_mono {S T : Set A} (h : S ⊆ T) : gen S ⊆ gen T := by
  rintro x ⟨F,hF,hx⟩
  exact ⟨F,fun y hy => h (hF y hy),hx⟩

theorem gen_ideal (S : Set A) : Ideal (gen S) := by
  classical
  refine ⟨⟨∅, by simp, by simp⟩, ?_, ?_⟩
  · rintro x y ⟨F,hF,hy⟩ hxy
    exact ⟨F,hF,hxy.trans hy⟩
  · rintro x y ⟨F,hF,hx⟩ ⟨G,hG,hy⟩
    refine ⟨F∪G, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · exact hF z hz
      · exact hG z hz
    · exact sup_le (hx.trans (Finset.sup_mono (Finset.subset_union_left)))
        (hy.trans (Finset.sup_mono (Finset.subset_union_right)))

theorem ideal_finset_sup {S : Set A} (hS : Ideal S) (F : Finset A)
    (h : ∀ x ∈ F, x ∈ S) : F.sup id ∈ S := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hS.1
  | @insert a F ha ih =>
    rw [Finset.sup_insert]
    apply hS.2.2
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem gen_least {S T : Set A} (hT : Ideal T) (hST : S ⊆ T) : gen S ⊆ T := by
  rintro x ⟨F,hF,hx⟩
  exact hT.2.1 (ideal_finset_sup hT F (fun y hy => hST (hF y hy))) hx

theorem gen_eq_self {S : Set A} (hS : Ideal S) : gen S = S :=
  Set.Subset.antisymm (gen_least hS (fun _ hx => hx)) (gen_contains S)

theorem gen_idem (S : Set A) : gen (gen S) = gen S := gen_eq_self (gen_ideal S)

def principal (x : A) : Set A := {y | y ≤ x}

theorem principal_ideal (x : A) : Ideal (principal x) :=
  ⟨bot_le, fun _ _ hy hxy => hxy.trans hy, fun _ _ hx hy => sup_le hx hy⟩

theorem principal_order (x y : A) :
    principal x ⊆ principal y ↔ x ≤ y := by
  constructor
  · intro h
    exact h le_rfl
  · intro h z hz
    exact hz.trans h

theorem principal_join (x y : A) :
    gen (principal x ∪ principal y) = principal (x ⊔ y) := by
  apply Set.Subset.antisymm
  · apply gen_least (principal_ideal _)
    rintro z (hz|hz)
    · exact hz.trans le_sup_left
    · exact hz.trans le_sup_right
  · intro z hz
    have hx : x ∈ gen (principal x ∪ principal y) :=
      gen_contains _ (Or.inl le_rfl)
    have hy : y ∈ gen (principal x ∪ principal y) :=
      gen_contains _ (Or.inr le_rfl)
    exact (gen_ideal _).2.1 ((gen_ideal _).2.2 hx hy) hz

theorem principal_meet (x y m : A) (h : ∀ z, z ≤ m ↔ z ≤ x ∧ z ≤ y) :
    principal m = principal x ∩ principal y := by
  ext z
  exact h z

section Bilinear
variable {B : Type v} {C : Type w} [SemilatticeSup B] [OrderBot B]
    [SemilatticeSup C] [OrderBot C]
variable (f : A → B → C)
variable (ml : ∀ b, Monotone (fun a => f a b)) (mr : ∀ a, Monotone (f a))
variable (bl : ∀ b, f ⊥ b = ⊥) (br : ∀ a, f a ⊥ = ⊥)
variable (jl : ∀ a a' b, f (a ⊔ a') b = f a b ⊔ f a' b)
variable (jr : ∀ a b b', f a (b ⊔ b') = f a b ⊔ f a b')
def mix (S : Set A) (T : Set B) : Set C :=
  {z | ∃ a ∈ S, ∃ b ∈ T, z = f a b}

include ml bl jl in
theorem left_section_ideal {I : Set C} (hI : Ideal I) (b : B) :
    Ideal {a | f a b ∈ I} := by
  refine ⟨?_,?_,?_⟩
  · change f ⊥ b ∈ I
    rw [bl]
    exact hI.1
  · intro x y hy hxy
    exact hI.2.1 hy (ml b hxy)
  · intro x y hx hy
    change f (x⊔y) b ∈ I
    rw [jl]
    exact hI.2.2 hx hy

include mr br jr in
theorem right_section_ideal {I : Set C} (hI : Ideal I) (a : A) :
    Ideal {b | f a b ∈ I} := by
  refine ⟨?_,?_,?_⟩
  · change f a ⊥ ∈ I
    rw [br]
    exact hI.1
  · intro x y hy hxy
    exact hI.2.1 hy (mr a hxy)
  · intro x y hx hy
    change f a (x⊔y) ∈ I
    rw [jr]
    exact hI.2.2 hx hy

include ml mr bl br jl jr in
theorem mix_closure_relative {S : Set A} {T : Set B} {I : Set C}
    (hI : Ideal I) (h : mix f S T ⊆ I) :
    mix f (gen S) (gen T) ⊆ I := by
  have hh (a : A) (ha : a ∈ S) :
      gen T ⊆ {b | f a b ∈ I} :=
    gen_least (right_section_ideal f mr br jr hI a)
      (fun b hb => h ⟨a,ha,b,hb,rfl⟩)
  rintro z ⟨a,ha,b,hb,rfl⟩
  have hh' : gen S ⊆ {a | f a b ∈ I} :=
    gen_least (left_section_ideal f ml bl jl hI b)
      (fun a ha => hh a ha hb)
  exact hh' ha

include ml mr bl br jl jr in
theorem mix_closure (S : Set A) (T : Set B) :
    gen (mix f (gen S) (gen T)) = gen (mix f S T) := by
  apply Set.Subset.antisymm
  · exact gen_least (gen_ideal _) (mix_closure_relative f ml mr bl br jl jr
      (gen_ideal _) (gen_contains _))
  · apply gen_mono
    rintro z ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,gen_contains _ ha,b,gen_contains _ hb,rfl⟩

include ml mr in
theorem mix_principal (a : A) (b : B) :
    gen (mix f (principal a) (principal b)) = principal (f a b) := by
  apply Set.Subset.antisymm
  · apply gen_least (principal_ideal _)
    rintro z ⟨x,hx,y,hy,rfl⟩
    exact (ml y hx).trans (mr a hy)
  · intro z hz
    apply (gen_ideal _).2.1 (gen_contains _ ?_) hz
    exact ⟨a,le_rfl,b,le_rfl,rfl⟩

include mr in
theorem right_adjoint_ideal (I : Set A) (b : B) (h : C) (r : A)
    (adj : ∀ x, f x b ≤ h ↔ x ≤ r) :
    gen (mix f I (principal b)) ⊆ principal h ↔ I ⊆ principal r := by
  constructor
  · intro hh x hx
    exact (adj x).mp (hh (gen_contains _ ⟨x,hx,b,le_rfl,rfl⟩))
  · intro hh
    apply gen_least (principal_ideal _)
    rintro z ⟨x,hx,y,hy,rfl⟩
    exact (mr x hy).trans ((adj x).mpr (hh hx))

include ml in
theorem left_adjoint_ideal (J : Set B) (a : A) (h : C) (r : B)
    (adj : ∀ y, f a y ≤ h ↔ y ≤ r) :
    gen (mix f (principal a) J) ⊆ principal h ↔ J ⊆ principal r := by
  constructor
  · intro hh y hy
    exact (adj y).mp (hh (gen_contains _ ⟨a,le_rfl,y,hy,rfl⟩))
  · intro hh
    apply gen_least (principal_ideal _)
    rintro z ⟨x,hx,y,hy,rfl⟩
    exact (ml y hx).trans ((adj y).mpr (hh hy))
end Bilinear

section Extension
variable {B : Type v} [CompleteLattice B]
variable (f : A → B) (hf : Monotone f) (hb : f ⊥ = ⊥)
variable (hj : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
noncomputable def ext (S : Set A) : B := ⨆ x : S, f x.val

theorem ext_le_iff (S : Set A) (b : B) :
    ext f S ≤ b ↔ ∀ a ∈ S, f a ≤ b := by
  simp only [ext, iSup_le_iff]
  exact ⟨fun h a ha => h ⟨a,ha⟩, fun h a => h a.val a.property⟩

theorem ext_mono {S T : Set A} (h : S ⊆ T) : ext f S ≤ ext f T := by
  rw [ext_le_iff]
  intro a ha
  exact le_iSup (fun x : T => f x.val) ⟨a,h ha⟩

include hf hb hj in
theorem ext_gen (S : Set A) : ext f (gen S) = ext f S := by
  apply le_antisymm
  · rw [ext_le_iff]
    have hI : Ideal {a | f a ≤ ext f S} := by
      refine ⟨?_, fun x y hy hxy => (hf hxy).trans hy, ?_⟩
      · change f ⊥ ≤ ext f S
        rw [hb]
        exact bot_le
      · intro x y hx hy
        change f (x⊔y) ≤ ext f S
        rw [hj]
        exact sup_le hx hy
    have hS : S ⊆ {a | f a ≤ ext f S} :=
      fun a ha => le_iSup (fun x : S => f x.val) ⟨a,ha⟩
    exact fun a ha => gen_least hI hS ha
  · exact ext_mono f (gen_contains S)

include hf in
theorem ext_principal (a : A) : ext f (principal a) = f a := by
  apply le_antisymm
  · rw [ext_le_iff]
    exact fun x hx => hf hx
  · exact le_iSup (fun x : principal a => f x.val) ⟨a,le_rfl⟩

theorem ext_union {J : Type w} (S : J → Set A) :
    ext f (⋃ j, S j) = ⨆ j, ext f (S j) := by
  apply le_antisymm
  · rw [ext_le_iff]
    intro a ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
    exact (le_iSup (fun x : S j => f x.val) ⟨a,hj⟩).trans (le_iSup (fun j => ext f (S j)) j)
  · apply iSup_le
    intro j
    exact ext_mono f (Set.subset_iUnion S j)

include hf hb hj in
theorem ext_generated_join {J : Type w} (S : J → Set A) :
    ext f (gen (⋃ j, S j)) = ⨆ j, ext f (S j) := by
  rw [ext_gen f hf hb hj, ext_union]

theorem ideal_union_principal {S : Set A} (hS : Ideal S) :
    (⋃ a : S, principal a.val) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact hS.2.1 a.property ha
  · intro hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,le_rfl⟩
theorem extension_unique (g : Set A → B)
    (hg : ∀ (S : Set A), Ideal S → g S = ⨆ x : S, g (principal x.val))
    (hp : ∀ x, g (principal x) = f x) (S : Set A) (hS : Ideal S) :
    g S = ext f S := by
  rw [hg S hS,ext]
  congr 1
  funext x
  exact hp x.val

end Extension

theorem finite_ideal_principal [Finite A] (S : Set A) (hS : Ideal S) :
    ∃ a, S = principal a := by
  classical
  letI F := Fintype.ofFinite A
  let T := Finset.univ.filter (fun a => a ∈ S)
  have ht : T.sup id ∈ S := ideal_finset_sup hS T (fun a ha => (Finset.mem_filter.mp ha).2)
  refine ⟨T.sup id, Set.Subset.antisymm ?_ ?_⟩
  · intro a ha
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  · intro a ha
    exact hS.2.1 ht ha
end Ideals
end NativeCommon
