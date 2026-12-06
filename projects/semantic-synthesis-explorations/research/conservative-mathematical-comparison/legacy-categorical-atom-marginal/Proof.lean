import Mathlib
set_option linter.unusedSectionVars false
namespace CategoricalAtomMeasures
open CategoryTheory

section FiniteEnd
variable {C : Type*} [Category C]

theorem finite_epi_end_isIso {X : C} [Finite (X ⟶ X)] (f : X ⟶ X) [Epi f] :
    IsIso f := by
  have inj : Function.Injective (fun g : X ⟶ X => f ≫ g) := fun g h e =>
    (cancel_epi f).mp e
  obtain ⟨g,hg⟩ := Finite.surjective_of_injective inj (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  have hgf : g ≫ f = 𝟙 X := by
    apply (cancel_epi f).mp
    calc
      f ≫ (g ≫ f) = (f ≫ g) ≫ f := (Category.assoc _ _ _).symm
      _ = f ≫ 𝟙 X := by rw [hg,Category.id_comp,Category.comp_id]
  exact ⟨⟨g,hg,hgf⟩⟩

theorem finite_mono_end_isIso {X : C} [Finite (X ⟶ X)] (f : X ⟶ X) [Mono f] :
    IsIso f := by
  have inj : Function.Injective (fun g : X ⟶ X => g ≫ f) := fun g h e =>
    (cancel_mono f).mp e
  obtain ⟨g,hg⟩ := Finite.surjective_of_injective inj (𝟙 X)
  change g ≫ f = 𝟙 X at hg
  have hfg : f ≫ g = 𝟙 X := by
    apply (cancel_mono f).mp
    calc
      (f ≫ g) ≫ f = f ≫ (g ≫ f) := Category.assoc _ _ _
      _ = 𝟙 X ≫ f := by rw [hg,Category.id_comp,Category.comp_id]
  exact ⟨⟨g,hfg,hg⟩⟩

theorem mutual_epi_finite_types {X Y : C} [Finite (X ⟶ X)]
    [Finite (Y ⟶ Y)] (f : X ⟶ Y) (g : Y ⟶ X) [Epi f] [Epi g] :
    Nonempty (X ≅ Y) := by
  letI : IsIso (f ≫ g) := finite_epi_end_isIso (f ≫ g)
  letI : IsIso (g ≫ f) := finite_epi_end_isIso (g ≫ f)
  let a : Y ⟶ X := g ≫ inv (f ≫ g)
  have fa : f ≫ a = 𝟙 X := by
    simp [a,←Category.assoc]
  have af : a ≫ f = 𝟙 Y := by
    apply (cancel_epi f).mp
    rw [← Category.assoc,fa,Category.id_comp,Category.comp_id]
  exact ⟨⟨f,a,fa,af⟩⟩

theorem mutual_mono_finite_types {X Y : C} [Finite (X ⟶ X)]
    [Finite (Y ⟶ Y)] (f : X ⟶ Y) (g : Y ⟶ X) [Mono f] [Mono g] :
    Nonempty (X ≅ Y) := by
  letI : IsIso (f ≫ g) := finite_mono_end_isIso (f ≫ g)
  letI : IsIso (g ≫ f) := finite_mono_end_isIso (g ≫ f)
  let a : Y ⟶ X := inv (g ≫ f) ≫ g
  have af : a ≫ f = 𝟙 Y := by simp [a,Category.assoc]
  have fa : f ≫ a = 𝟙 X := by
    apply (cancel_mono f).mp
    rw [Category.assoc,af,Category.comp_id,Category.id_comp]
  exact ⟨⟨f,a,fa,af⟩⟩

end FiniteEnd

section ActualFactorTable
variable {C : Type*} [Category C]
variable {I : Type*} [Fintype I]
variable (a : I → C) [∀ i j, Fintype (a i ⟶ a j)]
variable (Gen Emb : ∀ i j, (a i ⟶ a j) → Prop)

abbrev GenArrow (i k : I) := {f : a i ⟶ a k // Gen i k f}
abbrev EmbArrow (k j : I) := {f : a k ⟶ a j // Emb k j f}
abbrev FactorPair (i j k : I) := GenArrow a Gen i k × EmbArrow a Emb k j
abbrev FactorFibre (i j k : I) (f : a i ⟶ a j) :=
  {x : FactorPair a Gen Emb i j k // x.1.1 ≫ x.2.1 = f}

def factorMap (i j k : I) (p : FactorPair a Gen Emb i j k) : a i ⟶ a j :=
  p.1.1 ≫ p.2.1

def factorsByComposite (i j k : I) :
    FactorPair a Gen Emb i j k ≃ (Σ f : a i ⟶ a j, FactorFibre a Gen Emb i j k f) where
  toFun x := ⟨factorMap a Gen Emb i j k x, ⟨x,rfl⟩⟩
  invFun x := x.2.1
  left_inv x := rfl
  right_inv x := by
    rcases x with ⟨f,p,h⟩
    subst f
    rfl

noncomputable def genCount (i k : I) : ℕ := Nat.card (GenArrow a Gen i k)
noncomputable def embCount (k j : I) : ℕ := Nat.card (EmbArrow a Emb k j)
noncomputable def autoCount (k : I) : ℕ := Nat.card (a k ≅ a k)

theorem auto_positive (k : I) : 0 < autoCount a k := by
  unfold autoCount
  exact Nat.card_pos_iff.mpr ⟨⟨Iso.refl _⟩,Finite.of_injective Iso.hom
    (fun x y h => Iso.ext h)⟩

/-- The actual image-factorization supplier gives compatible native
isomorphisms. Counting this fibre is a conclusion, not a hypothesis. -/
noncomputable def factorAutEquiv {i j k : I} {f : a i ⟶ a j}
    (base : FactorFibre a Gen Emb i j k f)
    (epiBase : Epi base.1.1.1)
    (genIso : ∀ u : a k ≅ a k, Gen i k (base.1.1.1 ≫ u.hom))
    (embIso : ∀ u : a k ≅ a k, Emb k j (u.inv ≫ base.1.2.1))
    (lift : ∀ v : FactorFibre a Gen Emb i j k f,
      ∃ u : a k ≅ a k, base.1.1.1 ≫ u.hom = v.1.1.1 ∧
        u.inv ≫ base.1.2.1 = v.1.2.1) :
    (a k ≅ a k) ≃ FactorFibre a Gen Emb i j k f := by
  let fn (u : a k ≅ a k) : FactorFibre a Gen Emb i j k f :=
    ⟨(⟨_,genIso u⟩,⟨_,embIso u⟩), by
      change (base.1.1.1 ≫ u.hom) ≫ u.inv ≫ base.1.2.1 = f
      rw [Category.assoc,u.hom_inv_id_assoc,base.2]⟩
  apply Equiv.ofBijective fn
  constructor
  · intro u v h
    have he : base.1.1.1 ≫ u.hom = base.1.1.1 ≫ v.hom :=
      congrArg (fun x : FactorFibre a Gen Emb i j k f => x.1.1.1) h
    letI := epiBase
    exact Iso.ext ((cancel_epi _).mp he)
  · intro v
    obtain ⟨u,hu,hm⟩ := lift v
    refine ⟨u,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hm)

theorem factor_pair_count (i j k : I) :
    genCount a Gen i k * embCount a Emb k j =
      ∑ f : a i ⟶ a j, Nat.card (FactorFibre a Gen Emb i j k f) := by
  unfold genCount embCount
  rw [← Nat.card_prod, Nat.card_congr (factorsByComposite a Gen Emb i j k),
    Nat.card_sigma]

/-- The represented generated image of every actual arrow, with actual
factorization into epi-certified generators and embeddings. -/
structure ImageSupplier where
  which : ∀ i j, (a i ⟶ a j) → I
  chosen : ∀ i j f, FactorFibre a Gen Emb i j (which i j f) f
  epiChosen : ∀ i j f, Epi (chosen i j f).1.1.1
  stableGen : ∀ i j f (u : a (which i j f) ≅ a (which i j f)),
    Gen i (which i j f) ((chosen i j f).1.1.1 ≫ u.hom)
  stableEmb : ∀ i j f (u : a (which i j f) ≅ a (which i j f)),
    Emb (which i j f) j (u.inv ≫ (chosen i j f).1.2.1)
  lift : ∀ i j f (v : FactorFibre a Gen Emb i j (which i j f) f),
    ∃ u : a (which i j f) ≅ a (which i j f),
      (chosen i j f).1.1.1 ≫ u.hom = v.1.1.1 ∧
      u.inv ≫ (chosen i j f).1.2.1 = v.1.2.1
  noOther : ∀ i j f k, k ≠ which i j f → IsEmpty (FactorFibre a Gen Emb i j k f)

theorem supplier_fibre_count (S : ImageSupplier a Gen Emb) (i j k : I)
    (f : a i ⟶ a j) [DecidableEq I] :
    Nat.card (FactorFibre a Gen Emb i j k f) =
      if S.which i j f = k then autoCount a k else 0 := by
  by_cases h : S.which i j f = k
  · rw [if_pos h]
    subst k
    exact Nat.card_congr (factorAutEquiv a Gen Emb (S.chosen i j f) (S.epiChosen i j f)
      (S.stableGen i j f) (S.stableEmb i j f) (S.lift i j f)).symm
  · rw [if_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl (S.noOther i j f k (Ne.symm h)))

noncomputable def imageCount (S : ImageSupplier a Gen Emb) (i j k : I) : ℕ :=
  Nat.card {f : a i ⟶ a j // S.which i j f = k}

theorem factor_count_by_actual_image (S : ImageSupplier a Gen Emb) (i j k : I) :
    genCount a Gen i k * embCount a Emb k j =
      imageCount a Gen Emb S i j k * autoCount a k := by
  classical
  rw [factor_pair_count a Gen Emb i j k]
  simp only [supplier_fibre_count a Gen Emb S]
  rw [← Finset.sum_filter]
  simp [imageCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

noncomputable def homCount (i j : I) : ℕ := Nat.card (a i ⟶ a j)

theorem actual_hom_table_formula (S : ImageSupplier a Gen Emb) (i j : I) :
    (homCount a i j : ℚ) =
      ∑ k, (genCount a Gen i k : ℚ) * (embCount a Emb k j : ℚ) /
           (autoCount a k : ℚ) := by
  classical
  have fibreEq (k : I) :
      (genCount a Gen i k : ℚ) * (embCount a Emb k j : ℚ) /
          (autoCount a k : ℚ) = (imageCount a Gen Emb S i j k : ℚ) := by
    have eq : (genCount a Gen i k : ℚ) * (embCount a Emb k j : ℚ) =
        (imageCount a Gen Emb S i j k : ℚ) * (autoCount a k : ℚ) := by
      exact_mod_cast factor_count_by_actual_image a Gen Emb S i j k
    rw [eq]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.ne_of_gt (auto_positive a k))
  simp_rw [fibreEq]
  let e : (a i ⟶ a j) ≃ (Σ k : I, {f : a i ⟶ a j // S.which i j f = k}) :=
    { toFun := fun f => ⟨S.which i j f,⟨f,rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨k,f,h⟩
        subst k
        rfl }
  have size : homCount a i j = ∑ k, imageCount a Gen Emb S i j k := by
    unfold homCount imageCount
    rw [Nat.card_congr e,Nat.card_sigma]
  exact_mod_cast size

end ActualFactorTable


section FiniteTables
variable {I : Type*} [Fintype I]

noncomputable def tableLinear (A : I → I → ℚ) : (I → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [RingHom.id_apply]
    ring

theorem ordered_table_injective (A : I → I → ℚ) (rank : I → ℕ)
    (diag : ∀ i, A i i ≠ 0)
    (ord : ∀ i j, A i j ≠ 0 → i = j ∨ rank i < rank j) :
    Function.Injective (tableLinear A) := by
  classical
  intro x y he
  apply sub_eq_zero.mp
  let z := x-y
  change z=0
  have hz : tableLinear A z=0 := by rw [show z=x-y by rfl,map_sub,he,sub_self]
  by_contra hn
  let S := Finset.univ.filter (fun i : I => z i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hn
    funext i
    change z i=0
    by_contra nz
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  obtain ⟨i,hi,mx⟩ := Finset.exists_max_image S rank hS
  have hs : ∑ j, A i j * z j = A i i * z i := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      by_cases zj : z j=0
      · simp [zj]
      · have js : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zj⟩
        have zero : A i j=0 := by
          by_contra na
          rcases ord i j na with h | h
          · exact hji h.symm
          · exact (not_lt_of_ge (mx j js)) h
        simp [zero]
    · simp
  have zi := congrFun hz i
  change (∑ j, A i j * z j)=0 at zi
  rw [hs] at zi
  exact (Finset.mem_filter.mp hi).2 ((mul_eq_zero.mp zi).resolve_left (diag i))

noncomputable def downRank (R : I → I → Prop) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => R j i)).card

theorem relation_rank_strict (R : I → I → Prop)
    (refl : Reflexive R) (trans : Transitive R)
    (anti : ∀ {i j}, R i j → R j i → i = j) {i j : I} (h : R i j) (ne : i ≠ j) :
    downRank R i < downRank R j := by
  classical
  unfold downRank
  apply Finset.card_lt_card
  have inc : (Finset.univ.filter (fun k => R k i)) ⊆
      Finset.univ.filter (fun k => R k j) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,trans (Finset.mem_filter.mp hk).2 h⟩
  apply (Finset.ssubset_iff_of_subset inc).mpr
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,refl j⟩,?_⟩
  intro hji
  exact ne (anti h (Finset.mem_filter.mp hji).2)

theorem factored_table_injective (A E M : I → I → ℚ)
    (rE rM : I → ℕ)
    (dE : ∀ i, E i i ≠ 0) (dM : ∀ i, M i i ≠ 0)
    (oE : ∀ i j, E i j ≠ 0 → i=j ∨ rE i<rE j)
    (oM : ∀ i j, M i j ≠ 0 → i=j ∨ rM i<rM j)
    (fact : ∀ i j, A i j=∑ k, E i k * M k j) :
    Function.Injective (tableLinear A) := by
  have epi := ordered_table_injective E rE dE oE
  have mono := ordered_table_injective M rM dM oM
  have eq (x : I → ℚ) : tableLinear A x = tableLinear E (tableLinear M x) := by
    funext i
    change (∑ j, A i j * x j)= ∑ k,E i k*(∑ j,M k j*x j)
    simp_rw [fact,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  intro x y he
  exact mono (epi ((eq x).symm.trans (he.trans (eq y))))

end FiniteTables


section ImageTableCompleteness
variable {C : Type*} [Category C]
variable {I : Type*} [Fintype I]
variable (a : I → C) [∀ i j, Fintype (a i ⟶ a j)]
variable (Gen Emb : ∀ i j, (a i ⟶ a j) → Prop)

structure ActualArrowClasses where
  gen_id : ∀ i, Gen i i (𝟙 (a i))
  emb_id : ∀ i, Emb i i (𝟙 (a i))
  gen_comp : ∀ i j k (f : a i ⟶ a j) (g : a j ⟶ a k),
    Gen i j f → Gen j k g → Gen i k (f ≫ g)
  emb_comp : ∀ i j k (f : a i ⟶ a j) (g : a j ⟶ a k),
    Emb i j f → Emb j k g → Emb i k (f ≫ g)
  gen_epi : ∀ i j f, Gen i j f → Epi f
  emb_mono : ∀ i j f, Emb i j f → Mono f
  distinct : ∀ i j, Nonempty (a i ≅ a j) → i = j

def genRel (i j : I) : Prop := Nonempty (GenArrow a Gen i j)
def embRel (i j : I) : Prop := Nonempty (EmbArrow a Emb i j)

theorem gen_refl (L : ActualArrowClasses a Gen Emb) : Reflexive (genRel a Gen) :=
  fun i => ⟨⟨𝟙 _,L.gen_id i⟩⟩

theorem emb_refl (L : ActualArrowClasses a Gen Emb) : Reflexive (embRel a Emb) :=
  fun i => ⟨⟨𝟙 _,L.emb_id i⟩⟩

theorem gen_trans (L : ActualArrowClasses a Gen Emb) : Transitive (genRel a Gen) := by
  rintro i j k ⟨f⟩ ⟨g⟩
  exact ⟨⟨f.1 ≫ g.1,L.gen_comp _ _ _ _ _ f.2 g.2⟩⟩

theorem emb_trans (L : ActualArrowClasses a Gen Emb) : Transitive (embRel a Emb) := by
  rintro i j k ⟨f⟩ ⟨g⟩
  exact ⟨⟨f.1 ≫ g.1,L.emb_comp _ _ _ _ _ f.2 g.2⟩⟩

theorem gen_antisymm (L : ActualArrowClasses a Gen Emb) {i j : I}
    (hij : genRel a Gen i j) (hji : genRel a Gen j i) : i=j := by
  rcases hij with ⟨f⟩
  rcases hji with ⟨g⟩
  letI := L.gen_epi _ _ _ f.2
  letI := L.gen_epi _ _ _ g.2
  exact L.distinct _ _ (mutual_epi_finite_types f.1 g.1)

theorem emb_antisymm (L : ActualArrowClasses a Gen Emb) {i j : I}
    (hij : embRel a Emb i j) (hji : embRel a Emb j i) : i=j := by
  rcases hij with ⟨f⟩
  rcases hji with ⟨g⟩
  letI := L.emb_mono _ _ _ f.2
  letI := L.emb_mono _ _ _ g.2
  exact L.distinct _ _ (mutual_mono_finite_types f.1 g.1)

theorem gen_count_pos_iff (i j : I) : 0 < genCount a Gen i j ↔ genRel a Gen i j := by
  unfold genCount genRel
  rw [Nat.card_pos_iff]
  exact ⟨And.left,fun h => ⟨h,inferInstance⟩⟩

theorem emb_count_pos_iff (i j : I) : 0 < embCount a Emb i j ↔ embRel a Emb i j := by
  unfold embCount embRel
  rw [Nat.card_pos_iff]
  exact ⟨And.left,fun h => ⟨h,inferInstance⟩⟩

noncomputable def scaledGenTable (i j : I) : ℚ :=
  (genCount a Gen i j : ℚ) / (autoCount a j : ℚ)

noncomputable def actualEmbTable (i j : I) : ℚ := embCount a Emb i j
noncomputable def actualHomTable (i j : I) : ℚ := homCount a i j

/-- The actual category hom table is injective on its genuine finite
represented image-closed atom types. The proof derives the cardinality
factorization and triangularity from the two actual arrow classes. -/
theorem actual_category_probe_table_injective
    (S : ImageSupplier a Gen Emb) (L : ActualArrowClasses a Gen Emb) :
    Function.Injective (tableLinear (actualHomTable a)) := by
  classical
  apply factored_table_injective (actualHomTable a)
    (scaledGenTable a Gen) (actualEmbTable a Emb)
    (downRank (genRel a Gen)) (downRank (embRel a Emb))
  · intro i
    have hp := (gen_count_pos_iff a Gen i i).mpr (gen_refl a Gen Emb L i)
    exact div_ne_zero (by exact_mod_cast Nat.ne_of_gt hp)
      (by exact_mod_cast Nat.ne_of_gt (auto_positive a i))
  · intro i
    have hp := (emb_count_pos_iff a Emb i i).mpr (emb_refl a Gen Emb L i)
    unfold actualEmbTable
    exact_mod_cast Nat.ne_of_gt hp
  · intro i j nz
    by_cases eq : i=j
    · exact Or.inl eq
    · have ng : genCount a Gen i j ≠ 0 := by
        intro he
        apply nz
        simp [scaledGenTable,he]
      exact Or.inr (relation_rank_strict (genRel a Gen) (gen_refl a Gen Emb L)
        (gen_trans a Gen Emb L) (fun h k => gen_antisymm a Gen Emb L h k)
        ((gen_count_pos_iff a Gen i j).mp (Nat.pos_of_ne_zero ng)) eq)
  · intro i j nz
    by_cases eq : i=j
    · exact Or.inl eq
    · have ng : embCount a Emb i j ≠ 0 := by
        intro he
        apply nz
        simp [actualEmbTable,he]
      exact Or.inr (relation_rank_strict (embRel a Emb) (emb_refl a Gen Emb L)
        (emb_trans a Gen Emb L) (fun h k => emb_antisymm a Gen Emb L h k)
        ((emb_count_pos_iff a Emb i j).mp (Nat.pos_of_ne_zero ng)) eq)
  · intro i j
    rw [actualHomTable,actual_hom_table_formula a Gen Emb S]
    apply Finset.sum_congr rfl
    intro k hk
    unfold scaledGenTable actualEmbTable
    ring

end ImageTableCompleteness


section ActualGroupProbe
variable {H : Type*} [Group H] [Finite H]
variable {I : Type*} [Fintype I]
variable (L : I → Type*) [∀ i, Group (L i)] [∀ i, Finite (L i)]
variable (scope : ∀ i, L i →* H)

abbrev FaithfulPair (i j : I) :=
  {p : (L i →* L j) × H // Function.Injective p.1 ∧
    ∀ x : L i, scope j (p.1 x) = p.2 * scope i x * p.2⁻¹}

noncomputable instance finite_hom_type (i j : I) : Finite (L i →* L j) :=
  Finite.of_injective (fun f : L i →* L j => (f : L i → L j))
    (fun _ _ h => MonoidHom.ext (fun x => congrFun h x))

noncomputable def faithfulCount (i j : I) : ℕ :=
  Nat.card (FaithfulPair L scope i j)

theorem faithful_count_positive_iff (i j : I) :
    0 < faithfulCount L scope i j ↔ Nonempty (FaithfulPair L scope i j) := by
  unfold faithfulCount
  rw [Nat.card_pos_iff]
  exact ⟨And.left,fun h => ⟨h,inferInstance⟩⟩

theorem faithful_diag_positive (i : I) : 0 < faithfulCount L scope i i := by
  apply (faithful_count_positive_iff L scope i i).mpr
  refine ⟨⟨(MonoidHom.id _,1),fun x y h=>h,?_⟩⟩
  intro x
  simp

theorem faithful_probe_order (i j : I) (hp : 0 < faithfulCount L scope i j) :
    Nat.card (L i) ≤ Nat.card (L j) := by
  rcases (faithful_count_positive_iff L scope i j).mp hp with ⟨p⟩
  exact Nat.card_le_card_of_injective p.1.1 p.2.1

theorem faithful_probe_same_order_iso (i j : I)
    (hp : 0 < faithfulCount L scope i j) (size : Nat.card (L i) = Nat.card (L j)) :
    ∃ e : L i ≃* L j, ∃ h : H,
      ∀ x : L i, scope j (e x)=h*scope i x*h⁻¹ := by
  rcases (faithful_count_positive_iff L scope i j).mp hp with ⟨p⟩
  have bij := (Nat.bijective_iff_injective_and_card p.1.1).mpr ⟨p.2.1,size⟩
  refine ⟨MulEquiv.ofBijective p.1.1 bij,p.1.2,?_⟩
  intro x
  exact p.2.2 x

noncomputable def faithfulGroupoidTable (i j : I) : ℚ :=
  (faithfulCount L scope i j : ℚ) / (Nat.card (L j) : ℚ)

/-- Faithful weak-slice group probes. The actual type representatives
are distinct up to genuine group isomorphism and base conjugation. -/
theorem faithful_groupoid_probe_table_injective
    (distinct : ∀ i j (e : L i ≃* L j) (h : H),
      (∀ x : L i, scope j (e x)=h*scope i x*h⁻¹) → i=j) :
    Function.Injective (tableLinear (faithfulGroupoidTable L scope)) := by
  apply ordered_table_injective (faithfulGroupoidTable L scope)
    (fun i => Nat.card (L i))
  · intro i
    unfold faithfulGroupoidTable
    exact div_ne_zero (by exact_mod_cast Nat.ne_of_gt (faithful_diag_positive L scope i))
      (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := L i)))
  · intro i j nz
    have ne : faithfulCount L scope i j ≠ 0 := by
      intro h
      apply nz
      simp [faithfulGroupoidTable,h]
    have pos := Nat.pos_of_ne_zero ne
    have le := faithful_probe_order L scope i j pos
    rcases lt_or_eq_of_le le with lt | eq
    · exact Or.inr lt
    · obtain ⟨e,h,he⟩ := faithful_probe_same_order_iso L scope i j pos eq
      exact Or.inl (distinct i j e h he)

end ActualGroupProbe


section QuotientProbe
variable {Q L H : Type*} [Group Q] [Group L] [Group H]
variable (r : Q →* H) (ell : L →* H)

abbrev ScopedPair := {p : (Q →* L) × H //
  ∀ x : Q, ell (p.1 x) = p.2 * r x * p.2⁻¹}

theorem scoped_kernel_included (p : ScopedPair r ell) : p.1.1.ker ≤ r.ker := by
  intro x hx
  have e := p.2 x
  rw [MonoidHom.mem_ker.mp hx,map_one] at e
  apply MonoidHom.mem_ker.mpr
  calc
    r x = p.1.2⁻¹ * (p.1.2 * r x * p.1.2⁻¹) * p.1.2 := by group
    _ = 1 := by rw [← e]; group

variable (U : Subgroup Q) [U.Normal] (hU : U ≤ r.ker)

abbrev KernelScopedPair :=
  {p : ScopedPair r ell // p.1.1.ker = U}
abbrev FaithfulQuotientPair :=
  {p : ScopedPair (QuotientGroup.lift U r hU) ell // Function.Injective p.1.1}

theorem lift_injective_exact_kernel (f : Q →* L) (hk : f.ker = U) :
    Function.Injective (QuotientGroup.lift U f (le_of_eq hk.symm)) := by
  intro a b he
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U b
  change (QuotientGroup.lift U f (le_of_eq hk.symm)) ↑x =
    (QuotientGroup.lift U f (le_of_eq hk.symm)) ↑y at he
  rw [QuotientGroup.lift_mk,QuotientGroup.lift_mk] at he
  change (↑x : Q ⧸ U) = ↑y
  apply QuotientGroup.eq.mpr
  rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]

theorem kernel_comp_quotient_injective (f : Q ⧸ U →* L) (inj : Function.Injective f) :
    (f.comp (QuotientGroup.mk' U)).ker = U := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← QuotientGroup.eq_one_iff]
  constructor
  · intro h
    apply inj
    change f (↑x : Q ⧸ U) = 1 at h
    rw [h,map_one]
  · intro h
    change f (↑x : Q ⧸ U)=1
    rw [h,map_one]

/-- Exact equivalence of the actual scoped homomorphism pairs with a
given kernel and the faithful quotient probe pairs. The external base
conjugator is retained, not replaced by a guessed equivalence. -/
noncomputable def scopedKernelQuotientEquiv :
    KernelScopedPair r ell U ≃ FaithfulQuotientPair r ell U hU where
  toFun p :=
    ⟨⟨(QuotientGroup.lift U p.1.1.1 (le_of_eq p.2.symm),p.1.1.2),fun x => by
      obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective U x
      change ell ((QuotientGroup.lift U p.1.1.1 (le_of_eq p.2.symm)) ↑q) =
        p.1.1.2 * ((QuotientGroup.lift U r hU) ↑q) * p.1.1.2⁻¹
      rw [QuotientGroup.lift_mk,QuotientGroup.lift_mk]
      exact p.1.2 q⟩,lift_injective_exact_kernel U p.1.1.1 p.2⟩
  invFun p :=
    ⟨⟨(p.1.1.1.comp (QuotientGroup.mk' U),p.1.1.2),fun q => by
      have e := p.1.2 (QuotientGroup.mk' U q)
      change ell (p.1.1.1 ↑q) =
        p.1.1.2 * (QuotientGroup.lift U r hU ↑q) * p.1.1.2⁻¹ at e
      rw [QuotientGroup.lift_mk] at e
      exact e⟩,kernel_comp_quotient_injective U p.1.1.1 p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact QuotientGroup.lift_comp_mk' U p.1.1.1 (le_of_eq p.2.symm)
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply MonoidHom.ext
      intro x
      obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective U x
      change (QuotientGroup.lift U (p.1.1.1.comp (QuotientGroup.mk' U)) (le_of_eq (kernel_comp_quotient_injective U p.1.1.1 p.2).symm)) ↑q =
        p.1.1.1 ↑q
      rw [QuotientGroup.lift_mk]
      rfl
    · rfl

theorem scoped_kernel_quotient_count :
    Nat.card (KernelScopedPair r ell U) =
      Nat.card (FaithfulQuotientPair r ell U hU) :=
  Nat.card_congr (scopedKernelQuotientEquiv r ell U hU)

end QuotientProbe


section OrdinaryProbePartition
variable {Q L H : Type*} [Group Q] [Group L] [Group H]
variable (r : Q →* H) (ell : L →* H)

abbrev AllowedKernel := {U : Subgroup Q // U.Normal ∧ U ≤ r.ker}

noncomputable def actualKernelIndex (p : ScopedPair r ell) : AllowedKernel r :=
  ⟨p.1.1.ker,inferInstance,scoped_kernel_included r ell p⟩

noncomputable def actualKernelPartition :
    ScopedPair r ell ≃ (Σ U : AllowedKernel r, KernelScopedPair r ell U.1) where
  toFun p := ⟨actualKernelIndex r ell p,⟨p,rfl⟩⟩
  invFun x := x.2.1
  left_inv p := rfl
  right_inv x := by
    rcases x with ⟨⟨U,hU⟩,⟨p,hp⟩⟩
    change p.1.1.ker = U at hp
    subst U
    rfl

variable [Finite Q] [Finite L] [Finite H]

noncomputable instance allowedKernelFinite : Finite (AllowedKernel r) :=
  Finite.of_injective (fun U : AllowedKernel r => (U.1 : Set Q))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

noncomputable instance allowedKernelFintype : Fintype (AllowedKernel r) :=
  Fintype.ofFinite _

noncomputable instance scopedPairFinite : Finite (ScopedPair r ell) := by
  letI : Finite (Q →* L) := Finite.of_injective (fun f : Q →* L => (f : Q → L))
    (fun _ _ h => MonoidHom.ext (fun x => congrFun h x))
  infer_instance

noncomputable def quotientFaithfulCount (U : AllowedKernel r) : ℕ :=
  letI : U.1.Normal := U.2.1
  Nat.card (FaithfulQuotientPair r ell U.1 U.2.2)

/-- Count the entire actual scoped homomorphism set by the genuine
kernel-indexed faithful quotient pairs, with no change of external label. -/
theorem actual_ordinary_to_faithful_probe_count :
    Nat.card (ScopedPair r ell) =
      ∑ U : AllowedKernel r, quotientFaithfulCount r ell U := by
  rw [Nat.card_congr (actualKernelPartition r ell),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro U hU
  letI : U.1.Normal := U.2.1
  exact scoped_kernel_quotient_count r ell U.1 U.2.2

end OrdinaryProbePartition


section ActualScopeTypes
variable {C : Type*} [Category C] {T B P R : C}

/-- Actual native scope isomorphism on a retained unbased atom: the
whole actual categorical automorphism, not an arbitrary permutation. -/
def scopeRel (d d' : T ⟶ B) : Prop :=
  ∃ u : T ≅ T, u.hom ≫ d' = d

theorem scope_rel_refl (d : T ⟶ B) : scopeRel d d :=
  ⟨Iso.refl _,Category.id_comp _⟩

theorem scope_rel_symm (d d' : T ⟶ B) (h : scopeRel d d') : scopeRel d' d := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.symm,?_⟩
  change u.inv ≫ d=d'
  rw [←hu,u.inv_hom_id_assoc]

theorem scope_rel_trans (d d' d'' : T ⟶ B)
    (h : scopeRel d d') (k : scopeRel d' d'') : scopeRel d d'' := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u.trans v,?_⟩
  change (u.hom ≫ v.hom) ≫ d''=d
  rw [Category.assoc,hv,hu]

def scopeSetoid (T B : C) : Setoid (T ⟶ B) where
  r := scopeRel
  iseqv := ⟨scope_rel_refl,fun h => scope_rel_symm _ _ h,fun h k => scope_rel_trans _ _ _ h k⟩

abbrev ScopedAtom (T B : C) := Quotient (scopeSetoid T B)

theorem scope_postcompose (d d' : T ⟶ B) (p : B ⟶ P)
    (h : scopeRel d d') : scopeRel (d ≫ p) (d'≫p) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,by rw [←Category.assoc,hu]⟩

def retagAtom (T : C) (p : B ⟶ P) : ScopedAtom T B → ScopedAtom T P :=
  Quotient.map (fun d => d≫p) (fun d d' h => scope_postcompose d d' p h)

theorem retag_atom_id (T B : C) :
    retagAtom T (𝟙 B) = id := by
  funext x
  refine Quotient.inductionOn x ?_
  intro d
  change Quotient.mk _ (d≫𝟙 B) = Quotient.mk _ d
  rw [Category.comp_id]

theorem retag_atom_comp (T : C) (p : B ⟶ P) (q : P ⟶ R) :
    retagAtom T (p≫q) = retagAtom T q ∘ retagAtom T p := by
  funext x
  refine Quotient.inductionOn x ?_
  intro d
  change Quotient.mk _ (d≫(p≫q)) = Quotient.mk _ ((d≫p)≫q)
  rw [Category.assoc]

theorem reflected_scope_mono (d d' : T ⟶ B) (p : B ⟶ P) [Mono p]
    (h : scopeRel (d≫p) (d'≫p)) : scopeRel d d' := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  apply (cancel_mono p).mp
  rw [Category.assoc,hu]

theorem retag_atom_mono_injective (T : C) (p : B ⟶ P) [Mono p] :
    Function.Injective (retagAtom T p) := by
  intro x y he
  revert he
  refine Quotient.inductionOn₂ x y ?_
  intro d d' he
  apply Quotient.sound
  exact reflected_scope_mono d d' p (Quotient.exact he)

end ActualScopeTypes

end CategoricalAtomMeasures
