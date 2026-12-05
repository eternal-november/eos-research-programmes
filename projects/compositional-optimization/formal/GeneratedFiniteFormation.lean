import Mathlib

namespace Mosaic.Formation

noncomputable section

section FaceDimension

variable {V Y : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]

/-- Exact reflection of zero on actual attainable difference scope. -/
def Reflect (D : Set V) (M : V →ₗ[ℝ] Y) : Prop :=
  ∀ d∈D, M d=0 → d=0

/-- Checked relative interior supplier: every actual face-span
    direction has a small opposing point in the true face. -/
def Absorbs (F : Set V) (L : Submodule ℝ V) : Prop :=
  ∀ x∈L, ∃ c : ℝ, 0 < c ∧ (-c) • x ∈ F

theorem relative_ball_absorbs {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Set W) (L : Submodule ℝ W)
    (δ : ℝ) (hδ : 0 < δ)
    (hball : ∀ x∈L, ‖x‖ < δ → x∈F) :
    Absorbs F L := by
  intro x hx
  let c : ℝ := δ/(1+‖x‖)
  have hc : 0 < c := div_pos hδ (by positivity)
  refine ⟨c,hc,hball _ (L.smul_mem _ hx) ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hc]
  dsimp [c]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0 < 1+‖x‖)).mpr
  nlinarith

theorem reflect_injective_on_face_span
    (D F : Set V) (L : Submodule ℝ V)
    (hsub : F⊆D) (habs : Absorbs F L)
    (M : V →ₗ[ℝ] Y) (hM : Reflect D M) :
    Function.Injective (M.comp L.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hzero : M (x : V)=0 := hx
  obtain ⟨c,hc,hF⟩ := habs (x : V) x.property
  have hm : M ((-c) • (x : V))=0 := by rw [map_smul,hzero,smul_zero]
  have hz := hM _ (hsub hF) hm
  have hv : (x : V)=0 := (smul_eq_zero.mp hz).resolve_left (by linarith)
  exact Submodule.coe_eq_zero.mp hv

theorem face_dimension_lower [FiniteDimensional ℝ Y]
    (D F : Set V) (L : Submodule ℝ V)
    (hsub : F⊆D) (habs : Absorbs F L)
    (M : V →ₗ[ℝ] Y) (hM : Reflect D M) :
    Module.finrank ℝ ↥L ≤ Module.finrank ℝ Y :=
  LinearMap.finrank_le_finrank_of_injective
    (reflect_injective_on_face_span D F L hsub habs M hM)

/-- The extra exposing row is genuinely necessary: a rank-d map
    can cancel the image of a true outside-face point by an actual
    small opposing face vector. The counterpoint stays in D. -/
theorem proper_face_extra_row
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]
    (D F : Set V) (L : Submodule ℝ V)
    (hconv : Convex ℝ D) (hsub : F⊆D) (habs : Absorbs F L)
    (h : V →ₗ[ℝ] ℝ)
    (hface : ∀ x∈D, 0≤h x ∧ (h x=0 ↔ x∈F))
    (z : V) (hz : z∈D) (hout : z∉F)
    (M : V →ₗ[ℝ] Y) (hM : Reflect D M) :
    Module.finrank ℝ ↥L+1≤Module.finrank ℝ Y := by
  have hinj := reflect_injective_on_face_span D F L hsub habs M hM
  have hrank := face_dimension_lower D F L hsub habs M hM
  by_contra hn
  have heq : Module.finrank ℝ ↥L=Module.finrank ℝ Y := by omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  obtain ⟨l,hl⟩ := hsurj (M z)
  change M (l : V)=M z at hl
  obtain ⟨c,hc,hf⟩ := habs (l : V) l.property
  let a : ℝ := 1/(1+c)
  let b : ℝ := c/(1+c)
  have hden : 0 < 1+c := by linarith
  have ha : 0 < a := div_pos zero_lt_one hden
  have hb : 0 < b := div_pos hc hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have hcanc : a*(-c)+b=0 := by dsimp [a,b]; field_simp; ring
  let w : V := a • ((-c) • (l : V))+b • z
  have hw : w∈D := hconv (hsub hf) hz ha.le hb.le hab
  have hzero : M w=0 := by
    dsimp [w]
    simp only [map_add,map_smul,hl,smul_smul,← add_smul,hcanc,zero_smul]
  have hhf := ((hface _ (hsub hf)).2).mpr hf
  have hhz : 0 < h z := lt_of_le_of_ne (hface z hz).1
      (Ne.symm (fun he => hout (((hface z hz).2).mp he)))
  have hpos : 0 < h w := by
    have he : h w=a*h ((-c) • (l : V))+b*h z := by simp [w]
    rw [he,hhf,mul_zero,zero_add]
    exact mul_pos hb hhz
  have hq := hM w hw hzero
  rw [hq,map_zero] at hpos
  exact (lt_irrefl 0 hpos)

/-- A coordinate projection onto the true face span with identity
    restriction is enough when no outside face is present. -/
theorem face_coordinate_attained
    (D : Set V) (L : Submodule ℝ V)
    (hDL : D⊆↑L) :
    ∃ M : V →ₗ[ℝ] ↥L, Reflect D M := by
  have hk : LinearMap.ker L.subtype=⊥ :=
    LinearMap.ker_eq_bot.mpr L.subtype_injective
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective L.subtype hk
  refine ⟨P,?_⟩
  intro x hx hp
  let l : L := ⟨x,hDL hx⟩
  have he : P (l : V)=l :=
    congrArg (fun f : L →ₗ[ℝ] L => f l) hP
  have hz : l=0 := by rw [← he]; exact hp
  exact Submodule.coe_eq_zero.mpr hz

theorem proper_face_attained
    (D F : Set V) (L : Submodule ℝ V) (hFL : F⊆↑L)
    (h : V →ₗ[ℝ] ℝ)
    (hface : ∀ x∈D, h x=0 → x∈F) :
    ∃ M : V →ₗ[ℝ] (L×ℝ), Reflect D M := by
  obtain ⟨P,hP⟩ := face_coordinate_attained F L hFL
  refine ⟨P.prod h,?_⟩
  intro x hx hm
  have hh : h x=0 := congrArg Prod.snd hm
  have hp : P x=0 := congrArg Prod.fst hm
  exact hP x (hface x hx hh) hp

theorem proper_face_attained_size [FiniteDimensional ℝ V]
    (D F : Set V) (L : Submodule ℝ V)
    (hFL : F⊆↑L) (h : V →ₗ[ℝ] ℝ)
    (hface : ∀ x∈D, 0≤h x ∧ (h x=0 ↔ x∈F)) :
    (∃ M : V →ₗ[ℝ] (L×ℝ), Reflect D M) ∧
    Module.finrank ℝ (L×ℝ)=Module.finrank ℝ ↥L+1 := by
  exact ⟨proper_face_attained D F L hFL h
      (fun x hx he => ((hface x hx).2).mp he),by simp [Module.finrank_prod]⟩

end FaceDimension

section Repair

variable {V Y U Z : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]

def Diff (P Q : Set V) : Set V :=
  {d | ∃ p∈P, ∃ q∈Q, p-q=d}

theorem feature_exact_iff (P Q : Set V) (M : V →ₗ[ℝ] Y) :
    (∀ p∈P, ∀ q∈Q, M p=M q → p=q) ↔ Reflect (Diff P Q) M := by
  constructor
  · rintro h d ⟨p,hp,q,hq,rfl⟩ hd
    rw [map_sub,sub_eq_zero] at hd
    exact sub_eq_zero.mpr (h p hp q hq hd)
  · intro h p hp q hq he
    have hm : M (p-q)=0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (h _ ⟨p,hp,q,hq,rfl⟩ hm)

omit [Module ℝ V] in
theorem difference_mono {P Q P' Q' : Set V}
    (hp : P'⊆P) (hq : Q'⊆Q) :
    Diff P' Q'⊆Diff P Q := by
  rintro d ⟨p,hp',q,hq',he⟩
  exact ⟨p,hp hp',q,hq hq',he⟩

theorem reflection_restriction (D D' : Set V) (hD : D'⊆D)
    (M : V →ₗ[ℝ] Y) (h : Reflect D M) :
    Reflect D' M := fun d hd he => h d (hD hd) he

def Remaining (D : Set V) (M : V →ₗ[ℝ] Y) : Set V :=
  D∩↑(LinearMap.ker M)

/-- Exact restricted-feature image repair. Both actual fibre
    distinctions and the secondary image test are required. -/
theorem feature_repair_image_iff
    (D : Set V) (M : V →ₗ[ℝ] Y)
    (A : V →ₗ[ℝ] U) (B : U →ₗ[ℝ] Z) :
    Reflect D (M.prod (B.comp A)) ↔
    Reflect (Remaining D M) A ∧ Reflect (A '' Remaining D M) B := by
  constructor
  · intro h
    constructor
    · rintro d ⟨hd,hMd⟩ hAd
      apply h d hd
      apply Prod.ext
      · exact hMd
      · change B (A d)=0
        rw [hAd,map_zero]
    · rintro u ⟨d,⟨hd,hMd⟩,rfl⟩ hb
      have hz : d=0 := h d hd (Prod.ext hMd hb)
      rw [hz,map_zero]
  · rintro ⟨hA,hB⟩ d hd hzero
    have he : d∈Remaining D M := ⟨hd,congrArg Prod.fst hzero⟩
    have hBzero : B (A d)=0 := congrArg Prod.snd hzero
    exact hA d he (hB (A d) ⟨d,he,rfl⟩ hBzero)

theorem repair_impossible_all
    (D : Set V) (M : V →ₗ[ℝ] Y) (A : V →ₗ[ℝ] U)
    (d : V) (hd : d∈Remaining D M) (hne : d≠0) (hA : A d=0) :
    ∀ B : U →ₗ[ℝ] Z, ¬ Reflect D (M.prod (B.comp A)) := by
  intro B h
  exact hne (((feature_repair_image_iff D M A B).mp h).1 d hd hA)

theorem repair_full_available_iff
    (D : Set V) (M : V →ₗ[ℝ] Y) (A : V →ₗ[ℝ] U) :
    Reflect D (M.prod A) ↔ Reflect (Remaining D M) A := by
  constructor
  · intro h d hd he
    exact h d hd.1 (Prod.ext hd.2 he)
  · intro h d hd he
    exact h d ⟨hd,congrArg Prod.fst he⟩ (congrArg Prod.snd he)

/-- A genuine finite uniform family has no new law choices: the
    same coefficients and original retained scopes are required. -/
theorem uniform_repair_iff {ι : Type*}
    (D : ι → Set V) (M : V →ₗ[ℝ] Y)
    (A : V →ₗ[ℝ] U) :
    (∀ i, Reflect (D i) (M.prod A)) ↔
    (∀ i, Reflect (Remaining (D i) M) A) := by
  exact forall_congr' (fun i => repair_full_available_iff (D i) M A)

end Repair
section FiniteSupport

open scoped BigOperators
variable {S : Type*} [Fintype S]

/-- Genuine proof-convex weights on attained separator labels. -/
def WeightsOn (A : Set S) (p : S → ℝ) : Prop :=
  (∀ i, 0≤p i) ∧ (∑ i,p i)=1 ∧ ∀ i, i∉A → p i=0

noncomputable def mass (A : Set S) (p : S → ℝ) : ℝ := by
  classical
  exact ∑ i, if i∈A then p i else 0

noncomputable def outsideFeature (A B : Set S) (p : S → ℝ) : ℝ :=
  mass (A\B) p-mass (B\A) p

theorem mass_nonneg (A : Set S) (p : S → ℝ) (hp : ∀ i, 0≤p i) :
    0≤ mass A p := by
  classical
  unfold mass
  exact Finset.sum_nonneg (fun i _ => by split <;> simp [hp])

theorem mass_disjoint_zero (A B : Set S) (p : S → ℝ)
    (hp : WeightsOn A p) (hd : Disjoint A B) :
    mass B p=0 := by
  classical
  unfold mass
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i∈B
  · simp [h,hp.2.2 i (fun hh => Set.disjoint_left.mp hd hh h)]
  · simp [h]

theorem coefficient_le_mass (A : Set S) (p : S → ℝ)
    (hp : ∀ i, 0≤p i) (i : S) (hi : i∈A) :
    p i≤ mass A p := by
  classical
  unfold mass
  have h := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun j => if j∈A then p j else 0)
      (fun j _ => by dsimp; split <;> simp [hp]) (Finset.mem_univ i)
  simpa [hi] using h

/-- The single signed outside-mass row is exact for eliminating
    unmatched support; it is not a match of signed expectations alone. -/
theorem simplex_outside_face (A B : Set S) (p q : S → ℝ)
    (hp : WeightsOn A p) (hq : WeightsOn B q) :
    outsideFeature A B p-outsideFeature A B q =
       mass (A\B) p+mass (B\A) q := by
  have h₁ : Disjoint A (B\A) := by
    rw [Set.disjoint_left]
    exact fun a ha hb => hb.2 ha
  have h₂ : Disjoint B (A\B) := by
    rw [Set.disjoint_left]
    exact fun a ha hb => hb.2 ha
  unfold outsideFeature
  rw [mass_disjoint_zero A (B\A) p hp h₁,
      mass_disjoint_zero B (A\B) q hq h₂]
  ring

theorem outside_zero_forces_common_support (A B : Set S) (p q : S → ℝ)
    (hp : WeightsOn A p) (hq : WeightsOn B q)
    (he : outsideFeature A B p=outsideFeature A B q) :
    WeightsOn (A∩B) p ∧ WeightsOn (A∩B) q := by
  have hz := simplex_outside_face A B p q hp hq
  rw [he,sub_self] at hz
  have ha := mass_nonneg (A\B) p hp.1
  have hb := mass_nonneg (B\A) q hq.1
  have hpa : mass (A\B) p=0 := by linarith
  have hqb : mass (B\A) q=0 := by linarith
  refine ⟨⟨hp.1,hp.2.1,?_⟩,⟨hq.1,hq.2.1,?_⟩⟩
  · intro i hi
    by_cases hAi : i∈A
    · have hBi : i∉B := fun h => hi ⟨hAi,h⟩
      have hle := coefficient_le_mass (A\B) p hp.1 i ⟨hAi,hBi⟩
      linarith [hp.1 i]
    · exact hp.2.2 i hAi
  · intro i hi
    by_cases hBi : i∈B
    · have hAi : i∉A := fun h => hi ⟨h,hBi⟩
      have hle := coefficient_le_mass (B\A) q hq.1 i ⟨hBi,hAi⟩
      linarith [hq.1 i]
    · exact hq.2.2 i hBi

theorem common_support_outside_zero (A B : Set S) (p q : S → ℝ)
    (hp : WeightsOn (A∩B) p) (hq : WeightsOn (A∩B) q) :
    outsideFeature A B p=outsideFeature A B q := by
  have h₁ : Disjoint (A∩B) (A\B) := by
    rw [Set.disjoint_left]
    exact fun i h k => k.2 h.2
  have h₂ : Disjoint (A∩B) (B\A) := by
    rw [Set.disjoint_left]
    exact fun i h k => k.2 h.1
  unfold outsideFeature
  rw [mass_disjoint_zero _ _ p hp h₁,mass_disjoint_zero _ _ p hp h₂,
      mass_disjoint_zero _ _ q hq h₁,mass_disjoint_zero _ _ q hq h₂]

/-- With normalized genuine common support, all point coordinates
    except one suffice; the missing coordinate is reconstructed from
    normalization, not dropped independently. -/
theorem common_support_one_omitted_coordinate (C : Set S)
    (p q : S → ℝ) (hp : WeightsOn C p) (hq : WeightsOn C q)
    (a : S) (he : ∀ i∈C, i≠a → p i=q i) :
    p=q := by
  classical
  have hh : ∀ i, i≠a → p i=q i := by
    intro i hne
    by_cases hi : i∈C
    · exact he i hi hne
    · rw [hp.2.2 i hi,hq.2.2 i hi]
  have hsum : (∑ i∈Finset.univ.erase a,p i)=
      ∑ i∈Finset.univ.erase a,q i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hh i (Finset.mem_erase.mp hi).1
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset S) p (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add (Finset.univ : Finset S) q (Finset.mem_univ a)
  rw [hp.2.1] at h₁
  rw [hq.2.1] at h₂
  have ha : p a=q a := by linarith
  funext i
  by_cases hi : i=a
  · simpa [hi] using ha
  · exact hh i hi

theorem generated_simplex_feature_exact (A B : Set S)
    (p q : S → ℝ) (hp : WeightsOn A p) (hq : WeightsOn B q)
    (a : S)
    (hout : outsideFeature A B p=outsideFeature A B q)
    (he : ∀ i∈A∩B, i≠a → p i=q i) :
    p=q := by
  obtain ⟨h₁,h₂⟩ := outside_zero_forces_common_support A B p q hp hq hout
  exact common_support_one_omitted_coordinate (A∩B) p q h₁ h₂ a he

end FiniteSupport
section MarginalGlue

open scoped BigOperators
variable {A B S : Type*} [Fintype A] [Fintype B]
  [DecidableEq S]

def marginal (f : A → S) (p : A → ℝ) (s : S) : ℝ :=
  ∑ a, if f a=s then p a else 0

def joint (f : A → S) (g : B → S) (p : A → ℝ) (q : B → ℝ)
    (a : A) (b : B) : ℝ :=
  if f a=g b then p a*q b/(marginal f p (f a)) else 0

theorem marginal_nonneg (f : A → S) (p : A → ℝ)
    (hp : ∀ a, 0≤p a) (s : S) :
    0≤ marginal f p s := by
  unfold marginal
  exact Finset.sum_nonneg (fun a _ => by split <;> simp [hp])

theorem positive_row_positive_marginal (f : A → S) (p : A → ℝ)
    (hp : ∀ a, 0≤p a) (a : A) :
    p a≤ marginal f p (f a) := by
  unfold marginal
  have h := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun b => if f b=f a then p b else 0)
    (fun b _ => by dsimp; split <;> simp [hp]) (Finset.mem_univ a)
  simpa using h

omit [Fintype B] in
theorem joint_nonneg (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hq : ∀ b, 0≤q b) :
    ∀ a b, 0≤ joint f g p q a b := by
  intro a b
  unfold joint
  split
  · exact div_nonneg (mul_nonneg (hp a) (hq b)) (marginal_nonneg f p hp _)
  · exact le_rfl

/-- Actual equality of complete separator masses, not only expected
    separator values, makes the joint algebraic convex witness preserve
    the entire first marginal. Zero masses are treated explicitly. -/
theorem joint_first_marginal (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hmatch : ∀ s, marginal f p s=marginal g q s)
    (a : A) :
    (∑ b,joint f g p q a b)=p a := by
  by_cases hzero : marginal f p (f a)=0
  · have hpa : p a=0 := le_antisymm
      (hzero ▸ positive_row_positive_marginal f p hp a) (hp a)
    simp [joint,hpa]
  · have he (b : B) : joint f g p q a b=
        p a*(if g b=f a then q b else 0)/marginal f p (f a) := by
      unfold joint
      by_cases hb : f a=g b
      · simp [hb]
      · simp [hb,Ne.symm hb]
    simp only [he]
    rw [← Finset.sum_div,← Finset.mul_sum]
    change p a*marginal g q (f a)/marginal f p (f a)=p a
    rw [← hmatch]
    exact mul_div_cancel_right₀ _ hzero

/-- The other marginal, including the actual unsupported zero labels. -/
theorem joint_second_marginal (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ)
    (hq : ∀ b, 0≤q b) (hmatch : ∀ s, marginal f p s=marginal g q s)
    (b : B) :
    (∑ a,joint f g p q a b)=q b := by
  by_cases hzero : marginal g q (g b)=0
  · have hqb : q b=0 := le_antisymm
      (hzero ▸ positive_row_positive_marginal g q hq b) (hq b)
    simp [joint,hqb]
  · have he (a : A) : joint f g p q a b=
        (if f a=g b then p a else 0)*q b/marginal g q (g b) := by
      unfold joint
      by_cases ha : f a=g b
      · simp [ha,hmatch]
      · simp [ha]
    simp only [he]
    rw [← Finset.sum_div,← Finset.sum_mul]
    change marginal f p (g b)*q b/marginal g q (g b)=q b
    rw [hmatch,mul_comm]
    exact mul_div_cancel_right₀ _ hzero

omit [Fintype B] in
theorem joint_zero_on_mismatch (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ) (a : A) (b : B)
    (h : f a≠g b) : joint f g p q a b=0 := by
  simp [joint,h]

theorem joint_normalized (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hmatch : ∀ s, marginal f p s=marginal g q s)
    (hn : (∑ a,p a)=1) :
    (∑ a,∑ b,joint f g p q a b)=1 := by
  simp only [joint_first_marginal f g p q hp hmatch]
  exact hn

theorem joint_additive_score (f : A → S) (g : B → S)
    (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hq : ∀ b, 0≤q b)
    (hm : ∀ s, marginal f p s=marginal g q s)
    (c : A → ℝ) (d : B → ℝ) :
    (∑ a,∑ b,joint f g p q a b*(c a+d b))=
      (∑ a,p a*c a)+(∑ b,q b*d b) := by
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul,joint_first_marginal f g p q hp hm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul,joint_second_marginal f g p q hq hm]

theorem actual_marginal_weights [Fintype S] (f : A → S) (p : A → ℝ)
    (hp : ∀ a, 0≤p a) (hn : (∑ a,p a)=1) :
    WeightsOn (Set.range f) (marginal f p) := by
  refine ⟨marginal_nonneg f p hp,?_,?_⟩
  · unfold marginal
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq,hn]
  · intro s hs
    unfold marginal
    apply Finset.sum_eq_zero
    intro a _
    have he : f a≠s := fun h => hs ⟨a,h⟩
    simp [he]

/-- The actually generated compressed simplex interface feeds
    normalized joint reconstruction, eliminating spurious row mixtures. -/
theorem compressed_actual_marginal_exact [Fintype S]
    (f : A → S) (g : B → S) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hq : ∀ b, 0≤q b)
    (hpn : (∑ a,p a)=1) (hqn : (∑ b,q b)=1)
    (anchor : S)
    (hout : outsideFeature (Set.range f) (Set.range g) (marginal f p)=
       outsideFeature (Set.range f) (Set.range g) (marginal g q))
    (hcommon : ∀ s∈Set.range f∩Set.range g, s≠anchor →
       marginal f p s=marginal g q s) :
    (∀ a, (∑ b,joint f g p q a b)=p a) ∧
    (∀ b, (∑ a,joint f g p q a b)=q b) ∧
    (∀ a b, f a≠g b → joint f g p q a b=0) := by
  have he := generated_simplex_feature_exact (Set.range f) (Set.range g)
    (marginal f p) (marginal g q)
    (actual_marginal_weights f p hp hpn) (actual_marginal_weights g q hq hqn)
    anchor hout hcommon
  exact ⟨fun a => joint_first_marginal f g p q hp (fun s => congrFun he s) a,
    fun b => joint_second_marginal f g p q hq (fun s => congrFun he s) b,
    fun a b h => joint_zero_on_mismatch f g p q a b h⟩

omit [Fintype B] in
theorem joint_positive_exact
    (f : A → S) (g : B → S) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hq : ∀ b, 0≤q b) (a : A) (b : B) :
    0 < joint f g p q a b ↔ f a=g b ∧ 0 < p a ∧ 0 < q b := by
  constructor
  · intro h
    have hm : f a=g b := by
      by_contra he
      rw [joint_zero_on_mismatch f g p q a b he] at h
      exact (lt_irrefl 0 h)
    refine ⟨hm,?_,?_⟩
    · by_contra hpa
      have he : p a=0 := le_antisymm (le_of_not_gt hpa) (hp a)
      simp [joint,he] at h
    · by_contra hqb
      have he : q b=0 := le_antisymm (le_of_not_gt hqb) (hq b)
      simp [joint,he] at h
  · rintro ⟨he,hpa,hqb⟩
    simp only [joint,he,if_true]
    have hden : 0 < marginal f p (f a) :=
      hpa.trans_le (positive_row_positive_marginal f p hp a)
    rw [← he]
    exact div_pos (mul_pos hpa hqb) hden

end MarginalGlue
section ConvexWitness

open scoped BigOperators
variable {R : Type*} [Fintype R]

theorem normalized_has_positive (p : R → ℝ)
    (hp : ∀ r, 0≤p r) (hn : (∑ r,p r)=1) :
    ∃ r, 0 < p r := by
  by_contra h
  push_neg at h
  have hz : (∑ r,p r)=0 :=
    Finset.sum_eq_zero (fun r _ => le_antisymm (h r) (hp r))
  linarith

/-- Convex proof weights imply one genuinely supported witness no worse
    than the score, without authorizing a mixed choice as the final value. -/
theorem convex_score_has_witness (p c : R → ℝ)
    (hp : ∀ r, 0≤p r) (hn : (∑ r,p r)=1) :
    ∃ r, 0<p r ∧ c r≤∑ j,p j*c j := by
  classical
  let v := ∑ j,p j*c j
  by_contra h
  have hs : ∀ r, 0≤p r*(c r-v) := by
    intro r
    by_cases hz : p r=0
    · simp [hz]
    · have hpos : 0<p r := lt_of_le_of_ne (hp r) (Ne.symm hz)
      have hlt : v<c r := lt_of_not_ge (fun hh => h ⟨r,hpos,hh⟩)
      exact mul_nonneg (hp r) (sub_nonneg.mpr hlt.le)
  obtain ⟨r,hr⟩ := normalized_has_positive p hp hn
  have hlt : v<c r := lt_of_not_ge (fun hh => h ⟨r,hr,hh⟩)
  have hpos := Finset.sum_pos' (s:=Finset.univ)
    (fun i _ => hs i) ⟨r,Finset.mem_univ r,mul_pos hr (sub_pos.mpr hlt)⟩
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul] at hpos
  change 0 < v-v at hpos
  linarith

theorem all_positive_rows_optimal (p c : R → ℝ) (v : ℝ)
    (hp : ∀ r, 0≤p r) (hn : (∑ r,p r)=1)
    (hbound : ∀ r, 0<p r → v≤c r)
    (hvalue : (∑ r,p r*c r)=v) :
    ∀ r, 0<p r → c r=v := by
  have hnon : ∀ r, 0≤p r*(c r-v) := by
    intro r
    by_cases h : p r=0
    · simp [h]
    · exact mul_nonneg (hp r) (sub_nonneg.mpr
        (hbound r (lt_of_le_of_ne (hp r) (Ne.symm h))))
  have hz : (∑ r,p r*(c r-v))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,hvalue,sub_self]
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=Finset.univ) (f:=fun r => p r*(c r-v))
      (fun r _ => hnon r)).mp hz
  intro r hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hs r (Finset.mem_univ r))).resolve_left hr.ne')

end ConvexWitness

section TwoCutWitness

open scoped BigOperators
variable {A B S : Type*} [Fintype A] [Fintype B] [DecidableEq S]

/-- The actual reconstructed joint row is genuinely compatible and its
    source additive objective meets the convex certificate bound. -/
theorem glue_extract_original_witness
    (f : A → S) (g : B → S) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0≤p a) (hq : ∀ b, 0≤q b)
    (hpn : (∑ a,p a)=1)
    (hm : ∀ s, marginal f p s=marginal g q s)
    (c : A → ℝ) (d : B → ℝ) :
    ∃ a b, f a=g b ∧ 0<p a ∧ 0<q b ∧
      c a+d b≤(∑ a,p a*c a)+(∑ b,q b*d b) := by
  let w : A×B → ℝ := fun ab => joint f g p q ab.1 ab.2
  let cost : A×B → ℝ := fun ab => c ab.1+d ab.2
  have hW : ∀ ab, 0≤w ab := fun ab => joint_nonneg f g p q hp hq ab.1 ab.2
  have hn : (∑ ab,w ab)=1 := by
    rw [Fintype.sum_prod_type]
    exact joint_normalized f g p q hp hm hpn
  obtain ⟨ab,hpos,hv⟩ := convex_score_has_witness w cost hW hn
  obtain ⟨he,hpa,hqb⟩ :=
    (joint_positive_exact f g p q hp hq ab.1 ab.2).mp hpos
  rw [Fintype.sum_prod_type] at hv
  change c ab.1+d ab.2≤∑ a,∑ b,joint f g p q a b*(c a+d b) at hv
  rw [joint_additive_score f g p q hp hq hm c d] at hv
  exact ⟨ab.1,ab.2,he,hpa,hqb,hv⟩

end TwoCutWitness

section SourceBinding

/-- Genuine static proof-only local witnesses may vary under one
    external quantifier. The actual selected common choice x does not. -/
theorem local_proof_scope {X Θ I : Type*} {W : I → Type*}
    (R : Θ → X → (i : I) → W i → Prop) (x : X) :
    (∀ θ, ∃ w : ∀ i, W i, ∀ i, R θ x i (w i)) ↔
      ∀ i θ, ∃ w : W i, R θ x i w := by
  constructor
  · intro h i θ
    obtain ⟨w,hw⟩ := h θ
    exact ⟨w i,hw i⟩
  · intro h θ
    choose w hw using (fun i => h i θ)
    exact ⟨w,hw⟩

theorem common_choice_before_quantified_proof
    {X Θ I : Type*} {W : I → Type*}
    (R : Θ → X → (i : I) → W i → Prop) :
    (∃ x, ∀ θ, ∃ w : ∀ i, W i, ∀ i, R θ x i (w i)) ↔
      ∃ x, ∀ i θ, ∃ w : W i, R θ x i w :=
  exists_congr (local_proof_scope R)

end SourceBinding
section LocalCertificates

open scoped BigOperators
variable {I E S : Type*} [Fintype I] [Fintype E]
  [DecidableEq I]

/-- Orientation is proof arithmetic; every contribution comes from
    one actual local boundary function. -/
def boundaryCharge (src dst : E → I) (pi : E → S → ℝ)
    (mark : I → E → S) (i : I) : ℝ :=
  (∑ e,if src e=i then pi e (mark i e) else 0)-
  (∑ e,if dst e=i then pi e (mark i e) else 0)

def compatible (src dst : E → I) (mark : I → E → S) : Prop :=
  ∀ e, mark (src e) e=mark (dst e) e

theorem actual_boundary_cancellation
    (src dst : E → I) (pi : E → S → ℝ)
    (mark : I → E → S) (hmatch : compatible src dst mark) :
    (∑ i,boundaryCharge src dst pi mark i)=0 := by
  unfold boundaryCharge
  rw [Finset.sum_sub_distrib]
  have hs : (∑ i,∑ e,if src e=i then pi e (mark i e) else 0)=
      ∑ e,pi e (mark (src e) e) := by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  have hd : (∑ i,∑ e,if dst e=i then pi e (mark i e) else 0)=
      ∑ e,pi e (mark (dst e) e) := by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [hs,hd]
  have hh : (∑ e,pi e (mark (src e) e))=
      ∑ e,pi e (mark (dst e) e) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hmatch e]
  rw [hh,sub_self]

/-- Genuine local lower proofs cancel at the SAME original shared
    identity, not a freshly chosen boundary for each factor. -/
theorem dual_lower_global
    (src dst : E → I) (pi : E → S → ℝ) (mark : I → E → S)
    (alpha c : I → ℝ) (hmatch : compatible src dst mark)
    (hlocal : ∀ i, alpha i+boundaryCharge src dst pi mark i≤c i) :
    (∑ i,alpha i)≤∑ i,c i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hlocal i)
  rw [Finset.sum_add_distrib,actual_boundary_cancellation src dst pi mark hmatch,
    add_zero] at h
  exact h

variable {R : I → Type*}

def sourceFeasible (src dst : E → I) (K : ∀ i, Set (R i))
    (mark : ∀ i, R i → E → S) (r : ∀ i, R i) : Prop :=
  (∀ i,r i∈K i) ∧ compatible src dst (fun i => mark i (r i))

def localDual (src dst : E → I) (K : ∀ i, Set (R i))
    (mark : ∀ i, R i → E → S)
    (cost : ∀ i, R i → ℝ) (pi : E → S → ℝ) (alpha : I → ℝ) : Prop :=
  ∀ i r, r∈K i →
    alpha i+
      (∑ e,if src e=i then pi e (mark i r e) else 0)-
      (∑ e,if dst e=i then pi e (mark i r e) else 0)≤cost i r

theorem localDual_sound_for_authentic_source
    (src dst : E → I) (K : ∀ i, Set (R i))
    (mark : ∀ i, R i → E → S) (cost : ∀ i,R i → ℝ)
    (pi : E → S → ℝ) (alpha : I → ℝ)
    (h : localDual src dst K mark cost pi alpha)
    (r : ∀ i,R i) (hr : sourceFeasible src dst K mark r) :
    (∑ i,alpha i)≤∑ i,cost i (r i) := by
  apply dual_lower_global src dst pi (fun i => mark i (r i))
    alpha (fun i => cost i (r i)) hr.2
  intro i
  have hlocal := h i (r i) (hr.1 i)
  unfold boundaryCharge
  linarith

omit [Fintype I] in
theorem localDual_extend_iff
    (src dst : E → I) (K D : ∀ i, Set (R i))
    (mark : ∀ i, R i → E → S) (cost : ∀ i,R i → ℝ)
    (pi : E → S → ℝ) (alpha : I → ℝ)
    (hold : localDual src dst K mark cost pi alpha) :
    localDual src dst (fun i => K i∪D i) mark cost pi alpha ↔
      localDual src dst D mark cost pi alpha := by
  constructor
  · intro h i r hr
    exact h i r (Or.inr hr)
  · intro h i r hr
    cases hr with
    | inl he => exact hold i r he
    | inr he => exact h i r he

theorem old_optimal_after_admission
    (src dst : E → I) (K D : ∀ i, Set (R i))
    (mark : ∀ i, R i → E → S) (cost : ∀ i,R i → ℝ)
    (pi : E → S → ℝ) (alpha : I → ℝ)
    (hold : localDual src dst K mark cost pi alpha)
    (hnew : localDual src dst D mark cost pi alpha)
    (r : ∀ i,R i) (hr : sourceFeasible src dst K mark r)
    (hvalue : (∑ i,cost i (r i))=∑ i,alpha i) :
    sourceFeasible src dst (fun i => K i∪D i) mark r ∧
       ∀ r', sourceFeasible src dst (fun i => K i∪D i) mark r' →
         (∑ i,cost i (r i))≤∑ i,cost i (r' i) := by
  refine ⟨⟨fun i => Or.inl (hr.1 i),hr.2⟩,?_⟩
  intro r' hr'
  rw [hvalue]
  exact localDual_sound_for_authentic_source src dst
    (fun i => K i∪D i) mark cost pi alpha
    ((localDual_extend_iff src dst K D mark cost pi alpha hold).mpr hnew) r' hr'

end LocalCertificates

section StructuralTransport

open scoped BigOperators
variable {I E S S' : Type*}
  [Fintype I] [Fintype E] [DecidableEq I]
variable {R R' : I → Type*}

omit [Fintype E] [DecidableEq I] in
/-- Each new local object can itself be a whole checked subtree.
    Its boundary must be a common function of the actual old boundary,
    not a different choice for each neighbor. -/
theorem structural_witness_transport
    (src dst : E → I)
    (K : ∀ i, Set (R i)) (K' : ∀ i,Set (R' i))
    (mark : ∀ i,R i → E → S) (mark' : ∀ i,R' i → E → S')
    (cost : ∀ i,R i → ℝ) (cost' : ∀ i,R' i → ℝ)
    (phi : E → S → S') (embed : ∀ i,R i → R' i)
    (hlocal : ∀ i r, r∈K i → embed i r∈K' i)
    (hmark : ∀ i r, r∈K i → ∀ e,
      mark' i (embed i r) e=phi e (mark i r e))
    (hcost : ∀ i r, r∈K i → cost' i (embed i r)=cost i r)
    (r : ∀ i,R i) (hr : sourceFeasible src dst K mark r) :
    sourceFeasible src dst K' mark' (fun i => embed i (r i)) ∧
      (∑ i,cost' i (embed i (r i)))=∑ i,cost i (r i) := by
  refine ⟨⟨fun i => hlocal i (r i) (hr.1 i),?_⟩,?_⟩
  · intro e
    change mark' (src e) (embed (src e) (r (src e))) e=
      mark' (dst e) (embed (dst e) (r (dst e))) e
    rw [hmark (src e) (r (src e)) (hr.1 (src e)),
        hmark (dst e) (r (dst e)) (hr.1 (dst e))]
    exact congrArg (phi e) (hr.2 e)
  · apply Finset.sum_congr rfl
    intro i _
    exact hcost i (r i) (hr.1 i)

theorem structural_old_bound_recovery
    (src dst : E → I)
    (K : ∀ i, Set (R i)) (K' : ∀ i,Set (R' i))
    (mark : ∀ i,R i → E → S) (mark' : ∀ i,R' i → E → S')
    (cost : ∀ i,R i → ℝ) (cost' : ∀ i,R' i → ℝ)
    (phi : E → S → S') (embed : ∀ i,R i → R' i)
    (hlocal : ∀ i r, r∈K i → embed i r∈K' i)
    (hmark : ∀ i r, r∈K i → ∀ e,
      mark' i (embed i r) e=phi e (mark i r e))
    (hcost : ∀ i r, r∈K i → cost' i (embed i r)=cost i r)
    (pi' : E → S' → ℝ) (alpha : I → ℝ)
    (hnew : localDual src dst K' mark' cost' pi' alpha)
    (r : ∀ i,R i) (hr : sourceFeasible src dst K mark r)
    (hvalue : (∑ i,cost i (r i))=∑ i,alpha i) :
    sourceFeasible src dst K' mark' (fun i => embed i (r i)) ∧
    ∀ s, sourceFeasible src dst K' mark' s →
      (∑ i,cost' i (embed i (r i)))≤∑ i,cost' i (s i) := by
  obtain ⟨hneww,hval⟩ := structural_witness_transport src dst K K'
    mark mark' cost cost' phi embed hlocal hmark hcost r hr
  refine ⟨hneww,fun s hs => ?_⟩
  rw [hval,hvalue]
  exact localDual_sound_for_authentic_source src dst K' mark' cost'
    pi' alpha hnew s hs

end StructuralTransport

/-- The potential extension on genuinely merged boundary labels exists
    exactly when the old values are constant on their actual fibres. -/
theorem potential_extension_iff {S T : Type*}
    (A : Set S) (phi : S → T) (p : S → ℝ) :
    (∃ p' : T → ℝ, ∀ s∈A,p' (phi s)=p s) ↔
    ∀ s∈A,∀ t∈A, phi s=phi t → p s=p t := by
  constructor
  · rintro ⟨p',hp'⟩ s hs t ht he
    rw [← hp' s hs,← hp' t ht,he]
  · intro h
    classical
    let p' : T → ℝ := fun y =>
      if he : ∃ s∈A,phi s=y then p (Classical.choose he) else 0
    refine ⟨p',fun s hs => ?_⟩
    unfold p'
    have he : ∃ t∈A,phi t=phi s := ⟨s,hs,rfl⟩
    rw [dif_pos he]
    exact h _ (Classical.choose_spec he).1 s hs (Classical.choose_spec he).2
section SimplexDimension

open scoped BigOperators
variable {S : Type*} [Fintype S]

def zeroSumSupport (C : Set S) : Submodule ℝ (S → ℝ) where
  carrier := {v | (∑ i,v i)=0 ∧ ∀ i,i∉C → v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change (∑ i,(v i+w i))=0 ∧ ∀ i,i∉C → v i+w i=0
    exact ⟨by rw [Finset.sum_add_distrib,hv.1,hw.1,add_zero],
      fun i hi => by rw [hv.2 i hi,hw.2 i hi,add_zero]⟩
  smul_mem' := by
    intro c v hv
    change (∑ i,c*v i)=0 ∧ ∀ i,i∉C → c*v i=0
    exact ⟨by rw [← Finset.mul_sum,hv.1,mul_zero],
      fun i hi => by rw [hv.2 i hi,mul_zero]⟩

def simplex (C : Set S) : Set (S → ℝ) := {p | WeightsOn C p}

theorem simplexDiff_in_span (C : Set S) :
    Diff (simplex C) (simplex C)⊆↑(zeroSumSupport C) := by
  rintro v ⟨p,hp,q,hq,rfl⟩
  change (∑ i,(p i-q i))=0 ∧ ∀ i,i∉C → p i-q i=0
  exact ⟨by rw [Finset.sum_sub_distrib,hp.2.1,hq.2.1,sub_self],
    fun i hi => by rw [hp.2.2 i hi,hq.2.2 i hi,sub_self]⟩

/-- Actual relative interior of the full common-support difference
    simplex: construct a genuine opposing convex profile. -/
theorem simplexDiff_absorbs (C : Set S) (hne : C.Nonempty) :
    Absorbs (Diff (simplex C) (simplex C)) (zeroSumSupport C) := by
  classical
  intro v hv
  let cs : Finset S := Finset.univ.filter (fun i => i∈C)
  have hcs : cs.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,by simp [cs,hi]⟩
  let m : ℝ := cs.card
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Finset.card_pos.mpr hcs
  let q : S → ℝ := fun i => if i∈C then m⁻¹ else 0
  have hq : WeightsOn C q := by
    refine ⟨fun i => ?_,?_,fun i hi => by simp [q,hi]⟩
    · dsimp [q]; split
      · exact inv_nonneg.mpr hm.le
      · exact le_rfl
    · change (∑ i,if i∈C then m⁻¹ else 0)=1
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change m*m⁻¹=1
      exact mul_inv_cancel₀ hm.ne'
  let A := 1+∑ i,|v i|
  have hA : 0 < A := by
    dsimp [A]
    have h := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => |v i|)
      (fun i _ => abs_nonneg _)
    linarith
  let c := m⁻¹/A
  have hc : 0 < c := div_pos (inv_pos.mpr hm) hA
  let p : S → ℝ := fun i => q i-c*v i
  have hp : WeightsOn C p := by
    refine ⟨fun i => ?_,?_,fun i hi => ?_⟩
    · by_cases hi : i∈C
      · change 0≤q i-c*v i
        have hle : |v i|≤A := by
          have h := Finset.single_le_sum (s:=Finset.univ)
            (f:=fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp [A]
          linarith
        have hbound : c*v i≤ m⁻¹ := by
          have h := mul_le_mul_of_nonneg_left
            ((le_abs_self (v i)).trans hle) hc.le
          have hcan : c*A=m⁻¹ := div_mul_cancel₀ _ hA.ne'
          linarith
        simpa [q,hi] using sub_nonneg.mpr hbound
      · simp [p,q,hi,hv.2 i hi]
    · change (∑ i,(q i-c*v i))=1
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hq.2.1,hv.1,mul_zero,sub_zero]
    · simp [p,q,hi,hv.2 i hi]
  refine ⟨c,hc,p,hp,q,hq,?_⟩
  funext i
  change q i-c*v i-q i=(-c)*v i
  ring

theorem weightsOn_mono (C D : Set S) (h : C⊆D) (p : S → ℝ)
    (hp : WeightsOn C p) :
    WeightsOn D p := ⟨hp.1,hp.2.1,
      fun i hi => hp.2.2 i (fun hc => hi (h hc))⟩

theorem simplexDiff_common_subset (A B : Set S) :
    Diff (simplex (A∩B)) (simplex (A∩B))⊆
      Diff (simplex A) (simplex B) :=
  fun _ ⟨p,hp,q,hq,he⟩ => ⟨p,weightsOn_mono _ _ Set.inter_subset_left p hp,
    q,weightsOn_mono _ _ Set.inter_subset_right q hq,he⟩

noncomputable def outsideLinear (A B : Set S) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun := outsideFeature A B
  map_add' := by
    intro p q
    classical
    unfold outsideFeature mass
    have madd (C : Set S) :
      (∑ i,if i∈C then (p+q) i else 0)=
      (∑ i,if i∈C then p i else 0)+(∑ i,if i∈C then q i else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈C <;> simp [hi]
    rw [madd,madd]
    ring
  map_smul' := by
    intro c p
    classical
    unfold outsideFeature mass
    have mscale (C : Set S) :
      (∑ i,if i∈C then (c•p) i else 0)=c*(∑ i,if i∈C then p i else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈C <;> simp [hi,smul_eq_mul]
    rw [mscale,mscale]
    simp only [RingHom.id_apply,smul_eq_mul]
    ring

theorem simplexDiff_exposed_face (A B : Set S) :
    ∀ x∈Diff (simplex A) (simplex B),
      0≤ outsideLinear A B x ∧
      (outsideLinear A B x=0 ↔
       x∈Diff (simplex (A∩B)) (simplex (A∩B))) := by
  rintro x ⟨p,hp,q,hq,rfl⟩
  rw [map_sub]
  change 0≤ outsideFeature A B p-outsideFeature A B q ∧
    (outsideFeature A B p-outsideFeature A B q=0 ↔
        p-q∈Diff (simplex (A∩B)) (simplex (A∩B)))
  have he := simplex_outside_face A B p q hp hq
  constructor
  · rw [he]
    exact add_nonneg (mass_nonneg _ _ hp.1) (mass_nonneg _ _ hq.1)
  · constructor
    · intro hh
      obtain ⟨h₁,h₂⟩ := outside_zero_forces_common_support A B p q hp hq
        (sub_eq_zero.mp hh)
      exact ⟨p,h₁,q,h₂,rfl⟩
    · rintro ⟨p',hp',q',hq',he'⟩
      have hf : outsideLinear A B (p'-q')=0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (common_support_outside_zero A B p' q' hp' hq')
      rw [he',map_sub] at hf
      exact hf

theorem simplex_convex (C : Set S) : Convex ℝ (simplex C) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_,?_,fun i hi => ?_⟩
  · change 0≤a*p i+b*q i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · change (∑ i,(a*p i+b*q i))=1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      hp.2.1,hq.2.1,mul_one,mul_one,hab]
  · change a*p i+b*q i=0
    rw [hp.2.2 i hi,hq.2.2 i hi,mul_zero,mul_zero,add_zero]

theorem simplexDiff_convex (A B : Set S) :
    Convex ℝ (Diff (simplex A) (simplex B)) := by
  rintro x ⟨p,hp,q,hq,rfl⟩ y ⟨p',hp',q',hq',rfl⟩ a b ha hb hab
  refine ⟨a•p+b•p',simplex_convex A hp hp' ha hb hab,
    a•q+b•q',simplex_convex B hq hq' ha hb hab,?_⟩
  funext i
  change a*p i+b*p' i-(a*q i+b*q' i)=a*(p i-q i)+b*(p' i-q' i)
  ring

theorem pointWeight_mem (C : Set S) (a : S) (ha : a∈C) :
    ∃ p∈simplex C,p a=1 := by
  classical
  let p : S → ℝ := fun i => if i=a then 1 else 0
  refine ⟨p,⟨fun i => ?_,?_,fun i hi => ?_⟩,by simp [p]⟩
  · dsimp [p]; split <;> norm_num
  · simp [p,Finset.sum_ite_eq']
  · have hne : i≠a := fun h => hi (h.symm ▸ ha)
    simp [p,hne]

theorem simplex_proper_face_if_outside (A B : Set S)
    (hne : (A∩B).Nonempty)
    (hout : (A\B).Nonempty ∨ (B\A).Nonempty) :
    ∃ z∈Diff (simplex A) (simplex B),
      z∉Diff (simplex (A∩B)) (simplex (A∩B)) := by
  obtain ⟨a,ha⟩ := hne
  rcases hout with ⟨i,hi⟩|⟨i,hi⟩
  · obtain ⟨p,hp,hpi⟩ := pointWeight_mem A i hi.1
    obtain ⟨q,hq,_⟩ := pointWeight_mem B a ha.2
    refine ⟨p-q,⟨p,hp,q,hq,rfl⟩,?_⟩
    intro hF
    have he := ((simplexDiff_exposed_face A B _ ⟨p,hp,q,hq,rfl⟩).2).mpr hF
    rw [map_sub] at he
    obtain ⟨hc,_⟩ := outside_zero_forces_common_support A B p q hp hq
      (sub_eq_zero.mp he)
    have hz := hc.2.2 i (fun h => hi.2 h.2)
    linarith
  · obtain ⟨p,hp,_⟩ := pointWeight_mem A a ha.1
    obtain ⟨q,hq,hqi⟩ := pointWeight_mem B i hi.1
    refine ⟨p-q,⟨p,hp,q,hq,rfl⟩,?_⟩
    intro hF
    have he := ((simplexDiff_exposed_face A B _ ⟨p,hp,q,hq,rfl⟩).2).mpr hF
    rw [map_sub] at he
    obtain ⟨_,hc⟩ := outside_zero_forces_common_support A B p q hp hq
      (sub_eq_zero.mp he)
    have hz := hc.2.2 i (fun h => hi.2 h.1)
    linarith

/-- The true common difference span is exactly the free coordinates
    on common support after omitting one normalization anchor. -/
theorem zeroSumSupport_dimension (C : Set S) (a : S) (ha : a∈C) :
    Module.finrank ℝ ↥(zeroSumSupport C)=
      Module.finrank ℝ ({i : S // i∈C ∧ i≠a} → ℝ) := by
  classical
  let J := {i : S // i∈C ∧ i≠a}
  let L := zeroSumSupport C
  let R : L →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => (x : S → ℝ) i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hxz : R x=0 := hx
    have hother : ∀ i, i≠a → (x : S → ℝ) i=0 := by
      intro i hi
      by_cases hc : i∈C
      · exact congrFun hxz ⟨i,hc,hi⟩
      · exact x.property.2 i hc
    have hs : (∑ i∈Finset.univ.erase a,(x : S → ℝ) i)=0 :=
      Finset.sum_eq_zero (fun i hi => hother i (Finset.mem_erase.mp hi).1)
    have hsum := Finset.sum_erase_add (Finset.univ : Finset S)
      (x : S → ℝ) (Finset.mem_univ a)
    have hz := x.property.1
    have hxa : (x : S → ℝ) a=0 := by linarith
    apply Subtype.ext
    funext i
    by_cases hi : i=a
    · exact hi.symm ▸ hxa
    · exact hother i hi
  have hsurj : Function.Surjective R := by
    intro y
    let f : S → ℝ := fun i => if h : i∈C ∧ i≠a then y ⟨i,h⟩ else 0
    let v : S → ℝ := fun i => f i-(if i=a then ∑ j,f j else 0)
    have hv : v∈L := by
      change (∑ i,v i)=0 ∧ ∀ i,i∉C → v i=0
      constructor
      · dsimp [v]
        rw [Finset.sum_sub_distrib,Finset.sum_ite_eq']
        simp
      · intro i hi
        have hne : i≠a := fun h => hi (h.symm ▸ ha)
        simp [v,f,hi,hne]
    refine ⟨⟨v,hv⟩,?_⟩
    funext i
    change v i.val=y i
    simp [v,f,i.property.1,i.property.2]
  exact (LinearEquiv.ofBijective R ⟨hinj,hsurj⟩).finrank_eq

/-- Exact proper-face dimension obstruction on the actual full simplexes,
    not merely a postulated face abstraction. -/
theorem simplex_extra_row_necessary {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (A B : Set S) (hne : (A∩B).Nonempty)
    (hout : (A\B).Nonempty ∨ (B\A).Nonempty)
    (M : (S → ℝ) →ₗ[ℝ] Y)
    (hm : Reflect (Diff (simplex A) (simplex B)) M) :
    Module.finrank ℝ ↥(zeroSumSupport (A∩B))+1≤Module.finrank ℝ Y := by
  obtain ⟨z,hz,houtz⟩ := simplex_proper_face_if_outside A B hne hout
  exact proper_face_extra_row _ _ (zeroSumSupport (A∩B))
    (simplexDiff_convex A B) (simplexDiff_common_subset A B)
    (simplexDiff_absorbs _ hne) (outsideLinear A B)
    (simplexDiff_exposed_face A B) z hz houtz M hm

theorem zeroSumSupport_card (C : Finset S) (a : S) (ha : a∈C) :
    Module.finrank ℝ ↥(zeroSumSupport (C : Set S))=C.card-1 := by
  classical
  letI : Fintype {i : S // i∈(C : Set S) ∧ i≠a} := Fintype.ofFinite _
  rw [zeroSumSupport_dimension (C : Set S) a ha,
    Module.finrank_fintype_fun_eq_card,Fintype.card_subtype]
  have he : (Finset.univ.filter (fun i : S => i∈(C : Set S) ∧ i≠a))=C.erase a := by
    ext i
    simp [and_comm]
  rw [he,Finset.card_erase_of_mem ha]

theorem simplex_equal_support_attains (C : Set S) :
    ∃ M : (S → ℝ) →ₗ[ℝ] ↥(zeroSumSupport C),
      Reflect (Diff (simplex C) (simplex C)) M :=
  face_coordinate_attained _ _ (simplexDiff_in_span C)

theorem simplex_equal_support_lower {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (C : Set S) (hne : C.Nonempty) (M : (S → ℝ) →ₗ[ℝ] Y)
    (hm : Reflect (Diff (simplex C) (simplex C)) M) :
    Module.finrank ℝ ↥(zeroSumSupport C)≤Module.finrank ℝ Y :=
  face_dimension_lower _ _ _ (fun _ h => h) (simplexDiff_absorbs C hne) M hm

theorem simplex_proper_support_attains (A B : Set S) :
    ∃ M : (S → ℝ) →ₗ[ℝ] ((zeroSumSupport (A∩B))×ℝ),
      Reflect (Diff (simplex A) (simplex B)) M := by
  exact proper_face_attained _ _ _ (simplexDiff_in_span (A∩B))
    (outsideLinear A B) (fun x hx hzero =>
      ((simplexDiff_exposed_face A B x hx).2).mp hzero)

end SimplexDimension

end
end Mosaic.Formation
