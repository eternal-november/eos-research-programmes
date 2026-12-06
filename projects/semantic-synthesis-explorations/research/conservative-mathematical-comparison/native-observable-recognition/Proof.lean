import Mathlib

namespace CommonObservableRecognition

section Native
variable {F V W : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def Stable (N : Module.End F V) (H : Submodule F V) : Prop :=
  ∀ x ∈ H, N x ∈ H

def Faithful {I : Type*} (K : I → Submodule F V) (H : Submodule F V) : Prop :=
  ∀ i, Disjoint H (K i)

def Core (N : Module.End F V) (A : Submodule F V) : Submodule F V :=
  ⨅ n : ℕ, A.comap (N ^ n)

theorem core_iff (N : Module.End F V) (A : Submodule F V) (x : V) :
    x ∈ Core N A ↔ ∀ n : ℕ, (N ^ n) x ∈ A := by
  simp [Core, Submodule.mem_iInf]

theorem core_le (N : Module.End F V) (A : Submodule F V) :
    Core N A ≤ A := by
  intro x hx
  simpa [Module.End.one_apply] using (core_iff N A x).mp hx 0

theorem core_stable (N : Module.End F V) (A : Submodule F V) :
    Stable N (Core N A) := by
  intro x hx
  apply (core_iff N A _).mpr
  intro n
  simpa [pow_succ, Module.End.mul_apply] using (core_iff N A x).mp hx (n+1)

theorem stable_power (N : Module.End F V) (H : Submodule F V)
    (hs : Stable N H) (x : V) (hx : x ∈ H) (n : ℕ) :
    (N ^ n) x ∈ H := by
  induction n with
  | zero => simpa [Module.End.one_apply]
  | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hs _ ih

theorem stable_le_core (N : Module.End F V) (A H : Submodule F V)
    (hs : Stable N H) (hle : H ≤ A) : H ≤ Core N A := by
  intro x hx
  exact (core_iff N A x).mpr fun n => hle (stable_power N H hs x hx n)

theorem core_greatest (N : Module.End F V) (A H : Submodule F V)
    (hs : Stable N H) : H ≤ Core N A ↔ H ≤ A :=
  ⟨fun h => h.trans (core_le N A), stable_le_core N A H hs⟩

theorem core_monotone (N : Module.End F V) {A B : Submodule F V} (h : A ≤ B) :
    Core N A ≤ Core N B :=
  stable_le_core N B (Core N A) (core_stable N A) ((core_le N A).trans h)

theorem core_idempotent (N : Module.End F V) (A : Submodule F V) :
    Core N (Core N A) = Core N A :=
  le_antisymm (core_le N _) (stable_le_core N _ _ (core_stable N A) le_rfl)

theorem faithful_down {I : Type*} (K : I → Submodule F V)
    {H L : Submodule F V} (hle : H ≤ L) (hf : Faithful K L) :
    Faithful K H :=
  fun i => (hf i).mono_left hle

theorem faithful_restrict_iff {I : Type*} (p : I → V →ₗ[F] W)
    (H : Submodule F V) :
    Faithful (fun i => (p i).ker) H ↔
      ∀ i, Function.Injective ((p i).domRestrict H) := by
  constructor
  · intro hf i
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp (hf i)) x x.property hx
  · intro hf i
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    have he : (p i).domRestrict H ⟨x,hx⟩ = (p i).domRestrict H 0 := by
      simpa using hk
    exact congrArg Subtype.val (hf i he)

theorem faithful_retains_dual_records {I : Type*} (p : I → V →ₗ[F] W)
    (H : Submodule F V) (hf : Faithful (fun i => (p i).ker) H) :
    ∀ i, Function.Surjective ((p i).domRestrict H).dualMap := by
  intro i
  exact LinearMap.dualMap_surjective_of_injective ((faithful_restrict_iff p H).mp hf i)

theorem dual_record_converse {I : Type*} (p : I → V →ₗ[F] W)
    (H : Submodule F V)
    (hf : ∀ i, Function.Surjective ((p i).domRestrict H).dualMap) :
    Faithful (fun i => (p i).ker) H :=
  (faithful_restrict_iff p H).mpr fun i => LinearMap.dualMap_surjective_iff.mp (hf i)

theorem retain_prespecified_dual {I : Type*} (p : I → V →ₗ[F] W)
    (H : Submodule F V) (hf : Faithful (fun i => (p i).ker) H) (i : I)
    (f : Module.Dual F W) :
    ∃ g : I → Module.Dual F W, g i = f ∧
      ∀ j, ((p j).domRestrict H).dualMap (g j) =
        ((p i).domRestrict H).dualMap f := by
  classical
  choose g hg using fun j =>
    faithful_retains_dual_records p H hf j (((p i).domRestrict H).dualMap f)
  refine ⟨fun j => if j = i then f else g j, by simp, ?_⟩
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [h, hg j]

theorem two_dual_records_match {I : Type*} (p : I → V →ₗ[F] W)
    (H : Submodule F V) (i j : I) (a b : Module.Dual F W) :
    ((p i).domRestrict H).dualMap a = ((p j).domRestrict H).dualMap b
      ↔ ∀ x ∈ H, a (p i x) = b (p j x) := by
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h ⟨x,hx⟩
  · intro h
    ext x
    exact h x x.property

theorem full_dual_recovery (p : V →ₗ[F] W) (H : Submodule F V) :
    Function.Injective (p.domRestrict H).dualMap ↔
      Function.Surjective (p.domRestrict H) :=
  LinearMap.dualMap_injective_iff

theorem protected_dual_grade (p : V →ₗ[F] W) (H : Submodule F V) (u : W)
    (hu : u ∈ H.map p) (a b : Module.Dual F W)
    (h : (p.domRestrict H).dualMap a = (p.domRestrict H).dualMap b) :
    a u = b u := by
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hu
  exact DFunLike.congr_fun h ⟨x,hx⟩

theorem protected_grade_converse (p : V →ₗ[F] W) (H : Submodule F V) (u : W)
    (h : ∀ a b : Module.Dual F W,
      (p.domRestrict H).dualMap a = (p.domRestrict H).dualMap b → a u = b u) :
    u ∈ H.map p := by
  by_contra hu
  have hsep : ∃ a : Module.Dual F W, (∀ v ∈ H.map p, a v = 0) ∧ a u ≠ 0 := by
    let Q := W ⧸ H.map p
    let q : W →ₗ[F] Q := (H.map p).mkQ
    have hq : q u ≠ 0 := by
      intro hz
      exact hu ((Submodule.Quotient.mk_eq_zero (H.map p)).mp hz)
    let l : F →ₗ[F] Q := LinearMap.toSpanSingleton F Q (q u)
    have hi : Function.Injective l := smul_left_injective F hq
    obtain ⟨a,ha⟩ := LinearMap.dualMap_surjective_of_injective hi (LinearMap.id : F →ₗ[F] F)
    refine ⟨a.comp q,?_,?_⟩
    · intro v hv
      have hqv : q v = 0 := (Submodule.Quotient.mk_eq_zero (H.map p)).mpr hv
      change a (q v) = 0
      rw [hqv,map_zero]
    · have he := DFunLike.congr_fun ha 1
      rw [LinearMap.dualMap_apply,LinearMap.id_apply] at he
      simp only [l,LinearMap.toSpanSingleton_apply,one_smul] at he
      change a (q u) ≠ 0
      rw [he]
      exact one_ne_zero
  obtain ⟨a,ha,hau⟩ := hsep
  apply hau
  simpa using h a 0 (by
    ext x
    exact ha _ (Submodule.mem_map.mpr ⟨x,x.property,rfl⟩))

theorem stable_sup (N : Module.End F V) {H L : Submodule F V}
    (hh : Stable N H) (hl : Stable N L) : Stable N (H ⊔ L) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hh _ ha, _, hl _ hb, rfl⟩

theorem stable_span_extension (N : Module.End F V) (H : Submodule F V)
    (hs : Stable N H) (v : V) (hv : N v ∈ H) :
    Stable N (H ⊔ F ∙ v) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_add, map_smul]
  exact (show H ≤ H ⊔ F ∙ v from le_sup_left) (H.add_mem (hs _ ha) (H.smul_mem r hv))

theorem faithful_extension_iff {I : Type*} (K : I → Submodule F V)
    (H : Submodule F V) (hf : Faithful K H) (v : V) (hv : v ∉ H) :
    Faithful K (H ⊔ F ∙ v) ↔ ∀ i, v ∉ H ⊔ K i := by
  constructor
  · intro h i hi
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hi
    have hbm : b ∈ H ⊔ F ∙ v := by
      have he : b = v - a := by rw [← hab]; abel
      rw [he]
      exact Submodule.sub_mem (H ⊔ F ∙ v)
        ((show F ∙ v ≤ H ⊔ F ∙ v from le_sup_right) (Submodule.subset_span (Set.mem_singleton v)))
        ((show H ≤ H ⊔ F ∙ v from le_sup_left) ha)
    have hbz := Submodule.disjoint_def.mp (h i) b hbm hb
    apply hv
    rw [← hab, hbz, add_zero]
    exact ha
  · intro hn i
    apply Submodule.disjoint_def.mpr
    intro z hz hk
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
    by_cases hr : r = 0
    · simp only [hr, zero_smul, add_zero] at hk ⊢
      exact Submodule.disjoint_def.mp (hf i) a ha hk
    · exfalso
      apply hn i
      have hrx : r • v ∈ H ⊔ K i := by
        have he : r • v = (a + r • v) - a := by abel
        rw [he]
        exact Submodule.sub_mem (H ⊔ K i)
          ((show K i ≤ H ⊔ K i from le_sup_right) hk)
          ((show H ≤ H ⊔ K i from le_sup_left) ha)
      have h := Submodule.smul_mem (H ⊔ K i) r⁻¹ hrx
      simpa [smul_smul, hr] using h

theorem span_extension_strict (H : Submodule F V) (v : V) (hv : v ∉ H) :
    H < H ⊔ F ∙ v := by
  apply lt_of_le_not_ge le_sup_left
  intro h
  exact hv (h ((show F ∙ v ≤ H ⊔ F ∙ v from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton v))))

theorem stable_inter (N : Module.End F V) {H L : Submodule F V}
    (hh : Stable N H) (hl : Stable N L) : Stable N (H ⊓ L) := by
  intro x hx
  exact ⟨hh _ hx.1,hl _ hx.2⟩

theorem iterate_finds_boundary (N : Module.End F V) (H L : Submodule F V)
    (hl : Stable N L) (x : V) (hx : x ∈ L) (hnot : x ∉ H)
    (n : ℕ) (hn : (N ^ n) x ∈ H) :
    ∃ v ∈ L, v ∉ H ∧ N v ∈ H := by
  induction n generalizing x with
  | zero => exact (hnot (by simpa [Module.End.one_apply] using hn)).elim
  | succ n ih =>
    by_cases h : N x ∈ H
    · exact ⟨x,hx,hnot,h⟩
    · apply ih (N x) (hl _ hx) h
      simpa [pow_succ, Module.End.mul_apply] using hn

theorem nilpotent_finds_socle (N : Module.End F V) (L : Submodule F V)
    (hl : Stable N L) (x : V) (hx : x ∈ L) (hnx : x ≠ 0)
    (n : ℕ) (hn : (N ^ n) x = 0) :
    ∃ v ∈ L, v ≠ 0 ∧ N v = 0 := by
  obtain ⟨v,hv,hnot,hNv⟩ := iterate_finds_boundary N ⊥ L hl x hx
    (by simpa using hnx) n (by simpa using hn)
  exact ⟨v,hv,by simpa using hnot,by simpa using hNv⟩

theorem nilpotent_faithful_iff_socle {I : Type*} (N : Module.End F V)
    (K : I → Submodule F V) (H : Submodule F V) (hs : Stable N H)
    (hk : ∀ i, Stable N (K i)) (n : ℕ) (hn : N ^ n = 0) :
    Faithful K H ↔ Faithful K (H ⊓ N.ker) := by
  constructor
  · exact faithful_down K inf_le_left
  · intro hf i
    apply Submodule.disjoint_def.mpr
    intro x hx hki
    by_contra hne
    have hnil : (N ^ n) x = 0 := by rw [hn]; rfl
    obtain ⟨v,hv,hvn,hNv⟩ := nilpotent_finds_socle N (H ⊓ K i)
      (stable_inter N hs (hk i)) x ⟨hx,hki⟩ hne n hnil
    exact hvn (Submodule.disjoint_def.mp (hf i) v ⟨hv.1,hNv⟩ hv.2)

def MaxFaithful {I : Type*} (N : Module.End F V) (K : I → Submodule F V)
    (H : Submodule F V) : Prop :=
  ∀ L, H ≤ L → Stable N L → Faithful K L → L = H

theorem nilpotent_maximal_iff_cover {I : Type*} (N : Module.End F V)
    (K : I → Submodule F V) (H : Submodule F V) (hs : Stable N H)
    (hf : Faithful K H) (n : ℕ) (hn : N ^ n = 0) :
    MaxFaithful N K H ↔
      ∀ v, N v ∈ H → v ∉ H → ∃ i, v ∈ H ⊔ K i := by
  classical
  constructor
  · intro hm v hv hnot
    by_contra hbad
    push_neg at hbad
    have he := hm (H ⊔ F ∙ v) le_sup_left
      (stable_span_extension N H hs v hv)
      ((faithful_extension_iff K H hf v hnot).mpr hbad)
    exact (ne_of_gt (span_extension_strict H v hnot)) he
  · intro hc L hle hl hfl
    apply le_antisymm _ hle
    intro x hx
    by_contra hnot
    have hnil : (N ^ n) x ∈ H := by rw [hn]; exact H.zero_mem
    obtain ⟨v,hv,hvn,hNv⟩ := iterate_finds_boundary N H L hl x hx hnot n hnil
    obtain ⟨i,hi⟩ := hc v hNv hvn
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hi
    have hbL : b ∈ L := by
      have h : b = v - a := by rw [← hab]; abel
      rw [h]; exact L.sub_mem hv (hle ha)
    have hz := Submodule.disjoint_def.mp (hfl i) b hbL hb
    apply hvn
    rw [hz,add_zero] at hab
    rwa [← hab]

def Flag (N : Module.End F V) (h : ℕ) : Submodule F V :=
  N.ker ⊓ (N ^ h).range

theorem flag_has_actual_lift (N : Module.End F V) (h : ℕ) (s : V) :
    s ∈ Flag N h ↔ ∃ x, (N ^ h) x = s ∧ (N ^ (h+1)) x = 0 := by
  constructor
  · rintro ⟨hs,⟨x,hx⟩⟩
    refine ⟨x,hx,?_⟩
    simpa [pow_succ', Module.End.mul_apply, hx] using hs
  · rintro ⟨x,hx,hn⟩
    refine ⟨?_,⟨x,hx⟩⟩
    simpa [pow_succ', Module.End.mul_apply,hx] using hn

theorem flag_descends (N : Module.End F V) (h : ℕ) :
    Flag N (h+1) ≤ Flag N h := by
  rintro s ⟨hs,⟨x,hx⟩⟩
  exact ⟨hs,⟨N x,by simpa [pow_succ,Module.End.mul_apply] using hx⟩⟩

theorem flag_zero (N : Module.End F V) : Flag N 0 = N.ker := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    exact ⟨hx,⟨x,by simp [Module.End.one_apply]⟩⟩

theorem flag_bound_nilpotent (N : Module.End F V) (n : ℕ) (h : N ^ n = 0) :
    Flag N n = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro x ⟨_,⟨y,hy⟩⟩
  simpa [h] using hy.symm

theorem faithful_flag_bound {I : Type*} [FiniteDimensional F V]
    (N : Module.End F V) (p : I → V →ₗ[F] W) (H : Submodule F V)
    (h : Faithful (fun i => (p i).ker) H) (k : ℕ) (i : I) :
    Module.finrank F ↥(H ⊓ Flag N k) ≤ Module.finrank F ↥((Flag N k).map (p i)) := by
  have hinj : Function.Injective ((p i).domRestrict (H ⊓ Flag N k)) :=
    (faithful_restrict_iff p _).mp (faithful_down _ inf_le_left h) i
  let f : ↥(H ⊓ Flag N k) →ₗ[F] ↥((Flag N k).map (p i)) :=
    ((p i).domRestrict _).codRestrict _ fun x =>
      Submodule.mem_map.mpr ⟨x,x.property.2,rfl⟩
  have hf : Function.Injective f := fun a b hab =>
    hinj (congrArg Subtype.val hab)
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem faithful_rank_bound {I : Type*} [FiniteDimensional F V]
    (p : I → V →ₗ[F] W) (H : Submodule F V)
    (h : Faithful (fun i => (p i).ker) H) (i : I) :
    Module.finrank F ↥H ≤ Module.finrank F ↥(LinearMap.range (p i)) := by
  let f : ↥H →ₗ[F] ↥(LinearMap.range (p i)) :=
    ((p i).domRestrict H).codRestrict _ fun x => ⟨x,rfl⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply (faithful_restrict_iff p H).mp h i
    exact congrArg (fun t : ↥(LinearMap.range (p i)) => t.val) hab
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem raw_anchor_extension {I : Type*} (K : I → Submodule F V) (A H : Submodule F V)
    (hle : A ≤ H) (ha : Faithful K A) :
    Faithful K H ↔ ∀ i, H ⊓ (A ⊔ K i) ≤ A := by
  constructor
  · intro hf i x hx
    obtain ⟨a,ham,b,hbm,hab⟩ := Submodule.mem_sup.mp hx.2
    have hbH : b ∈ H := by
      have hb : b = x - a := by rw [← hab]; abel
      rw [hb]; exact H.sub_mem hx.1 (hle ham)
    have hz := Submodule.disjoint_def.mp (hf i) b hbH hbm
    rw [hz,add_zero] at hab
    rwa [← hab]
  · intro h i
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    exact Submodule.disjoint_def.mp (ha i) x (h i ⟨hx,(show K i ≤ A ⊔ K i from le_sup_right) hk⟩) hk

end Native

section FiniteField
variable {F V I : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V] [Fintype V] [Fintype I]

theorem finite_cover_avoid (K : I → Submodule F V) (hK : ∀ i, K i ≠ ⊤)
    (hq : Fintype.card I ≤ Fintype.card F) (hm : 0 < Module.finrank F V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, v ∉ K i := by
  classical
  let q := Fintype.card F
  let m := Module.finrank F V
  let a := q ^ (m-1)
  have hq2 : 2 ≤ q := by
    exact Fintype.one_lt_card
  have ha : 0 < a := Nat.pow_pos (by omega)
  have hcardV : Fintype.card V = q*a := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V)]
    dsimp [a,q,m]
    have he : Module.finrank F V = (Module.finrank F V - 1) + 1 := by omega
    conv_lhs => rw [he,Nat.pow_succ]
    exact Nat.mul_comm _ _
  let E : I → Finset V := fun i => (Finset.univ.filter (fun x => x ∈ K i)).erase 0
  have hEi : ∀ i, (E i).card ≤ a-1 := by
    intro i
    have hk : Module.finrank F ↥(K i) < m := by
      have ht : K i < ⊤ := lt_top_iff_ne_top.mpr (hK i)
      have hlt := Submodule.finrank_lt_finrank_of_lt ht
      simpa [m] using hlt
    letI : Fintype ↥(K i) := Fintype.ofFinite _
    have hc : (Finset.univ.filter (fun x => x ∈ K i)).card =
        q ^ Module.finrank F ↥(K i) := by
      rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := F)]
    dsimp [E]
    rw [Finset.card_erase_of_mem (by simp),hc]
    have hpow : q ^ Module.finrank F ↥(K i) ≤ a :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_contra h
  push_neg at h
  have hle : Finset.univ.erase (0 : V) ⊆ Finset.univ.biUnion E := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    obtain ⟨i,hi⟩ := h v hv0
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [E,hi,hv0]⟩
  have hcnt : (Finset.univ.erase (0 : V)).card ≤ Fintype.card I * (a-1) := calc
    _ ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hle
    _ ≤ ∑ i ∈ Finset.univ, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ (Finset.univ : Finset I), (a-1) := Finset.sum_le_sum fun i _ => hEi i
    _ = _ := by simp
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hcardV] at hcnt
  have hmul : Fintype.card I * (a-1) ≤ q*(a-1) := Nat.mul_le_mul_right _ hq
  have hsub : (a-1)+1=a := by omega
  have hqmul : q*(a-1)+q=q*a := by
    conv_rhs => rw [← hsub,Nat.mul_add,Nat.mul_one]
  omega

theorem finite_good_span (K : I → Submodule F V) (hK : ∀ i, K i ≠ ⊤)
    (hq : Fintype.card I + 1 ≤ Fintype.card F) :
    Submodule.span F {v : V | ∀ i, v ∉ K i} = ⊤ := by
  classical
  by_contra h
  let S : Submodule F V := Submodule.span F {v : V | ∀ i, v ∉ K i}
  have hS : S ≠ ⊤ := h
  have hm : 0 < Module.finrank F V := by
    by_contra hzero
    have hs := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hS)
    simp at hs
    omega
  let L : Option I → Submodule F V := fun i => match i with
    | none => S
    | some j => K j
  have hL : ∀ i, L i ≠ ⊤ := by
    intro i
    cases i with
    | none => exact hS
    | some j => exact hK j
  have hq' : Fintype.card (Option I) ≤ Fintype.card F := by simpa using hq
  obtain ⟨v,_,hv⟩ := finite_cover_avoid L hL hq' hm
  exact hv none (Submodule.subset_span (show ∀ i, v ∉ K i from fun i => hv (some i)))

end FiniteField

section Growth
variable {F V W I : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W] [FiniteDimensional F V] [Fintype V]
variable [Fintype I] [Nonempty I]

theorem proper_span_extension_rank (H : Submodule F V) (v : V)
    (hv : v ∉ H) : Module.finrank F ↥(H ⊔ F ∙ v) = Module.finrank F ↥H + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h.symm ▸ H.zero_mem)
  have hi : H ⊓ F ∙ v = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx.2
    by_cases haz : a = 0
    · simpa [haz] using ha.symm
    · exfalso
      apply hv
      have hx' : a • v ∈ H := ha ▸ hx.1
      simpa [smul_smul,haz] using H.smul_mem a⁻¹ hx'
  have he := Submodule.finrank_sup_add_finrank_inf_eq H (F ∙ v)
  rw [hi,finrank_span_singleton hv0] at he
  simpa using he

theorem map_kernel_sup (p : V →ₗ[F] W) (H : Submodule F V) :
    (H ⊔ p.ker).map p = H.map p := by
  apply le_antisymm
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have hz : p b = 0 := hb
    rw [map_add,hz,add_zero]
    exact Submodule.mem_map.mpr ⟨a,ha,rfl⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hw
    exact Submodule.mem_map.mpr ⟨x,(show H ≤ H ⊔ p.ker from le_sup_left) hx,rfl⟩

theorem restricted_rank_growth (p : I → V →ₗ[F] W) (H L : Submodule F V)
    (hf : Faithful (fun i => (p i).ker) H)
    (hi : Fintype.card I ≤ Fintype.card F)
    (hr : ∀ i, Module.finrank F ↥H < Module.finrank F ↥(L.map (p i))) :
    ∃ v ∈ L, v ∉ H ∧ Faithful (fun i => (p i).ker) (H ⊔ F ∙ v) := by
  classical
  let K : I → Submodule F ↥L := fun i => (H ⊔ (p i).ker).comap L.subtype
  have hK : ∀ i, K i ≠ ⊤ := by
    intro i h
    have hle : L ≤ H ⊔ (p i).ker := by
      intro x hx
      have hmem : (⟨x,hx⟩ : L) ∈ K i := by rw [h]; exact Submodule.mem_top
      exact hmem
    have hmap : L.map (p i) ≤ H.map (p i) := by
      rw [← map_kernel_sup (p i) H]
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨y,hle hy,rfl⟩
    have h1 := Submodule.finrank_mono hmap
    have h2 := Submodule.finrank_map_le (p i) H
    have h3 := hr i
    omega
  letI : Fintype ↥L := Fintype.ofFinite _
  have hm : 0 < Module.finrank F ↥L := by
    let i : I := Classical.choice inferInstance
    have h1 := hr i
    have h2 := Submodule.finrank_map_le (p i) L
    omega
  obtain ⟨v,_,hv⟩ := finite_cover_avoid K hK hi hm
  have hnot : (v : V) ∉ H := by
    intro h
    let i : I := Classical.choice inferInstance
    exact hv i ((show H ≤ H ⊔ (p i).ker from le_sup_left) h)
  exact ⟨v,v.property,hnot,(faithful_extension_iff _ H hf _ hnot).mpr fun i => hv i⟩

theorem restricted_greedy_rank (p : I → V →ₗ[F] W) (L H : Submodule F V)
    (hh : H ≤ L) (hf : Faithful (fun i => (p i).ker) H)
    (hi : Fintype.card I ≤ Fintype.card F) (r : ℕ)
    (hr : ∀ i, Module.finrank F ↥H + r ≤ Module.finrank F ↥(L.map (p i))) :
    ∃ S : Submodule F V, H ≤ S ∧ S ≤ L ∧
      Faithful (fun i => (p i).ker) S ∧ Module.finrank F ↥S = Module.finrank F ↥H + r := by
  induction r generalizing H with
  | zero => exact ⟨H,le_rfl,hh,hf,by simp⟩
  | succ r ih =>
    have hgt : ∀ i, Module.finrank F ↥H < Module.finrank F ↥(L.map (p i)) := by
      intro i
      have h := hr i
      omega
    obtain ⟨v,hv,hnot,hf'⟩ := restricted_rank_growth p H L hf hi hgt
    let H' := H ⊔ F ∙ v
    have hhle : H' ≤ L := sup_le hh (Submodule.span_le.mpr (by simpa using hv))
    have hr' : Module.finrank F ↥H' = Module.finrank F ↥H + 1 :=
      proper_span_extension_rank H v hnot
    obtain ⟨S,hS,hSL,hfS,hSr⟩ := ih H' hhle hf' (fun i => by rw [hr']; have h := hr i; omega)
    refine ⟨S,le_sup_left.trans hS,hSL,hfS,?_⟩
    omega

theorem finite_cover_sharp_binary :
    ∀ x : ZMod 2 × ZMod 2, x.1 = 0 ∨ x.2 = 0 ∨ x.1 + x.2 = 0 := by
  decide

end Growth

section Principal
variable {F V I : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V] [Fintype V] [Fintype I]

def GreatestFaithful (N : Module.End F V) (K : I → Submodule F V) : Prop :=
  ∃ H, Stable N H ∧ Faithful K H ∧
    ∀ L, Stable N L → Faithful K L → L ≤ H

theorem nilpotent_no_nonzero_if_socle_blocked (N : Module.End F V)
    (K : I → Submodule F V) (_hK : ∀ i, Stable N (K i))
    (n : ℕ) (hn : N ^ n = 0) (i : I) (hi : N.ker ≤ K i)
    (H : Submodule F V) (hs : Stable N H) (hf : Faithful K H) :
    H = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  by_contra hne
  have hnil : (N^n) x = 0 := by rw [hn]; rfl
  obtain ⟨v,hv,hvz,hNv⟩ := nilpotent_finds_socle N H hs x hx hne n hnil
  exact hvz (Submodule.disjoint_def.mp (hf i) v hv (hi hNv))

theorem singleton_faithful (K : I → Submodule F V) (v : V)
    (hv : ∀ i, v ∉ K i) :
    Faithful K (F ∙ v) := by
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hx hk
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases h : a = 0
  · simp [h]
  · exfalso
    apply hv i
    simpa [smul_smul,h] using (K i).smul_mem a⁻¹ hk

theorem socle_good_singleton_stable (N : Module.End F V) (v : V) (hv : N v = 0) :
    Stable N (F ∙ v) := by
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [map_smul,hv]

theorem nilpotent_principal_large_field (N : Module.End F V)
    (K : I → Submodule F V) (hK : ∀ i, Stable N (K i))
    (n : ℕ) (hn : N ^ n = 0)
    (hq : Fintype.card I + 1 ≤ Fintype.card F) :
    GreatestFaithful N K ↔ (∃ i, N.ker ≤ K i) ∨ (∀ i, K i = ⊥) := by
  classical
  constructor
  · rintro ⟨H,hs,hf,hg⟩
    by_cases hp : ∃ i, N.ker ≤ K i
    · exact Or.inl hp
    · right
      push_neg at hp
      let L : I → Submodule F ↥N.ker := fun i => (K i).comap N.ker.subtype
      have hL : ∀ i, L i ≠ ⊤ := by
        intro i he
        apply hp i
        intro v hv
        have hmem : (⟨v,hv⟩ : N.ker) ∈ L i := by rw [he]; exact Submodule.mem_top
        exact hmem
      letI : Fintype ↥N.ker := Fintype.ofFinite _
      have hspan := finite_good_span L hL hq
      have hsub : N.ker ≤ H := by
        intro v hv
        have he : (⟨v,hv⟩ : N.ker) ∈ H.comap N.ker.subtype := by
          have hle :
              Submodule.span F {x : ↥N.ker | ∀ i, x ∉ L i} ≤ H.comap N.ker.subtype := by
            apply Submodule.span_le.mpr
            intro x hx
            have hfaith : Faithful K (F ∙ (x : V)) := singleton_faithful K x (fun i => hx i)
            have hst : Stable N (F ∙ (x : V)) :=
              socle_good_singleton_stable N x x.property
            have hmem : (x : V) ∈ H := hg _ hst hfaith
                (Submodule.subset_span (Set.mem_singleton _))
            exact hmem
          rw [hspan] at hle
          exact hle Submodule.mem_top
        exact he
      intro i
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      by_contra hne
      have hnil : (N^n) x = 0 := by rw [hn]; rfl
      obtain ⟨v,hv,hvz,hNv⟩ := nilpotent_finds_socle N (K i) (hK i) x hx hne n hnil
      exact hvz (Submodule.disjoint_def.mp (hf i) v (hsub hNv) hv)
  · rintro (⟨i,hi⟩ | hp)
    · refine ⟨⊥,?_,?_,?_⟩
      · intro x hx
        simp at hx
        simp [hx]
      · intro j
        exact Submodule.disjoint_def.mpr (fun x h _ => by simpa using h)
      · intro L hs hf
        exact le_of_eq (nilpotent_no_nonzero_if_socle_blocked N K hK n hn i hi L hs hf)
    · refine ⟨⊤,fun _ _ => Submodule.mem_top,?_,fun _ _ _ => le_top⟩
      intro i
      rw [hp i]
      exact Submodule.disjoint_def.mpr (fun x _ h => by simpa using h)

end Principal

section Symmetry
variable {I : Type*} {X : I → Type*}
theorem independent_symmetry_fixes_coordinates (H : Set ((i : I) → X i))
    (hfaith : ∀ j, Set.InjOn (fun x : (i : I) → X i => x j) H)
    (i j : I) (_hij : i ≠ j) (g : X i → X i)
    (hst : ∀ (x : (i : I) → X i), x ∈ H →
      ∃ y ∈ H, y i = g (x i) ∧ y j = x j)
    (x : (i : I) → X i) (hx : x ∈ H) :
    g (x i) = x i := by
  obtain ⟨y,hy,hi,hj⟩ := hst x hx
  have he := hfaith j hy hx hj
  simpa [he] using hi.symm

end Symmetry

section ExactProfile
variable {I G : Type*} {X : I → Type*}
variable (e : (i : I) → X i → G)

def Match (x : (i : I) → X i) : Prop :=
  ∀ i j, e i (x i) = e j (x j)

def Retains : Prop :=
  ∀ i (x : X i), ∃ t : (i : I) → X i, t i = x ∧ Match e t

def UniformImages : Prop :=
  ∀ i j, Set.range (e i) = Set.range (e j)

theorem exact_retention_iff_uniform_images :
    Retains e ↔ UniformImages e := by
  classical
  constructor
  · intro h i j
    apply Set.Subset.antisymm <;> rintro _ ⟨x,rfl⟩
    · obtain ⟨t,ht,hm⟩ := h i x
      exact ⟨t j,by rw [hm j i,ht]⟩
    · obtain ⟨t,ht,hm⟩ := h j x
      exact ⟨t i,by rw [hm i j,ht]⟩
  · intro h i x
    choose g hg using fun j =>
      (show e i x ∈ Set.range (e j) by rw [← h i j]; exact ⟨x,rfl⟩)
    let t : (j : I) → X j := fun j =>
      if hji : j = i then hji.symm ▸ x else g j
    have ht : ∀ j, e j (t j) = e i x := by
      intro j
      by_cases hj : j = i
      · subst j; simp [t]
      · simp [t,hj,hg j]
    exact ⟨t,by simp [t],fun j k => (ht j).trans (ht k).symm⟩

theorem exact_joint_tuple_preserves_original (x : (i : I) → X i) :
    (∃ t : (i : I) → X i, Match e t ∧ ∀ i, t i = x i) ↔ Match e x := by
  constructor
  · rintro ⟨t,ht,he⟩
    have : t = x := funext he
    simpa [this] using ht
  · intro h
    exact ⟨x,h,fun _ => rfl⟩

theorem image_mismatch_witness (i j : I) (x : X i)
    (h : e i x ∉ Set.range (e j)) :
    ¬∃ t : (i : I) → X i, t i = x ∧ Match e t := by
  rintro ⟨t,ht,hm⟩
  exact h ⟨t j,by rw [hm j i,ht]⟩

end ExactProfile

end CommonObservableRecognition
