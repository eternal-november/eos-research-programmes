import Mathlib

open Set Classical
namespace CommonDoctrineSecondIntegration

section LiftFlags
variable {F E R : Type*} [Field F]
  [AddCommGroup E] [Module F E] [AddCommGroup R] [Module F R]

def heightFlag (q : E →ₗ[F] R) (N : E →ₗ[F] E) (n : ℕ) : Submodule F R :=
  (LinearMap.ker (N ^ (n+1))).map (q.comp (N ^ n))

theorem mem_heightFlag (q : E →ₗ[F] R) (N : E →ₗ[F] E) (n : ℕ) (s : R) :
    s ∈ heightFlag q N n ↔ ∃ x, (N ^ (n+1)) x = 0 ∧ q ((N ^ n) x) = s := by
  rfl

theorem heightFlag_succ_le (q : E →ₗ[F] R) (N : E →ₗ[F] E) (n : ℕ) :
    heightFlag q N (n+1) ≤ heightFlag q N n := by
  intro s hs
  obtain ⟨x,hx,hq⟩ := (mem_heightFlag q N (n+1) s).mp hs
  refine (mem_heightFlag q N n s).mpr ⟨N x,?_,?_⟩
  · simpa only [pow_succ, Module.End.mul_apply] using hx
  · simpa only [pow_succ, Module.End.mul_apply] using hq

theorem heightFlag_antitone (q : E →ₗ[F] R) (N : E →ₗ[F] E) :
    Antitone (heightFlag q N) := antitone_nat_of_succ_le (heightFlag_succ_le q N)

theorem pow_intertwine (q : E →ₗ[F] R) (N : E →ₗ[F] E) (M : R →ₗ[F] R)
    (h : ∀ x, q (N x) = M (q x)) (n : ℕ) (x : E) :
    q ((N ^ n) x) = (M ^ n) (q x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    rw [ih, h]

theorem projected_flag_le (q : E →ₗ[F] R) (N : E →ₗ[F] E) (M : R →ₗ[F] R)
    (h : ∀ x, q (N x) = M (q x)) (n : ℕ) :
    heightFlag q N n ≤ heightFlag LinearMap.id M n := by
  intro s hs
  obtain ⟨x,hx,hq⟩ := (mem_heightFlag q N n s).mp hs
  refine (mem_heightFlag LinearMap.id M n s).mpr ⟨q x,?_,?_⟩
  · rw [← pow_intertwine q N M h, hx, map_zero]
  · rw [LinearMap.id_apply, ← pow_intertwine q N M h, hq]

theorem torsion_lift_flag_eq (q : E →ₗ[F] R) (N : E →ₗ[F] E) (M : R →ₗ[F] R)
    (h : ∀ x, q (N x) = M (q x)) (n : ℕ)
    (hl : ∀ y, (M ^ (n+1)) y = 0 → ∃ x, (N ^ (n+1)) x = 0 ∧ q x = y) :
    heightFlag q N n = heightFlag LinearMap.id M n := by
  apply le_antisymm (projected_flag_le q N M h n)
  intro s hs
  obtain ⟨y,hy,hs⟩ := (mem_heightFlag LinearMap.id M n s).mp hs
  obtain ⟨x,hx,hq⟩ := hl y hy
  refine (mem_heightFlag q N n s).mpr ⟨x,hx,?_⟩
  rw [pow_intertwine q N M h, hq]
  exact hs

theorem lifted_bottom_exact (q : E →ₗ[F] R) (N : E →ₗ[F] E) (M : R →ₗ[F] R)
    (h : ∀ x, q (N x) = M (q x)) {n : ℕ} {s : R}
    (hs : s ∈ heightFlag q N n) (hne : s ≠ 0) :
    ∃ x, (N ^ (n+1)) x = 0 ∧ (N ^ n) x ≠ 0 ∧
      (M ^ (n+1)) (q x) = 0 ∧ (M ^ n) (q x) = s := by
  obtain ⟨x,hx,hq⟩ := (mem_heightFlag q N n s).mp hs
  refine ⟨x,hx,?_,?_,?_⟩
  · intro he
    apply hne
    rw [← hq,he,map_zero]
  · rw [← pow_intertwine q N M h,hx,map_zero]
  · rw [← pow_intertwine q N M h,hq]

def nilStep : (F × F) →ₗ[F] (F × F) :=
  (LinearMap.inl F F F).comp (LinearMap.snd F F F)

theorem nilStep_apply (x : F × F) :
    nilStep x = (x.2, (0 : F)) := rfl

theorem nilStep_projected_intertwine (x : F × F) :
    LinearMap.snd F F F (nilStep x) = (0 : F →ₗ[F] F) (LinearMap.snd F F F x) := rfl

theorem nilStep_height0 :
    heightFlag (LinearMap.snd F F F) (nilStep : F × F →ₗ[F] F × F) 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro s hs
  obtain ⟨x,hx,hq⟩ := (mem_heightFlag (LinearMap.snd F F F) nilStep 0 s).mp hs
  have hzero : x.2 = 0 := by
    have he : nilStep x = (0 : F × F) := by simpa using hx
    exact congrArg Prod.fst he
  have hqs : x.2 = s := by simpa using hq
  exact (Submodule.mem_bot F).mpr (hqs.symm.trans hzero)

theorem zero_end_height0 :
    heightFlag (LinearMap.id : F →ₗ[F] F) (0 : F →ₗ[F] F) 0 = ⊤ := by
  apply le_antisymm le_top _
  intro s _
  apply (mem_heightFlag LinearMap.id 0 0 s).mpr
  exact ⟨s,by simp,by simp⟩

end LiftFlags

section Sections
variable {B E R : Type*} [Ring B]
  [AddCommGroup E] [Module B E] [AddCommGroup R] [Module B R]

def IsSection (q : E →ₗ[B] R) (H : Submodule B R) (s : H →ₗ[B] E) : Prop :=
  ∀ x, q (s x) = (x : R)

theorem section_injective (q : E →ₗ[B] R) (H : Submodule B R) (s : H →ₗ[B] E)
    (hs : IsSection q H s) : Function.Injective s := by
  intro x y h
  apply Subtype.ext
  rw [← hs x,← hs y,h]

theorem section_range_map (q : E →ₗ[B] R) (H : Submodule B R) (s : H →ₗ[B] E)
    (hs : IsSection q H s) : (LinearMap.range s).map q = H := by
  ext y
  constructor
  · rintro ⟨u,⟨x,rfl⟩,rfl⟩
    rw [hs x]
    exact x.property
  · intro hy
    exact ⟨s ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,hs ⟨y,hy⟩⟩

theorem section_range_injective (q : E →ₗ[B] R) (H : Submodule B R) (s : H →ₗ[B] E)
    (hs : IsSection q H s) : Set.InjOn q (LinearMap.range s) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  have hxy : x = y := Subtype.ext ((hs x).symm.trans (he.trans (hs y)))
  rw [hxy]

theorem range_section_from_inj (q : E →ₗ[B] R) (L : Submodule B E)
    (hi : Set.InjOn q L) :
    ∃ s : (L.map q) →ₗ[B] E, IsSection q (L.map q) s ∧ LinearMap.range s = L := by
  let u : L →ₗ[B] L.map q := (q.domRestrict L).codRestrict (L.map q) (by
    intro x
    exact ⟨x,x.property,rfl⟩)
  have hu : Function.Bijective u := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hi x.property y.property (congrArg Subtype.val h)
    · rintro ⟨r,x,hx,hr⟩
      exact ⟨⟨x,hx⟩,Subtype.ext hr⟩
  let eu := LinearEquiv.ofBijective u hu
  let s : L.map q →ₗ[B] E := L.subtype.comp eu.symm.toLinearMap
  have hs : IsSection q (L.map q) s := by
    intro x
    exact congrArg Subtype.val (eu.apply_symm_apply x)
  refine ⟨s,hs,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (eu.symm y).property
  · intro hx
    refine ⟨eu ⟨x,hx⟩,?_⟩
    change ↑(eu.symm (eu ⟨x,hx⟩)) = x
    rw [eu.symm_apply_apply]

theorem section_iff_actual_submodule (q : E →ₗ[B] R) (H : Submodule B R) :
    (∃ s : H →ₗ[B] E, IsSection q H s) ↔
      ∃ L : Submodule B E, L.map q = H ∧ Set.InjOn q L := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨LinearMap.range s,section_range_map q H s hs,section_range_injective q H s hs⟩
  · rintro ⟨L,rfl,hL⟩
    obtain ⟨s,hs,_⟩ := range_section_from_inj q L hL
    exact ⟨s,hs⟩

variable {I U : Type*} [AddCommGroup U] [Module B U]

theorem faithful_section_range (q : E →ₗ[B] R) (H : Submodule B R) (s : H →ₗ[B] E)
    (hs : IsSection q H s) (v : I → R →ₗ[B] U)
    (hv : ∀ i, Set.InjOn (v i) H) :
    ∀ i, Set.InjOn ((v i).comp q) (LinearMap.range s) := by
  intro i a ha b hb he
  apply section_range_injective q H s hs ha hb
  apply hv i
  · rw [← section_range_map q H s hs]
    exact ⟨a,ha,rfl⟩
  · rw [← section_range_map q H s hs]
    exact ⟨b,hb,rfl⟩
  · exact he


theorem section_range_le_iff (q : E →ₗ[B] R) (H H' : Submodule B R)
    (s : H →ₗ[B] E) (s' : H' →ₗ[B] E)
    (hs : IsSection q H s) (hs' : IsSection q H' s') :
    LinearMap.range s ≤ LinearMap.range s' ↔
      ∀ x : H, ∃ y : H', (y : R) = (x : R) ∧ s' y = s x := by
  constructor
  · intro h x
    obtain ⟨y,he⟩ := h (show s x ∈ LinearMap.range s from ⟨x,rfl⟩)
    exact ⟨y,(hs' y).symm.trans ((congrArg q he).trans (hs x)),he⟩
  · intro h a ha
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,_,he⟩ := h x
    exact ⟨y,he⟩

theorem section_range_determines (q : E →ₗ[B] R) (H : Submodule B R)
    (s s' : H →ₗ[B] E) (hs : IsSection q H s) (hs' : IsSection q H s')
    (hr : LinearMap.range s = LinearMap.range s') : s = s' := by
  ext x
  obtain ⟨y,hy,he⟩ := (section_range_le_iff q H H s s' hs hs').mp hr.le x
  have hyx : y = x := Subtype.ext hy
  simpa [hyx] using he.symm

theorem faithful_composites_imply_unique_projection [Nonempty I]
    (q : E →ₗ[B] R) (L : Submodule B E) (v : I → R →ₗ[B] U)
    (hv : ∀ i, Set.InjOn ((v i).comp q) L) : Set.InjOn q L := by
  intro a ha b hb h
  let i : I := Classical.choice inferInstance
  exact hv i ha hb (congrArg (v i) h)

theorem faithful_composites_imply_faithful_image
    (q : E →ₗ[B] R) (L : Submodule B E) (v : I → R →ₗ[B] U)
    (hv : ∀ i, Set.InjOn ((v i).comp q) L) :
    ∀ i, Set.InjOn (v i) (L.map q) := by
  intro i a ha b hb he
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact congrArg q (hv i hx hy he)

end Sections

section FiniteSupport
variable {S : Type*} [Preorder S] {A : S → Type*}

abbrev Tables (A : S → Type*) := (s : S) → Set (A s)
abbrev Restriction (A : S → Type*) := ∀ {s t : S}, s ≤ t → A t → A s

def trim (r : Restriction A) (T : Tables A) : Tables A :=
  fun s => {a | a ∈ T s ∧ (∀ d (h : d ≤ s), r h a ∈ T d) ∧
    ∀ t (h : s ≤ t), ∃ b ∈ T t, r h b = a }

def Supported (r : Restriction A) (T : Tables A) : Prop :=
  ∀ s (a : A s), a ∈ T s →
    (∀ d (h : d ≤ s), r h a ∈ T d) ∧
    ∀ t (h : s ≤ t), ∃ b ∈ T t, r h b = a

theorem trim_le (r : Restriction A) (T : Tables A) : trim r T ≤ T := by
  intro s a ha
  exact ha.1

theorem trim_monotone (r : Restriction A) : Monotone (trim r) := by
  intro T U h s a ha
  exact ⟨h s ha.1,fun d hd => h d (ha.2.1 d hd),fun t ht => by
    obtain ⟨b,hb,he⟩ := ha.2.2 t ht
    exact ⟨b,h t hb,he⟩⟩

theorem trim_eq_iff (r : Restriction A) (T : Tables A) :
    trim r T = T ↔ Supported r T := by
  constructor
  · intro h s a ha
    have hh : a ∈ trim r T s := by rw [h]; exact ha
    exact hh.2
  · intro h
    apply le_antisymm (trim_le r T)
    intro s a ha
    exact ⟨ha,h s a ha⟩

def stage (r : Restriction A) (T : Tables A) : ℕ → Tables A
  | 0 => T
  | n+1 => trim r (stage r T n)

theorem stage_succ (r : Restriction A) (T : Tables A) (n : ℕ) :
    stage r T (n+1) = trim r (stage r T n) := rfl

theorem stage_antitone (r : Restriction A) (T : Tables A) :
    Antitone (stage r T) :=
  antitone_nat_of_succ_le (fun n => trim_le r (stage r T n))

def omegaTable (r : Restriction A) (T : Tables A) : Tables A :=
  fun s => {a | ∀ n, a ∈ stage r T n s}

theorem omega_le_stage (r : Restriction A) (T : Tables A) (n : ℕ) :
    omegaTable r T ≤ stage r T n := by
  intro s a ha
  exact ha n

theorem supported_le_stage (r : Restriction A) (T U : Tables A)
    (hu : Supported r U) (hUT : U ≤ T) (n : ℕ) :
    U ≤ stage r T n := by
  induction n with
  | zero => exact hUT
  | succ n ih =>
    rw [stage_succ]
    calc
      U = trim r U := ((trim_eq_iff r U).mpr hu).symm
      _ ≤ trim r (stage r T n) := trim_monotone r ih

theorem supported_le_omega (r : Restriction A) (T U : Tables A)
    (hu : Supported r U) (hUT : U ≤ T) :
    U ≤ omegaTable r T := by
  intro s a ha n
  exact supported_le_stage r T U hu hUT n s ha

theorem omega_restrict (r : Restriction A) (T : Tables A)
    {s d : S} (h : d ≤ s) {a : A s} (ha : a ∈ omegaTable r T s) :
    r h a ∈ omegaTable r T d := by
  intro n
  exact (ha (n+1)).2.1 d h

theorem finite_uniform_disappearance {B : Type*} [Fintype B] (T : ℕ → Set B)
    (hT : Antitone T) (P : B → Prop)
    (h : ∀ b, P b → ∃ n, b ∉ T n) :
    ∃ n, ∀ b, P b → b ∉ T n := by
  classical
  have he : ∀ b, ∃ n, P b → b ∉ T n := by
    intro b
    by_cases hp : P b
    · obtain ⟨n,hn⟩ := h b hp
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun hb => (hp hb).elim⟩
  choose f hf using he
  refine ⟨Finset.univ.sup f,?_⟩
  intro b hp hb
  apply hf b hp
  exact hT (Finset.le_sup (f := f) (Finset.mem_univ b)) hb

theorem omega_extend (r : Restriction A) (T : Tables A)
    {s t : S} (h : s ≤ t) [Fintype (A t)] {a : A s}
    (ha : a ∈ omegaTable r T s) :
    ∃ b ∈ omegaTable r T t, r h b = a := by
  classical
  by_contra! hn
  have he : ∀ b, r h b = a → ∃ n, b ∉ stage r T n t := by
    intro b hb
    have hh := hn b
    change (∀ n, b ∈ stage r T n t) → r h b ≠ a at hh
    by_contra! hh'
    exact hh hh' hb
  obtain ⟨n,hn⟩ := finite_uniform_disappearance
    (fun n => stage r T n t) (fun _ _ h => stage_antitone r T h t)
    (fun b => r h b = a) he
  obtain ⟨b,hb,he⟩ := (ha (n+1)).2.2 t h
  exact hn b he hb

theorem omega_supported (r : Restriction A) (T : Tables A) [∀ s, Fintype (A s)] :
    Supported r (omegaTable r T) := by
  intro s a ha
  exact ⟨fun d h => omega_restrict r T h ha,fun t h => omega_extend r T h ha⟩

theorem omega_fixed (r : Restriction A) (T : Tables A) [∀ s, Fintype (A s)] :
    trim r (omegaTable r T) = omegaTable r T :=
  (trim_eq_iff r _).mpr (omega_supported r T)

theorem omega_greatest (r : Restriction A) (T : Tables A) [∀ s, Fintype (A s)] :
    Supported r (omegaTable r T) ∧ omegaTable r T ≤ T ∧
      ∀ U, Supported r U → U ≤ T → U ≤ omegaTable r T := by
  exact ⟨omega_supported r T,omega_le_stage r T 0,fun U hU hUT => supported_le_omega r T U hU hUT⟩

inductive Bad (r : Restriction A) (T : Tables A) : (s : S) → A s → Prop
  | initial {s : S} {a : A s} : a ∉ T s → Bad r T s a
  | restrict {s d : S} {a : A s} (h : d ≤ s) : Bad r T d (r h a) → Bad r T s a
  | unsupported {s t : S} {a : A s} (h : s ≤ t) :
      (∀ b : A t, r h b = a → Bad r T t b) → Bad r T s a

theorem bad_sound (r : Restriction A) (T U : Tables A)
    (hu : Supported r U) (hut : U ≤ T) {s : S} {a : A s}
    (ha : Bad r T s a) : a ∉ U s := by
  induction ha with
  | initial h => exact fun hh => h (hut _ hh)
  | restrict h _ ih => exact fun hh => ih ((hu _ _ hh).1 _ h)
  | unsupported h _ ih =>
    intro hh
    obtain ⟨b,hb,he⟩ := (hu _ _ hh).2 _ h
    exact ih b he hb

theorem bad_complete_stage (r : Restriction A) (T : Tables A) (n : ℕ)
    {s : S} {a : A s} (h : ¬Bad r T s a) : a ∈ stage r T n s := by
  induction n generalizing s with
  | zero =>
    by_contra hh
    exact h (Bad.initial hh)
  | succ n ih =>
    refine ⟨ih h,?_,?_⟩
    · intro d hd
      apply ih
      intro hb
      exact h (Bad.restrict hd hb)
    · intro t ht
      classical
      have he : ∃ b, r ht b = a ∧ ¬Bad r T t b := by
        by_contra! hh
        exact h (Bad.unsupported ht hh)
      obtain ⟨b,hb,hnb⟩ := he
      exact ⟨b,ih hnb,hb⟩

theorem bad_iff_not_surviving (r : Restriction A) (T : Tables A) [∀ s, Fintype (A s)]
    {s : S} {a : A s} : Bad r T s a ↔ a ∉ omegaTable r T s := by
  constructor
  · apply bad_sound r T (omegaTable r T) (omega_supported r T) (omega_le_stage r T 0)
  · intro h
    by_contra hh
    apply h
    exact fun n => bad_complete_stage r T n hh

theorem bad_has_finite_stage (r : Restriction A) (T : Tables A) [∀ s, Fintype (A s)]
    {s : S} {a : A s} : Bad r T s a ↔ ∃ n, a ∉ stage r T n s := by
  rw [bad_iff_not_surviving]
  simp [omegaTable]


section Charts
variable {C W : Type*} [∀ s, Fintype (A s)]

theorem exact_chart_lift_iff
    (r : Restriction A) (T : C → Tables A) (Q : Set C)
    (D : C → Finset S) (x : (c : C) → (s : S) → A s)
    (K : C → Set W) (Anchor : C → W → Prop)
    (hl : ∀ c ∈ Q, (∃ w ∈ K c, Anchor c w) ↔
       ∀ s ∈ D c, x c s ∈ omegaTable r (T c) s) :
    (∃ c ∈ Q, ∃ w ∈ K c, Anchor c w) ↔
      ∃ c ∈ Q, ∀ s ∈ D c, ¬Bad r (T c) s (x c s) := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun s hs hb => (bad_iff_not_surviving r (T c)).mp hb ((hl c hc).mp h s hs)⟩
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,(hl c hc).mpr ?_⟩
    intro s hs
    by_contra hn
    exact h s hs ((bad_iff_not_surviving r (T c)).mpr hn)

theorem exact_chart_exclusion_iff
    (r : Restriction A) (T : C → Tables A) (Q : Set C)
    (D : C → Finset S) (x : (c : C) → (s : S) → A s)
    (K : C → Set W) (Anchor : C → W → Prop)
    (hl : ∀ c ∈ Q, (∃ w ∈ K c, Anchor c w) ↔
       ∀ s ∈ D c, x c s ∈ omegaTable r (T c) s) :
    (¬∃ c ∈ Q, ∃ w ∈ K c, Anchor c w) ↔
       ∀ c ∈ Q, ∃ s ∈ D c, Bad r (T c) s (x c s) := by
  rw [exact_chart_lift_iff r T Q D x K Anchor hl]
  push_neg
  rfl

end Charts
end FiniteSupport

section PenaltyFiber
variable {Y X : Type*}

def Opt (K : Set (Y × X)) (f : Y × X → ℝ) : Set (Y × X) :=
  {a | a ∈ K ∧ ∀ b ∈ K, f a ≤ f b}

theorem penalty_minimum_fiber (KY : Set Y) (y₀ : Y) (C : Set X) (base : Y → ℝ)
    (pen : Y × X → ℝ) (hn : C.Nonempty) (hy : y₀ ∈ KY)
    (hb : ∀ y ∈ KY, y ≠ y₀ → base y₀ < base y)
    (hp : ∀ yx, 0 ≤ pen yx)
    (hz : ∀ x, pen (y₀,x) = 0 ↔ x ∈ C) :
    Opt (KY ×ˢ (univ : Set X)) (fun yx => base yx.1 + pen yx) = {y₀} ×ˢ C := by
  ext a
  rcases a with ⟨y,x⟩
  obtain ⟨x₀,hx₀⟩ := hn
  have hzero := (hz x₀).mpr hx₀
  constructor
  · rintro ⟨⟨hy',_⟩,hm⟩
    have hl := hm (y₀,x₀) ⟨hy,mem_univ _⟩
    change base y + pen (y,x) ≤ base y₀ + pen (y₀,x₀) at hl
    rw [hzero,add_zero] at hl
    have he : y = y₀ := by
      by_contra h
      have hs := hb y hy' h
      linarith [hp (y,x)]
    subst y
    exact ⟨rfl,(hz x).mp (by linarith [hp (y₀,x)])⟩
  · rintro ⟨he,hx⟩
    have h : y = y₀ := he
    subst y
    refine ⟨⟨hy,mem_univ _⟩,?_⟩
    rintro ⟨z,t⟩ ⟨hz',_⟩
    change base y₀ + pen (y₀,x) ≤ base z + pen (z,t)
    rw [(hz x).mpr hx,add_zero]
    by_cases he : z = y₀
    · rw [he]
      linarith [hp (y₀,t)]
    · linarith [hb z hz' he,hp (z,t)]

end PenaltyFiber

end CommonDoctrineSecondIntegration
