import Mathlib
open CategoryTheory
namespace IntrinsicProofGrades
universe u v w u' v' w'
section Categorical
variable {D : Type u} {A : Type v} {B : Type w}
  [Category.{u'} D] [Category.{v'} A] [Category.{w'} B]
def Fact (F : D ⥤ A) (G : D ⥤ B) : Prop := ∃ H : A ⥤ B, F ⋙ H = G
theorem fact_refl (F : D ⥤ A) : Fact F F := by
  exact ⟨𝟭 A, rfl⟩
theorem fact_kernel_obj {F : D ⥤ A} {G : D ⥤ B} (h : Fact F G)
    {x y : D} (e : F.obj x = F.obj y) : G.obj x = G.obj y := by
  obtain ⟨H,rfl⟩ := h
  exact congrArg H.obj e
theorem fact_kernel_arrow {F : D ⥤ A} {G : D ⥤ B} (h : Fact F G)
    {x y : D} (f g : x ⟶ y) (e : F.map f = F.map g) : G.map f = G.map g := by
  obtain ⟨H,rfl⟩ := h
  exact congrArg H.map e
def rectified (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B)
    (e : F ⋙ H ≅ G) {x y : D} (g : F.obj x ⟶ F.obj y) : G.obj x ⟶ G.obj y :=
  e.inv.app x ≫ H.map g ≫ e.hom.app y
theorem rectified_id (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B) (e : F ⋙ H ≅ G) (x : D) :
    rectified F G H e (𝟙 (F.obj x)) = 𝟙 (G.obj x) := by
  simp [rectified]
theorem rectified_comp (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B) (e : F ⋙ H ≅ G)
    {x y z : D} (g : F.obj x ⟶ F.obj y) (h : F.obj y ⟶ F.obj z) :
    rectified F G H e (g ≫ h) = rectified F G H e g ≫ rectified F G H e h := by
  simp [rectified, Category.assoc]
theorem rectified_on_raw (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B) (e : F ⋙ H ≅ G)
    {x y : D} (g : x ⟶ y) : rectified F G H e (F.map g) = G.map g := by
  have he := e.hom.naturality g
  dsimp at he
  simp only [rectified]
  rw [he]
  simp
theorem pseudo_fact_kernel_arrow (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B)
    (e : F ⋙ H ≅ G) {x y : D} (f g : x ⟶ y) (h : F.map f = F.map g) :
    G.map f = G.map g := by
  rw [← rectified_on_raw F G H e f, ← rectified_on_raw F G H e g, h]
theorem pseudo_fact_obj_iso (F : D ⥤ A) (G : D ⥤ B) (H : A ⥤ B)
    (e : F ⋙ H ≅ G) {x y : D} (h : F.obj x = F.obj y) : Nonempty (G.obj x ≅ G.obj y) := by
  exact ⟨(e.app x).symm ≪≫ eqToIso (congrArg H.obj h) ≪≫ e.app y⟩
end Categorical

section GroupFactors
variable {G A B C : Type u} [Group G] [Group A] [Group B] [Group C]
def KernelLE (f : G →* A) (g : G →* B) : Prop := ∀ x, f x = 1 → g x = 1
theorem kernel_reflexive (f : G →* A) : KernelLE f f := by
  intro x h; exact h
theorem kernel_transitive (f : G →* A) (g : G →* B) (h : G →* C)
    (hf : KernelLE f g) (hg : KernelLE g h) : KernelLE f h := by
  intro x hx; exact hg x (hf x hx)
theorem kernel_eq_pair (f : G →* A) (g : G →* B) (h : KernelLE f g) {x y : G}
    (e : f x = f y) : g x = g y := by
  have hf : f (x * y⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  have hg := h (x * y⁻¹) hf
  rw [map_mul,map_inv] at hg
  exact mul_inv_eq_one.mp hg
theorem kernel_pair_eq (f : G →* A) (g : G →* B)
    (h : ∀ x y, f x = f y → g x = g y) : KernelLE f g := by
  intro x hx
  simpa using h x 1 (by simpa using hx)
theorem factor_implies_kernel (f : G →* A) (g : G →* B)
    (h : A →* B) (e : h.comp f = g) : KernelLE f g := by
  intro x hx
  rw [← e]
  simp [hx]
theorem surj_factor_unique (f : G →* A) (g : G →* B) (hf : Function.Surjective f)
    (r s : A →* B) (hr : r.comp f = g) (hs : s.comp f = g) : r = s := by
  ext y
  obtain ⟨x,rfl⟩ := hf y
  exact (DFunLike.congr_fun hr x).trans (DFunLike.congr_fun hs x).symm
noncomputable def descend (f : G →* A) (g : G →* B) (hf : Function.Surjective f)
    (h : KernelLE f g) : A →* B where
  toFun y := g (Classical.choose (hf y))
  map_one' := by
    exact h _ (Classical.choose_spec (hf 1))
  map_mul' x y := by
    rw [← map_mul]
    apply kernel_eq_pair f g h
    simp [Classical.choose_spec (hf (x*y)), Classical.choose_spec (hf x), Classical.choose_spec (hf y)]
theorem descend_on_raw (f : G →* A) (g : G →* B) (hf : Function.Surjective f)
    (h : KernelLE f g) (x : G) : descend f g hf h (f x) = g x := by
  apply kernel_eq_pair f g h
  exact Classical.choose_spec (hf (f x))
theorem surj_factor_iff (f : G →* A) (g : G →* B) (hf : Function.Surjective f) :
    KernelLE f g ↔ ∃! h : A →* B, h.comp f = g := by
  constructor
  · intro h
    have he : (descend f g hf h).comp f = g := by
      ext x
      exact descend_on_raw f g hf h x
    exact ⟨_,he,fun s hs => surj_factor_unique f g hf s _ hs he⟩
  · rintro ⟨h,he,_⟩
    exact factor_implies_kernel f g h he
def jointHom (f : G →* A) (g : G →* B) : G →* (A × B) where
  toFun x := (f x,g x)
  map_one' := by simp
  map_mul' x y := by simp
theorem joint_kernel (f : G →* A) (g : G →* B) (h : G →* C) :
    KernelLE (jointHom f g) h ↔ ∀ x, f x = 1 → g x = 1 → h x = 1 := by
  constructor
  · intro K x hx hy; exact K x (Prod.ext hx hy)
  · intro K x hx
    exact K x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
theorem joint_dominates_left (f : G →* A) (g : G →* B) :
    KernelLE (jointHom f g) f := by
  intro x h; exact congrArg Prod.fst h
theorem joint_dominates_right (f : G →* A) (g : G →* B) :
    KernelLE (jointHom f g) g := by
  intro x h; exact congrArg Prod.snd h
theorem joint_least_kernel (f : G →* A) (g : G →* B) (h : G →* C)
    (hf : KernelLE h f) (hg : KernelLE h g) : KernelLE h (jointHom f g) := by
  intro x hx; exact Prod.ext (hf x hx) (hg x hx)
theorem retraction_extends (i : G →* A) (r : A →* G) (h : r.comp i = MonoidHom.id G)
    (f : G →* B) : ∃ k : A →* B, k.comp i = f := by
  refine ⟨f.comp r,?_⟩
  ext x
  change f (r (i x)) = f x
  exact congrArg f (DFunLike.congr_fun h x)
theorem all_fixed_extensions_retract (i : G →* A)
    (h : ∀ f : G →* G, ∃ k : A →* G, k.comp i = f) :
    ∃ r : A →* G, r.comp i = MonoidHom.id G := h _
theorem split_unique_recovery (i : G →* A) (r : A →* G)
    (h : r.comp i = MonoidHom.id G) (he : ∀ k l : A →* A, k.comp i = l.comp i → k = l) :
    i.comp r = MonoidHom.id A := by
  apply he
  ext x
  change i (r (i x)) = i x
  exact congrArg i (DFunLike.congr_fun h x)
end GroupFactors

section PullbackGroups
variable {G A B C : Type u} [Group G] [Group A] [Group B] [Group C]
def Compatible (p : A →* C) (q : B →* C) (x : A × B) : Prop := p x.1 = q x.2
def RectA (p : A →* C) (q : B →* C) (v : C →* A) (a : A) (b : B) :=
  a * (v (p a))⁻¹ * v (q b)
def RectB (p : A →* C) (q : B →* C) (w : C →* B) (a : A) (b : B) :=
  w (p a) * (w (q b))⁻¹ * b
theorem rectA_fixed (p : A →* C) (q : B →* C) (v : C →* A) (a : A) (b : B)
    (h : p a = q b) : RectA p q v a b = a := by
  simp [RectA,h]
theorem rectB_fixed (p : A →* C) (q : B →* C) (w : C →* B) (a : A) (b : B)
    (h : p a = q b) : RectB p q w a b = b := by
  simp [RectB,h]
theorem rect_on_compatible (p : A →* C) (q : B →* C) (v : C →* A) (w : C →* B)
    (x : A × B) (h : Compatible p q x) :
    (RectA p q v x.1 x.2, RectB p q w x.1 x.2) = x := by
  exact Prod.ext (rectA_fixed p q v _ _ h) (rectB_fixed p q w _ _ h)
theorem rect_compatible (p : A →* C) (q : B →* C) (v : C →* A) (w : C →* B)
    (h : ∀ c, q (w c) * p (v c) = c) (a : A) (b : B) :
    Compatible p q (RectA p q v a b, RectB p q w a b) := by
  dsimp [Compatible,RectA,RectB]
  simp only [map_mul,map_inv]
  have ha : p a * (p (v (p a)))⁻¹ = q (w (p a)) := by
    calc
      p a * (p (v (p a)))⁻¹ = (q (w (p a)) * p (v (p a))) * (p (v (p a)))⁻¹ := congrArg (fun c => c * (p (v (p a)))⁻¹) (h (p a)).symm
      _ = _ := by group
  have hb : (q (w (q b)))⁻¹ * q b = p (v (q b)) := by
    calc
      (q (w (q b)))⁻¹ * q b = (q (w (q b)))⁻¹ * (q (w (q b)) * p (v (q b))) := congrArg (fun c => (q (w (q b)))⁻¹ * c) (h (q b)).symm
      _ = _ := by group
  rw [ha,mul_assoc,hb]
theorem correction_commutes (p : A →* C) (v : C →* A)
    (h : ∀ a c, a * v c * a⁻¹ = v (p a) * v c * (v (p a))⁻¹)
    (a : A) (c : C) :
    Commute (a * (v (p a))⁻¹) (v c) := by
  have ht := h a ((p a)⁻¹*c*(p a))
  simp only [map_mul,map_inv] at ht
  rw [show v (p a) * ((v (p a))⁻¹ * v c * v (p a)) * (v (p a))⁻¹ = v c by group] at ht
  show (a*(v (p a))⁻¹)*v c = v c*(a*(v (p a))⁻¹)
  calc
    (a*(v (p a))⁻¹)*v c = (a*((v (p a))⁻¹*v c*v (p a))*a⁻¹)*(a*(v (p a))⁻¹) := by group
    _ = _ := by rw [ht]
theorem correction_of_commute (p : A →* C) (v : C →* A)
    (h : ∀ a c, Commute (a * (v (p a))⁻¹) (v c))
    (a : A) (c : C) :
    a * v c * a⁻¹ = v (p a) * v c * (v (p a))⁻¹ := by
  have he := (h a (p a * c * (p a)⁻¹)).eq
  simp only [map_mul,map_inv] at he
  calc
    a * v c * a⁻¹ =
        ((a*(v (p a))⁻¹)*(v (p a)*v c*(v (p a))⁻¹)) * (v (p a)*a⁻¹) := by group
    _ = _ := by rw [he]; group
theorem correction_mul (p : A →* C) (v : C →* A)
    (h : ∀ a c, Commute (a * (v (p a))⁻¹) (v c))
    (a b : A) :
    a*b*(v (p (a*b)))⁻¹ = (a*(v (p a))⁻¹)*(b*(v (p b))⁻¹) := by
  have he := (h b (p a)).eq
  simp only [map_mul, mul_inv_rev]
  calc
    a*b*((v (p b))⁻¹*(v (p a))⁻¹)
        = a*((b*(v (p b))⁻¹)*(v (p a))⁻¹) := by group
    _ = a*((v (p a))⁻¹*(b*(v (p b))⁻¹)) := by
      rw [← (h b (p a)).inv_right.eq]
    _ = _ := by group
end PullbackGroups

section LinearCocycle
variable {I : Type u} {V W : I → Type v}
  [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (W i)]
/- One triangle of the category, where native maps act additively. -/
theorem defect_triangle {i j k : I}
    (a : V i →+ V j) (b : V j →+ V k)
    (c : W i →+ W j) (d : W j →+ W k)
    (h : V i →+ W i) (l : V j →+ W j) (m : V k →+ W k) (x : V i) :
    d (c (h x)) - m (b (a x)) =
      d (c (h x) - l (a x)) + (d (l (a x)) - m (b (a x))) := by
  rw [map_sub]
  abel
theorem defect_change {i j : I}
    (a : V i →+ V j) (b : W i →+ W j)
    (h : V i →+ W i) (l : V j →+ W j)
    (p : V i →+ W i) (q : V j →+ W j) (x : V i) :
    b (h x + p x) - (l (a x) + q (a x)) =
      (b (h x) - l (a x)) + (b (p x) - q (a x)) := by
  rw [map_add]
  abel
theorem defect_zero_iff {i j : I}
    (a : V i →+ V j) (b : W i →+ W j)
    (h : V i →+ W i) (l : V j →+ W j) :
    (∀ x, b (h x) - l (a x) = 0) ↔ b.comp h = l.comp a := by
  constructor
  · intro e; ext x; exact sub_eq_zero.mp (e x)
  · intro e x; exact sub_eq_zero.mpr (DFunLike.congr_fun e x)
theorem defect_difference_natural {i j : I}
    (a : V i →+ V j) (b : W i →+ W j)
    (h p : V i →+ W i) (l q : V j →+ W j)
    (hh : b.comp h = l.comp a) (hp : b.comp p = q.comp a) (x : V i) :
    b (h x - p x) = l (a x) - q (a x) := by
  have hh' : b (h x) = l (a x) := DFunLike.congr_fun hh x
  have hp' : b (p x) = q (a x) := DFunLike.congr_fun hp x
  rw [map_sub,hh',hp']
end LinearCocycle

section FiniteExamples
theorem no_square_root_extension : ¬ ∃ h : ZMod 4 →+ ZMod 2, h 2 = 1 := by
  rintro ⟨h,he⟩
  have h2 := h.map_add (1 : ZMod 4) 1
  norm_num at h2
  rw [he] at h2
  have hh : ∀ x : ZMod 2, x+x = 0 := by decide
  rw [hh] at h2
  contradiction
abbrev ParityCompatible (x : ZMod 4 × ZMod 4) : Prop := x.1.val % 2 = x.2.val % 2
theorem parity_double_impossible : ∀ x : ZMod 4 × ZMod 4,
    ParityCompatible x → x+x ≠ (2,0) := by decide
theorem parity_no_retraction :
    ¬ ∃ r : (ZMod 4 × ZMod 4) →+ (ZMod 4 × ZMod 4),
      (∀ x, ParityCompatible (r x)) ∧ (∀ x, ParityCompatible x → r x = x) := by
  rintro ⟨r,hr,hfix⟩
  have hh : ParityCompatible (2,0) := by decide
  have he := hfix (2,0) hh
  have hsum : ((1,0) : ZMod 4 × ZMod 4) + (1,0) = (2,0) := by decide
  have hh' := r.map_add (1,0) (1,0)
  rw [hsum,he] at hh'
  exact parity_double_impossible _ (hr _) hh'.symm
def Shear (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (x.1+x.2,x.2)
theorem shear_involutive : ∀ x, Shear (Shear x) = x := by decide
theorem shear_preserves_line : ∀ x : ZMod 2, Shear (x,0) = (x,0) := by decide
theorem shear_no_natural_retract :
    ¬ ∃ r : (ZMod 2 × ZMod 2) →+ ZMod 2,
      (∀ x, r (x,0) = x) ∧ (∀ x, r (Shear x) = r x) := by
  rintro ⟨r,hr,hs⟩
  have h := hs (0,1)
  have he : Shear (0,1) = (1,1) := by decide
  rw [he] at h
  have hsum : ((1,0) : ZMod 2 × ZMod 2) + (0,1) = (1,1) := by decide
  have q := r.map_add (1,0) (0,1)
  rw [hsum,hr,h] at q
  have q' : ∀ x : ZMod 2, x ≠ 1+x := by decide
  exact q' _ q
end FiniteExamples

section StableNormalFamilies
variable {I : Type u} {G : I → Type v} [∀ i, Group (G i)]
def Stable (T : ∀ i j, Set (G i →* G j)) (N : ∀ i, Subgroup (G i)) : Prop :=
  ∀ i j, ∀ f ∈ T i j, ∀ x ∈ N i, f x ∈ N j
def Safe (N : ∀ i, Subgroup (G i)) (P : ∀ i, G i → Prop) : Prop :=
  ∀ i x, x ∈ N i → ¬ P i x
def GreatestSafe (T : ∀ i j, Set (G i →* G j)) (P : ∀ i, G i → Prop)
    (N : ∀ i, Subgroup (G i)) : Prop :=
  Stable T N ∧ Safe N P ∧
    ∀ M, Stable T M → Safe M P → ∀ i, M i ≤ N i
theorem stable_bot (T : ∀ i j, Set (G i →* G j)) :
    Stable T (fun i => (⊥ : Subgroup (G i))) := by
  intro i j f hf x hx
  simpa using (show f x = 1 by simpa using congrArg f (Subgroup.mem_bot.mp hx))
theorem safe_bot (P : ∀ i, G i → Prop) (hp : ∀ i, ¬ P i 1) :
    Safe (fun i => (⊥ : Subgroup (G i))) P := by
  intro i x hx
  rw [Subgroup.mem_bot.mp hx]
  exact hp i
theorem mixed_product_outside {H K : Subgroup (G i)} {x y : G i}
    (hx : x∈H) (hx' : x∉K) (hy : y∈K) (hy' : y∉H) :
    x*y∉H ∧ x*y∉K := by
  constructor
  · intro h
    apply hy'
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) h
  · intro h
    apply hx'
    simpa using K.mul_mem h (K.inv_mem hy)
theorem all_principal_implies_local_chain (T : ∀ i j, Set (G i →* G j))
    (h : ∀ P : ∀ i, G i → Prop, (∀ i, ¬ P i 1) → ∃ N, GreatestSafe T P N)
    {N M : ∀ i, Subgroup (G i)} (hn : Stable T N) (hm : Stable T M) (i : I) :
    N i ≤ M i ∨ M i ≤ N i := by
  classical
  by_contra hnot
  push_neg at hnot
  obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp hnot.1
  obtain ⟨y,hy,hy'⟩ := SetLike.not_le_iff_exists.mp hnot.2
  have hout := mixed_product_outside hx hx' hy hy'
  let P : ∀ j, G j → Prop := fun j z => ∃ e : j=i, e ▸ z = x*y
  have hp : ∀ j, ¬ P j 1 := by
    intro j he
    obtain ⟨e,hz⟩ := he
    subst j
    exact hout.1 (hz ▸ (N i).one_mem)
  obtain ⟨L,hl,hs,hu⟩ := h P hp
  have sn : Safe N P := by
    intro j z hz he
    obtain ⟨e,hz'⟩ := he
    subst j
    exact hout.1 (hz' ▸ hz)
  have sm : Safe M P := by
    intro j z hz he
    obtain ⟨e,hz'⟩ := he
    subst j
    exact hout.2 (hz' ▸ hz)
  exact hs i (x*y) ((L i).mul_mem (hu N hn sn i hx) (hu M hm sm i hy)) ⟨rfl,rfl⟩
theorem local_chain_implies_all_principal (T : ∀ i j, Set (G i →* G j))
    (h : ∀ N M, Stable T N → Stable T M → ∀ i, N i ≤ M i ∨ M i ≤ N i)
    (P : ∀ i, G i → Prop) (hp : ∀ i, ¬ P i 1) :
    ∃ N, GreatestSafe T P N := by
  let U : ∀ i, Subgroup (G i) := fun i =>
    { carrier := {x | ∃ N, Stable T N ∧ Safe N P ∧ x∈N i}
      one_mem' := ⟨fun j => ⊥,stable_bot T,safe_bot P hp,(⊥ : Subgroup (G i)).one_mem⟩
      mul_mem' := by
        rintro x y ⟨N,hn,sn,hx⟩ ⟨M,hm,sm,hy⟩
        rcases h N M hn hm i with hnm|hmn
        · exact ⟨M,hm,sm,(M i).mul_mem (hnm hx) hy⟩
        · exact ⟨N,hn,sn,(N i).mul_mem hx (hmn hy)⟩
      inv_mem' := by
        rintro x ⟨N,hn,sn,hx⟩
        exact ⟨N,hn,sn,(N i).inv_mem hx⟩ }
  refine ⟨U,?_,?_,?_⟩
  · rintro i j f hf x ⟨N,hn,sn,hx⟩
    exact ⟨N,hn,sn,hn i j f hf x hx⟩
  · rintro i x ⟨N,hn,sn,hx⟩
    exact sn i x hx
  · intro N hn sn i x hx
    exact ⟨N,hn,sn,hx⟩
theorem all_principal_iff_local_chain (T : ∀ i j, Set (G i →* G j)) :
    (∀ P : ∀ i, G i → Prop, (∀ i, ¬ P i 1) → ∃ N, GreatestSafe T P N) ↔
    (∀ N M, Stable T N → Stable T M → ∀ i, N i ≤ M i ∨ M i ≤ N i) := by
  constructor
  · intro h N M hn hm i
    exact all_principal_implies_local_chain T h hn hm i
  · intro h P hp
    exact local_chain_implies_all_principal T h P hp
end StableNormalFamilies
end IntrinsicProofGrades