import Mathlib

namespace StaticCutIntegration

universe u v w z

section Linear
variable {𝕜 : Type*} [Field 𝕜]
variable {V W X Z R S : Type*}
variable [AddCommGroup V] [Module 𝕜 V]
variable [AddCommGroup W] [Module 𝕜 W]
variable [AddCommGroup X] [Module 𝕜 X]
variable [AddCommGroup Z] [Module 𝕜 Z]
variable [AddCommGroup R] [Module 𝕜 R]
variable [AddCommGroup S] [Module 𝕜 S]

def Spans (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V) : Prop :=
  ∀ v : V, ∃ x z, v = t x + n z

theorem cut_range (a : V →ₗ[𝕜] W) (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : a.comp n = 0) :
    (a.comp t).range = a.range := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨t x, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨x,z,rfl⟩ := hs v
    have h : a (n z) = 0 := DFunLike.congr_fun hn z
    exact ⟨x, by simp [map_add, h]⟩

theorem cut_zero_iff (a : V →ₗ[𝕜] W) (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : a.comp n = 0) :
    a.comp t = 0 ↔ a = 0 := by
  constructor
  · intro ht
    ext v
    obtain ⟨x,z,rfl⟩ := hs v
    have h : a (t x) = 0 := DFunLike.congr_fun ht x
    have k : a (n z) = 0 := DFunLike.congr_fun hn z
    simp [map_add, h, k]
  · rintro rfl
    simp

theorem cut_eq_iff (a b : V →ₗ[𝕜] W)
    (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : a.comp n = b.comp n) :
    a.comp t = b.comp t ↔ a = b := by
  constructor
  · intro ht
    ext v
    obtain ⟨x,z,rfl⟩ := hs v
    have h : a (t x) = b (t x) := DFunLike.congr_fun ht x
    have k : a (n z) = b (n z) := DFunLike.congr_fun hn z
    simp [map_add, h, k]
  · rintro rfl
    rfl

theorem cut_dual_ker (p : R →ₗ[𝕜] V →ₗ[𝕜] W)
    (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : ∀ r, (p r).comp n = 0) :
    (fun r : R => (p r).comp t = 0) = (fun r : R => p r = 0) := by
  funext r
  exact propext (cut_zero_iff (p r) t n hs (hn r))

theorem price_marks_iff (p : V →ₗ[𝕜] W) (h : V →ₗ[𝕜] R) :
    (∀ a b, p a = p b → h a = h b) ↔ p.ker ≤ h.ker := by
  constructor
  · intro law x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact (law x 0 (by simpa using hx)).trans (map_zero h)
  · intro law a b hp
    have hx : a-b ∈ p.ker := by simp [LinearMap.mem_ker, map_sub, hp]
    have hh : h (a-b) = 0 := law hx
    rw [map_sub, sub_eq_zero] at hh
    exact hh

theorem price_marks_extra (p : V →ₗ[𝕜] W) (g : V →ₗ[𝕜] X) (h : V →ₗ[𝕜] R) :
    (∀ a b, p a = p b → g a = g b → h a = h b) ↔ p.ker ⊓ g.ker ≤ h.ker := by
  constructor
  · intro law x hx
    have hp : p x = 0 := hx.1
    have hg : g x = 0 := hx.2
    have hh := law x 0 (by simpa using hp) (by simpa using hg)
    simpa [LinearMap.mem_ker] using hh
  · intro law a b hp hg
    have hk : a-b ∈ p.ker ⊓ g.ker := by
      constructor <;> simp [LinearMap.mem_ker, map_sub, hp, hg]
    have hh : h (a-b) = 0 := law hk
    rw [map_sub, sub_eq_zero] at hh
    exact hh

theorem gauge_difference (p : V →ₗ[𝕜] W) (a b : V) :
    p a = p b ↔ a-b ∈ p.ker := by
  simp [LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem gauge_translation (p : V →ₗ[𝕜] W) (a : V) (k : p.ker) :
    p (a + (k : V)) = p a := by
  have hk : p (k : V) = 0 := k.property
  simp [map_add, hk]

def gaugeEquiv (p : V →ₗ[𝕜] W) (a : V) :
    p.ker ≃ {b : V // p b = p a} where
  toFun k := ⟨a + k, gauge_translation p a k⟩
  invFun b := ⟨b-a, (gauge_difference p b a).mp b.property⟩
  left_inv k := by ext; simp
  right_inv b := by
    apply Subtype.ext
    change a + (b.val-a) = b.val
    abel

theorem gauge_no_fixed (p : V →ₗ[𝕜] W) (a : V) (k : p.ker)
    (hk : (k : V) ≠ 0) : a + (k : V) ≠ a := by
  intro eq
  exact hk (add_left_cancel (by simpa using eq : a + (k : V) = a + 0))

theorem gauge_mark_same (p : V →ₗ[𝕜] W) (h : V →ₗ[𝕜] R) (k : p.ker)
    (a : V) : h (a+(k:V)) = h a ↔ h k=0 := by
  rw [map_add]
  constructor
  · intro e
    exact add_left_cancel (by simpa using e : h a + h k = h a + 0)
  · intro e
    simp [e]

theorem gauge_mark_image (p : V →ₗ[𝕜] W) (h : V →ₗ[𝕜] R) (a : V) (y : R) :
    (∃ b, p b = p a ∧ h b = y) ↔
    ∃ k : p.ker, h a + h k = y := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    let k : p.ker := ⟨b-a, (gauge_difference p b a).mp hb⟩
    refine ⟨k,?_⟩
    change h a + h (b-a) = h b
    rw [map_sub]
    abel
  · rintro ⟨k,hk⟩
    exact ⟨a+k, gauge_translation p a k, by simpa [map_add] using hk⟩

theorem factor_through_injective (p : V →ₗ[𝕜] W) (j : W →ₗ[𝕜] R)
    (hj : Function.Injective j) : (j.comp p).ker = p.ker := by
  ext x
  change j (p x) = 0 ↔ p x = 0
  constructor
  · intro h
    apply hj
    simpa using h
  · intro h
    simp [h]

theorem matching_rank [FiniteDimensional 𝕜 W] (p : V →ₗ[𝕜] W) (a : W →ₗ[𝕜] R)
    (h : a.ker = p.range) :
    Module.finrank 𝕜 a.range + Module.finrank 𝕜 p.range =
      Module.finrank 𝕜 W := by
  rw [← h]
  exact a.finrank_range_add_finrank_ker

theorem matching_exists (p : V →ₗ[𝕜] W) :
    ∃ a : W →ₗ[𝕜] W ⧸ p.range, a.ker = p.range := by
  exact ⟨p.range.mkQ, Submodule.ker_mkQ _⟩

theorem matching_rank_le [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 R]
    (p : V →ₗ[𝕜] W) (a : W →ₗ[𝕜] R) (h : a.ker = p.range) :
    Module.finrank 𝕜 W ≤ Module.finrank 𝕜 R + Module.finrank 𝕜 p.range := by
  rw [← matching_rank p a h]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem mark_supplement_rank [FiniteDimensional 𝕜 V]
    (p : V →ₗ[𝕜] W) (g : V →ₗ[𝕜] X) (h : V →ₗ[𝕜] R)
    (law : ∀ a b, p a = p b → g a = g b → h a = h b) :
    Module.finrank 𝕜 (h.comp p.ker.subtype).range ≤
      Module.finrank 𝕜 (g.comp p.ker.subtype).range := by
  let H := h.comp p.ker.subtype
  let G := g.comp p.ker.subtype
  have incl : G.ker ≤ H.ker := by
    intro x hx
    have hg : g (x:V) = 0 := hx
    have hp : p (x:V) = 0 := x.property
    change h (x:V) = 0
    simpa using law (x:V) 0 (by simp [hp]) (by simp [hg])
  have e₁ := H.finrank_range_add_finrank_ker
  have e₂ := G.finrank_range_add_finrank_ker
  have e₃ : Module.finrank 𝕜 G.ker ≤ Module.finrank 𝕜 H.ker := Submodule.finrank_mono incl
  change Module.finrank 𝕜 H.range ≤ Module.finrank 𝕜 G.range
  omega

def priceRestriction (p : R →ₗ[𝕜] V →ₗ[𝕜] W)
    (t : X →ₗ[𝕜] V) : R →ₗ[𝕜] X →ₗ[𝕜] W where
  toFun r := (p r).comp t
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem priceRestriction_ker (p : R →ₗ[𝕜] V →ₗ[𝕜] W)
    (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : ∀ r, (p r).comp n = 0) :
    (priceRestriction p t).ker = p.ker := by
  ext x
  change (p x).comp t = 0 ↔ p x = 0
  exact cut_zero_iff (p x) t n hs (hn x)

theorem priceRestriction_rank [FiniteDimensional 𝕜 R] (p : R →ₗ[𝕜] V →ₗ[𝕜] W)
    (t : X →ₗ[𝕜] V) (n : Z →ₗ[𝕜] V)
    (hs : Spans t n) (hn : ∀ r, (p r).comp n = 0) :
    Module.finrank 𝕜 (priceRestriction p t).range =
      Module.finrank 𝕜 p.range := by
  have e1 := (priceRestriction p t).finrank_range_add_finrank_ker
  have e2 := p.finrank_range_add_finrank_ker
  rw [priceRestriction_ker p t n hs hn] at e1
  omega

section Pi
variable {I : Type*} {F : I → Type*} {G : I → Type*}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]
variable [∀ i, AddCommGroup (G i)] [∀ i, Module 𝕜 (G i)]

theorem joint_kernel (p : (i : I) → R →ₗ[𝕜] F i) :
    (LinearMap.pi p).ker = ⨅ i, (p i).ker := by
  ext r
  simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem joint_kernel_invariance (p : (i : I) → R →ₗ[𝕜] F i)
    (q : (i : I) → R →ₗ[𝕜] G i) (h : ∀ i, (p i).ker = (q i).ker) :
    (LinearMap.pi p).ker = (LinearMap.pi q).ker := by
  rw [joint_kernel p, joint_kernel q]
  simp only [h]

theorem joint_rank_invariance [FiniteDimensional 𝕜 R] (p : (i : I) → R →ₗ[𝕜] F i)
    (q : (i : I) → R →ₗ[𝕜] G i) (h : ∀ i, (p i).ker = (q i).ker) :
    Module.finrank 𝕜 (LinearMap.pi p).range =
      Module.finrank 𝕜 (LinearMap.pi q).range := by
  have e1 := (LinearMap.pi p).finrank_range_add_finrank_ker
  have e2 := (LinearMap.pi q).finrank_range_add_finrank_ker
  rw [joint_kernel_invariance p q h] at e1
  omega

end Pi

end Linear

section Matching
variable {I A : Type*} {W : I → Type*} {W' : I → Type*}
variable (p : (i : I) → A → W i)
variable (j : (i : I) → W i → W' i)

def Compatible (r : (i : I) → W i) : Prop :=
  ∃ a : A, ∀ i, p i a = r i

def ConnectedRows (r : (i : I) → W i) : Prop :=
  ∀ i, ∃ a : A, p i a = r i

theorem compatible_individual {r : (i : I) → W i}
    (h : Compatible p r) : ConnectedRows p r := by
  obtain ⟨a,ha⟩ := h
  exact fun i => ⟨a,ha i⟩

theorem compatibility_convert (hj : ∀ i, Function.Injective (j i))
    (r : (i : I) → W i) :
    Compatible p r ↔
    Compatible (fun i a => j i (p i a)) (fun i => j i (r i)) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i => congrArg (j i) (ha i)⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i => hj i (ha i)⟩

theorem compatible_fibers (r : (i : I) → W i) :
    Compatible p r ↔ (⋂ i, {a : A | p i a = r i}).Nonempty := by
  simp [Compatible, Set.nonempty_def]

theorem all_matches_iff (hs : ∀ i, Function.Surjective (p i)) :
    (∀ r, ConnectedRows p r → Compatible p r) ↔
      Function.Surjective (fun a i => p i a) := by
  constructor
  · intro h r
    obtain ⟨a,ha⟩ := h r (fun i => hs i (r i))
    exact ⟨a,funext ha⟩
  · intro h r _
    obtain ⟨a,ha⟩ := h r
    exact ⟨a,fun i => congrFun ha i⟩

theorem mismatch_preserved (hj : ∀ i, Function.Injective (j i))
    (r : (i : I) → W i) :
    ¬ Compatible p r ↔
    ¬ Compatible (fun i a => j i (p i a)) (fun i => j i (r i)) :=
  not_congr (compatibility_convert p j hj r)

def CommonProof {i : I} (r : W i) := {a : A // p i a = r}

theorem commonProof_iff (r : (i : I) → W i) :
    Nonempty {a : A // ∀ i, p i a = r i} ↔ Compatible p r := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.val,a.property⟩
  · rintro ⟨a,ha⟩
    exact ⟨⟨a,ha⟩⟩

end Matching

section ProofGrade
variable {A B C E : Type*} [AddCommGroup A] [AddCommGroup B]
variable [AddCommGroup C] [AddCommGroup E]

abbrev ProofArrow (d : C →+ A) (a b : A) := {c : C // a + d c = b}

def proofId (d : C →+ A) (a : A) : ProofArrow d a a := ⟨0,by simp⟩

def proofComp (d : C →+ A) {a b c : A}
    (f : ProofArrow d a b) (g : ProofArrow d b c) : ProofArrow d a c :=
  ⟨f+g, by
    rw [map_add, ← add_assoc, f.property, g.property]⟩

def proofInv (d : C →+ A) {a b : A} (f : ProofArrow d a b) : ProofArrow d b a :=
  ⟨-f, by
    rw [map_neg]
    calc
      b + -d f = (a + d f) + -d f := congrArg (fun x => x + -d f) f.property.symm
      _ = a := by abel⟩

theorem proof_left (d : C →+ A) {a b : A} (f : ProofArrow d a b) :
    proofComp d (proofId d a) f = f := by ext; exact zero_add _

theorem proof_right (d : C →+ A) {a b : A} (f : ProofArrow d a b) :
    proofComp d f (proofId d b) = f := by ext; exact add_zero _

theorem proof_assoc (d : C →+ A) {a b c e : A} (f : ProofArrow d a b)
    (g : ProofArrow d b c) (h : ProofArrow d c e) :
    proofComp d (proofComp d f g) h = proofComp d f (proofComp d g h) := by
  ext
  exact add_assoc _ _ _

theorem proof_inverse (d : C →+ A) {a b : A} (f : ProofArrow d a b) :
    proofComp d f (proofInv d f) = proofId d a := by ext; exact add_neg_cancel _

theorem proof_reachable (d : C →+ A) (a b : A) :
    Nonempty (ProofArrow d a b) ↔ b-a ∈ d.range := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f,?_⟩
    calc
      d f = (a + d f) - a := by abel
      _ = b-a := congrArg (fun x => x-a) f.property
  · rintro ⟨c,hc⟩
    exact ⟨⟨c,by rw [hc]; abel⟩⟩

def proofLoopEquiv (d : C →+ A) (a : A) : d.ker ≃ ProofArrow d a a where
  toFun c := ⟨c, by have h : d c = 0 := c.property; simp [h]⟩
  invFun c := ⟨c, by
    change d c = 0
    exact add_left_cancel (c.property.trans (add_zero a).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem proof_nontrivial_loop (d : C →+ A) (a : A) (k : C)
    (hk : d k = 0) (hne : k ≠ 0) : ∃ f : ProofArrow d a a, f ≠ proofId d a := by
  refine ⟨⟨k,by simp [hk]⟩,?_⟩
  intro h
  exact hne (congrArg Subtype.val h)

variable (d : C →+ A) (e : E →+ B) (p : A →+ B) (t : C →+ E)
variable (sq : ∀ c, p (d c) = e (t c))

def proofMap {a b : A} (f : ProofArrow d a b) : ProofArrow e (p a) (p b) :=
  ⟨t f, by rw [← sq, ← map_add, f.property]⟩

theorem proofMap_comp {a b c : A} (f : ProofArrow d a b) (g : ProofArrow d b c) :
    proofMap d e p t sq (proofComp d f g) =
      proofComp e (proofMap d e p t sq f) (proofMap d e p t sq g) := by
  ext
  exact map_add t _ _

theorem proofMap_injective_of_kernel {a b : A}
    (hk : ∀ c, d c = 0 → t c = 0 → c = 0) :
    Function.Injective (proofMap d e p t sq (a:=a) (b:=b)) := by
  intro f g eq
  apply Subtype.ext
  have ht : t (f:C) = t (g:C) := congrArg Subtype.val eq
  have hd : d (f:C) = d (g:C) := add_left_cancel (f.property.trans g.property.symm)
  have hz := hk ((f:C)-(g:C)) (by rw [map_sub, hd, sub_self]) (by rw [map_sub, ht, sub_self])
  exact sub_eq_zero.mp hz

theorem proofMap_surjective_of_kernel {a b : A}
    (hr : Nonempty (ProofArrow e (p a) (p b)) → Nonempty (ProofArrow d a b))
    (hk : ∀ y, e y = 0 → ∃ c, d c = 0 ∧ t c = y) :
    Function.Surjective (proofMap d e p t sq (a:=a) (b:=b)) := by
  intro g
  obtain ⟨f⟩ := hr ⟨g⟩
  have heq : e (g:E) = e (t (f:C)) := by
    apply add_left_cancel (a:=p a)
    exact g.property.trans (proofMap d e p t sq f).property.symm
  obtain ⟨c,hc,ht⟩ := hk ((g:E)-t (f:C)) (by rw [map_sub,heq,sub_self])
  have hb : a+d ((f:C)+c) = b := by rw [map_add,hc,add_zero,f.property]
  refine ⟨⟨f+c,hb⟩,?_⟩
  apply Subtype.ext
  change t ((f:C)+c) = (g:E)
  rw [map_add,ht]
  abel

theorem proofMap_fullfaithful
    (hk₁ : ∀ c, d c = 0 → t c = 0 → c = 0)
    (hk₂ : ∀ y, e y = 0 → ∃ c, d c = 0 ∧ t c = y)
    (hr : ∀ a b, Nonempty (ProofArrow e (p a) (p b)) → Nonempty (ProofArrow d a b)) :
    ∀ a b, Function.Bijective (proofMap d e p t sq (a:=a) (b:=b)) :=
  fun a b => ⟨proofMap_injective_of_kernel d e p t sq hk₁,
    proofMap_surjective_of_kernel d e p t sq (hr a b) hk₂⟩

theorem proofMap_kernel_necessary
    (h : ∀ a b, Function.Bijective (proofMap d e p t sq (a:=a) (b:=b))) :
    (∀ c, d c = 0 → t c = 0 → c = 0) ∧
    (∀ y, e y = 0 → ∃ c, d c = 0 ∧ t c = y) := by
  constructor
  · intro c hc ht
    let f : ProofArrow d 0 0 := ⟨c, by simp [hc]⟩
    have he : proofMap d e p t sq f = proofMap d e p t sq (proofId d 0) := by
      apply Subtype.ext
      change t c = t 0
      simp [ht]
    exact congrArg Subtype.val ((h 0 0).1 he)
  · intro y hy
    let g : ProofArrow e (p 0) (p 0) := ⟨y,by simp [hy]⟩
    obtain ⟨f,hf⟩ := (h 0 0).2 g
    exact ⟨f,by simpa using f.property,congrArg Subtype.val hf⟩

theorem proofMap_reach_necessary
    (h : ∀ a b, Function.Bijective (proofMap d e p t sq (a:=a) (b:=b))) :
    ∀ a b, Nonempty (ProofArrow e (p a) (p b)) → Nonempty (ProofArrow d a b) := by
  rintro a b ⟨g⟩
  obtain ⟨f,_⟩ := (h a b).2 g
  exact ⟨f⟩

theorem proofMap_iff :
    (∀ a b, Function.Bijective (proofMap d e p t sq (a:=a) (b:=b))) ↔
    (∀ c, d c = 0 → t c = 0 → c = 0) ∧
    (∀ y, e y = 0 → ∃ c, d c = 0 ∧ t c = y) ∧
    (∀ a b, Nonempty (ProofArrow e (p a) (p b)) → Nonempty (ProofArrow d a b)) := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := proofMap_kernel_necessary d e p t sq h
    exact ⟨h₁,h₂,proofMap_reach_necessary d e p t sq h⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact proofMap_fullfaithful d e p t sq h₁ h₂ h₃

end ProofGrade
section Quadratic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
variable (sym : ∀ x y, b x y = b y x)

noncomputable def quad (l : V →ₗ[ℝ] ℝ) (x : V) : ℝ :=
  b x x / 2 - l x

include sym

theorem quad_shift (l : V →ₗ[ℝ] ℝ) (x d : V) :
    quad b l (x+d) = quad b l x + (b x d-l d) + b d d / 2 := by
  simp only [quad, map_add, LinearMap.add_apply, sym d x]
  ring

theorem quad_conditional_gap (l : V →ₗ[ℝ] ℝ) (x d : V)
    (h : b x d = l d) :
    quad b l (x+d) - quad b l x = b d d / 2 := by
  rw [quad_shift b sym, h]
  ring

theorem quad_conditional_strict (l : V →ₗ[ℝ] ℝ) (x d : V)
    (h : b x d = l d) (pd : 0 < b d d) :
    quad b l x < quad b l (x+d) := by
  have hg := quad_conditional_gap b sym l x d h
  linarith

omit sym in
theorem common_branch_dominance {I : Type*}
    (bs : I → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ls : I → V →ₗ[ℝ] ℝ)
    (sy : ∀ i x y, bs i x y = bs i y x) (x d : V)
    (h : ∀ i, bs i x d = ls i d) (pd : ∀ i, 0 < bs i d d) :
    ∀ i, quad (bs i) (ls i) x < quad (bs i) (ls i) (x+d) :=
  fun i => quad_conditional_strict (bs i) (sy i) (ls i) x d (h i) (pd i)

theorem paired_center_identity (u v z : V) :
    b u v + 2 * b (z-(1/2:ℝ) • (u-v)) (z-(1/2:ℝ) • (u-v)) =
    b u u/2-2*b z u+b v v/2+2*b z v+2*b z z := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sym u z, sym v z, sym v u]
  ring

end Quadratic

section Sums
open scoped BigOperators
variable {I : Type*} [Fintype I] {A : I → Type*}
variable (f : (i : I) → A i → ℝ) (p : (i : I) → A i → ℝ)
variable (a c : (i:I) → A i)

theorem joint_inequality
    (h : ∀ i, f i (a i) + p i (a i) ≤ f i (c i) + p i (c i))
    (he : ∑ i, p i (a i) = ∑ i, p i (c i)) :
    (∑ i, f i (a i)) ≤ ∑ i, f i (c i) := by
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h i)
  simp only [Finset.sum_add_distrib, he] at hh
  linarith

theorem sum_gap_zero_iff (h : ∀ i, f i (a i) + p i (a i) ≤ f i (c i) + p i (c i))
    (he : ∑ i, p i (a i) = ∑ i, p i (c i)) :
    (∑ i, f i (a i)) = ∑ i, f i (c i) ↔
      ∀ i, f i (a i) + p i (a i) = f i (c i) + p i (c i) := by
  constructor
  · intro hf
    have sumzero : ∑ i, (f i (c i) + p i (c i) - (f i (a i)+p i (a i))) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, he, hf, sub_self]
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i∈Finset.univ) => sub_nonneg.mpr (h i))).mp sumzero
    intro i
    exact (sub_eq_zero.mp (each i (Finset.mem_univ i))).symm
  · intro hh
    have e := Finset.sum_congr rfl (fun i (_ : i∈Finset.univ) => hh i)
    simp only [Finset.sum_add_distrib, he] at e
    linarith

end Sums

end StaticCutIntegration
