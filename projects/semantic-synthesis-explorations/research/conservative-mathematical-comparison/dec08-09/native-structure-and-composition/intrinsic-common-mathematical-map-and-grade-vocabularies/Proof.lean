import Mathlib

namespace NativeVocabulary

section Natural
variable {I : Type} {U V W : I → Type}
variable (E : I → I → Type)
variable (u : ∀ {i j}, E i j → U i → U j)
variable (v : ∀ {i j}, E i j → V i → V j)
variable (w : ∀ {i j}, E i j → W i → W j)

def IsNatural (f : ∀ i, U i → V i) : Prop :=
  ∀ i j (e : E i j) x, v e (f i x) = f j (u e x)

theorem natural_id : IsNatural E u u (fun _ x => x) := by
  intro i j e x
  rfl

theorem natural_comp (f : ∀ i, U i → V i) (g : ∀ i, V i → W i)
    (hf : IsNatural E u v f) (hg : IsNatural E v w g) :
    IsNatural E u w (fun i x => g i (f i x)) := by
  intro i j e x
  rw [hg i j e (f i x), hf i j e x]

theorem natural_pair (f : ∀ i, U i → V i) (g : ∀ i, U i → W i)
    (hf : IsNatural E u v f) (hg : IsNatural E u w g) :
    IsNatural E u (fun e z => (v e z.1, w e z.2)) (fun i x => (f i x, g i x)) := by
  intro i j e x
  change (v e (f i x), w e (g i x)) = (f j (u e x), g j (u e x))
  exact Prod.ext (hf i j e x) (hg i j e x)

theorem natural_fst :
    IsNatural E (fun e (z : V _ × W _) => (v e z.1, w e z.2)) v (fun _ z => z.1) := by
  intro i j e x
  rfl

theorem natural_snd :
    IsNatural E (fun e (z : V _ × W _) => (v e z.1, w e z.2)) w (fun _ z => z.2) := by
  intro i j e x
  rfl

theorem generic_readout (g : I) (a : U g) (f : ∀ i, U i → V i)
    (hf : IsNatural E u v f) (i : I) (x : U i) (e : E g i)
    (he : u e a = x) :
    f i x = v e (f g a) := by
  have h : v e (f g a) = f i (u e a) := hf g i e a
  rw [he] at h
  exact h.symm

theorem generic_determines (g : I) (a : U g) (f h : ∀ i, U i → V i)
    (hf : IsNatural E u v f) (hh : IsNatural E u v h)
    (cover : ∀ i (x : U i), ∃ e : E g i, u e a = x)
    (eqv : f g a = h g a) : f = h := by
  funext i x
  obtain ⟨e, he⟩ := cover i x
  rw [generic_readout E u v g a f hf i x e he,
      generic_readout E u v g a h hh i x e he, eqv]

omit E u v w
theorem generic_eval_inverse {G : Type} {X : G → Type} {Y : G → Type}
    (g : G) (a : X g) (mk : Y g → ∀ i, X i → Y i)
    (h : ∀ y, mk y g a = y) : Function.Injective mk := by
  intro y z e
  have q := congrFun (congrFun e g) a
  simpa only [h] using q

end Natural

section Generic
variable {I : Type} {U V : I → Type}
variable (E : I → I → Type)
variable (u : ∀ {i j}, E i j → U i → U j)
variable (v : ∀ {i j}, E i j → V i → V j)
variable {G : Type} (m : G → I) (a : ∀ g, U (m g))

def CompatibleValues (b : ∀ g, V (m g)) : Prop :=
  ∀ g h i (e : E (m g) i) (e' : E (m h) i),
    u e (a g) = u e' (a h) → v e (b g) = v e' (b h)

theorem natural_readouts_compatible (f : ∀ i, U i → V i)
    (hf : IsNatural E u v f) :
    CompatibleValues E u v m a (fun g => f (m g) (a g)) := by
  intro g h i e e' he
  have h1 : v e (f (m g) (a g)) = f i (u e (a g)) := hf (m g) i e (a g)
  have h2 : v e' (f (m h) (a h)) = f i (u e' (a h)) := hf (m h) i e' (a h)
  exact h1.trans ((congrArg (f i) he).trans h2.symm)

noncomputable def decodeFamily (b : ∀ g, V (m g))
    (cover : ∀ i (x : U i), ∃ p : Σ g, E (m g) i, u p.2 (a p.1) = x) :
    ∀ i, U i → V i := fun i x =>
  let p := Classical.choose (cover i x)
  v p.2 (b p.1)

theorem decode_agrees (b : ∀ g, V (m g))
    (cover : ∀ i (x : U i), ∃ p : Σ g, E (m g) i, u p.2 (a p.1) = x)
    (hb : CompatibleValues E u v m a b)
    (g : G) (i : I) (e : E (m g) i) (x : U i) (he : u e (a g) = x) :
    decodeFamily E u v m a b cover i x = v e (b g) := by
  unfold decodeFamily
  let p := Classical.choose (cover i x)
  have hp : u p.2 (a p.1) = x := Classical.choose_spec (cover i x)
  exact hb p.1 g i p.2 e (hp.trans he.symm)

theorem decode_natural (b : ∀ g, V (m g))
    (cover : ∀ i (x : U i), ∃ p : Σ g, E (m g) i, u p.2 (a p.1) = x)
    (hb : CompatibleValues E u v m a b)
    (comp : ∀ {i j k}, E j k → E i j → E i k)
    (u_comp : ∀ i j k (d : E j k) (e : E i j) x,
      u (comp d e) x = u d (u e x))
    (v_comp : ∀ i j k (d : E j k) (e : E i j) x,
      v (comp d e) x = v d (v e x)) :
    IsNatural E u v (decodeFamily E u v m a b cover) := by
  intro i j d x
  obtain ⟨⟨g,e⟩,he⟩ := cover i x
  have hce : u (comp d e) (a g) = u d x := by
    rw [u_comp,he]
  change v d (decodeFamily E u v m a b cover i x) =
      decodeFamily E u v m a b cover j (u d x)
  rw [decode_agrees E u v m a b cover hb g i e x he,
      decode_agrees E u v m a b cover hb g j (comp d e) (u d x) hce,v_comp]

theorem decode_generic (b : ∀ g, V (m g))
    (cover : ∀ i (x : U i), ∃ p : Σ g, E (m g) i, u p.2 (a p.1) = x)
    (hb : CompatibleValues E u v m a b)
    (ident : ∀ i, E i i)
    (ui : ∀ i x, u (ident i) x = x)
    (vi : ∀ i x, v (ident i) x = x) (g : G) :
    decodeFamily E u v m a b cover (m g) (a g) = b g := by
  rw [decode_agrees E u v m a b cover hb g (m g) (ident (m g)) (a g) (ui _ _),vi]

theorem decode_recovers_natural (f : ∀ i, U i → V i)
    (hf : IsNatural E u v f)
    (cover : ∀ i (x : U i), ∃ p : Σ g, E (m g) i, u p.2 (a p.1) = x) :
    decodeFamily E u v m a (fun g => f (m g) (a g)) cover = f := by
  funext i x
  obtain ⟨⟨g,e⟩,he⟩ := cover i x
  rw [decode_agrees E u v m a _ cover (natural_readouts_compatible E u v m a f hf) g i e x he]
  exact (generic_readout E u v (m g) (a g) f hf i x e he).symm

end Generic

section CutClosure
variable {α : Type}

def cutClose (cuts : Set (Set α)) (S : Set α) : Set α :=
  {x | ∀ T ∈ cuts, S ⊆ T → x ∈ T}

theorem le_cutClose (cuts : Set (Set α)) (S : Set α) : S ⊆ cutClose cuts S := by
  intro x hx T hT hs
  exact hs hx

theorem cutClose_mono (cuts : Set (Set α)) {S T : Set α} (h : S ⊆ T) :
    cutClose cuts S ⊆ cutClose cuts T := by
  intro x hx H hH hT
  exact hx H hH (h.trans hT)

theorem cutClose_le_cut (cuts : Set (Set α)) {S T : Set α} (ht : T ∈ cuts)
    (hs : S ⊆ T) : cutClose cuts S ⊆ T := by
  intro x hx
  exact hx T ht hs

theorem cutClose_cut (cuts : Set (Set α)) {T : Set α} (ht : T ∈ cuts) :
    cutClose cuts T = T := by
  exact Set.Subset.antisymm (cutClose_le_cut cuts ht (by rfl)) (le_cutClose cuts T)

theorem cutClose_idem (cuts : Set (Set α)) (S : Set α) :
    cutClose cuts (cutClose cuts S) = cutClose cuts S := by
  apply Set.Subset.antisymm
  · intro x hx T hT hS
    exact hx T hT (cutClose_le_cut cuts hT hS)
  · exact le_cutClose cuts _

theorem cutClose_antitone {A B : Set (Set α)} (h : A ⊆ B) (S : Set α) :
    cutClose B S ⊆ cutClose A S := by
  intro x hx T ht hs
  exact hx T (h ht) hs

theorem cutClose_characterizes_inclusion (cuts : Set (Set α)) (A B : Set α) :
    A ⊆ cutClose cuts B ↔ ∀ T ∈ cuts, B ⊆ T → A ⊆ T := by
  constructor
  · intro h T hT hB
    exact h.trans (cutClose_le_cut cuts hT hB)
  · intro h x hx T hT hB
    exact h T hT hB hx

theorem cutClose_equal_iff_profile (cuts : Set (Set α)) (A B : Set α) :
    cutClose cuts A = cutClose cuts B ↔ ∀ T ∈ cuts, (A ⊆ T ↔ B ⊆ T) := by
  constructor
  · intro h T hT
    constructor
    · intro ha
      apply (le_cutClose cuts B).trans
      rw [← h]
      exact cutClose_le_cut cuts hT ha
    · intro hb
      apply (le_cutClose cuts A).trans
      rw [h]
      exact cutClose_le_cut cuts hT hb
  · intro h
    ext x
    constructor
    · intro hx T hT hb
      exact hx T hT ((h T hT).mpr hb)
    · intro hx T hT ha
      exact hx T hT ((h T hT).mp ha)

def Stable (ctx : Set (α → α)) (k : Set α → Set α) : Prop :=
  ∀ c ∈ ctx, ∀ S, c '' (k S) ⊆ k (c '' S)

def ClosedFamily (cuts : Set (Set α)) (ctx : Set (α → α)) : Prop :=
  ∀ c ∈ ctx, ∀ T ∈ cuts, c ⁻¹' T ∈ cuts

theorem closedFamily_stable (ctx : Set (α → α)) (cuts : Set (Set α))
    (hc : ClosedFamily cuts ctx) : Stable ctx (cutClose cuts) := by
  intro c hC S y hy T hT hST
  obtain ⟨x, hx, rfl⟩ := hy
  apply hx (c ⁻¹' T) (hc c hC T hT)
  intro z hz
  exact hST ⟨z, hz, rfl⟩

def saturated (ctx : Set (α → α)) (cuts : Set (Set α)) : Set (Set α) :=
  {T | ∃ c ∈ ctx, ∃ H ∈ cuts, T = c ⁻¹' H}

theorem saturation_contains (ctx : Set (α → α)) (cuts : Set (Set α))
    (hid : id ∈ ctx) : cuts ⊆ saturated ctx cuts := by
  intro T hT
  exact ⟨id, hid, T, hT, rfl⟩

theorem saturation_closed (ctx : Set (α → α)) (cuts : Set (Set α))
    (hcomp : ∀ c ∈ ctx, ∀ d ∈ ctx, d ∘ c ∈ ctx) :
    ClosedFamily (saturated ctx cuts) ctx := by
  intro c hC T hT
  obtain ⟨d, hd, H, hH, rfl⟩ := hT
  exact ⟨d ∘ c, hcomp c hC d hd, H, hH, rfl⟩

theorem saturation_stable (ctx : Set (α → α)) (cuts : Set (Set α))
    (hcomp : ∀ c ∈ ctx, ∀ d ∈ ctx, d ∘ c ∈ ctx) :
    Stable ctx (cutClose (saturated ctx cuts)) :=
  closedFamily_stable ctx _ (saturation_closed ctx cuts hcomp)

theorem saturated_fixed_primitive (ctx : Set (α → α)) (cuts : Set (Set α))
    (hid : id ∈ ctx) {T : Set α} (ht : T ∈ cuts) :
    cutClose (saturated ctx cuts) T = T :=
  cutClose_cut _ (saturation_contains ctx cuts hid ht)

theorem stable_preserves_preimage (ctx : Set (α → α)) (k : Set α → Set α)
    (ext : ∀ S, S ⊆ k S) (mono : Monotone k) (stable : Stable ctx k)
    {c : α → α} (hc : c ∈ ctx) {T : Set α} (ht : k T = T) :
    k (c ⁻¹' T) = c ⁻¹' T := by
  apply Set.Subset.antisymm _ (ext _)
  intro x hx
  have h₁ := stable c hc (c ⁻¹' T) (show c x ∈ c '' k (c ⁻¹' T) from ⟨x,hx,rfl⟩)
  have sub : c '' (c ⁻¹' T) ⊆ T := by
    rintro y ⟨z,hz,rfl⟩
    exact hz
  have h₂ := mono sub h₁
  rw [ht] at h₂
  exact h₂

theorem greatest_observational (ctx : Set (α → α)) (cuts : Set (Set α))
    (k : Set α → Set α) (ext : ∀ S, S ⊆ k S) (mono : Monotone k)
    (stable : Stable ctx k) (fix : ∀ T ∈ cuts, k T = T) (S : Set α) :
    k S ⊆ cutClose (saturated ctx cuts) S := by
  intro x hx T hT hS
  obtain ⟨c,hc,H,hH,rfl⟩ := hT
  have h := mono hS hx
  rw [stable_preserves_preimage ctx k ext mono stable hc (fix H hH)] at h
  exact h

theorem closure_test_exact (k : Set α → Set α) (ext : ∀ S, S ⊆ k S)
    (mono : Monotone k) (T : Set α) :
    k T = T ↔ ∀ S, (k S ⊆ T ↔ S ⊆ T) := by
  constructor
  · intro h S
    constructor
    · intro hS
      exact (ext _).trans hS
    · intro hS
      simpa only [h] using mono hS
  · intro h
    exact Set.Subset.antisymm ((h T).mpr (by rfl)) (ext T)

def RuleCuts (ctx : Set (α → α)) (rules : Set (Set α × Set α)) : Set (Set α) :=
  {H | ∀ p ∈ rules, ∀ c ∈ ctx, c '' p.2 ⊆ H → c '' p.1 ⊆ H}

theorem ruleCuts_closed (ctx : Set (α → α)) (rules : Set (Set α × Set α))
    (hcomp : ∀ c ∈ ctx, ∀ d ∈ ctx, d ∘ c ∈ ctx) :
    ClosedFamily (RuleCuts ctx rules) ctx := by
  intro d hd T ht p hp c hc hB y hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hi : (d ∘ c) '' p.2 ⊆ T := by
    rintro z ⟨b,hb,rfl⟩
    exact hB ⟨b,hb,rfl⟩
  exact ht p hp (d ∘ c) (hcomp c hc d hd) hi ⟨x,hx,rfl⟩

theorem ruleClosure_stable (ctx : Set (α → α)) (rules : Set (Set α × Set α))
    (hcomp : ∀ c ∈ ctx, ∀ d ∈ ctx, d ∘ c ∈ ctx) :
    Stable ctx (cutClose (RuleCuts ctx rules)) :=
  closedFamily_stable ctx _ (ruleCuts_closed ctx rules hcomp)

theorem ruleClosure_enforces (ctx : Set (α → α)) (rules : Set (Set α × Set α))
    (hid : id ∈ ctx) {A B : Set α} (h : (A,B) ∈ rules) :
    A ⊆ cutClose (RuleCuts ctx rules) B := by
  intro x hx T ht hB
  exact ht (A,B) h id hid (by simpa only [Set.image_id] using hB) ⟨x,hx,rfl⟩

theorem fixed_cut_obeys_rules (ctx : Set (α → α)) (rules : Set (Set α × Set α))
    (k : Set α → Set α) (mono : Monotone k) (stab : Stable ctx k)
    (laws : ∀ p ∈ rules, p.1 ⊆ k p.2)
    {T : Set α} (fix : k T = T) : T ∈ RuleCuts ctx rules := by
  intro p hp c hc hB
  rintro y ⟨x,hx,rfl⟩
  have h₁ := stab c hc p.2 (show c x ∈ c '' k p.2 from ⟨x,laws p hp hx,rfl⟩)
  have h₂ := mono hB h₁
  rw [fix] at h₂
  exact h₂

theorem least_rule_closure (ctx : Set (α → α)) (rules : Set (Set α × Set α))
    (k : Set α → Set α) (ext : ∀ S, S ⊆ k S) (mono : Monotone k)
    (idem : ∀ S, k (k S) = k S) (stab : Stable ctx k)
    (laws : ∀ p ∈ rules, p.1 ⊆ k p.2) (S : Set α) :
    cutClose (RuleCuts ctx rules) S ⊆ k S :=
  cutClose_le_cut _ (fixed_cut_obeys_rules ctx rules k mono stab laws (idem S)) (ext S)

theorem consistent_rules_iff_cuts (ctx : Set (α → α)) (cuts : Set (Set α))
    (rules : Set (Set α × Set α)) :
    (∀ T ∈ cuts, T ∈ RuleCuts ctx rules) ↔
      (∀ p ∈ rules, p.1 ⊆ cutClose (saturated ctx cuts) p.2) := by
  constructor
  · intro h p hp x hx T hT hB
    obtain ⟨c,hc,H,hH,rfl⟩ := hT
    exact h H hH p hp c hc (by rintro y ⟨z,hz,rfl⟩; exact hB hz) ⟨x,hx,rfl⟩
  · intro h T ht p hp c hc hB y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact h p hp hx (c ⁻¹' T) ⟨c,hc,T,ht,rfl⟩ (by intro z hz; exact hB ⟨z,hz,rfl⟩)

theorem consistent_rules_interval (ctx : Set (α → α)) (cuts : Set (Set α))
    (rules : Set (Set α × Set α))
    (hid : id ∈ ctx) (hcomp : ∀ c ∈ ctx, ∀ d ∈ ctx, d ∘ c ∈ ctx) :
    (∀ S, cutClose (RuleCuts ctx rules) S ⊆ cutClose (saturated ctx cuts) S) ↔
      (∀ T ∈ cuts, T ∈ RuleCuts ctx rules) := by
  constructor
  · intro h
    apply (consistent_rules_iff_cuts ctx cuts rules).mpr
    intro p hp
    exact (ruleClosure_enforces ctx rules hid hp).trans (h p.2)
  · intro h
    apply least_rule_closure ctx rules _ (le_cutClose _) (fun _ _ => cutClose_mono _)
      (cutClose_idem _) (saturation_stable ctx cuts hcomp)
    exact (consistent_rules_iff_cuts ctx cuts rules).mp h

theorem interval_exact_test (ctx : Set (α → α)) (cuts : Set (Set α))
    (rules : Set (Set α × Set α)) (hid : id ∈ ctx)
    (k : Set α → Set α) (ext : ∀ S, S ⊆ k S)
    (lo : ∀ S, cutClose (RuleCuts ctx rules) S ⊆ k S)
    (hi : ∀ S, k S ⊆ cutClose (saturated ctx cuts) S) :
    (∀ p ∈ rules, p.1 ⊆ k p.2) ∧ ∀ T ∈ cuts, k T = T := by
  constructor
  · intro p hp
    exact (ruleClosure_enforces ctx rules hid hp).trans (lo p.2)
  · intro T ht
    apply Set.Subset.antisymm _ (ext T)
    have h := hi T
    rw [saturated_fixed_primitive ctx cuts hid ht] at h
    exact h

theorem closure_context_congruence (ctx : Set (α → α)) (k : Set α → Set α)
    (ext : ∀ S, S ⊆ k S) (mono : Monotone k) (idem : ∀ S, k (k S) = k S)
    (stable : Stable ctx k) {c : α → α} (hc : c ∈ ctx) (S : Set α) :
    k (c '' k S) = k (c '' S) := by
  apply Set.Subset.antisymm
  · have h := mono (stable c hc S)
    simpa only [idem] using h
  · apply mono
    exact Set.image_mono (ext S)

theorem separating_cuts_identity (cuts : Set (Set α)) :
    (∀ S, cutClose cuts S = S) ↔ ∀ x, ∃ T ∈ cuts, T = ({x} : Set α)ᶜ := by
  classical
  constructor
  · intro h x
    by_contra hn
    have hx : x ∈ cutClose cuts ({x}ᶜ) := by
      intro T hT hsub
      by_contra hxt
      apply hn
      refine ⟨T,hT,Set.Subset.antisymm ?_ hsub⟩
      intro y hy he
      have hyx : y = x := by simpa using he
      exact hxt (hyx ▸ hy)
    rw [h] at hx
    exact hx rfl
  · intro h S
    apply Set.Subset.antisymm _ (le_cutClose cuts S)
    intro x hx
    by_contra hn
    obtain ⟨T,hT,rfl⟩ := h x
    have hs : S ⊆ ({x} : Set α)ᶜ := by
      intro y hy hyx
      have : y = x := by simpa using hyx
      exact hn (this ▸ hy)
    exact hx _ hT hs rfl

theorem negative_inclusion_possible (lo hi : Set α → Set α)
    (hlohi : ∀ S, lo S ⊆ hi S) (N : Set (Set α × Set α)) :
    (∃ k : Set α → Set α, (∀ S, lo S ⊆ k S) ∧ (∀ S, k S ⊆ hi S) ∧
      ∀ p ∈ N, ¬ p.1 ⊆ k p.2) ↔ ∀ p ∈ N, ¬ p.1 ⊆ lo p.2 := by
  constructor
  · rintro ⟨k,hlo,_,hne⟩ p hp h
    exact hne p hp (h.trans (hlo p.2))
  · intro h
    exact ⟨lo,fun _ => by rfl,hlohi,h⟩

theorem negative_closed_cut (k : Set α → Set α)
    (ext : ∀ S, S ⊆ k S) (mono : Monotone k) (idem : ∀ S, k (k S) = k S)
    (A B : Set α) :
    (¬ A ⊆ k B) ↔ ∃ H : Set α, k H = H ∧ B ⊆ H ∧ ¬ A ⊆ H := by
  constructor
  · intro h
    exact ⟨k B,idem B,ext _,h⟩
  · rintro ⟨H,hh,hB,hA⟩ ha
    apply hA
    have h := mono hB
    rw [hh] at h
    exact ha.trans h

theorem law_separation_identity (ctx : Set (α → α)) (cuts : Set (Set α))
    (rules : Set (Set α × Set α)) :
    (∀ S, cutClose (RuleCuts ctx rules) S = cutClose (saturated ctx cuts) S) ↔
      ∀ S x, x ∉ cutClose (RuleCuts ctx rules) S ↔
        ∃ T ∈ saturated ctx cuts, S ⊆ T ∧ x ∉ T := by
  classical
  constructor
  · intro h S x
    rw [h]
    change (¬ ∀ T ∈ saturated ctx cuts, S ⊆ T → x ∈ T) ↔ _
    push_neg
    rfl
  · intro h S
    ext x
    have h1 := h S x
    have h2 : x ∉ cutClose (saturated ctx cuts) S ↔
        ∃ T ∈ saturated ctx cuts, S ⊆ T ∧ x ∉ T := by
      change (¬ ∀ T ∈ saturated ctx cuts, S ⊆ T → x ∈ T) ↔ _
      push_neg
      rfl
    exact not_iff_not.mp (h1.trans h2.symm)

def binaryImage (mul : α → α → α) (S T : Set α) : Set α :=
  {z | ∃ x ∈ S, ∃ y ∈ T, mul x y = z}

theorem context_binary_compatible (ctx : Set (α → α)) (k : Set α → Set α)
    (mono : Monotone k) (idem : ∀ S, k (k S) = k S)
    (stable : Stable ctx k) (mul : α → α → α)
    (left : ∀ y, (fun x => mul x y) ∈ ctx)
    (right : ∀ x, mul x ∈ ctx) (S T : Set α) :
    binaryImage mul (k S) (k T) ⊆ k (binaryImage mul S T) := by
  have first : binaryImage mul (k S) (k T) ⊆ k (binaryImage mul S (k T)) := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    apply mono (show (fun x => mul x y) '' S ⊆ binaryImage mul S (k T) from by
      rintro a ⟨b,hb,rfl⟩
      exact ⟨b,hb,y,hy,rfl⟩)
    exact stable _ (left y) S ⟨x,hx,rfl⟩
  have second : binaryImage mul S (k T) ⊆ k (binaryImage mul S T) := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    apply mono (show (mul x) '' T ⊆ binaryImage mul S T from by
      rintro a ⟨b,hb,rfl⟩
      exact ⟨x,hx,b,hb,rfl⟩)
    exact stable _ (right x) T ⟨y,hy,rfl⟩
  have h := mono second
  rw [idem] at h
  exact first.trans h

theorem binary_context_necessary (k : Set α → Set α) (ext : ∀ S, S ⊆ k S)
    (mul : α → α → α)
    (compat : ∀ S T, binaryImage mul (k S) (k T) ⊆ k (binaryImage mul S T))
    (y : α) (S : Set α) :
    (fun x => mul x y) '' k S ⊆ k ((fun x => mul x y) '' S) := by
  have h : binaryImage mul S ({y} : Set α) = (fun x => mul x y) '' S := by
    ext z
    constructor
    · rintro ⟨x,hx,u,hu,rfl⟩
      have eq : u = y := hu
      rw [eq]
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,y,rfl,rfl⟩
  rw [← h]
  rintro z ⟨x,hx,rfl⟩
  exact compat S {y} ⟨x,hx,y,ext _ rfl,rfl⟩

end CutClosure

section Local
variable {I A : Type} {B : I → Type}
variable (r : ∀ i, A → B i)
variable (k : ∀ i, Set (B i) → Set (B i))

def localClosure (S : Set A) : Set A :=
  {x | ∀ i, r i x ∈ k i (r i '' S)}

theorem local_ext (ext : ∀ i S, S ⊆ k i S) (S : Set A) :
    S ⊆ localClosure r k S := by
  intro x hx i
  exact ext i _ ⟨x,hx,rfl⟩

theorem local_mono (mono : ∀ i, Monotone (k i)) :
    Monotone (localClosure r k) := by
  intro S T h x hx i
  exact mono i (Set.image_mono h) (hx i)

theorem local_image_le (i : I) (S : Set A) :
    r i '' localClosure r k S ⊆ k i (r i '' S) := by
  rintro y ⟨x,hx,rfl⟩
  exact hx i

theorem local_grade_preserves (ext : ∀ i S, S ⊆ k i S)
    (mono : ∀ i, Monotone (k i)) (idem : ∀ i S, k i (k i S) = k i S)
    (i : I) (S : Set A) : k i (r i '' localClosure r k S) = k i (r i '' S) := by
  apply Set.Subset.antisymm
  · simpa only [idem] using mono i (local_image_le r k i S)
  · exact mono i (Set.image_mono (local_ext r k ext S))

theorem local_idem (ext : ∀ i S, S ⊆ k i S)
    (mono : ∀ i, Monotone (k i)) (idem : ∀ i S, k i (k i S) = k i S)
    (S : Set A) : localClosure r k (localClosure r k S) = localClosure r k S := by
  ext x
  change (∀ i, r i x ∈ k i (r i '' localClosure r k S)) ↔ ∀ i, r i x ∈ k i (r i '' S)
  simp only [local_grade_preserves r k ext mono idem]

theorem local_cap_iff (ext : ∀ i S, S ⊆ k i S)
    (mono : ∀ i, Monotone (k i)) (H : ∀ i, Set (B i))
    (fix : ∀ i, k i (H i) = H i) (S : Set A) :
    S ⊆ {x | ∀ i, r i x ∈ H i} ↔ ∀ i, k i (r i '' S) ⊆ H i := by
  constructor
  · intro h i
    have hi : r i '' S ⊆ H i := by
      rintro y ⟨x,hx,rfl⟩
      exact h hx i
    simpa only [fix] using mono i hi
  · intro h x hx i
    exact h i (ext i _ ⟨x,hx,rfl⟩)

theorem local_tuple_realizable (ext : ∀ i S, S ⊆ k i S)
    (mono : ∀ i, Monotone (k i)) (H : ∀ i, Set (B i))
    (fix : ∀ i, k i (H i) = H i) :
    (∃ S : Set A, ∀ i, k i (r i '' S) = H i) ↔
      ∀ i, k i (r i '' {x | ∀ j, r j x ∈ H j}) = H i := by
  constructor
  · rintro ⟨S,hS⟩ i
    let M : Set A := {x | ∀ j, r j x ∈ H j}
    have sub : S ⊆ M := (local_cap_iff r k ext mono H fix S).mpr (fun j => (hS j).le)
    apply Set.Subset.antisymm
    · exact (local_cap_iff r k ext mono H fix M).mp (by rfl) i
    · rw [← hS i]
      exact mono i (Set.image_mono sub)
  · intro h
    exact ⟨_,h⟩

theorem local_precise_iff_private (ext : ∀ i S, S ⊆ k i S)
    (mono : ∀ i, Monotone (k i)) :
    (∀ S, localClosure r k S = S) ↔
      ∀ x, ∃ i, r i x ∉ k i (r i '' ({x} : Set A)ᶜ) := by
  classical
  constructor
  · intro h x
    by_contra hn
    push_neg at hn
    have hx : x ∈ localClosure r k ({x}ᶜ) := hn
    rw [h] at hx
    exact hx rfl
  · intro h S
    apply Set.Subset.antisymm _ (local_ext r k ext S)
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := h x
    apply hi
    apply mono i (Set.image_mono ?_) (hx i)
    intro y hy he
    have e : y = x := by simpa using he
    exact hn (e ▸ hy)

theorem local_singleton_identity (x y : A) :
    x ∈ localClosure r (fun _ => id) ({y} : Set A) ↔ ∀ i, r i x = r i y := by
  simp only [localClosure, Set.mem_setOf_eq, id, Set.image_singleton, Set.mem_singleton_iff]

theorem local_full_projection_private :
    (∀ S, localClosure r (fun _ => id) S = S) ↔
      ∀ x, ∃ i, ∀ y, r i y = r i x → y = x := by
  classical
  rw [local_precise_iff_private r (fun _ => id) (fun _ _ => by rfl) (fun _ _ _ h => h)]
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := h x
    refine ⟨i,?_⟩
    intro y he
    by_contra hn
    exact hi ⟨y,hn,he⟩
  · intro h x
    obtain ⟨i,hi⟩ := h x
    refine ⟨i,?_⟩
    rintro ⟨y,hy,he⟩
    exact hy (hi y he)

def diag : Set (Bool × Bool) := {x | x.1 = x.2}
def anti : Set (Bool × Bool) := {x | x.1 ≠ x.2}

theorem diag_ne_anti : diag ≠ anti := by
  intro h
  have hh : (false,false) ∈ diag := rfl
  rw [h] at hh
  exact hh rfl

theorem diag_fst : Prod.fst '' diag = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨(x,x),rfl,rfl⟩

theorem anti_fst : Prod.fst '' anti = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨(x,!x),?_,rfl⟩
    cases x <;> simp [anti]

theorem diag_snd : Prod.snd '' diag = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨(x,x),rfl,rfl⟩

theorem anti_snd : Prod.snd '' anti = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨(!x,x),?_,rfl⟩
    cases x <;> simp [anti]

theorem same_marginals_distinct :
    ∃ S T : Set (Bool × Bool), S ≠ T ∧
      Prod.fst '' S = Prod.fst '' T ∧ Prod.snd '' S = Prod.snd '' T :=
  ⟨diag,anti,diag_ne_anti,diag_fst.trans anti_fst.symm,diag_snd.trans anti_snd.symm⟩

end Local

section Support
variable {A : Type}

def Avoids (bad : Set (Set A)) (S : Set A) : Prop :=
  ∀ B ∈ bad, ¬ B ⊆ S

theorem avoids_downward {bad : Set (Set A)} {S T : Set A} (h : S ⊆ T)
    (ht : Avoids bad T) : Avoids bad S := by
  intro B hB hs
  exact ht B hB (hs.trans h)

def IsCandidate (cl : Set A → Set A) (P : Set A) (bad : Set (Set A)) (S : Set A) : Prop :=
  cl S = S ∧ P ⊆ S ∧ Avoids bad S

theorem candidate_least (cl : Set A → Set A) (P : Set A) (bad : Set (Set A))
    (mono : Monotone cl) {S : Set A} (h : IsCandidate cl P bad S) : cl P ⊆ S := by
  rw [← h.1]
  exact mono h.2.1

theorem candidate_exists_iff (cl : Set A → Set A) (P : Set A) (bad : Set (Set A))
    (ext : ∀ S, S ⊆ cl S) (mono : Monotone cl) (idem : ∀ S, cl (cl S) = cl S) :
    (∃ S, IsCandidate cl P bad S) ↔ Avoids bad (cl P) := by
  constructor
  · rintro ⟨S,h⟩
    exact avoids_downward (candidate_least cl P bad mono h) h.2.2
  · intro h
    exact ⟨cl P,idem P,ext P,h⟩

theorem possible_iff (cl : Set A → Set A) (P : Set A) (bad : Set (Set A))
    (ext : ∀ S, S ⊆ cl S) (mono : Monotone cl) (idem : ∀ S, cl (cl S) = cl S)
    (x : A) : (∃ S, IsCandidate cl P bad S ∧ x ∈ S) ↔ Avoids bad (cl (P ∪ {x})) := by
  constructor
  · rintro ⟨S,h,hx⟩
    have hsub : P ∪ {x} ⊆ S := Set.union_subset h.2.1 (by simpa using hx)
    have hh := mono hsub
    rw [h.1] at hh
    exact avoids_downward hh h.2.2
  · intro h
    have hsub := ext (P ∪ {x})
    exact ⟨_, ⟨idem _, (Set.subset_union_left : P ⊆ P ∪ {x}).trans hsub,h⟩,
      hsub (Or.inr rfl)⟩

def Possible (cl : Set A → Set A) (P : Set A) (bad : Set (Set A)) : Set A :=
  {x | ∃ S, IsCandidate cl P bad S ∧ x ∈ S}

theorem candidate_subset_possible (cl : Set A → Set A) (P : Set A) (bad : Set (Set A))
    {S : Set A} (h : IsCandidate cl P bad S) : S ⊆ Possible cl P bad := by
  intro x hx
  exact ⟨S,h,hx⟩

theorem greatest_iff_possible (cl : Set A → Set A) (P : Set A) (bad : Set (Set A)) :
    (∃ S, IsCandidate cl P bad S ∧ ∀ T, IsCandidate cl P bad T → T ⊆ S) ↔
      IsCandidate cl P bad (Possible cl P bad) := by
  constructor
  · rintro ⟨S,h,hgreat⟩
    have eq : S = Possible cl P bad := Set.Subset.antisymm (candidate_subset_possible cl P bad h) (by
      rintro x ⟨T,hT,hx⟩
      exact hgreat T hT hx)
    rw [← eq]
    exact h
  · intro h
    exact ⟨_,h,fun T hT => candidate_subset_possible cl P bad hT⟩

theorem unique_iff_possible_base (cl : Set A → Set A) (P : Set A) (bad : Set (Set A))
    (ext : ∀ S, S ⊆ cl S) (mono : Monotone cl) (idem : ∀ S, cl (cl S) = cl S)
    (hbase : Avoids bad (cl P)) :
    (∀ S, IsCandidate cl P bad S → S = cl P) ↔ Possible cl P bad = cl P := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro x ⟨S,hS,hx⟩
      rw [← h S hS]
      exact hx
    · exact candidate_subset_possible cl P bad ⟨idem _,ext _,hbase⟩
  · intro h S hs
    apply Set.Subset.antisymm _ (candidate_least cl P bad mono hs)
    rw [← h]
    exact candidate_subset_possible cl P bad hs

end Support
end NativeVocabulary
