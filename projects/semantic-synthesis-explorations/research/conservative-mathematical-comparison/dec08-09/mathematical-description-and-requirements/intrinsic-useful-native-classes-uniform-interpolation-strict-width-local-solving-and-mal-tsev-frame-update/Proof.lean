import Mathlib
namespace NativeInterpolation
open Set
universe u v w z
variable {S : Type u} {A : S → Type v} {O : Type w} {arity : O → Nat}
inductive Term (arity : O → Nat) (k : Nat) : Type w
  | var : Fin k → Term arity k
  | app : (o : O) → (Fin (arity o) → Term arity k) → Term arity k
def Eval (op : (o : O) → (s : S) → (Fin (arity o) → A s) → A s)
    (s : S) {k : Nat} (e : Fin k → A s) : Term arity k → A s
  | .var j => e j
  | .app o t => op o s (fun j => Eval op s e (t j))
variable (op : (o : O) → (s : S) → (Fin (arity o) → A s) → A s)
def ProductEval {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) (t : Term arity k) :
    (i : I) → A (sort i) := fun i => Eval op (sort i) (fun j => g j i) t
def Closed {I : Type z} (sort : I → S) (R : Set ((i : I) → A (sort i))) :=
  ∀ o (g : Fin (arity o) → (i : I) → A (sort i)),
    (∀ j, g j ∈ R) → (fun i => op o (sort i) (fun j => g j i)) ∈ R
theorem term_mem {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) {R : Set ((i : I) → A (sort i))}
    (hR : Closed op sort R) (hG : ∀ j, g j ∈ R) (t : Term arity k) :
    ProductEval op sort g t ∈ R := by
  induction t with
  | var j => exact hG j
  | app o t ih => exact hR o (fun j => ProductEval op sort g (t j)) ih
def Generated {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) : Set ((i : I) → A (sort i)) :=
  {a | ∃ t : Term arity k, ProductEval op sort g t = a}
theorem generators_mem {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) (j : Fin k) :
    g j ∈ Generated op sort g := by
  exact ⟨.var j,rfl⟩
theorem generated_closed {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) : Closed op sort (Generated op sort g) := by
  classical
  intro o f hf
  choose t ht using hf
  refine ⟨.app o t,?_⟩
  funext i
  change op o (sort i) (fun j => ProductEval op sort g (t j) i) =
    op o (sort i) (fun j => f j i)
  simp_rw [ht]
theorem generated_least {I : Type z} (sort : I → S) {k : Nat}
    (g : Fin k → (i : I) → A (sort i)) {R : Set ((i : I) → A (sort i))}
    (hR : Closed op sort R) (hG : ∀ j, g j ∈ R) :
    Generated op sort g ⊆ R := by
  rintro _ ⟨t,rfl⟩
  exact term_mem op sort g hR hG t
theorem product_eval_reindex {I J : Type z} (sort : I → S) (f : J → I) {k}
    (g : Fin k → (i : I) → A (sort i)) (t : Term arity k) :
    ProductEval op (sort ∘ f) (fun j a => g j (f a)) t =
      fun a => ProductEval op sort g t (f a) := rfl
theorem universal_protocol_iff {I : Type z} (sort : I → S) {k}
    (g : Fin k → (i : I) → A (sort i)) (h : (i : I) → A (sort i)) :
    h ∈ Generated op sort g ↔
      ∀ (J : Type z) (f : J → I) (R : Set ((j : J) → A (sort (f j)))),
        Closed op (sort ∘ f) R →
        (∀ l, (fun j => g l (f j)) ∈ R) → (fun j => h (f j)) ∈ R := by
  constructor
  · rintro ⟨t,rfl⟩ J f R hR hG
    exact term_mem op (sort ∘ f) _ hR hG t
  · intro H
    exact H I id (Generated op sort g) (generated_closed op sort g)
      (generators_mem op sort g)
theorem finite_protocol_suff {I : Type z} (sort : I → S) {k}
    (g : Fin k → (i : I) → A (sort i)) (h : (i : I) → A (sort i))
    (localTerm : ∀ (J : Type z) [Finite J] (f : J → I),
      (fun j => h (f j)) ∈ Generated op (sort ∘ f) (fun l j => g l (f j))) :
    ∀ (J : Type z) [Finite J] (f : J → I) (R : Set ((j : J) → A (sort (f j)))),
        Closed op (sort ∘ f) R →
        (∀ l, (fun j => g l (f j)) ∈ R) → (fun j => h (f j)) ∈ R := by
  intro J _ f R hR hG
  exact generated_least op _ _ hR hG (localTerm J f)
theorem finite_protocol_necessary {I : Type z} (sort : I → S) {k}
    (g : Fin k → (i : I) → A (sort i)) (h : (i : I) → A (sort i))
    (univ : ∀ (J : Type z) [Finite J] (f : J → I) (R : Set ((j : J) → A (sort (f j)))),
        Closed op (sort ∘ f) R →
        (∀ l, (fun j => g l (f j)) ∈ R) → (fun j => h (f j)) ∈ R) :
    ∀ (J : Type z) [Finite J] (f : J → I),
      (fun j => h (f j)) ∈ Generated op (sort ∘ f) (fun l j => g l (f j)) := by
  intro J _ f
  exact univ J f _ (generated_closed op (sort ∘ f) _)
    (generators_mem op (sort ∘ f) _)
def Determined {I : Type z} (sort : I → S) {k}
    (known : I → Fin k → Prop) (obs : (i : I) → Fin k → A (sort i))
    (target : (i : I) → A (sort i)) (t : Term arity k) :=
  ∀ i (e : Fin k → A (sort i)),
    (∀ j, known i j → e j = obs i j) → Eval op (sort i) e t = target i
theorem actual_local_extension_assembly {I J : Type z} (sort : I → S)
    (f : J → I) {k} (known : I → Fin k → Prop)
    (obs : (i : I) → Fin k → A (sort i)) (target : (i : I) → A (sort i))
    (t : Term arity k) (det : Determined op sort known obs target t)
    (R : Set ((j : J) → A (sort (f j)))) (hR : Closed op (sort ∘ f) R)
    (exts : Fin k → (j : J) → A (sort (f j))) (hex : ∀ l, exts l ∈ R)
    (agree : ∀ l j, known (f j) l → exts l j = obs (f j) l) :
    (fun j => target (f j)) ∈ R := by
  have hm := term_mem op (sort ∘ f) exts hR hex t
  have eq : ProductEval op (sort ∘ f) exts t = fun j => target (f j) := by
    funext j
    exact det (f j) (fun l => exts l j) (fun l hl => agree l j hl)
  rwa [eq] at hm
def Scenario {I : Type z} (sort : I → S) {k}
    (known : I → Fin k → Prop) (obs : (i : I) → Fin k → A (sort i)) :=
  Σ i : I, {e : Fin k → A (sort i) // ∀ j, known i j → e j = obs i j}
theorem determined_iff_table {I : Type z} (sort : I → S) {k}
    (known : I → Fin k → Prop) (obs : (i : I) → Fin k → A (sort i))
    (target : (i : I) → A (sort i)) :
    (∃ t : Term arity k, Determined op sort known obs target t) ↔
    (fun u : Scenario sort known obs => target u.1) ∈
      Generated op (fun u : Scenario sort known obs => sort u.1)
        (fun j u => u.2.1 j) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    funext u
    exact ht u.1 u.2.1 u.2.2
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    intro i e he
    exact congrFun ht ⟨i,e,he⟩
section Transport
variable {B : S → Type z}
variable (opB : (o : O) → (s : S) → (Fin (arity o) → B s) → B s)
variable (q : (s : S) → A s → B s)
theorem term_natural (comm : ∀ o s (e : Fin (arity o) → A s),
    q s (op o s e) = opB o s (fun j => q s (e j)))
    (s : S) {k} (e : Fin k → A s) (t : Term arity k) :
    q s (Eval op s e t) = Eval opB s (fun j => q s (e j)) t := by
  induction t with
  | var j => rfl
  | app o ts ih =>
    change q s (op o s (fun j => Eval op s e (ts j))) =
      opB o s (fun j => Eval opB s (fun i => q s (e i)) (ts j))
    rw [comm]
    simp_rw [ih]
end Transport
end NativeInterpolation


namespace NativeStrictWidth
open Set
universe u v
variable {I : Type u} [DecidableEq I] {A : I → Type v}
abbrev Rec (A : I → Type v) := (i : I) → A i
def Agree (U : Finset I) (a b : Rec A) :=
  ∀ i ∈ U, a i = b i
def Good (R : Finset I → Set (Rec A)) (k : ℕ) (U : Finset I) (a : Rec A) :=
  ∀ V ⊆ U, V.card ≤ k → a ∈ R V
def Locality (R : Finset I → Set (Rec A)) (k : ℕ) :=
  ∀ U, U.card ≤ k+1 → ∀ a b : Rec A, a ∈ R U → Agree U a b → b ∈ R U
def Coherent (R : Finset I → Set (Rec A)) (k : ℕ) :=
  ∀ U V : Finset I, U.card ≤ k+1 → V.card ≤ k+1 →
    ∀ a ∈ R U, ∃ b ∈ R V, Agree (U ∩ V) a b
def NEU (k : ℕ) (nu : (i : I) → (Fin (k+1) → A i) → A i) :=
  ∀ i (x : A i) (e : Fin (k+1) → A i) (j : Fin (k+1)),
    (∀ l, l ≠ j → e l = x) → nu i e = x
def NClosed (R : Finset I → Set (Rec A)) (k : ℕ)
    (nu : (i : I) → (Fin (k+1) → A i) → A i) :=
  ∀ U, U.card ≤ k+1 → ∀ f : Fin (k+1) → Rec A,
    (∀ l, f l ∈ R U) → (fun i => nu i (fun l => f l i)) ∈ R U
omit [DecidableEq I] in
theorem good_restrict {R : Finset I → Set (Rec A)} {k : ℕ}
    {S T : Finset I} {a : Rec A} (h : Good R k T a) (hs : S ⊆ T) :
    Good R k S a := by
  intro U hU hc
  exact h U (hU.trans hs) hc
theorem local_project {R : Finset I → Set (Rec A)} {k : ℕ}
    (loc : Locality R k) (coh : Coherent R k)
    {U V : Finset I} (hUV : V ⊆ U) (hc : U.card ≤ k+1) (a : Rec A)
    (ha : a ∈ R U) : a ∈ R V := by
  have hV : V.card ≤ k+1 := (Finset.card_le_card hUV).trans hc
  obtain ⟨b,hb,hab⟩ := coh U V hc hV a ha
  apply loc V hV b a hb
  intro i hi
  exact (hab i (Finset.mem_inter.mpr ⟨hUV hi,hi⟩)).symm
theorem good_from_local {R : Finset I → Set (Rec A)} {k : ℕ}
    (loc : Locality R k) (coh : Coherent R k)
    {U : Finset I} (hc : U.card ≤ k+1) {a : Rec A} (ha : a ∈ R U) :
    Good R k U a := by
  intro V hv _
  exact local_project loc coh hv hc a ha
theorem strict_width_extend (R : Finset I → Set (Rec A)) (k : ℕ)
    (nu : (i : I) → (Fin (k+1) → A i) → A i)
    (loc : Locality R k) (coh : Coherent R k)
    (hn : NEU k nu) (hcl : NClosed R k nu) (T : Finset I) :
    ∀ (a : Rec A) (v : I), Good R k T a → v ∉ T →
        ∃ b : Rec A, Good R k (insert v T) b ∧ Agree T a b := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro a v ha hv
    by_cases hc : T.card ≤ k
    · have he : (insert v T).card ≤ k+1 := by
        rw [Finset.card_insert_of_notMem hv]
        omega
      obtain ⟨b,hb,hab⟩ := coh T (insert v T) (by omega) he a (ha T Subset.rfl hc)
      refine ⟨b,good_from_local loc coh he hb,?_⟩
      intro i hi
      exact hab i (Finset.mem_inter.mpr ⟨hi,Finset.mem_insert_of_mem hi⟩)
    · have hcard : Fintype.card (Fin (k+1)) ≤ Fintype.card ↥T := by
        simp only [Fintype.card_fin,Fintype.card_coe]
        omega
      obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le hcard
      let e : Fin (k+1) → I := fun j => (inj j).1
      have heT : ∀ j, e j ∈ T := fun j => (inj j).2
      have hEinj : Function.Injective e := fun x y h =>
        inj.injective (Subtype.ext h)
      have hlocal (j : Fin (k+1)) : ∃ b : Rec A,
          Good R k (insert v (T.erase (e j))) b ∧ Agree (T.erase (e j)) a b := by
        exact ih _ (Finset.erase_ssubset (heT j)) a v
          (good_restrict ha (Finset.erase_subset _ _))
          (fun h => hv (Finset.erase_subset _ _ h))
      choose b hb using hlocal
      let out : Rec A := Function.update a v (nu v (fun j => b j v))
      refine ⟨out,?_,?_⟩
      · intro U hU hcU
        by_cases hvU : v ∈ U
        · let K := fun j : Fin (k+1) => U.erase (e j)
          have hK (j : Fin (k+1)) : K j ⊆ insert v (T.erase (e j)) := by
            intro i hi
            obtain ⟨hne,hiU⟩ := Finset.mem_erase.mp hi
            rcases Finset.mem_insert.mp (hU hiU) with eq|hiT
            · exact Finset.mem_insert.mpr (Or.inl eq)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne,hiT⟩))
          have hKU (j : Fin (k+1)) : K j ⊆ U := Finset.erase_subset _ _
          have hkCard (j : Fin (k+1)) : (K j).card ≤ k :=
            (Finset.card_le_card (hKU j)).trans hcU
          have hC (j : Fin (k+1)) : ∃ c : Rec A, c ∈ R U ∧ Agree (K j ∩ U) (b j) c := by
            exact coh (K j) U (by have := hkCard j; omega) (by omega)
              (b j) ((hb j).1 (K j) (hK j) (hkCard j))
          choose c hC using hC
          let mixed : Rec A := fun i => nu i (fun j => c j i)
          have hm : mixed ∈ R U := hcl U (by omega) c (fun j => (hC j).1)
          apply loc U (by omega) mixed out hm
          intro i hiU
          by_cases hiv : i = v
          · subst i
            have hvK (j : Fin (k+1)) : v ∈ K j :=
              Finset.mem_erase.mpr ⟨fun ee => hv (ee ▸ heT j),hvU⟩
            have hrow : (fun j => c j v) = fun j => b j v := by
              funext j
              exact ((hC j).2 v (Finset.mem_inter.mpr ⟨hvK j,hvU⟩)).symm
            simp only [mixed,out,Function.update_self,hrow]
          · have hiT : i ∈ T := (Finset.mem_insert.mp (hU hiU)).resolve_left hiv
            have goodcol (j : Fin (k+1)) (hne : i ≠ e j) : c j i = a i := by
              have hiK : i ∈ K j := Finset.mem_erase.mpr ⟨hne,hiU⟩
              have ha1 := (hb j).2 i (Finset.mem_erase.mpr ⟨hne,hiT⟩)
              have ha2 := (hC j).2 i (Finset.mem_inter.mpr ⟨hiK,hiU⟩)
              exact (ha1.trans ha2).symm
            have hvalue : mixed i = a i := by
              by_cases hh : ∃ j, e j = i
              · obtain ⟨j,hj⟩ := hh
                apply hn i (a i) (fun j => c j i) j
                intro l hne
                apply goodcol
                intro e'
                exact hne (hEinj (e'.symm.trans hj.symm))
              · apply hn i (a i) (fun j => c j i) 0
                intro j _
                exact goodcol j (fun ee => hh ⟨j,ee.symm⟩)
            simpa [out,Function.update_of_ne hiv] using hvalue
        · have hUT : U ⊆ T := by
            intro i hi
            rcases Finset.mem_insert.mp (hU hi) with eq|hiT
            · exact False.elim (hvU (eq ▸ hi))
            · exact hiT
          apply loc U (by omega) a out (ha U hUT hcU)
          intro i hi
          have hne : i ≠ v := fun eq => hvU (eq ▸ hi)
          simp [out,Function.update_of_ne hne]
      · intro i hi
        have hne : i ≠ v := fun eq => hv (eq ▸ hi)
        simp [out,Function.update_of_ne hne]

omit [DecidableEq I] in
theorem agree_trans (S : Finset I) {a b c : Rec A}
    (h1 : Agree S a b) (h2 : Agree S b c) : Agree S a c := by
  intro i hi
  exact (h1 i hi).trans (h2 i hi)
theorem extend_finite_set (R : Finset I → Set (Rec A)) (k : ℕ)
    (nu : (i : I) → (Fin (k+1) → A i) → A i)
    (loc : Locality R k) (coh : Coherent R k)
    (hn : NEU k nu) (hcl : NClosed R k nu)
    (T : Finset I) (a : Rec A) (ha : Good R k T a) (extra : Finset I) :
    ∃ b, Good R k (T ∪ extra) b ∧ Agree T a b := by
  classical
  induction extra using Finset.induction_on with
  | empty =>
    exact ⟨a,by simpa using ha,fun _ _ => rfl⟩
  | @insert v extra _ ih =>
    obtain ⟨b,hb,hab⟩ := ih
    have heq : T ∪ insert v extra = insert v (T ∪ extra) := by
      ext i
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    rw [heq]
    by_cases hv : v ∈ T ∪ extra
    · simpa [Finset.insert_eq_of_mem hv] using ⟨b,hb,hab⟩
    · obtain ⟨c,hc,hbc⟩ := strict_width_extend R k nu loc coh hn hcl _ b v hb hv
      exact ⟨c,hc,agree_trans T hab (fun i hi => hbc i (Finset.mem_union_left _ hi))⟩
def ProjectGood (R : Set (Rec A)) (k : ℕ) (T : Finset I) (a : Rec A) :=
  ∀ U ⊆ T, U.card ≤ k → ∃ b ∈ R, Agree U a b
theorem projection_reconstruction (R : Set (Rec A)) (k : ℕ)
    (nu : (i : I) → (Fin (k+1) → A i) → A i)
    (hn : NEU k nu)
    (hcl : ∀ f : Fin (k+1) → Rec A, (∀ j, f j ∈ R) →
      (fun i => nu i (fun j => f j i)) ∈ R)
    (T : Finset I) (a : Rec A) (ha : ProjectGood R k T a) :
    ∃ b ∈ R, Agree T a b := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hc : T.card ≤ k
    · exact ha T Subset.rfl hc
    · have hcard : Fintype.card (Fin (k+1)) ≤ Fintype.card ↥T := by
        simp only [Fintype.card_fin,Fintype.card_coe]
        omega
      obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le hcard
      let e : Fin (k+1) → I := fun j => (inj j).1
      have heT : ∀ j, e j ∈ T := fun j => (inj j).2
      have hEinj : Function.Injective e := fun x y h =>
        inj.injective (Subtype.ext h)
      have hex (j : Fin (k+1)) : ∃ b ∈ R, Agree (T.erase (e j)) a b := by
        apply ih _ (Finset.erase_ssubset (heT j))
        intro U hU hcard
        exact ha U (hU.trans (Finset.erase_subset _ _)) hcard
      choose b hb using hex
      refine ⟨fun i => nu i (fun j => b j i),hcl b (fun j => (hb j).1),?_⟩
      intro i hi
      symm
      by_cases hh : ∃ j, e j = i
      · obtain ⟨j,hj⟩ := hh
        apply hn i (a i) (fun j => b j i) j
        intro l hne
        have hi' : i ≠ e l := fun e' => hne (hEinj (e'.symm.trans hj.symm))
        exact ((hb l).2 i (Finset.mem_erase.mpr ⟨hi',hi⟩)).symm
      · apply hn i (a i) (fun j => b j i) 0
        intro j _
        have hi' : i ≠ e j := fun e' => hh ⟨j,e'.symm⟩
        exact ((hb j).2 i (Finset.mem_erase.mpr ⟨hi',hi⟩)).symm
end NativeStrictWidth



namespace NativeForks
open Set
universe u
inductive Synth {T : Type*} (p : T → T → T → T) (W : Set T) : T → Prop
  | seed {x} (hx : x ∈ W) : Synth p W x
  | combine {x y z} (hx : Synth p W x) (hy : Synth p W y) (hz : Synth p W z) :
      Synth p W (p x y z)
theorem synth_sound {T : Type*} (p : T → T → T → T) (W R : Set T)
    (hs : W ⊆ R) (hc : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, p x y z ∈ R)
    {x : T} (hx : Synth p W x) : x ∈ R := by
  induction hx with
  | seed h => exact hs h
  | combine _ _ _ ih1 ih2 ih3 => exact hc _ ih1 _ ih2 _ ih3
theorem synth_map {T U : Type*} (p : T → T → T → T) (q : U → U → U → U)
    (W : Set T) (V : Set U) (f : T → U)
    (hf : ∀ x y z, f (p x y z) = q (f x) (f y) (f z))
    (hW : ∀ x ∈ W, f x ∈ V) {x : T} (hx : Synth p W x) :
    Synth q V (f x) := by
  induction hx with
  | seed h => exact Synth.seed (hW _ h)
  | combine _ _ _ ih1 ih2 ih3 =>
    rw [hf]
    exact Synth.combine ih1 ih2 ih3
theorem synth_image_lift {T U : Type*} (p : T → T → T → T) (q : U → U → U → U)
    (W : Set T) (f : T → U)
    (hf : ∀ x y z, f (p x y z) = q (f x) (f y) (f z))
    {u : U} (hu : Synth q (f '' W) u) :
    ∃ x, Synth p W x ∧ f x = u := by
  induction hu with
  | seed h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x,Synth.seed hx,rfl⟩
  | combine _ _ _ ih1 ih2 ih3 =>
    obtain ⟨x,hx,ex⟩ := ih1
    obtain ⟨y,hy,ey⟩ := ih2
    obtain ⟨z,hz,ez⟩ := ih3
    exact ⟨p x y z,Synth.combine hx hy hz,by rw [hf,ex,ey,ez]⟩
variable {n : ℕ} {A : Fin n → Type u}
abbrev Rec (A : Fin n → Type u) := (i : Fin n) → A i
def Prefix (k : ℕ) (x y : Rec A) :=
  ∀ i : Fin n, i.val < k → x i = y i
def POp (p : (i : Fin n) → A i → A i → A i → A i) (x y z : Rec A) : Rec A :=
  fun i => p i (x i) (y i) (z i)
def Maltsev (p : (i : Fin n) → A i → A i → A i → A i) :=
  (∀ i x y, p i x y y = x) ∧ (∀ i x y, p i x x y = y)
def Closed (p : (i : Fin n) → A i → A i → A i → A i) (R : Set (Rec A)) :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, POp p x y z ∈ R
def Frame (W R : Set (Rec A)) :=
  W ⊆ R ∧ W.Nonempty ∧
  ∀ i : Fin n, ∀ x y : Rec A, x ∈ R → y ∈ R → Prefix i.val x y →
    ∃ a ∈ W, ∃ b ∈ W, Prefix i.val a b ∧ a i = x i ∧ b i = y i
theorem prefix_symm {k : ℕ} {x y : Rec A} (h : Prefix k x y) : Prefix k y x :=
  fun i hi => (h i hi).symm
theorem prefix_trans {k : ℕ} {x y z : Rec A}
    (h1 : Prefix k x y) (h2 : Prefix k y z) : Prefix k x z :=
  fun i hi => (h1 i hi).trans (h2 i hi)
theorem prefix_mono {k l : ℕ} {x y : Rec A} (h : Prefix l x y) (hkl : k ≤ l) :
    Prefix k x y := fun i hi => h i (hi.trans_le hkl)
theorem prefix_full {x y : Rec A} (h : Prefix n x y) : x = y :=
  funext fun i => h i i.isLt
theorem prefix_step (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (j : Fin n) (x y a b : Rec A)
    (hxy : Prefix j.val x y) (hab : Prefix j.val a b)
    (ha : a j = x j) (hb : b j = y j) :
    Prefix (j.val+1) (POp p x a b) y := by
  intro i hi
  by_cases hlt : i.val < j.val
  · change p i (x i) (a i) (b i) = y i
    rw [← hab i hlt,hp.1,hxy i hlt]
  · have he : i = j := Fin.ext (by omega)
    subst i
    change p j (x j) (a j) (b j) = y j
    rw [ha,hb,hp.2]
theorem frame_prefix_generate (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (W R : Set (Rec A)) (hf : Frame W R) (hc : Closed p R)
    (y : Rec A) (hy : y ∈ R) (k : ℕ) (hk : k ≤ n) :
    ∃ x, Synth (POp p) W x ∧ Prefix k x y := by
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hf.2.1
    exact ⟨x,Synth.seed hx,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨x,hx,hpref⟩ := ih (by omega)
    have hxR := synth_sound (POp p) W R hf.1 hc hx
    let j : Fin n := ⟨k,by omega⟩
    obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := hf.2.2 j x y hxR hy hpref
    exact ⟨POp p x a b,Synth.combine hx (Synth.seed ha) (Synth.seed hb),
      prefix_step p hp j x y a b hpref hab ea eb⟩
theorem frame_exact_generation (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (W R : Set (Rec A)) (hf : Frame W R) (hc : Closed p R)
    (x : Rec A) : Synth (POp p) W x ↔ x ∈ R := by
  constructor
  · exact synth_sound (POp p) W R hf.1 hc
  · intro hx
    obtain ⟨y,hy,he⟩ := frame_prefix_generate p hp W R hf hc x hx n le_rfl
    rw [prefix_full he] at hy
    exact hy
def PairOp (p : (i : Fin n) → A i → A i → A i → A i)
    (x y z : Rec A × Rec A) : Rec A × Rec A :=
  (POp p x.1 y.1 z.1,POp p x.2 y.2 z.2)
def PairRel (R : Set (Rec A)) (l : ℕ) : Set (Rec A × Rec A) :=
  {z | z.1 ∈ R ∧ z.2 ∈ R ∧ Prefix l z.1 z.2}
def PairSeed (W : Set (Rec A)) (l : ℕ) : Set (Rec A × Rec A) :=
  PairRel W l
theorem pairrel_closed (p : (i : Fin n) → A i → A i → A i → A i)
    (R : Set (Rec A)) (l : ℕ) (hc : Closed p R) :
    ∀ x ∈ PairRel R l, ∀ y ∈ PairRel R l, ∀ z ∈ PairRel R l,
      PairOp p x y z ∈ PairRel R l := by
  intro x hx y hy z hz
  refine ⟨hc _ hx.1 _ hy.1 _ hz.1,hc _ hx.2.1 _ hy.2.1 _ hz.2.1,?_⟩
  intro j hj
  simp only [PairOp,POp]
  rw [hx.2.2 j hj,hy.2.2 j hj,hz.2.2 j hj]
theorem pairseed_subset (W R : Set (Rec A)) (l : ℕ) (h : W ⊆ R) :
    PairSeed W l ⊆ PairRel R l :=
  fun _ hx => ⟨h hx.1,h hx.2.1,hx.2.2⟩
theorem diagonal_generate (p : (i : Fin n) → A i → A i → A i → A i)
    (W : Set (Rec A)) (l : ℕ) {x : Rec A} (hx : Synth (POp p) W x) :
    Synth (PairOp p) (PairSeed W l) (x,x) := by
  exact synth_map (POp p) (PairOp p) W (PairSeed W l) (fun x => (x,x))
    (fun _ _ _ => rfl) (fun x hx => ⟨hx,hx,fun _ _ => rfl⟩) hx
theorem pair_first_fixed (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (x a : Rec A) : POp p x a a = x := by
  funext i
  exact hp.1 i (x i) (a i)
theorem pair_prefix_generate (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (W R : Set (Rec A)) (hf : Frame W R) (hc : Closed p R)
    (l : ℕ) (x y : Rec A) (hx : x ∈ R) (hy : y ∈ R) (hxy : Prefix l x y)
    (k : ℕ) (hk : l+k ≤ n) :
    ∃ z, Synth (PairOp p) (PairSeed W l) (x,z) ∧ Prefix (l+k) z y := by
  induction k with
  | zero =>
    refine ⟨x,diagonal_generate p W l ((frame_exact_generation p hp W R hf hc x).mpr hx),?_⟩
    simpa using hxy
  | succ k ih =>
    obtain ⟨z,hz,hpref⟩ := ih (by omega)
    have hzR : (x,z) ∈ PairRel R l :=
      synth_sound (PairOp p) (PairSeed W l) (PairRel R l)
        (pairseed_subset W R l hf.1) (pairrel_closed p R l hc) hz
    let j : Fin n := ⟨l+k,by omega⟩
    obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := hf.2.2 j z y hzR.2.1 hy hpref
    have hda : (a,a) ∈ PairSeed W l := ⟨ha,ha,fun _ _ => rfl⟩
    have hab' : (a,b) ∈ PairSeed W l := ⟨ha,hb,prefix_mono hab (by dsimp [j]; omega)⟩
    have hnew := Synth.combine hz (Synth.seed hda) (Synth.seed hab')
    change Synth (PairOp p) (PairSeed W l) (POp p x a a,POp p z a b) at hnew
    rw [pair_first_fixed p hp x a] at hnew
    refine ⟨POp p z a b,hnew,?_⟩
    simpa [j, Nat.add_assoc] using prefix_step p hp j z y a b hpref hab ea eb
theorem pair_exact_generation (p : (i : Fin n) → A i → A i → A i → A i)
    (hp : Maltsev p) (W R : Set (Rec A)) (hf : Frame W R) (hc : Closed p R)
    (l : ℕ) (hl : l ≤ n) (z : Rec A × Rec A) :
    Synth (PairOp p) (PairSeed W l) z ↔ z ∈ PairRel R l := by
  constructor
  · exact synth_sound (PairOp p) (PairSeed W l) (PairRel R l)
      (pairseed_subset W R l hf.1) (pairrel_closed p R l hc)
  · rintro ⟨hx,hy,hxy⟩
    obtain ⟨w,hw,he⟩ := pair_prefix_generate p hp W R hf hc l z.1 z.2
      hx hy hxy (n-l) (by omega)
    have he' : Prefix n w z.2 := by rwa [show l+(n-l)=n by omega] at he
    rwa [prefix_full he'] at hw
end NativeForks


namespace NativeObjectiveReuse
open Set
universe u v w
variable {A : Type u} {B : Type v} {K : Type w}
def ClosedN {T : Type*} {l : ℕ} (m : (Fin l → T) → T) (C : Set T) :=
  ∀ a : Fin l → T, (∀ i, a i ∈ C) → m a ∈ C
def IdemN {T : Type*} {l : ℕ} (m : (Fin l → T) → T) :=
  ∀ x, m (fun _ => x) = x
def PreservesPair {l : ℕ} (m : (Fin l → A) → A) (n : (Fin l → B) → B)
    (R : A → B → Prop) :=
  ∀ x : Fin l → A, ∀ y : Fin l → B, (∀ i, R (x i) (y i)) → R (m x) (n y)
theorem left_slice_closed {l : ℕ} (m : (Fin l → A) → A) (n : (Fin l → B) → B)
    (hn : IdemN n) (R : A → B → Prop) (hR : PreservesPair m n R) (b : B) :
    ClosedN m {a | R a b} := by
  intro x hx
  have h := hR x (fun _ => b) hx
  rwa [hn b] at h
theorem right_slice_closed {l : ℕ} (m : (Fin l → A) → A) (n : (Fin l → B) → B)
    (hm : IdemN m) (R : A → B → Prop) (hR : PreservesPair m n R) (a : A) :
    ClosedN n {b | R a b} := by
  intro y hy
  have h := hR (fun _ => a) y hy
  rwa [hm a] at h
theorem universal_rival_closed {l : ℕ} (m : (Fin l → A) → A) (n : (Fin l → B) → B)
    (hn : IdemN n) (R : A → B → Prop) (hR : PreservesPair m n R) (V : Set B) :
    ClosedN m {a | ∀ b ∈ V, R a b} := by
  intro x hx b hb
  exact left_slice_closed m n hn R hR b x (fun i => hx i b hb)
theorem native_predicate_pullback {l : ℕ} (m : (Fin l → A) → A) (n : (Fin l → B) → B)
    (f : A → B) (h : ∀ x, f (m x) = n (fun i => f (x i)))
    (C : Set B) (hc : ClosedN n C) :
    ClosedN m (f ⁻¹' C) := by
  intro x hx
  change f (m x) ∈ C
  rw [h]
  exact hc _ hx
theorem all_generated_iff_frame (p : B → B → B → B) (W : Set B)
    (T : Set B) (hc : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, p x y z ∈ T) :
    (∀ x, NativeForks.Synth p W x → x ∈ T) ↔ W ⊆ T := by
  constructor
  · intro h x hx
    exact h x (NativeForks.Synth.seed hx)
  · intro h x hx
    exact NativeForks.synth_sound p W T h hc hx
def ClosedTernary {T : Type*} (p : T → T → T → T) (C : Set T) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, p x y z ∈ C
theorem joint_right_slice_ternary (p : A → A → A → A) (q : B → B → B → B)
    (hid : ∀ a, p a a a = a) (R : A → B → Prop)
    (hR : ∀ a a' a'' b b' b'', R a b → R a' b' → R a'' b'' →
      R (p a a' a'') (q b b' b'')) (a : A) : ClosedTernary q {b | R a b} := by
  intro x hx y hy z hz
  simpa [hid a] using hR a a a x y z hx hy hz
theorem exact_frame_optimizers (p : A → A → A → A) (q : B → B → B → B)
    (hid : ∀ a, p a a a = a) (R : A → B → Prop)
    (hR : ∀ a a' a'' b b' b'', R a b → R a' b' → R a'' b'' →
      R (p a a' a'') (q b b' b'')) (W : Set B) (V : Set A) (a : A) :
    (a ∈ V ∧ ∀ b, NativeForks.Synth q W b → R a b) ↔
      a ∈ V ∧ ∀ b ∈ W, R a b := by
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun b hb => h b (NativeForks.Synth.seed hb)⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha, (all_generated_iff_frame q W {b | R a b}
      (joint_right_slice_ternary p q hid R hR a)).mpr h⟩
theorem exact_local_universal {C : K → Type*} {D : K → Type*}
    (aRead : (k : K) → A → C k) (bRead : (k : K) → B → D k)
    (T : (k : K) → C k → D k → Prop)
    (R : A → B → Prop) (hR : ∀ a b, R a b ↔ ∀ k, T k (aRead k a) (bRead k b))
    (V : Set B) (a : A) :
    (∀ b ∈ V, R a b) ↔ ∀ k t, t ∈ bRead k '' V → T k (aRead k a) t := by
  constructor
  · intro h k t ht
    obtain ⟨b,hb,rfl⟩ := ht
    exact (hR a b).mp (h b hb) k
  · intro h b hb
    exact (hR a b).mpr (fun k => h k _ ⟨b,hb,rfl⟩)
theorem feasible_intersection_closed {T : Type*} {l : ℕ}
    (f : (Fin l → T) → T) (C D : Set T)
    (hc : ClosedN f C) (hd : ClosedN f D) :
    ClosedN f (C ∩ D) := fun x hx => ⟨hc x (fun i => (hx i).1),hd x (fun i => (hx i).2)⟩
end NativeObjectiveReuse
