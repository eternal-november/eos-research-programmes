import Mathlib
open CategoryTheory
namespace ScalarEffectivity
universe u v
section GroupSubsets
variable {G : Type u} [Group G]
def smul (A B : Set G) : Set G := {g | ∃ a∈A,∃ b∈B,g=a*b}
def rdiv (H F : Set G) : Set G := {g | ∀ f∈F,g*f∈H}
def ldiv (G₀ H : Set G) : Set G := {f | ∀ g∈G₀,g*f∈H}
def Native (K : Subgroup G) (A : Set G) : Prop := A⊆(K : Set G) ∨ A=Set.univ
theorem rdiv_adj (A B H : Set G) : smul A B⊆H ↔ A⊆rdiv H B := by
  constructor
  · intro h a ha b hb
    exact h ⟨a,ha,b,hb,rfl⟩
  · intro h z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    exact h ha b hb
theorem ldiv_adj (A B H : Set G) : smul A B⊆H ↔ B⊆ldiv A H := by
  constructor
  · intro h b hb a ha
    exact h ⟨a,ha,b,hb,rfl⟩
  · intro h z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    exact h hb a ha
theorem rdiv_empty (H : Set G) : rdiv H ∅=Set.univ := by
  ext g
  simp [rdiv]
theorem rdiv_top (F : Set G) : rdiv Set.univ F=Set.univ := by
  ext g
  simp [rdiv]
theorem ldiv_empty (H : Set G) : ldiv ∅ H=Set.univ := by
  ext g
  simp [ldiv]
theorem ldiv_top (F : Set G) : ldiv F Set.univ=Set.univ := by
  ext g
  simp [ldiv]
theorem smul_empty_left (B : Set G) : smul ∅ B=∅ := by
  ext g
  simp [smul]
theorem smul_empty_right (A : Set G) : smul A ∅=∅ := by
  ext g
  simp [smul]
theorem smul_top_left {B : Set G} (h : B.Nonempty) : smul Set.univ B=Set.univ := by
  ext g
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨b,hb⟩ := h
    exact ⟨g*b⁻¹,Set.mem_univ _,b,hb,by group⟩
theorem smul_top_right {A : Set G} (h : A.Nonempty) : smul A Set.univ=Set.univ := by
  ext g
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨a,ha⟩ := h
    exact ⟨a,ha,a⁻¹*g,Set.mem_univ _,by group⟩
theorem rdiv_subgroup (K : Subgroup G) {H F : Set G}
    (hh : H⊆(K : Set G)) (hf : F⊆(K : Set G)) (hne : F.Nonempty) :
    rdiv H F⊆(K : Set G) := by
  intro g hg
  obtain ⟨f,hf0⟩ := hne
  have h1 : g*f∈K := hh (hg f hf0)
  have h2 := K.mul_mem h1 (K.inv_mem (hf hf0))
  simpa using h2
theorem ldiv_subgroup (K : Subgroup G) {H F : Set G}
    (hh : H⊆(K : Set G)) (hf : F⊆(K : Set G)) (hne : F.Nonempty) :
    ldiv F H⊆(K : Set G) := by
  intro g hg
  obtain ⟨f,hf0⟩ := hne
  have h1 : f*g∈K := hh (hg f hf0)
  have h2 := K.mul_mem (K.inv_mem (hf hf0)) h1
  simpa using h2
theorem rdiv_full_denom {H : Set G} (h : H≠Set.univ) : rdiv H Set.univ=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  apply h
  ext z
  constructor
  · intro _; trivial
  · intro _
    have hh := hg (g⁻¹*z) (Set.mem_univ _)
    simpa using hh
theorem ldiv_full_denom {H : Set G} (h : H≠Set.univ) : ldiv Set.univ H=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  apply h
  ext z
  constructor
  · intro _; trivial
  · intro _
    have hh := hg (z*g⁻¹) (Set.mem_univ _)
    simpa using hh
theorem native_bottom (K : Subgroup G) : Native K ∅ := Or.inl (Set.empty_subset _)
theorem native_top (K : Subgroup G) : Native K Set.univ := Or.inr rfl
theorem native_unit (K : Subgroup G) : Native K ({1} : Set G) := by
  refine Or.inl ?_
  simpa using K.one_mem
theorem native_iUnion (K : Subgroup G) {I : Type v} (A : I→Set G)
    (h : ∀ i,Native K (A i)) : Native K (⋃ i,A i) := by
  classical
  by_cases he : ∃ i,A i=Set.univ
  · obtain ⟨i,hi⟩ := he
    right
    apply Set.eq_univ_of_univ_subset
    rw [← hi]
    exact Set.subset_iUnion A i
  · left
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rcases h i with hs|hs
    · exact hs hi
    · exact False.elim (he ⟨i,hs⟩)
theorem native_iInter (K : Subgroup G) {I : Type v} (A : I→Set G)
    (h : ∀ i,Native K (A i)) : Native K (⋂ i,A i) := by
  classical
  by_cases he : ∃ i,A i⊆(K : Set G)
  · obtain ⟨i,hi⟩ := he
    exact Or.inl ((Set.iInter_subset A i).trans hi)
  · right
    apply Set.eq_univ_of_univ_subset
    intro x _
    apply Set.mem_iInter.mpr
    intro i
    rcases h i with hs|hs
    · exact False.elim (he ⟨i,hs⟩)
    · simp [hs]
theorem native_product (K : Subgroup G) {A B : Set G}
    (ha : Native K A) (hb : Native K B) : Native K (smul A B) := by
  rcases ha with ha|rfl
  · rcases hb with hb|rfl
    · left
      rintro g ⟨a,h1,b,h2,rfl⟩
      exact K.mul_mem (ha h1) (hb h2)
    · by_cases hn : A.Nonempty
      · exact Or.inr (smul_top_right hn)
      · rw [Set.not_nonempty_iff_eq_empty.mp hn,smul_empty_left]
        exact native_bottom K
  · by_cases hn : B.Nonempty
    · exact Or.inr (smul_top_left hn)
    · rw [Set.not_nonempty_iff_eq_empty.mp hn,smul_empty_right]
      exact native_bottom K
theorem native_right_residual (K : Subgroup G) {H F : Set G}
    (hh : Native K H) (hf : Native K F) : Native K (rdiv H F) := by
  by_cases htop : H=Set.univ
  · subst H
    exact Or.inr (rdiv_top F)
  by_cases hf0 : F.Nonempty
  · rcases hf with hs|rfl
    · rcases hh with hu|hu
      · exact Or.inl (rdiv_subgroup K hu hs hf0)
      · exact False.elim (htop hu)
    · rw [rdiv_full_denom htop]
      exact native_bottom K
  · rw [Set.not_nonempty_iff_eq_empty.mp hf0,rdiv_empty]
    exact native_top K
theorem native_left_residual (K : Subgroup G) {H F : Set G}
    (hh : Native K H) (hf : Native K F) : Native K (ldiv F H) := by
  by_cases htop : H=Set.univ
  · subst H
    exact Or.inr (ldiv_top F)
  by_cases hf0 : F.Nonempty
  · rcases hf with hs|rfl
    · rcases hh with hu|hu
      · exact Or.inl (ldiv_subgroup K hu hs hf0)
      · exact False.elim (htop hu)
    · rw [ldiv_full_denom htop]
      exact native_bottom K
  · rw [Set.not_nonempty_iff_eq_empty.mp hf0,ldiv_empty]
    exact native_top K
theorem subgroup_top_strict (K : Subgroup G) {g : G} (h : g∉K) :
    (K : Set G)≠Set.univ := by
  intro he
  apply h
  change g∈(K : Set G)
  simp [he]
end GroupSubsets

section Gauge
variable {C : Type u} [Category.{v} C] {A B D : C}
structure Gauge (A B D : C) where
  u : A⟶B
  uinv : B⟶A
  v : B⟶D
  q : A⟶D
  qinv : D⟶A
  uu : u≫uinv=𝟙 A
  iu : uinv≫u=𝟙 B
  qq : q≫qinv=𝟙 A
  iq : qinv≫q=𝟙 D
  uv : u≫v=q
variable (T : Gauge A B D)
structure Copy (T : Gauge A B D) where
  a : A⟶B
  b : B⟶D
  c : A⟶D
  av : a≫T.v=c
  ub : T.u≫b=c
def loop (X : Copy T) : A⟶A := X.a≫T.uinv
theorem gauge_copy01 (X : Copy T) : loop T X≫T.u=X.a := by
  rw [loop,Category.assoc,T.iu,Category.comp_id]
theorem gauge_copy02 (X : Copy T) : loop T X≫T.q=X.c := by
  rw [← T.uv,← Category.assoc,gauge_copy01,X.av]
theorem gauge_copy12 (X : Copy T) : T.uinv≫(loop T X≫T.q)=X.b := by
  rw [gauge_copy02,← X.ub,← Category.assoc,T.iu,Category.id_comp]
theorem gauge_triangle (X Y Z : Copy T) (h : X.a≫Y.b=Z.c) :
    loop T X≫loop T Y=loop T Z := by
  have he : (loop T X≫loop T Y)≫T.q=loop T Z≫T.q := by
    calc
      (loop T X≫loop T Y)≫T.q =
          (loop T X≫T.u)≫(T.uinv≫(loop T Y≫T.q)) := by
        simp only [Category.assoc]
        rw [← Category.assoc T.u T.uinv,T.uu,Category.id_comp]
      _ = X.a≫Y.b := by rw [gauge_copy01,gauge_copy12]
      _ = Z.c := h
      _ = loop T Z≫T.q := (gauge_copy02 T Z).symm
  have hh := congrArg (fun f => f≫T.qinv) he
  simpa only [Category.assoc,T.qq,Category.comp_id] using hh
theorem gauge_unit (X : Copy T) (h : X.a=T.u) : loop T X=𝟙 A := by
  rw [loop,h,T.uu]
theorem gauge_loop_invertible (X : Copy T) (b : B⟶A)
    (h1 : X.a≫b=𝟙 A) (h2 : b≫X.a=𝟙 B) :
    (loop T X)≫(T.u≫b)=𝟙 A ∧ (T.u≫b)≫loop T X=𝟙 A := by
  constructor
  · simp only [loop,Category.assoc]
    rw [← Category.assoc T.uinv T.u,T.iu,Category.id_comp,h1]
  · simp only [loop,Category.assoc]
    rw [← Category.assoc b X.a,h2,Category.id_comp,T.uu]
end Gauge

section Lamps
variable {G : Type u} [Group G] [DecidableEq G]
def lamp (g : G) : G→Bool := fun x=> if x=g then true else false
def zeroLamp : G→Bool := fun _=>false
def toggle (f h : G→Bool) : G→Bool := fun x=> xor (f x) (h x)
def shift (g : G) (f : G→Bool) : G→Bool := fun x=>f (g⁻¹*x)
theorem shift_lamp (g h : G) : shift g (lamp h)=lamp (g*h) := by
  funext x
  simp only [shift,lamp]
  have he : g⁻¹*x=h ↔ x=g*h := by
    constructor
    · intro hh
      calc x = g*(g⁻¹*x) := by group
           _ = g*h := by rw [hh]
    · intro hh
      rw [hh]
      group
  by_cases hp : x=g*h
  · simp [hp,he.mpr hp]
  · have hn : g⁻¹*x≠h := fun hk=>hp (he.mp hk)
    simp [hp,hn]
theorem toggle_self (f : G→Bool) : toggle f f=zeroLamp := by
  funext x
  cases h : f x <;> simp [toggle,zeroLamp,h]
theorem lamp_pair_nonzero {w : G} (h : w≠1) :
    toggle (lamp (1 : G)) (lamp w)≠zeroLamp := by
  intro he
  have hh := congrFun he (1:G)
  have hn : (1:G)≠w := Ne.symm h
  simp [toggle,lamp,zeroLamp,hn] at hh
theorem lamp_pair_zero_iff (w : G) :
    toggle (lamp (1:G)) (lamp w)=zeroLamp ↔ w=1 := by
  constructor
  · intro h
    by_contra hn
    exact lamp_pair_nonzero hn h
  · rintro rfl
    exact toggle_self _
theorem lamp_pair_support (w : G) :
    {x : G | toggle (lamp (1:G)) (lamp w) x = true} ⊆ ({1,w} : Set G) := by
  intro x hx
  by_cases h1 : x=1
  · simp [h1]
  by_cases h2 : x=w
  · exact Set.mem_insert_of_mem 1 (Set.mem_singleton_iff.mpr h2)
  simp [toggle,lamp,h1,h2] at hx
theorem conjugation_relation_collapses (w a t : G)
    (h : t=a⁻¹*w*a*w⁻¹) (hw : w=1) : t=1 := by rw [h,hw]; group
end Lamps

section Rank
theorem strictly_ranked_length (b n : ℕ) (r : Fin (n+1)→ℕ)
    (h : ∀ i,r i<b) (hstep : ∀ i : Fin n,r i.castSucc<r i.succ) : n<b := by
  have hb : ∀ i : Fin (n+1), i.val≤r i := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have ht := hstep i
      have hv : i.succ.val=i.val+1 := rfl
      change i.castSucc.val≤r i.castSucc at ih
      have hw : i.castSucc.val=i.val := rfl
      omega
  exact (hb (Fin.last n)).trans_lt (h (Fin.last n))
theorem bounded_form_length (b cross internal : ℕ)
    (hc : cross<b) (hi : internal≤cross+1) : cross+internal<2*b := by omega
theorem infinite_support_forces_top {L : Type u} [CompleteLattice L]
    (a : ℕ→L) (x : L) (htop : (⨆ n,a n)=⊤)
    (hm : Monotone a) (u : ℕ→ℕ)
    (hunb : ∀ n,∃ i,n≤u i)
    (hx : ∀ i,a (u i)≤x) : x=⊤ := by
  apply top_unique
  rw [← htop]
  apply iSup_le
  intro n
  obtain ⟨i,hi⟩ := hunb n
  exact (hm hi).trans (hx i)
theorem bounded_support_supplier {L : Type u} [Preorder L]
    (a : ℕ→L) (hm : Monotone a) (u : ℕ→ℕ) (N : ℕ)
    (hb : ∀ i,u i≤N) : ∀ i,a (u i)≤a N := fun i=>hm (hb i)
end Rank

section Corners
variable {S : Type u} [Monoid S]
def Corner (e f x : S) : Prop := f*x*e=x
theorem corner_left {e f x : S} (hf : f*f=f) (h : Corner e f x) : f*x=x := by
  rw [← h]
  unfold Corner at h
  rw [← mul_assoc,← mul_assoc,hf]
theorem corner_right {e f x : S} (he : e*e=e) (h : Corner e f x) : x*e=x := by
  rw [← h]
  rw [mul_assoc,he]
theorem corner_id {e : S} (he : e*e=e) : Corner e e e := by
  simp [Corner,he]
theorem corner_product {e f g x y : S}
    (he : e*e=e) (hg : g*g=g) (hx : Corner e f x) (hy : Corner f g y) :
    Corner e g (y*x) := by
  unfold Corner
  rw [← mul_assoc,corner_left hg hy,mul_assoc,corner_right he hx]
end Corners

section Polar
variable {A B : Type u}
def Pol (C : B→Set A) (S : Set A) : Set A := {p | ∀ i,S⊆C i → p∈C i}
theorem pol_extensive (C : B→Set A) (S : Set A) : S⊆Pol C S := by
  intro p hp i hi
  exact hi hp
theorem pol_mono (C : B→Set A) {S T : Set A} (h : S⊆T) : Pol C S⊆Pol C T := by
  intro p hp i hi
  exact hp i (h.trans hi)
theorem pol_column (C : B→Set A) (i : B) : Pol C (C i)=C i :=
  Set.Subset.antisymm (fun _ h=>h i (Set.Subset.refl _)) (pol_extensive C _)
theorem pol_idempotent (C : B→Set A) (S : Set A) : Pol C (Pol C S)=Pol C S := by
  apply Set.Subset.antisymm _ (pol_extensive C _)
  intro p hp i hi
  exact hp i ((pol_mono C hi).trans (le_of_eq (pol_column C i)))
theorem pol_principal (C : B→Set A) (p : A) (D : Set A)
    (i : B) (hi : C i=D) (hp : p∈D)
    (hleast : ∀ j,p∈C j→D⊆C j) : Pol C {p}=D := by
  apply Set.Subset.antisymm
  · intro x hx
    have he : {p}⊆C i := by simpa [hi] using hp
    simpa only [hi] using hx i he
  · intro x hx j hj
    exact hleast j (hj (by simp)) hx
theorem section_compatibility {M N I J : Type u}
    (C : I→Set M) (D : J→Set N) (act : M→N→N)
    (h1 : ∀ i p,∃ j, D j={t | act p t∈D i})
    (h2 : ∀ i t,∃ j, C j={p | act p t∈D i})
    (S : Set M) (T : Set N)
    (p : M) (t : N) (hp : p∈Pol C S) (ht : t∈Pol D T) :
    act p t∈Pol D {z | ∃ a∈S,∃ b∈T,z=act a b} := by
  intro i hi
  obtain ⟨j,hj⟩ := h2 i t
  have hs : S⊆C j := by
    intro a ha
    rw [hj]
    obtain ⟨k,hk⟩ := h1 i a
    have hT : T⊆D k := by
      intro b hb
      rw [hk]
      exact hi ⟨a,ha,b,hb,rfl⟩
    have hmem := ht k hT
    simpa only [hk,Set.mem_setOf_eq] using hmem
  have hmem := hp j hs
  simpa only [hj,Set.mem_setOf_eq] using hmem
theorem no_strict_upset_chain {P : Type u} [Preorder P]
    (wqo : ∀ f : ℕ→P,∃ i j,i<j ∧ f i≤f j)
    (U : ℕ→Set P) (hu : ∀ n,IsUpperSet (U n))
    (hm : Monotone U) : ¬ (∀ n,U n⊂U (n+1)) := by
  classical
  intro hs
  have hex : ∀ n, ∃ x, x∈U (n+1) ∧ x∉U n := by
    intro n
    by_contra hn
    apply (ne_of_lt (hs n)) _
    apply Set.Subset.antisymm (hm (Nat.le_succ n))
    intro x hx
    by_contra hb
    exact hn ⟨x,hx,hb⟩
  choose x hx hn using hex
  obtain ⟨i,j,hij,hxij⟩ := wqo x
  have hi : x i∈U j := hm (Nat.succ_le_of_lt hij) (hx i)
  exact hn j (hu j hxij hi)
end Polar
end ScalarEffectivity
