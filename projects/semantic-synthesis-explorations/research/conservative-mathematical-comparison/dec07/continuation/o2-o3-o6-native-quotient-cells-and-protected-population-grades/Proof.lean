import Mathlib

namespace NativeMark

variable {X C P : Type*}

/-- Cell incidence is not a pairing of observations from different charts. -/
def Seen (E : X → C → Prop) (U : Set X) (c : C) : Prop :=
  ∃ x ∈ U, E x c

def Has (p : X → P) (U : Set X) (t : P) : Prop :=
  ∃ x ∈ U, p x = t

def Pure (E : X → C → Prop) (p : X → P) (c : C) (t : P) : Prop :=
  ∀ y, E y c → p y = t

def Covered (E : X → C → Prop) (p : X → P) : Prop :=
  ∀ x, ∃ c, E x c ∧ Pure E p c (p x)

def Supports (E : X → C → Prop) (p : X → P) : Prop :=
  ∀ U V : Set X, (∀ c, Seen E U c ↔ Seen E V c) →
    ∀ t, Has p U t ↔ Has p V t

theorem has_iff_local (E : X → C → Prop) (p : X → P) (h : Covered E p)
    (U : Set X) (t : P) :
    Has p U t ↔ ∃ c, Seen E U c ∧ Pure E p c t := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨c,hc,hp⟩ := h x
    exact ⟨c,⟨x,hx,hc⟩,hp⟩
  · rintro ⟨c,⟨x,hx,hc⟩,hp⟩
    exact ⟨x,hx,hp x hc⟩

theorem covered_supports (E : X → C → Prop) (p : X → P) (h : Covered E p) :
    Supports E p := by
  intro U V huv t
  rw [has_iff_local E p h U t, has_iff_local E p h V t]
  simp_rw [huv]

theorem supports_covered (E : X → C → Prop) (p : X → P) (h : Supports E p) :
    Covered E p := by
  classical
  intro x
  by_contra hn
  let U : Set X := {y | p y ≠ p x}
  have hh : ∀ c, Seen E (insert x U) c ↔ Seen E U c := by
    intro c
    constructor
    · rintro ⟨y,hy,he⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · by_contra hnone
        apply hn
        refine ⟨c,he,?_⟩
        intro z hz
        by_contra hz'
        exact hnone ⟨z,hz',hz⟩
      · exact ⟨y,hy',he⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨y,Set.mem_insert_of_mem x hy,he⟩
  obtain ⟨y,hy,eq⟩ := (h _ _ hh (p x)).mp ⟨x,Set.mem_insert x U,rfl⟩
  exact hy eq

theorem support_law (E : X → C → Prop) (p : X → P) :
    Supports E p ↔ Covered E p := ⟨supports_covered E p, covered_supports E p⟩

theorem pointwise_of_covered (E : X → C → Prop) (p : X → P)
    (h : Covered E p) (x y : X) (hxy : ∀ c, E x c → E y c) : p y = p x := by
  obtain ⟨c,hc,hp⟩ := h x
  exact hp y (hxy c hc)

theorem split_through_native {A B : Type*} (q : X → A) (r : X → B)
    (onto : Function.Surjective q) (h : ∀ x y, q x = q y → r x = r y) :
    ∃ f : A → B, ∀ x, f (q x) = r x := by
  classical
  let s : A → X := fun a => (onto a).choose
  exact ⟨fun a => r (s a), fun x => h _ _ (onto (q x)).choose_spec⟩

def Local {I : Type*} [Fintype I] (E : X → I → C) {A : Type*} [AddCommMonoid A]
    (f : I → C → A) (x : X) : A := ∑ i, f i (E x i)

theorem local_refine {I C' A : Type*} [Fintype I] [AddCommMonoid A]
    (E : X → I → C) (E' : X → I → C') (a : I → C → C')
    (h : ∀ x i, E' x i = a i (E x i)) (f : I → C' → A) (x : X) :
    Local E' f x = Local E (fun i c => f i (a i c)) x := by
  simp [Local,h]

variable {I : Type*} [Fintype I]

def Budget (E : X → I → C) (p : X → P) [DecidableEq P] (k : ℕ) : Prop :=
  ∃ a : I → C → P → ℕ, ∀ x t, (∑ i, a i (E x i) t) = if p x = t then k else 0

theorem zero_budget (E : X → I → C) (p : X → P) [DecidableEq P] :
    Budget E p 0 := by
  exact ⟨fun _ _ _ => 0,by simp⟩

theorem add_budget (E : X → I → C) (p : X → P) [DecidableEq P] {j k : ℕ}
    (hj : Budget E p j) (hk : Budget E p k) : Budget E p (j+k) := by
  obtain ⟨a,ha⟩ := hj
  obtain ⟨b,hb⟩ := hk
  refine ⟨fun i c t => a i c t + b i c t,?_⟩
  intro x t
  rw [Finset.sum_add_distrib,ha,hb]
  split <;> simp_all

theorem multiple_budget (E : X → I → C) (p : X → P) [DecidableEq P] {k : ℕ}
    (hk : Budget E p k) (m : ℕ) : Budget E p (m*k) := by
  induction m with
  | zero => simpa using zero_budget E p
  | succ m ih => simpa [Nat.succ_mul] using add_budget E p ih hk

theorem cell_zero_off (E : X → I → C) (p : X → P) [DecidableEq P] {k : ℕ}
    (a : I → C → P → ℕ)
    (h : ∀ x t, (∑ i, a i (E x i) t) = if p x = t then k else 0)
    (y : X) (t : P) (neq : p y ≠ t) (i : I) : a i (E y i) t = 0 := by
  have hz := h y t
  rw [if_neg neq] at hz
  have hle : a i (E y i) t ≤ ∑ j, a j (E y j) t :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a j (E y j) t)) (Finset.mem_univ i)
  omega

theorem pos_budget_covers (E : X → I → C) (p : X → P) [DecidableEq P]
    {k : ℕ} (hk : 0 < k) (h : Budget E p k) (x : X) :
    ∃ i, ∀ y, E y i = E x i → p y = p x := by
  classical
  obtain ⟨a,ha⟩ := h
  have pos : ∃ i, a i (E x i) (p x) ≠ 0 := by
    by_contra! hn
    have hh := ha x (p x)
    simp [hn] at hh
    omega
  obtain ⟨i,hi⟩ := pos
  refine ⟨i,fun y hy => ?_⟩
  by_contra np
  have hz := cell_zero_off E p a ha y (p x) np i
  exact hi (hy ▸ hz)

theorem budget_iff_free (E : X → I → C) (p : X → P) [DecidableEq P] (k : ℕ) :
    Budget E p k ↔ ∃ f : I → C → (P → ℕ), ∀ x,
    Local E f x = fun t => if p x = t then k else 0 := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,fun x => funext fun t => ?_⟩
    simpa [Local, Finset.sum_apply] using ha x t
  · rintro ⟨f,hf⟩
    refine ⟨f,fun x t => ?_⟩
    simpa [Local, Finset.sum_apply] using congrFun (hf x) t

theorem budget_decodes {A : Type*} [AddCommMonoid A] [Fintype P] [DecidableEq P]
    (E : X → I → C) (p : X → P) (k : ℕ) (h : Budget E p k)
    (grade : P → A) : ∃ f : I → C → A, ∀ x, Local E f x = k • grade (p x) := by
  classical
  obtain ⟨b,hb⟩ := h
  refine ⟨fun i c => ∑ t, b i c t • grade t,?_⟩
  intro x
  unfold Local
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, (∑ i, b i (E x i) t) • grade t := by
      apply Finset.sum_congr rfl
      intro t _
      have hs (S : Finset I) : (∑ i ∈ S, b i (E x i) t • grade t) = (∑ i ∈ S, b i (E x i) t) • grade t := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [ha,ih,add_nsmul]
      exact hs Finset.univ
    _ = _ := by simp [hb,ite_smul]

theorem criterion_from_all_nat (E : X → I → C) (p : X → P) [DecidableEq P]
    (k : ℕ) (h : ∀ g : P → ℕ, ∃ f : I → C → ℕ, ∀ x, Local E f x = k * g (p x)) :
    Budget E p k := by
  classical
  choose f hf using fun t => h (fun s => if s = t then 1 else 0)
  refine ⟨fun i c t => f t i c,fun x t => ?_⟩
  simpa [Local,mul_ite] using hf t x

theorem integer_factor_total_iff [Fintype P] [DecidableEq P] (E : X → I → C)
    (p : X → P) (k : ℕ) :
    Budget E p k ↔ ∀ g : P → ℕ, ∃ f : I → C → ℕ, ∀ x, Local E f x = k * g (p x) := by
  constructor
  · intro h g
    simpa [nsmul_eq_mul] using budget_decodes E p k h g
  · exact criterion_from_all_nat E p k

theorem copy_link {a b k : ℕ} (ha : a ≤ k) :
    (∃ s : ℕ, a+s=k ∧ b+s=k) ↔ a=b := by
  constructor
  · rintro ⟨s,hs,hs'⟩
    omega
  · rintro rfl
    exact ⟨k-a,by omega,by omega⟩

theorem plus_link {a b c k : ℕ} (hc : c ≤ k) :
    (∃ s : ℕ, a+b+s=k ∧ c+s=k) ↔ a+b=c := by
  constructor
  · rintro ⟨s,hs,hs'⟩
    omega
  · rintro h
    exact ⟨k-c,by omega,by omega⟩

theorem copy_unique {a s t k : ℕ} (h : a+s=k) (j : a+t=k) : s=t := by omega

theorem duplicate_wire {a k : ℕ} (h : a ≤ k) : a + (k-a) = k := by omega

theorem signed_gap_example {a b : ℕ} (h : a + b = 1) : ¬ (a = 1 ∧ b = 1) := by omega

theorem half_denominator (a b c k : ℕ)
    (h1 : a+b=k) (h2 : b+c=k) (h3 : a+c=k) :
    a=b ∧ b=c ∧ k=2*a := by omega

theorem cofinite_example (k : ℕ) : (∃ a b : ℕ, k = 2*a + 3*b) ↔ k ≠ 1 := by
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    by_cases he : k % 2 = 0
    · exact ⟨k/2,0,by omega⟩
    · exact ⟨(k-3)/2,1,by omega⟩

end NativeMark
