import Mathlib
noncomputable section
namespace JointGuarded
section Tags
variable {D E : Type*} (T : D → Type*) [Unique (Sigma T)]
def pick : D := (default : Sigma T).1


theorem picked_nonempty : Nonempty (T (pick T)) := by
  exact ⟨(default : Sigma T).2⟩

theorem all_tags_equal (d : D) (t : T d) : d = pick T := by
  exact congrArg Sigma.fst (Subsingleton.elim ⟨d,t⟩ (default : Sigma T))

theorem other_tag_empty (d : D) (h : d ≠ pick T) : IsEmpty (T d) := by
  exact ⟨fun t => h (all_tags_equal T d t)⟩

theorem chosen_tag_subsingleton (d : D) : Subsingleton (T d) := by
  constructor
  intro x y
  have h : (⟨d,x⟩ : Sigma T) = ⟨d,y⟩ := Subsingleton.elim _ _
  cases h
  rfl

theorem tag_map_forces_pick (S : D → Type*) [Unique (Sigma S)] (f : ∀ d, T d → S d) : pick T = pick S := by
  obtain ⟨t⟩ := picked_nonempty T
  exact all_tags_equal S (pick T) (f _ t)

omit [Unique (Sigma T)] in
theorem empty_domain_impossible [IsEmpty D] (t : Sigma T) : False := by
  exact isEmptyElim t.1

end Tags

section Guards
variable {V : Type*} {D : V → Type*}
def Guard (S : Set V) := ∀ v : S, D v.1
def Satisfies (x : ∀ v, D v) {S : Set V} (g : Guard (D := D) S) : Prop := ∀ v : S, x v.1 = g v


theorem guard_empty (x : ∀ v, D v) (g : Guard (D := D) (∅ : Set V)) : Satisfies x g := by
  intro ⟨v,hv⟩
  exact False.elim hv

theorem guard_restrict {S : Set V} (x y : ∀ v, D v) (g : Guard (D := D) S) (h : Satisfies x g) (he : ∀ v ∈ S, x v = y v) : Satisfies y g := by
  intro v
  exact (he _ v.2).symm.trans (h v)

theorem guard_failure_mismatch {S : Set V} (x : ∀ v, D v) (g : Guard (D := D) S) (h : ¬ Satisfies x g) : ∃ v : S, x v.1 ≠ g v := by
  classical
  by_contra H
  apply h
  intro v
  by_contra hn
  exact H ⟨v,hn⟩

theorem guard_two_profiles {S : Set V} (x y : ∀ v, D v) (g : Guard (D := D) S) (hx : Satisfies x g) (hy : Satisfies y g) (v : S) : x v.1 = y v.1 := by
  exact (hx v).trans (hy v).symm

end Guards

section GuardedLaw
variable {A B P : Type*}
def timesGuard (f : A → B) (P : Type*) : A × P → B × P := fun w => (f w.1,w.2)


theorem guard_inj_active (f : A → B) (p : P) : Function.Injective (timesGuard f P) ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact congrArg Prod.fst (h (show timesGuard f P (a,p) = timesGuard f P (b,p) by simp [timesGuard,hab]))
  · intro h a b hab
    exact Prod.ext (h (congrArg Prod.fst hab)) (congrArg (fun z : B × P => z.2) hab)

theorem guard_surj_active (f : A → B) (p : P) : Function.Surjective (timesGuard f P) ↔ Function.Surjective f := by
  constructor
  · intro h b
    obtain ⟨a,ha⟩ := h (b,p)
    exact ⟨a.1,congrArg Prod.fst ha⟩
  · intro h b
    obtain ⟨a,ha⟩ := h b.1
    exact ⟨(a,b.2),Prod.ext ha rfl⟩

theorem guard_bij_active (f : A → B) (p : P) : Function.Bijective (timesGuard f P) ↔ Function.Bijective f := by
  simp only [Function.Bijective,guard_inj_active f p,guard_surj_active f p]

theorem guard_bij_inactive (f : A → B) [IsEmpty P] : Function.Bijective (timesGuard f P) := by
  constructor
  · intro a _ _
    exact isEmptyElim a.2
  · intro b
    exact isEmptyElim b.2

theorem guard_surj_inactive (f : A → B) [IsEmpty P] : Function.Surjective (timesGuard f P) := by
  exact (guard_bij_inactive f).2

theorem guard_empty_positive (p : P) (x : A) : Nonempty (A × P) := by
  exact ⟨(x,p)⟩

theorem guard_empty_negative [IsEmpty P] : IsEmpty (A × P) := by
  exact ⟨fun z => isEmptyElim z.2⟩

end GuardedLaw
section Graph
variable {A B G A' B' G' : Type*}
def evalGraph (s : G → A) (hs : Function.Bijective s) (t : G → B) : A → B := fun a => t ((Equiv.ofBijective s hs).symm a)


theorem eval_at_graph (s : G → A) (hs : Function.Bijective s) (t : G → B) (g : G) : evalGraph s hs t (s g) = t g := by
  simp [evalGraph]

theorem graph_factor_unique (s : G → A) (hs : Function.Bijective s) (t : G → B) (f : A → B) (h : ∀ g, f (s g) = t g) : f = evalGraph s hs t := by
  funext a
  obtain ⟨g,rfl⟩ := hs.2 a
  exact (h g).trans (eval_at_graph s hs t g).symm

theorem canonical_graph_eval (f : A → B) (a : A) : evalGraph id Function.bijective_id f a = f a := by
  exact eval_at_graph id Function.bijective_id f a

theorem graph_iso_of_both_bij (s : G → A) (hs : Function.Bijective s) (t : G → B) (ht : Function.Bijective t) : Function.Bijective (evalGraph s hs t) := by
  exact ht.comp (Equiv.ofBijective s hs).symm.bijective

theorem graph_naturality (s : G → A) (hs : Function.Bijective s) (t : G → B) (s' : G' → A') (hs' : Function.Bijective s') (t' : G' → B') (a : A → A') (b : B → B') (m : G → G') (h₁ : ∀ g, s' (m g) = a (s g)) (h₂ : ∀ g, t' (m g) = b (t g)) : ∀ x, evalGraph s' hs' t' (a x) = b (evalGraph s hs t x) := by
  intro x
  obtain ⟨g,rfl⟩ := hs.2 x
  rw [←h₁ g,eval_at_graph,eval_at_graph,h₂]

theorem graph_map_forced (s : G → A) (s' : G' → A') (hs' : Function.Injective s') (a : A → A') (m n : G → G') (h₁ : ∀ g, s' (m g) = a (s g)) (h₂ : ∀ g, s' (n g) = a (s g)) : m = n := by
  funext g
  exact hs' ((h₁ g).trans (h₂ g).symm)

theorem graph_map_exists (s : G → A) (s' : G' → A') (hs' : Function.Bijective s') (a : A → A') : ∃! m : G → G', ∀ g, s' (m g) = a (s g) := by
  refine ⟨fun g => (Equiv.ofBijective s' hs').symm (a (s g)), ?_, ?_⟩
  · intro g
    exact (Equiv.ofBijective s' hs').apply_symm_apply _
  · intro m hm
    exact graph_map_forced s s' hs'.1 a m _ hm (fun g => (Equiv.ofBijective s' hs').apply_symm_apply _)

theorem inactive_maps_unique [IsEmpty G] (f g : G → A) : f = g := by
  funext z
  exact isEmptyElim z

theorem inactive_graph_any_target [IsEmpty G] : Nonempty (G → A) := by
  exact ⟨fun g => isEmptyElim g⟩

theorem no_active_to_empty [Nonempty A] [IsEmpty B] (s : G → A) (hs : Function.Surjective s) (t : G → B) : False := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨g,_⟩ := hs a
  exact isEmptyElim (t g)

end Graph

section ProtectedReturns
variable {R B E : Type*}
def oldReturn (p : E → B) (b : B) (f : R → E) (h : ∀ r, p (f r) = b) : R → {e : E // p e = b} := fun r => ⟨f r,h r⟩


theorem old_injective_iff (p : E → B) (b : B) (f : R → E) (h : ∀ r, p (f r) = b) : Function.Injective (oldReturn p b f h) ↔ Function.Injective f := by
  constructor
  · intro hf r s hrs
    exact hf (Subtype.ext hrs)
  · intro hf r s hrs
    exact hf (congrArg Subtype.val hrs)

theorem old_exhaustive_iff (p : E → B) (b : B) (f : R → E) (h : ∀ r, p (f r) = b) : Function.Surjective (oldReturn p b f h) ↔ ∀ e, p e = b → ∃ r, f r = e := by
  constructor
  · intro H e he
    obtain ⟨r,hr⟩ := H ⟨e,he⟩
    exact ⟨r,congrArg Subtype.val hr⟩
  · intro H e
    obtain ⟨r,hr⟩ := H e.1 e.2
    exact ⟨r,Subtype.ext hr⟩

theorem protected_new_return_excluded (p : E → B) (b : B) (f : R → E) (h : ∀ r, p (f r) = b) (H : Function.Surjective (oldReturn p b f h)) (z : E) (hz : p z = b) (hne : ∀ r, z ≠ f r) : False := by
  obtain ⟨r,hr⟩ := (old_exhaustive_iff p b f h).1 H z hz
  exact hne r hr.symm

theorem protected_distinct_returns (p : E → B) (b : B) (f : R → E) (h : ∀ r, p (f r) = b) (H : Function.Injective (oldReturn p b f h)) (r s : R) (hne : r ≠ s) : f r ≠ f s := by
  intro ht
  exact hne ((old_injective_iff p b f h).1 H ht)

theorem old_fibre_irrelevant_outside (p : E → B) (b : B) (e : E) (h : p e ≠ b) : ¬ ∃ z : {w : E // p w = b}, z.1 = e := by
  rintro ⟨z,rfl⟩
  exact h z.2

end ProtectedReturns

section Gauge
variable {G R B : Type*} [Group G] [MulAction G R]
def OrbitIdent (a b : R) : Prop := ∃ g : G, g • a = b
def Fixed (r : R) : Prop := ∀ g : G, g • r = r


theorem orbit_refl (a : R) : OrbitIdent (G := G) a a := by
  exact ⟨1,one_smul _ _⟩

theorem orbit_symm {a b : R} (h : OrbitIdent (G := G) a b) : OrbitIdent (G := G) b a := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g⁻¹,inv_smul_smul _ _⟩

theorem orbit_trans {a b c : R} (h : OrbitIdent (G := G) a b) (h' : OrbitIdent (G := G) b c) : OrbitIdent (G := G) a c := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨k,rfl⟩ := h'
  exact ⟨k*g,mul_smul _ _ _⟩

theorem orbit_injective_iff_fixed : (∀ a b : R, OrbitIdent (G := G) a b → a = b) ↔ (∀ r : R, Fixed (G := G) r) := by
  constructor
  · intro h r g
    exact (h r (g • r) ⟨g,rfl⟩).symm
  · rintro h a b ⟨g,rfl⟩
    exact (h a g).symm

theorem fixed_orbit_singleton (r : R) (h : Fixed (G := G) r) (s : R) (hs : OrbitIdent (G := G) r s) : s = r := by
  obtain ⟨g,rfl⟩ := hs
  exact h g

theorem two_fixed_distinct_orbits (r s : R) (h : Fixed (G := G) r) (hne : r ≠ s) : ¬ OrbitIdent (G := G) r s := by
  intro H
  exact hne ((fixed_orbit_singleton r h s H).symm)

theorem nontrivial_gauge_map_multiple (g h k : G) (hne : g ≠ h) : g * k ≠ h * k := by
  exact fun H => hne (mul_right_cancel H)

end Gauge

section ChoiceCompactness
variable {D : Type*}
def avoids (S : Finset D) (d : D) : Prop := d ∉ S


theorem infinite_range_exclusion (F : Set D) (hi : F.Infinite) (S : Finset D) : ∃ x ∈ F, avoids S x := by
  classical
  by_contra H
  have sub : F ⊆ (↑S : Set D) := by
    intro x hx
    by_contra h
    exact H ⟨x,hx,h⟩
  exact hi (S.finite_toSet.subset sub)

theorem all_viable_excluded (F : Set D) (d : D) (h : d ∈ F) (he : ∀ x ∈ F, d ≠ x) : False := by
  exact he d h rfl

theorem finite_exhaustion_excludes (I : Finset D) (F : Set D) (hc : F ⊆ (↑I : Set D)) (d : D) (hd : d ∈ F) (h : ∀ i ∈ I, d ≠ i) : False := by
  exact h d (hc hd) rfl

def returnFeasible (bits : ℕ → Bool) : Prop := ∃ n, bits n = false
def oldFeasible (bits : ℕ → Bool) : Prop := ∃ z : ℕ, ∀ n, bits n = true → z ≠ n


theorem old_feasible_iff (bits : ℕ → Bool) : oldFeasible bits ↔ returnFeasible bits := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    cases hb : bits z with
    | false => rfl
    | true => exact False.elim (h z hb rfl)
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    intro n hn he
    subst n
    rw [hz] at hn
    contradiction

theorem all_one_not_feasible : ¬ returnFeasible (fun _ => true) := by
  rintro ⟨n,hn⟩
  contradiction

theorem finite_ones_feasible (S : Finset ℕ) : ∃ bits : ℕ → Bool, (∀ n ∈ S, bits n = true) ∧ returnFeasible bits := by
  classical
  let z := S.sup id + 1
  have hz : z ∉ S := by
    intro H
    have h : id z ≤ S.sup id := Finset.le_sup H
    dsimp [z] at h
    omega
  refine ⟨fun n => if n = z then false else true, ?_, ⟨z,by simp⟩⟩
  intro n hn
  have hne : n ≠ z := fun H => hz (H ▸ hn)
  simp [hne]

theorem hidden_match_exact (bits : ℕ → Bool) : (∃ h : ℕ, ∀ n, h = n → bits n = false) ↔ returnFeasible bits := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,hh h rfl⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,fun n he => he ▸ hh⟩

theorem finite_hidden_subset_obstruction (bits : ℕ → Bool) (S : Finset ℕ) (hs : ∀ n ∈ S, bits n = true) : ¬ ∃ h ∈ S, ∀ n, h = n → bits n = false := by
  rintro ⟨h,hh,H⟩
  have x := H h rfl
  rw [hs h hh] at x
  contradiction

end ChoiceCompactness
end JointGuarded
end
