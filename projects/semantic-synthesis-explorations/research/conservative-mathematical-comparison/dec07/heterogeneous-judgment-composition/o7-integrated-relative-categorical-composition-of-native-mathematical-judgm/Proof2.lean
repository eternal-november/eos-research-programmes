import Mathlib
namespace O7IntegrationSupport

section Seam
variable {B : Type*} (M N : B → Type*) (H : B → B → Type*)
variable (id : ∀ b, H b b) (act : ∀ b b', H b b' → M b → M b')

def Matched := Σ b, M b × N b
def Loose := Σ b b', M b × H b b' × N b'

def absorb : Loose M N H → Matched M N :=
  fun x => ⟨x.2.1,act _ _ x.2.2.2.1 x.2.2.1,x.2.2.2.2⟩

def includeMatched : Matched M N → Loose M N H :=
  fun x => ⟨x.1,x.1,x.2.1,id x.1,x.2.2⟩

theorem matched_support : Nonempty (Matched M N) ↔ ∃ b, Nonempty (M b) ∧ Nonempty (N b) := by
  constructor
  · rintro ⟨⟨b,m,n⟩⟩
    exact ⟨b,⟨m⟩,⟨n⟩⟩
  · rintro ⟨b,⟨m⟩,⟨n⟩⟩
    exact ⟨⟨b,m,n⟩⟩

include id act in
theorem loose_support_same :
    Nonempty (Loose M N H) ↔ Nonempty (Matched M N) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨absorb M N H act x⟩
  · rintro ⟨x⟩
    exact ⟨includeMatched M N H id x⟩

include id act in
theorem support_composition :
    Nonempty (Loose M N H) ↔ ∃ b, Nonempty (M b) ∧ Nonempty (N b) :=
  (loose_support_same M N H id act).trans (matched_support M N)

theorem absorb_include (hid : ∀ b (m : M b), act b b (id b) m = m)
    (x : Matched M N) : absorb M N H act (includeMatched M N H id x) = x := by
  rcases x with ⟨b,m,n⟩
  simp [absorb,includeMatched,hid]

theorem absorb_surjective (hid : ∀ b (m : M b), act b b (id b) m = m) :
    Function.Surjective (absorb M N H act) :=
  fun x => ⟨includeMatched M N H id x,absorb_include M N H id act hid x⟩

theorem quotient_support {A : Type*} (r : A → A → Prop) :
    Nonempty (Quot r) ↔ Nonempty A := by
  constructor
  · rintro ⟨x⟩
    induction x using Quot.inductionOn with
    | _ a => exact ⟨a⟩
  · rintro ⟨x⟩
    exact ⟨Quot.mk r x⟩

theorem balanced_support (r : Matched M N → Matched M N → Prop) :
    Nonempty (Quot r) ↔ ∃ b, Nonempty (M b) ∧ Nonempty (N b) :=
  (quotient_support r).trans (matched_support M N)

end Seam

section OriginalMarks
variable {X : Type*} {A B : X → Type*} (q : ∀ x, A x → B x)

include q in
theorem mark_support_forward (x : X) : Nonempty (A x) → Nonempty (B x) := by
  rintro ⟨a⟩
  exact ⟨q x a⟩

theorem mark_support_exact (h : ∀ x, Function.Surjective (q x)) (x : X) :
    Nonempty (A x) ↔ Nonempty (B x) := by
  constructor
  · exact mark_support_forward q x
  · rintro ⟨b⟩
    obtain ⟨a,_⟩ := h x b
    exact ⟨a⟩

theorem original_mark_sets_equal (h : ∀ x, Function.Surjective (q x)) :
    {x | Nonempty (A x)} = {x | Nonempty (B x)} := by
  ext x
  exact mark_support_exact q h x

theorem original_joint_surj (h : ∀ x, Function.Surjective (q x)) :
    Function.Surjective (fun s : Sigma A => (⟨s.1,q s.1 s.2⟩ : Sigma B)) := by
  rintro ⟨x,b⟩
  obtain ⟨a,rfl⟩ := h x b
  exact ⟨⟨x,a⟩,rfl⟩

theorem original_joint_inj (h : ∀ x, Function.Injective (q x)) :
    Function.Injective (fun s : Sigma A => (⟨s.1,q s.1 s.2⟩ : Sigma B)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have hab := congrArg Sigma.fst he
  change a = b at hab
  subst b
  have hx : q a x = q a y := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  rw [h a hx]

theorem original_joint_bij (h : ∀ x, Function.Bijective (q x)) :
    Function.Bijective (fun s : Sigma A => (⟨s.1,q s.1 s.2⟩ : Sigma B)) :=
  ⟨original_joint_inj q (fun x => (h x).1),original_joint_surj q (fun x => (h x).2)⟩

theorem pointwise_truth_not_fixed_choice :
    Nonempty Bool ∧ ¬ ∃ b : Bool, (!b) = b := by
  refine ⟨⟨false⟩,?_⟩
  rintro ⟨b,h⟩
  cases b <;> contradiction

theorem support_pointwise_not_joint_feasibility :
    (∃ x : Bool,x = false) ∧ (∃ x : Bool,x = true) ∧
      ¬ ∃ x : Bool,x = false ∧ x = true :=
  ⟨⟨false,rfl⟩,⟨true,rfl⟩,by rintro ⟨x,rfl,h⟩; contradiction⟩

end OriginalMarks

section Curvature
variable {A B V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
variable (L : A →+ V) (R : B →+ V) (b : V)
variable (NA : AddSubgroup A) (NB : AddSubgroup B) (N : AddSubgroup V)
def Fuse (x : A) (y : B) : V := L x + R y + b

theorem fuse_difference (x x' : A) (y y' : B) :
    Fuse L R b x' y' - Fuse L R b x y = L (x'-x)+R (y'-y) := by
  simp only [Fuse,map_sub]
  abel

def Descends : Prop := ∀ x x' y y', x'-x ∈ NA → y'-y ∈ NB →
    Fuse L R b x' y' - Fuse L R b x y ∈ N

theorem descent_of_noise
    (hL : ∀ a ∈ NA, L a ∈ N) (hR : ∀ a ∈ NB, R a ∈ N) :
    Descends L R b NA NB N := by
  intro x x' y y' hx hy
  rw [fuse_difference]
  exact N.add_mem (hL _ hx) (hR _ hy)

theorem descent_left_necessary (h : Descends L R b NA NB N) (x : A) (hx : x ∈ NA) :
    L x ∈ N := by
  have hh := h 0 x 0 0 (by simpa using hx) (by simp)
  rw [fuse_difference] at hh
  simpa using hh

theorem descent_right_necessary (h : Descends L R b NA NB N) (y : B) (hy : y ∈ NB) :
    R y ∈ N := by
  have hh := h 0 0 0 y (by simp) (by simpa using hy)
  rw [fuse_difference] at hh
  simpa using hh

theorem descent_iff_noise : Descends L R b NA NB N ↔
    (∀ a ∈ NA,L a ∈ N) ∧ (∀ a ∈ NB,R a ∈ N) :=
  ⟨fun h => ⟨descent_left_necessary L R b NA NB N h,
     descent_right_necessary L R b NA NB N h⟩,
   fun h => descent_of_noise L R b NA NB N h.1 h.2⟩

variable (KA : Set A) (KB : Set B) (K : Set V)
def ComparisonPreserved : Prop := ∀ x x' y y', x'-x ∈ KA → y'-y ∈ KB →
    Fuse L R b x' y' - Fuse L R b x y ∈ K

theorem preservation_from_images (hL : ∀ a ∈ KA,L a ∈ K) (hR : ∀ a ∈ KB,R a ∈ K)
    (hK : ∀ a c, a ∈ K → c ∈ K → a+c ∈ K) :
    ComparisonPreserved L R b KA KB K := by
  intro x x' y y' hx hy
  rw [fuse_difference]
  exact hK _ _ (hL _ hx) (hR _ hy)

theorem preservation_left_image (h : ComparisonPreserved L R b KA KB K) (hzero : 0 ∈ KB)
    (a : A) (ha : a ∈ KA) : L a ∈ K := by
  have hh := h 0 a 0 0 (by simpa using ha) (by simpa using hzero)
  rw [fuse_difference] at hh
  simpa using hh

theorem preservation_right_image (h : ComparisonPreserved L R b KA KB K) (hzero : 0 ∈ KA)
    (a : B) (ha : a ∈ KB) : R a ∈ K := by
  have hh := h 0 0 0 a (by simpa using hzero) (by simpa using ha)
  rw [fuse_difference] at hh
  simpa using hh

theorem preservation_iff_images (hza : 0 ∈ KA) (hzb : 0 ∈ KB)
    (hK : ∀ a c, a ∈ K → c ∈ K → a+c ∈ K) :
    ComparisonPreserved L R b KA KB K ↔ (∀ a ∈ KA,L a ∈ K) ∧ (∀ a ∈ KB,R a ∈ K) :=
  ⟨fun h => ⟨preservation_left_image L R b KA KB K h hzb,
    preservation_right_image L R b KA KB K h hza⟩,
   fun h => preservation_from_images L R b KA KB K h.1 h.2 hK⟩

theorem reflection_exact :
    (∀ x x' y y', Fuse L R b x' y' - Fuse L R b x y ∈ K ↔ x'-x ∈ KA ∧ y'-y ∈ KB) ↔
    (∀ x y, L x+R y ∈ K ↔ x ∈ KA ∧ y ∈ KB) := by
  constructor
  · intro h x y
    have hh := h 0 x 0 y
    rw [fuse_difference] at hh
    simpa using hh
  · intro h x x' y y'
    rw [fuse_difference]
    exact h (x'-x) (y'-y)

theorem offset_difference (b' : V) (x : A) (y : B) :
    Fuse L R b' x y - Fuse L R b x y = b'-b := by
  unfold Fuse
  abel

theorem offset_retention (b' : V) :
    (∀ x y, Fuse L R b' x y - Fuse L R b x y ∈ N) ↔ b'-b ∈ N := by
  constructor
  · intro h
    simpa only [offset_difference] using h 0 0
  · intro h x y
    simpa only [offset_difference] using h

end Curvature

section Chart
variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]
variable (L : A →+ V) (T : A →+ A) (S : V →+ V)
variable (a : A) (b c : V) (N : AddSubgroup V)

theorem affine_chart_difference (x : A) :
    (L (T x + a) + b) - (S (L x + b) + c)
      = (L (T x)-S (L x))+(L a+b-S b-c) := by
  simp only [map_add]
  abel

theorem chart_coherent_iff :
    (∀ x, (L (T x + a) + b) - (S (L x + b) + c) ∈ N) ↔
    (∀ x,L (T x)-S (L x) ∈ N) ∧ L a+b-S b-c ∈ N := by
  constructor
  · intro h
    have h0 := h 0
    rw [affine_chart_difference] at h0
    simp only [map_zero,sub_self,zero_add] at h0
    refine ⟨?_,h0⟩
    intro x
    have hx := h x
    rw [affine_chart_difference] at hx
    have hh := N.sub_mem hx h0
    simpa using hh
  · rintro ⟨h,ho⟩ x
    rw [affine_chart_difference]
    exact N.add_mem (h x) ho

end Chart
end O7IntegrationSupport
