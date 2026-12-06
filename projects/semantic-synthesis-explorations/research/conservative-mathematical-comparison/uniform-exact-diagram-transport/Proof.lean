import Mathlib
open CategoryTheory
namespace UniformComparison

section Pairwise
variable {A B C D : Type*}
theorem exact_comp (f : A → B) (g : B → C)
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (g ∘ f) := hg.comp hf
theorem exact_cancel_right (f : A → B) (g : B → C)
    (hg : Function.Bijective g) (h : Function.Bijective (g ∘ f)) :
    Function.Bijective f := by
  constructor
  · intro x y heq
    apply h.1
    exact congrArg g heq
  · intro b
    obtain ⟨a,ha⟩ := h.2 (g b)
    exact ⟨a,hg.1 ha⟩
theorem exact_cancel_left (f : A → B) (g : B → C)
    (hf : Function.Bijective f) (h : Function.Bijective (g ∘ f)) :
    Function.Bijective g := by
  constructor
  · intro b b' hb
    obtain ⟨a,rfl⟩ := hf.2 b
    obtain ⟨a',rfl⟩ := hf.2 b'
    exact congrArg f (h.1 hb)
  · intro c
    obtain ⟨a,ha⟩ := h.2 c
    exact ⟨f a,ha⟩
theorem exact_inverse_unique (f : A → B) (r s : B → A)
    (hr : Function.LeftInverse r f) (hs : Function.RightInverse s f) : r = s := by
  funext b
  calc
    r b = r (f (s b)) := by rw [hs b]
    _ = s b := hr _
theorem exact_pasting (f : A→B) (g : B→D) (h : A→C) (k : C→D)
    (eq : ∀ x, g (f x)=k (h x)) (hf : Function.Bijective f)
    (hg : Function.Bijective g) : Function.Bijective (k ∘ h) := by
  have he : g ∘ f = k ∘ h := funext eq
  rw [← he]
  exact exact_comp f g hf hg
end Pairwise

section UniversalTests
universe u v w
variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w)
variable (η : F ⟶ G)
variable {I J : Type*}
variable (T : I → C) (a : ∀ i, G.obj (T i))
variable (S : J → C) (p q : ∀ j, F.obj (S j))
theorem generic_surjectivity
    (gen : ∀ X (b : G.obj X), ∃ (i : I) (f : T i ⟶ X), G.map f (a i)=b)
    (lift : ∀ i, ∃ r : F.obj (T i), η.app (T i) r=a i) :
    ∀ X, Function.Surjective (η.app X) := by
  intro X b
  obtain ⟨i,f,hf⟩ := gen X b
  obtain ⟨r,hr⟩ := lift i
  refine ⟨F.map f r,?_⟩
  have hn := congrFun (η.naturality f) r
  change η.app X (F.map f r)=G.map f (η.app (T i) r) at hn
  rw [hn,hr,hf]
theorem generic_injectivity
    (gen : ∀ X (x y : F.obj X), η.app X x=η.app X y →
      ∃ (j : J) (f : S j ⟶ X), F.map f (p j)=x ∧ F.map f (q j)=y)
    (collapse : ∀ j, p j=q j) :
    ∀ X, Function.Injective (η.app X) := by
  intro X x y h
  obtain ⟨j,f,hx,hy⟩ := gen X x y h
  rw [← hx,← hy,collapse j]
theorem generic_surjectivity_iff
    (gen : ∀ X (b : G.obj X), ∃ (i : I) (f : T i ⟶ X), G.map f (a i)=b) :
    (∀ X, Function.Surjective (η.app X)) ↔
      ∀ i, ∃ r : F.obj (T i), η.app (T i) r=a i :=
  ⟨fun h i => h (T i) (a i), generic_surjectivity F G η T a gen⟩
theorem generic_injectivity_iff
    (gen : ∀ X (x y : F.obj X), η.app X x=η.app X y →
      ∃ (j : J) (f : S j ⟶ X), F.map f (p j)=x ∧ F.map f (q j)=y)
    (hs : ∀ j, η.app (S j) (p j)=η.app (S j) (q j)) :
    (∀ X, Function.Injective (η.app X)) ↔ ∀ j, p j=q j :=
  ⟨fun h j => h (S j) (hs j), generic_injectivity F G η S p q gen⟩
theorem failed_lift_witness
    (i : I) (h : ¬ ∃ r : F.obj (T i), η.app (T i) r=a i) :
    ¬ (∀ X, Function.Surjective (η.app X)) := fun hs => h (hs (T i) (a i))
theorem failed_relation_witness
    (j : J) (h : p j ≠ q j)
    (he : η.app (S j) (p j)=η.app (S j) (q j)) :
    ¬ (∀ X, Function.Injective (η.app X)) := fun hi => h (hi (S j) he)
end UniversalTests

section TwoFixedProbes
variable {C : Type*} [Category C] {A B : C} (θ : A ⟶ B)
def precomp (X : C) : (B ⟶ X) → (A ⟶ X) := fun f => θ ≫ f
theorem inverse_from_probes
    (hs : Function.Surjective (precomp θ A))
    (hi : Function.Injective (precomp θ B)) :
    ∃ r : B ⟶ A, θ ≫ r=𝟙 A ∧ r ≫ θ=𝟙 B := by
  obtain ⟨r,hr⟩ := hs (𝟙 A)
  change θ≫r=𝟙 A at hr
  refine ⟨r,hr,?_⟩
  apply hi
  change θ ≫ (r≫θ)=θ≫𝟙 B
  rw [← Category.assoc,hr,Category.id_comp,Category.comp_id]
theorem inverse_precomp_exact (r : B ⟶ A) (hl : θ≫r=𝟙 A)
    (hr : r≫θ=𝟙 B) (X : C) : Function.Bijective (precomp θ X) := by
  constructor
  · intro f g h
    have he := congrArg (fun k => r≫k) h
    change r≫(θ≫f)=r≫(θ≫g) at he
    simpa only [← Category.assoc,hr,Category.id_comp] using he
  · intro f
    refine ⟨r≫f,?_⟩
    change θ≫(r≫f)=f
    rw [← Category.assoc,hl,Category.id_comp]
theorem all_precomp_iff_two :
    (∀ X, Function.Bijective (precomp θ X)) ↔
    Function.Surjective (precomp θ A) ∧ Function.Injective (precomp θ B) := by
  constructor
  · intro h; exact ⟨(h A).2,(h B).1⟩
  · rintro ⟨hs,hi⟩
    obtain ⟨r,hl,hr⟩ := inverse_from_probes θ hs hi
    exact inverse_precomp_exact θ r hl hr
theorem decoder_unique (r s : B⟶A) (hr : θ≫r=𝟙 A)
    (hs : s≫θ=𝟙 B) : r=s := by
  calc
    r = (𝟙 B)≫r := (Category.id_comp r).symm
    _ = (s≫θ)≫r := by rw [hs]
    _ = s≫(θ≫r) := Category.assoc _ _ _
    _ = s := by rw [hr,Category.comp_id]
end TwoFixedProbes

section AbsoluteNormalization
variable {C : Type*} [Category C] {I : Type*}
variable (D : I→C) (Z : C) (k : ∀ i, D i ⟶ Z)
def Rep (x : C) := Σ i, x ⟶ D i
def eval {x : C} (r : Rep D x) : x ⟶ Z := r.2≫k r.1
def pre {x y : C} (f : x⟶y) (r : Rep D y) : Rep D x := ⟨r.1,f≫r.2⟩
theorem identity_surjectivity_split
    (h : Function.Surjective (fun r : Rep D Z => eval D Z k r)) :
    ∃ (i : I) (s : Z⟶D i), s≫k i=𝟙 Z := by
  obtain ⟨⟨i,s⟩,hs⟩ := h (𝟙 Z)
  exact ⟨i,s,hs⟩
variable (rel : ∀ x, Rep D x → Rep D x → Prop)
variable (hrel : ∀ x, Equivalence (rel x))
variable (hpre : ∀ {x y} (f : x⟶y) {a b : Rep D y},
    rel y a b → rel x (pre D f a) (pre D f b))
variable {mu : I} (s : Z⟶D mu)
variable (hs : s≫k mu=𝟙 Z)
variable (hbase : ∀ i, rel (D i) ⟨i,𝟙 _⟩ ⟨mu,k i≫s⟩)
def norm {x : C} (r : Rep D x) : Rep D x := ⟨mu,eval D Z k r≫s⟩
include hpre hbase in
theorem normalize_all {x : C} (r : Rep D x) :
    rel x r (norm D Z k s r) := by
  obtain ⟨i,f⟩ := r
  have h := hpre f (hbase i)
  simpa only [pre,norm,eval,Category.comp_id,Category.assoc] using h
include hs in
theorem eval_normalized {x : C} (r : Rep D x) :
    eval D Z k (norm D Z k s r)=eval D Z k r := by
  simp only [norm,eval,Category.assoc,hs,Category.comp_id]
include hrel hpre hbase in
theorem compare_exact (sound : ∀ x {a b}, rel x a b →
    eval D Z k a=eval D Z k b) {x : C} (a b : Rep D x) :
    rel x a b ↔ eval D Z k a=eval D Z k b := by
  constructor
  · exact sound x
  · intro he
    have ha := normalize_all D Z k rel hpre s hbase a
    have hb := normalize_all D Z k rel hpre s hbase b
    have hn : norm D Z k s a = norm D Z k s b := by
      unfold norm; rw [he]
    rw [hn] at ha
    exact (hrel x).trans ha ((hrel x).symm hb)
include hs in
theorem norm_surjective (x : C) :
    Function.Surjective (fun r : Rep D x => eval D Z k r) := by
  intro f
  refine ⟨⟨mu,f≫s⟩,?_⟩
  change (f≫s)≫k mu=f
  rw [Category.assoc,hs,Category.comp_id]
include hs in
theorem identity_relations_necessary
    (complete : ∀ x (a b : Rep D x),
      eval D Z k a=eval D Z k b → rel x a b) :
    ∀ i, rel (D i) ⟨i,𝟙 _⟩ ⟨mu,k i≫s⟩ := by
  intro i
  apply complete
  change (𝟙 _)≫k i=(k i≫s)≫k mu
  rw [Category.id_comp,Category.assoc,hs,Category.comp_id]
theorem identity_failure_detects (i : I)
    (h : ¬ rel (D i) ⟨i,𝟙 _⟩ ⟨mu,k i≫s⟩)
    (hs' : s≫k mu=𝟙 Z) :
    ¬ (∀ x (a b : Rep D x), eval D Z k a=eval D Z k b → rel x a b) := by
  intro hc
  exact h (identity_relations_necessary D Z k rel s hs' hc i)
end AbsoluteNormalization

section Star
variable {I : Type*} {A W L : I → Type*} {B Z : Type*}
variable (c : ∀ i, A i → W i) (d : ∀ i, B → W i)
variable (kA : ∀ i, Z → A i) (kB : Z → B)
variable (hcompat : ∀ i z, c i (kA i z)=d i (kB z))
variable (tau : ∀ i,L i → A i)
def CenterTarget := { p : (∀ i,A i) × B // ∀ i, c i (p.1 i)=d i p.2 }
def CenterSource := Z
def center (z : Z) : CenterTarget c d := ⟨(fun i => kA i z,kB z),fun i=>hcompat i z⟩
def Source := { p : (∀ i,L i) × Z // ∀ i, tau i (p.1 i)=kA i p.2 }
def Target := { p : (∀ i,L i) × B // ∀ i, c i (tau i (p.1 i))=d i p.2 }
include hcompat in
def compare (p : Source kA tau) : Target c d tau :=
  ⟨(p.val.1,kB p.val.2),fun i=>by rw [p.property i,hcompat]⟩
include hcompat in
theorem center_injective_implies
    (h : Function.Injective (center c d kA kB hcompat)) :
    Function.Injective (compare c d kA kB hcompat tau) := by
  intro p q he
  have hL : p.val.1=q.val.1 := congrArg (fun r : Target c d tau => r.val.1) he
  have hB : kB p.val.2=kB q.val.2 :=
    congrArg (fun r : Target c d tau => r.val.2) he
  apply Subtype.ext
  apply Prod.ext hL
  apply h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change kA i p.val.2=kA i q.val.2
    rw [← p.property i,← q.property i,hL]
  · exact hB
include hcompat in
theorem center_surjective_implies
    (h : Function.Surjective (center c d kA kB hcompat)) :
    Function.Surjective (compare c d kA kB hcompat tau) := by
  intro p
  obtain ⟨z,hz⟩ := h ⟨(fun i=>tau i (p.val.1 i),p.val.2),p.property⟩
  have hA : ∀ i, kA i z=tau i (p.val.1 i) := by
    intro i
    exact congrArg (fun r : CenterTarget c d => r.val.1 i) hz
  have hB : kB z=p.val.2 := congrArg (fun r : CenterTarget c d => r.val.2) hz
  refine ⟨⟨(p.val.1,z),fun i=>(hA i).symm⟩,?_⟩
  apply Subtype.ext
  exact Prod.ext rfl hB
include hcompat in
theorem center_exact_implies (h : Function.Bijective (center c d kA kB hcompat)) :
    Function.Bijective (compare c d kA kB hcompat tau) :=
  ⟨center_injective_implies c d kA kB hcompat tau h.1,
   center_surjective_implies c d kA kB hcompat tau h.2⟩
include hcompat in
theorem all_leaf_test_injective
    (h : Function.Injective (compare c d kA kB hcompat (fun i : I => @id (A i)))) :
    Function.Injective (center c d kA kB hcompat) := by
  intro z z' he
  let s : Z → Source kA (fun i : I => @id (A i)) :=
    fun z => ⟨(fun i=> kA i z,z),fun i=>rfl⟩
  have he' : compare c d kA kB hcompat (fun i : I => @id (A i)) (s z)=
      compare c d kA kB hcompat (fun i : I => @id (A i)) (s z') := by
    apply Subtype.ext
    exact congrArg Subtype.val he
  exact congrArg (fun r => r.val.2) (h he')
include hcompat in
theorem all_leaf_test_surjective
    (h : Function.Surjective (compare c d kA kB hcompat (fun i : I => @id (A i)))) :
    Function.Surjective (center c d kA kB hcompat) := by
  intro b
  obtain ⟨p,hp⟩ := h ⟨b.val,b.property⟩
  refine ⟨p.val.2,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · funext i
    have hA := congrArg (fun r : Target c d (fun i : I => @id (A i)) => r.val.1 i) hp
    exact (p.property i).symm.trans hA
  · change kB p.val.2=b.val.2
    exact congrArg (fun r : Target c d (fun i : I => @id (A i)) => r.val.2) hp
include hcompat in
theorem all_leaf_test_iff :
    Function.Bijective (center c d kA kB hcompat) ↔
    Function.Bijective (compare c d kA kB hcompat (fun i : I => @id (A i))) :=
  ⟨center_exact_implies c d kA kB hcompat _,
    fun h=>⟨all_leaf_test_injective c d kA kB hcompat h.1,
      all_leaf_test_surjective c d kA kB hcompat h.2⟩⟩
end Star

section HighArity
variable {I : Type*}
def Law (s : Set I) : Prop := s ≠ Set.univ
theorem all_proper_have_record (s : Set I) (h : s ≠ Set.univ) :
    Nonempty {_p : Unit // Law s} := ⟨⟨(),h⟩⟩
theorem whole_has_no_record : ¬ Nonempty {_p : Unit // Law (Set.univ : Set I)} := by
  rintro ⟨⟨_,h⟩⟩
  exact h rfl
theorem every_finite_support_proper [Infinite I] (s : Finset I) :
    (↑s : Set I) ≠ Set.univ := by
  intro h
  have hf : (Set.univ : Set I).Finite := h ▸ s.finite_toSet
  exact Set.infinite_univ hf
theorem proper_subset_missing {s t : Set I} (h : s ⊆ t) (ht : Law t) : Law s := by
  intro hs
  apply ht
  exact Set.Subset.antisymm (Set.subset_univ _) (hs ▸ h)
theorem no_split_factor_through_proper [PartialOrder I] {z a : I}
    (h : a < z) : ¬ z ≤ a := not_le_of_gt h
theorem hidden_two_records : ¬ Function.Injective (fun _ : Bool => ()) := by
  intro h
  have e : false=true := h rfl
  contradiction
theorem hidden_two_records_survive : Nonempty Bool ∧ (∃ x y : Bool, x≠y) ∧
    Function.Surjective (fun _ : Bool => ()) := by
  refine ⟨⟨false⟩,⟨false,true,by decide⟩,?_⟩
  intro u
  cases u
  exact ⟨false,rfl⟩
theorem all_proper_object_grade {I : Type*} (s : Set I) (h : s ≠ Set.univ) :
    Function.Bijective (fun _ : {_p : Unit // Law s} => ()) := by
  constructor
  · intro x y _
    apply Subtype.ext
    exact Subsingleton.elim _ _
  · intro u
    cases u
    exact ⟨⟨(),h⟩,rfl⟩
theorem full_nonempty_failure {I : Type*} : 
    ¬ Function.Surjective (fun _ : {_p : Unit // Law (Set.univ : Set I)} => ()) := by
  intro h
  obtain ⟨⟨_,hbad⟩,_⟩ := h ()
  exact hbad rfl
end HighArity

section UnboundedZigzags
inductive PathLen : ℕ → ℕ → ℕ → Prop
| refl (x : ℕ) : PathLen 0 x x
| cons {l x y z : ℕ} : x ≤ y+1 → y ≤ x+1 → PathLen l y z → PathLen (l+1) x z
theorem path_bound {n x z : ℕ} (h : PathLen n x z) :
    x ≤ z+n ∧ z ≤ x+n := by
  induction h with
  | refl x => omega
  | @cons l x y z hxy hyx _ ih =>
    obtain ⟨h1,h2⟩ := ih
    omega
theorem endpoints_obstruction (L r : ℕ)
    (h0 : PathLen L 0 r) (h1 : PathLen L (2*L+1) r) : False := by
  obtain ⟨_,hr⟩ := path_bound h0
  obtain ⟨h2,_⟩ := path_bound h1
  omega
theorem no_uniform_length (s : ℕ → ℕ) :
    ¬ ∃ L, ∀ m k, k ≤ m → PathLen L k (s m) := by
  rintro ⟨L,h⟩
  exact endpoints_obstruction L (s (2*L+1))
    (h (2*L+1) 0 (by omega)) (h (2*L+1) (2*L+1) le_rfl)
theorem bounded_colored_moves {X : Type*} (a b : X→ℕ) (L : ℕ)
    (f : Fin (L+1)→X→ℕ)
    (h0 : f 0=a) (hLast : f (Fin.last L)=b)
    (hstep : ∀ (i : Fin L) x, f i.castSucc x ≤ f i.succ x+1 ∧
      f i.succ x ≤ f i.castSucc x+1) :
    ∀ x, a x ≤ b x+L ∧ b x ≤ a x+L := by
  intro x
  have H : ∀ (i : Fin (L+1)), f 0 x ≤ f i x+i.val ∧
    f i x ≤ f 0 x+i.val := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hh := hstep i x
      have hnew : i.succ.val=i.val+1 := rfl
      obtain ⟨hh1,hh2⟩ := hh
      obtain ⟨hi1,hi2⟩ := ih
      change f i.castSucc x ≤ f 0 x+(i.castSucc).val at hi2
      change f 0 x ≤ f i.castSucc x+(i.castSucc).val at hi1
      have hv : (i.castSucc).val = i.val := rfl
      omega
  have hh := H (Fin.last L)
  rw [h0,hLast] at hh
  exact hh
end UnboundedZigzags
end UniformComparison
