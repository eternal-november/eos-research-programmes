import Mathlib
open CategoryTheory
namespace TypedRealization
universe u v w z
section Typed
variable {S : Type u} [Category.{v} S]
variable [∀ a b : S, CompleteLattice (a ⟶ b)]
variable (rr : ∀ {a b c : S}, (a⟶c) → (a⟶b) → (b⟶c))
variable (lr : ∀ {a b c : S}, (b⟶c) → (a⟶c) → (a⟶b))
variable (rrLaw : ∀ {a b c : S} (f : a⟶b) (g : b⟶c) (h : a⟶c),
    f ≫ g ≤ h ↔ g ≤ rr h f)
variable (lrLaw : ∀ {a b c : S} (f : a⟶b) (g : b⟶c) (h : a⟶c),
    f ≫ g ≤ h ↔ f ≤ lr g h)
include rrLaw lrLaw in
theorem residual_mixed {a b c d : S} (f : a⟶b) (k : c⟶d) (h : a⟶d) :
    lr k (rr h f) = rr (lr k h) f := by
  have he : ∀ q : b⟶c, q ≤ lr k (rr h f) ↔ q ≤ rr (lr k h) f := by
    intro q
    rw [← lrLaw q k (rr h f), ← rrLaw f (q≫k) h,
      ← Category.assoc, lrLaw (f≫q) k h, rrLaw f q (lr k h)]
  exact le_antisymm ((he _).1 le_rfl) ((he _).2 le_rfl)
include rrLaw in
theorem rr_inf {I : Type w} {a b c : S} (f : a⟶b) (h : I→(a⟶c)) :
    rr (⨅ i, h i) f = ⨅ i, rr (h i) f := by
  apply le_antisymm
  · apply le_iInf
    intro i
    apply (rrLaw f _ _).1
    exact ((rrLaw f _ _).2 le_rfl).trans (iInf_le h i)
  · apply (rrLaw f _ _).1
    apply le_iInf
    intro i
    exact (rrLaw f _ _).2 (iInf_le _ i)
include lrLaw in
theorem lr_inf {I : Type w} {a b c : S} (g : b⟶c) (h : I→(a⟶c)) :
    lr g (⨅ i, h i) = ⨅ i, lr g (h i) := by
  apply le_antisymm
  · apply le_iInf
    intro i
    apply (lrLaw _ g _).1
    exact ((lrLaw _ g _).2 le_rfl).trans (iInf_le h i)
  · apply (lrLaw _ g _).1
    apply le_iInf
    intro i
    exact (lrLaw _ g _).2 (iInf_le _ i)
include lrLaw in
theorem lr_comp {a b c d : S} (f : b⟶c) (g : c⟶d) (h : a⟶d) :
    lr (f≫g) h = lr f (lr g h) := by
  have he : ∀ q : a⟶b, q≤lr (f≫g) h ↔ q≤lr f (lr g h) := by
    intro q
    rw [← lrLaw q (f≫g) h, ← Category.assoc,
      lrLaw (q≫f) g h,lrLaw q f (lr g h)]
  exact le_antisymm ((he _).1 le_rfl) ((he _).2 le_rfl)
variable {O : Type z} (ty : O→S)
abbrev Vec (b : S) := ∀ x : O, ty x ⟶ b
def act {a b : S} (f : a⟶b) (z : Vec ty a) : Vec ty b := fun x => z x ≫ f
def cot {a b : S} (f : a⟶b) (z : Vec ty b) : Vec ty a := fun x => lr f (z x)
include lrLaw in
theorem action_adj {a b : S} (f : a⟶b) :
    GaloisConnection (act ty f) (cot lr ty f) := by
  intro z w
  constructor
  · intro h x
    exact (lrLaw (z x) f (w x)).1 (h x)
  · intro h x
    exact (lrLaw (z x) f (w x)).2 (h x)
theorem action_comp {a b c : S} (f : a⟶b) (g : b⟶c) (z : Vec ty a) :
    act ty (f≫g) z=act ty g (act ty f z) := by
  funext x
  exact (Category.assoc (z x) f g).symm
variable (R : ∀ x y : O, ty x ⟶ ty y)
def Profile {b : S} (z : Vec ty b) : Prop :=
   ∀ x y, R x y ≫ z y ≤ z x
def Col (y : O) : Vec ty (ty y) := fun x => R x y
theorem col_profile
    (ht : ∀ x y z, R x y ≫ R y z≤R x z) (y : O) :
    Profile ty R (Col ty R y) := fun x z => ht x z y
theorem profile_iInf {I : Type w} {b : S}
    (hm : ∀ {a b c : S} (f : a⟶b), Monotone (fun g : b⟶c => f≫g))
    (z : I→Vec ty b) (hp : ∀ i, Profile ty R (z i)) :
    Profile ty R (⨅ i,z i) := by
  intro x y
  change R x y ≫ ((⨅ i,z i) y) ≤ (⨅ i,z i) x
  simp only [iInf_apply]
  apply le_iInf
  intro i
  exact (hm (R x y) (iInf_le _ i)).trans (hp i x y)
include lrLaw in
theorem profile_cot {a b : S}
    (hm : ∀ {a b c : S} (f : a⟶b), Monotone (fun g : b⟶c => f≫g))
    (k : a⟶b) (z : Vec ty b) (h : Profile ty R z) :
    Profile ty R (cot lr ty k z) := by
  intro x y
  change R x y ≫ lr k (z y) ≤ lr k (z x)
  apply (lrLaw _ k (z x)).1
  rw [Category.assoc]
  have hk : lr k (z y) ≫ k ≤ z y := (lrLaw _ k _).2 le_rfl
  exact (hm (R x y) hk).trans (h x y)
def JoinLaw {I : Type w} {b : S} (c : O) (xs : I→O)
    (fs : ∀ i, ty (xs i)⟶ty c) (z : Vec ty b) : Prop :=
    z c = ⨅ i, rr (z (xs i)) (fs i)
include rrLaw in
theorem joinlaw_iInf {I J : Type w} {b : S} (c : O) (xs : I→O)
    (fs : ∀ i, ty (xs i)⟶ty c) (z : J→Vec ty b)
    (hz : ∀ j, JoinLaw rr ty c xs fs (z j)) :
    JoinLaw rr ty c xs fs (⨅ j,z j) := by
  change (⨅ j,z j) c = ⨅ i, rr ((⨅ j,z j) (xs i)) (fs i)
  simp only [iInf_apply]
  calc
    (⨅ j, z j c) = ⨅ j, ⨅ i, rr (z j (xs i)) (fs i) := by
      congr 1
      funext j
      exact hz j
    _ = ⨅ i, ⨅ j, rr (z j (xs i)) (fs i) := iInf_comm
    _ = ⨅ i, rr (⨅ j, z j (xs i)) (fs i) := by
      congr 1
      funext i
      exact (rr_inf rr rrLaw (fs i) (fun j => z j (xs i))).symm
include rrLaw lrLaw in
theorem joinlaw_cot {I : Type w} {a b : S} (c : O) (xs : I→O)
    (fs : ∀ i, ty (xs i)⟶ty c) (k : a⟶b) (z : Vec ty b)
    (hz : JoinLaw rr ty c xs fs z) :
    JoinLaw rr ty c xs fs (cot lr ty k z) := by
  change lr k (z c) = ⨅ i, rr (lr k (z (xs i))) (fs i)
  change z c = ⨅ i, rr (z (xs i)) (fs i) at hz
  rw [hz,lr_inf lr lrLaw k]
  congr 1
  funext i
  exact residual_mixed rr lr rrLaw lrLaw (fs i) k (z (xs i))
theorem profile_antitone {R' : ∀ x y : O, ty x ⟶ ty y}
    (hm : ∀ {a b c : S} (g : b⟶c), Monotone (fun f : a⟶b => f≫g))
    (h : ∀ x y, R x y≤R' x y) {b : S} (z : Vec ty b)
    (hz : Profile ty R' z) : Profile ty R z := by
  intro x y
  exact (hm (z y) (h x y)).trans (hz x y)
def delta [DecidableEq O] (y : O) : Vec ty (ty y) :=
    fun x => if h : x=y then eqToHom (congrArg ty h) else ⊥
def J {b : S} (D : Set (Vec ty b)) (u : Vec ty b) :=
    sInf {z | z∈D ∧ u≤z}
theorem delta_col [DecidableEq O] (hr : ∀ y, 𝟙 (ty y)≤R y y) (y : O) :
    delta ty y ≤ Col ty R y := by
  intro x
  by_cases h : x=y
  · subst x
    simpa [delta,Col] using hr y
  · simp [delta,h]
theorem profile_unit_col
    (hm : ∀ {a b c : S} (f : a⟶b), Monotone (fun g : b⟶c => f≫g))
    (y : O) (z : Vec ty (ty y)) (hz : Profile ty R z)
    (hy : 𝟙 (ty y) ≤ z y) : Col ty R y≤z := by
  intro x
  have h := hm (R x y) hy
  change R x y ≫ 𝟙 (ty y) ≤ R x y ≫ z y at h
  rw [Category.comp_id] at h
  exact h.trans (hz x y)
theorem exact_column [DecidableEq O] (y : O) (D : Set (Vec ty (ty y)))
    (hr : ∀ y, 𝟙 (ty y)≤R y y)
    (hm : ∀ {a b c : S} (f : a⟶b), Monotone (fun g : b⟶c => f≫g))
    (hcol : Col ty R y∈D) (hp : ∀ z∈D, Profile ty R z) :
    J ty D (delta ty y)=Col ty R y := by
  apply le_antisymm
  · exact sInf_le ⟨hcol,delta_col ty R hr y⟩
  · apply le_sInf
    intro z hz
    apply profile_unit_col ty R hm y z (hp z hz.1)
    simpa [delta] using hz.2 y

def MeetClosed {b : S} (D : Set (Vec ty b)) : Prop :=
  ∀ s : Set (Vec ty b), s⊆D → sInf s∈D
def Closed (D : ∀ b, Set (Vec ty b)) : Prop :=
  (∀ b, MeetClosed ty (D b)) ∧
  ∀ {a b : S} (f : a⟶b) z, z∈D b → cot lr ty f z∈D a
theorem j_ext {b : S} (D : Set (Vec ty b)) (u : Vec ty b) :
    u≤J ty D u := le_sInf (fun _ hz => hz.2)
theorem j_mem {b : S} {D : Set (Vec ty b)} (hD : MeetClosed ty D) (u : Vec ty b) :
    J ty D u∈D := hD _ (fun _ hz => hz.1)
theorem j_below {b : S} {D : Set (Vec ty b)} {u z : Vec ty b} (hz : z∈D) (hu : u≤z) :
    J ty D u≤z := sInf_le ⟨hz,hu⟩
theorem j_mono {b : S} (D : Set (Vec ty b)) :
    Monotone (J ty D) := by
  intro a b hab
  apply le_sInf
  intro z hz
  exact j_below ty hz.1 (hab.trans hz.2)
include lrLaw in
theorem typed_action_quotient (D : ∀ b, Set (Vec ty b)) (hd : Closed lr ty D)
    {a b : S} (f : a⟶b) (u : Vec ty a) :
    J ty (D b) (act ty f (J ty (D a) u))=
      J ty (D b) (act ty f u) := by
  let z := J ty (D b) (act ty f u)
  have hz : z∈D b := j_mem ty (hd.1 b) _
  have hadj := action_adj lr lrLaw ty f
  apply le_antisymm
  · apply j_below ty hz
    apply (hadj _ _).2
    apply j_below ty (hd.2 f z hz)
    apply (hadj _ _).1
    exact j_ext ty (D b) _
  · exact j_mono ty (D b) (hadj.monotone_l (j_ext ty (D a) u))
theorem typed_lower_separator (D : ∀ b, Set (Vec ty b)) (hd : ∀ b, MeetClosed ty (D b))
    {a b : S} (f : a⟶b) (u : Vec ty a) (v : Vec ty b) :
    act ty f u≤J ty (D b) v ↔
      ∀ z∈D b, v≤z → act ty f u≤z := by
  constructor
  · intro h z hz hv
    exact h.trans (j_below ty hz hv)
  · intro h
    exact h _ (j_mem ty (hd b) v) (j_ext ty (D b) v)
include lrLaw in
theorem typed_scaled_positive (D : ∀ b, Set (Vec ty b)) (hd : Closed lr ty D)
    {a b : S} (f : a⟶b) (u : Vec ty a) (v : Vec ty b) :
    (∀ z∈D b, v≤z → act ty f u≤z) ↔
      ∀ {c : S} (k : b⟶c) z, z∈D c → act ty k v≤z → act ty (f≫k) u≤z := by
  constructor
  · intro h c k z hz hv
    rw [action_comp ty f k u]
    have adj := action_adj lr lrLaw ty k
    apply (adj _ _).2
    exact h _ (hd.2 k z hz) ((adj _ _).1 hv)
  · intro h z hz hv
    have he : act ty (𝟙 b) v=v := by funext x; exact Category.comp_id _
    have he' : f≫𝟙 b=f := Category.comp_id f
    have hv' : act ty (𝟙 b) v≤z := by rwa [he]
    simpa only [he'] using h (𝟙 b) z hz hv'
end Typed

section Asymmetric
def rightGood (H : Set Bool) : Set Bool := {g | ∀ f : Bool, f∈H}
def leftGood (H : Set Bool) : Set Bool := {f | ∀ _g : Bool, f∈H}
theorem right_residual_uniform (H : Set Bool) :
    rightGood H = ∅ ∨ rightGood H = Set.univ := by
  classical
  by_cases h : ∀ f : Bool, f∈H
  · right; ext g; change (∀ f : Bool, f∈H) ↔ True; exact ⟨fun _ => trivial,fun _ => h⟩
  · left; ext g; change (∀ f : Bool, f∈H) ↔ False; exact ⟨h,False.elim⟩
theorem left_residual_identity (H : Set Bool) : leftGood H=H := by
  ext f
  constructor
  · intro h
    exact h false
  · intro h g
    exact h
theorem left_residual_partial :
    leftGood ({false} : Set Bool) ≠ ∅ ∧
      leftGood ({false} : Set Bool) ≠ Set.univ := by
  rw [left_residual_identity]
  constructor
  · intro h
    have hb : false ∈ ({false} : Set Bool) := by simp
    rw [h] at hb
    exact hb
  · intro h
    have hb : true ∈ (Set.univ : Set Bool) := Set.mem_univ _
    rw [← h] at hb
    simpa using hb
end Asymmetric

section Units
variable {A : Type u} {L : Type v} {M : Type w} [CompleteLattice L] [CompleteLattice M]
variable (ins : A→L→M) (pr : A→M→L)
variable [DecidableEq A]
variable (cross : ∀ a b (z : L), pr a (ins b z) = if a=b then z else ⊥)
variable (prSup : ∀ (a : A) (x : A→M), pr a (⨆ i,x i)=⨆ i,pr a (x i))
variable (decompose : ∀ x : M, (⨆ a, ins a (pr a x))=x)
def toTuple (x : M) : A→L := fun a => pr a x
def fromTuple (z : A→L) : M := ⨆ a, ins a (z a)
include cross prSup in
theorem to_from (z : A→L) : toTuple pr (fromTuple ins z)=z := by
  funext a
  change pr a (⨆ i,ins i (z i))=z a
  rw [prSup]
  apply le_antisymm
  · apply iSup_le
    intro b
    rw [cross]
    split
    · rename_i e
      simp [e]
    · exact bot_le
  · have h := le_iSup (fun b => pr a (ins b (z b))) a
    simpa [cross] using h
include decompose in
theorem from_to (x : M) : fromTuple ins (toTuple pr x)=x :=
  decompose x
include cross prSup decompose in
def coordinateEquiv : M ≃ (A→L) where
  toFun := toTuple pr
  invFun := fromTuple ins
  left_inv := from_to ins pr decompose
  right_inv := to_from ins pr cross prSup
include decompose in
theorem coordinates_separate {x y : M} (h : toTuple pr x = toTuple pr y) : x=y := by
  rw [← from_to ins pr decompose x,← from_to ins pr decompose y,h]
theorem component_morphism {L' M' : Type z}
    [CompleteLattice L'] [CompleteLattice M']
    (pr' : A→M'→L') (k : L→L') (m : M→M')
    (h : ∀ a x, pr' a (m x)=k (pr a x)) (x : M) :
    toTuple pr' (m x) = fun a => k (toTuple pr x a) := by
  funext a
  exact h a x
end Units

section Atoms
variable {A : Type u} {B : Type v} {W : Type w}
variable (supp : W→Set (A×B))
theorem cell_witness_injective (chooseW : A×B→W)
    (h : ∀ c, c∈supp (chooseW c))
    (hatom : ∀ w c d, c∈supp w → d∈supp w → c=d) :
    Function.Injective chooseW := by
  intro c d he
  apply hatom (chooseW c)
  · exact h c
  · simpa only [he] using h d
theorem atom_coverage_lower [Fintype A] [Fintype B] [Fintype W]
    (hcover : ∀ c : A×B, ∃ w, c∈supp w)
    (hatom : ∀ w c d, c∈supp w → d∈supp w → c=d) :
    Fintype.card A * Fintype.card B ≤ Fintype.card W := by
  classical
  choose f hf using hcover
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f (cell_witness_injective supp f hf hatom)
theorem native_return_atom {G : Type z} (ret : W→G) (native : G→Set (A×B))
    (hret : ∀ w, supp w ⊆ native (ret w))
    (hatom : ∀ g c d, c∈native g → d∈native g → c=d) :
    ∀ w c d, c∈supp w → d∈supp w → c=d :=
  fun w c d hc hd => hatom (ret w) c d (hret w hc) (hret w hd)
theorem atomic_exact_achieved (c : A×B) :
    c∈({c} : Set (A×B)) := by simp
theorem atomic_cardinal_exact [Fintype A] [Fintype B] :
    Fintype.card (A×B)=Fintype.card A*Fintype.card B := Fintype.card_prod A B
end Atoms

section MatrixResidual
variable {A : Type u} {B : Type v} {C : Type w} {V : Type z} [CompleteLattice V]
variable (mul rr lr : V→V→V)
variable (hr : ∀ g f h, mul g f≤h ↔ g≤rr h f)
variable (hl : ∀ g f h, mul g f≤h ↔ f≤lr g h)
def matrixComp (g : C→B→V) (f : B→A→V) : C→A→V :=
    fun c a => ⨆ b, mul (g c b) (f b a)
include hr in
theorem matrix_right_division (f : B→A→V) (g : C→B→V) (h : C→A→V) :
    (∀ c a, matrixComp mul g f c a≤h c a) ↔
      ∀ c b, g c b≤⨅ a,rr (h c a) (f b a) := by
  constructor
  · intro he c b
    apply le_iInf
    intro a
    apply (hr _ _ _).1
    exact (le_iSup (fun b => mul (g c b) (f b a)) b).trans (he c a)
  · intro he c a
    apply iSup_le
    intro b
    exact (hr _ _ _).2 ((he c b).trans (iInf_le _ a))
include hl in
theorem matrix_left_division (f : B→A→V) (g : C→B→V) (h : C→A→V) :
    (∀ c a, matrixComp mul g f c a≤h c a) ↔
      ∀ b a, f b a≤⨅ c, lr (g c b) (h c a) := by
  constructor
  · intro he b a
    apply le_iInf
    intro c
    apply (hl _ _ _).1
    exact (le_iSup (fun b => mul (g c b) (f b a)) b).trans (he c a)
  · intro he c a
    apply iSup_le
    intro b
    exact (hl _ _ _).2 ((he b a).trans (iInf_le _ c))
variable {W : Type z} [CompleteLattice W]
variable (J : V→W) (rr' lr' : W→W→W)
variable (meetJ : ∀ f : A→V, J (⨅ a,f a)=⨅ a,J (f a))
variable (rrJ : ∀ h f,J (rr h f)=rr' (J h) (J f))
include meetJ rrJ in
theorem right_matrix_change (h : C→A→V) (f : B→A→V) (c : C) (b : B) :
    J (⨅ a,rr (h c a) (f b a)) = ⨅ a,rr' (J (h c a)) (J (f b a)) := by
  rw [meetJ]
  congr 1
  funext a
  exact rrJ _ _
variable (meetJC : ∀ f : C→V, J (⨅ c,f c)=⨅ c,J (f c))
variable (lrJ : ∀ g h,J (lr g h)=lr' (J g) (J h))
include meetJC lrJ in
theorem left_matrix_change (h : C→A→V) (g : C→B→V) (b : B) (a : A) :
    J (⨅ c,lr (g c b) (h c a)) = ⨅ c,lr' (J (g c b)) (J (h c a)) := by
  rw [meetJC]
  congr 1
  funext c
  exact lrJ _ _
end MatrixResidual

section CoordinateGrade
variable {A : Type u} {B : Type v} {V : Type w} {L : Type z}
variable [CompleteLattice V] [CompleteLattice L]
variable (act : V→L→L) (H : L→L→V)
variable (hgrade : ∀ v x y, act v x≤y ↔ v≤H x y)
def matrixAction (f : B→A→V) (x : A→L) : B→L :=
    fun b => ⨆ a,act (f b a) (x a)
include hgrade in
theorem coordinate_grade (f : B→A→V) (x : A→L) (y : B→L) :
    matrixAction act f x≤y ↔ ∀ b a,f b a≤H (x a) (y b) := by
  constructor
  · intro h b a
    apply (hgrade _ _ _).1
    exact (le_iSup (fun a => act (f b a) (x a)) a).trans (h b)
  · intro h b
    apply iSup_le
    intro a
    exact (hgrade _ _ _).2 (h b a)
end CoordinateGrade

section FreeFactor
variable {F : Type u} {L : Type v} [CompleteLattice F] [PartialOrder L]
variable (lam : F→L) (alpha : L→F)
variable (hAdj : GaloisConnection lam alpha)
variable (D : Set F)
def close (u : F) : F := sInf {z | z∈D ∧ u≤z}
include hAdj in
theorem free_factor (h : ∀ x : L, alpha x∈D) (u : F) :
    lam (close D u)=lam u := by
  apply le_antisymm
  · apply (hAdj _ _).2
    apply sInf_le
    exact ⟨h _, (hAdj _ _).1 le_rfl⟩
  · exact hAdj.monotone_l (le_sInf (fun _ hz => hz.2))
theorem quotient_unique_on_terms (j : F→F) (h : ∀ z∈D,j z=z)
    (f g : F→L) (heq : ∀ u, f (j u)=g (j u)) :
    ∀ z∈D,f z=g z := by
  intro z hz
  simpa only [h z hz] using heq z
end FreeFactor

end TypedRealization