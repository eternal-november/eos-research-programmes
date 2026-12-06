import Mathlib

open Set
namespace GradedRelationalQuotients
universe u v w z
abbrev Reln (X : Type u) (Y : Type v) := X→Y→Prop

def RLe {X : Type u} {Y : Type v} (r s : Reln X Y) : Prop :=
  ∀ x y,r x y → s x y

def Comp {X : Type u} {Y : Type v} {Z : Type w} (r : Reln X Y) (s : Reln Y Z) : Reln X Z :=
  fun x z=>∃ y,r x y ∧ s y z

def EqRel (X : Type u) : Reln X X := fun x y=>x=y

def RPre {X : Type u} (e : Reln X X) : Prop := Reflexive e ∧ Transitive e

def Sat {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y) (r : Reln X Y) :=
  Comp (Comp e r) d

theorem rle_refl {X : Type u} {Y : Type v} (r : Reln X Y) : RLe r r :=
  fun _ _ h=>h

theorem rle_trans {X : Type u} {Y : Type v} (r s t : Reln X Y)
    (h : RLe r s) (h' : RLe s t) : RLe r t :=
  fun x y hp=>h' x y (h x y hp)

theorem rle_antisymm {X : Type u} {Y : Type v} (r s : Reln X Y)
    (h : RLe r s) (h' : RLe s r) : r=s := by
  funext x y
  exact propext ⟨h x y,h' x y⟩

theorem comp_assoc {X : Type u} {Y : Type v} {Z : Type w} {W : Type z}
    (r : Reln X Y) (s : Reln Y Z) (t : Reln Z W) :
    Comp (Comp r s) t=Comp r (Comp s t) := by
  funext x w
  apply propext
  constructor
  · rintro ⟨z,⟨y,hr,hs⟩,ht⟩
    exact ⟨y,hr,z,hs,ht⟩
  · rintro ⟨y,hr,z,hs,ht⟩
    exact ⟨z,⟨y,hr,hs⟩,ht⟩

theorem comp_mono {X : Type u} {Y : Type v} {Z : Type w}
    (r r' : Reln X Y) (s s' : Reln Y Z) (hr : RLe r r') (hs : RLe s s') :
    RLe (Comp r s) (Comp r' s') := by
  rintro x z ⟨y,hy,hy'⟩
  exact ⟨y,hr _ _ hy,hs _ _ hy'⟩

theorem comp_eq_left {X : Type u} {Y : Type v} (r : Reln X Y) :
    Comp (EqRel X) r=r := by
  funext x y
  exact propext ⟨by rintro ⟨z,rfl,h⟩; exact h,fun h=>⟨x,rfl,h⟩⟩

theorem comp_eq_right {X : Type u} {Y : Type v} (r : Reln X Y) :
    Comp r (EqRel Y)=r := by
  funext x y
  exact propext ⟨by rintro ⟨z,h,rfl⟩; exact h,fun h=>⟨y,h,rfl⟩⟩

theorem preorder_idempotent {X : Type u} (e : Reln X X) (he : RPre e) :
    Comp e e=e := by
  funext x y
  exact propext ⟨fun ⟨z,hz,hz'⟩=>he.2 hz hz',fun h=>⟨x,he.1 x,h⟩⟩

theorem sat_extensive {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (r : Reln X Y) : RLe r (Sat e d r) :=
  fun x y h=>⟨y,⟨x,he _,h⟩,hd _⟩

theorem sat_mono {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (r s : Reln X Y) (h : RLe r s) : RLe (Sat e d r) (Sat e d s) :=
  comp_mono _ _ _ _ (comp_mono _ _ _ _ (rle_refl e) h) (rle_refl d)

theorem sat_idempotent {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : RPre e) (hd : RPre d) (r : Reln X Y) :
    Sat e d (Sat e d r)=Sat e d r := by
  apply rle_antisymm
  · rintro x y ⟨z,⟨x',hxx',⟨w,⟨v,hx'v,hvw⟩,hwz⟩⟩,hzy⟩
    exact ⟨w,⟨v,he.2 hxx' hx'v,hvw⟩,hd.2 hwz hzy⟩
  · exact sat_extensive e d he.1 hd.1 _

theorem sat_least {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (r s : Reln X Y) (h : RLe r s) (hs : Sat e d s=s) : RLe (Sat e d r) s := by
  have hh := sat_mono e d r s h
  rwa [hs] at hh

theorem saturated_left {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (r : Reln X Y) (hs : Sat e d r=r) :
    Comp e r=r := by
  funext x y
  apply propext
  constructor
  · intro h
    have hh : Sat e d r x y := ⟨y,h,hd y⟩
    rwa [hs] at hh
  · exact fun h=>⟨x,he x,h⟩

theorem saturated_right {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (r : Reln X Y) (hs : Sat e d r=r) :
    Comp r d=r := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,hz,hdz⟩
    have hh : Sat e d r x y := ⟨z,⟨x,he x,hz⟩,hdz⟩
    rwa [hs] at hh
  · exact fun h=>⟨y,h,hd y⟩

theorem saturated_iff_two_sides {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (r : Reln X Y) :
    Sat e d r=r ↔ Comp e r=r ∧ Comp r d=r := by
  constructor
  · exact fun h=>⟨saturated_left e d he hd r h,saturated_right e d he hd r h⟩
  · rintro ⟨h,h'⟩
    unfold Sat
    rw [h,h']

theorem saturated_shrink {X : Type u} {Y : Type v}
    (e e' : Reln X X) (d d' : Reln Y Y) (he : Reflexive e') (hd : Reflexive d')
    (hE : RLe e' e) (hD : RLe d' d) (r : Reln X Y) (h : Sat e d r=r) :
    Sat e' d' r=r := by
  apply rle_antisymm
  · have hh := comp_mono _ _ _ _ (comp_mono _ _ _ _ hE (rle_refl r)) hD
    change RLe (Sat e' d' r) (Sat e d r) at hh
    rwa [h] at hh
  · exact sat_extensive e' d' he hd r

def Adj {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (f : Reln X Y) (g : Reln Y X) : Prop :=
  Sat e d f=f ∧ Sat d e g=g ∧ RLe e (Comp f g) ∧ RLe (Comp g f) d

theorem adjoint_choice_exists {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (f : Reln X Y) (g : Reln Y X) (h : Adj e d f g) (x : X) :
    ∃ y,f x y ∧ g y x := h.2.2.1 x x (he x)

theorem adjoint_left_row {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (f : Reln X Y) (g : Reln Y X)
    (h : Adj e d f g) (x : X) (y : Y) (hfy : f x y) (hgy : g y x) (z : Y) :
    f x z ↔ d y z := by
  constructor
  · exact fun hfz=>h.2.2.2 y z ⟨x,hgy,hfz⟩
  · intro hyz
    have hh : Comp f d x z := ⟨y,hfy,hyz⟩
    rwa [saturated_right e d he hd f h.1] at hh

theorem adjoint_right_row {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d) (f : Reln X Y) (g : Reln Y X)
    (h : Adj e d f g) (x : X) (y : Y) (hfy : f x y) (hgy : g y x) (z : Y) :
    g z x ↔ d z y := by
  constructor
  · exact fun hgz=>h.2.2.2 z y ⟨x,hgz,hfy⟩
  · intro hzy
    have hh : Comp d g z x := ⟨y,hzy,hgy⟩
    rwa [saturated_left d e hd he g h.2.1] at hh

theorem adjoint_choices_agree_mod {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (f : Reln X Y) (g : Reln Y X) (h : Adj e d f g)
    (x : X) (y z : Y) (hy : f x y ∧ g y x) (hz : f x z ∧ g z x) :
    d y z ∧ d z y :=
  ⟨h.2.2.2 y z ⟨x,hy.2,hz.1⟩,h.2.2.2 z y ⟨x,hz.2,hy.1⟩⟩

theorem adjoint_selected_monotone {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d)
    (f : Reln X Y) (g : Reln Y X) (h : Adj e d f g)
    (x x' : X) (y y' : Y) (hx : e x x')
    (hy : f x y ∧ g y x) (hy' : f x' y' ∧ g y' x') : d y y' := by
  have hh : Comp e f x y' := ⟨x',hx,hy'.1⟩
  rw [saturated_left e d he hd f h.1] at hh
  exact h.2.2.2 y y' ⟨x,hy.2,hh⟩

theorem adjoint_kernel_order_exact {X : Type u} {Y : Type v} (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : RPre d) (f : Reln X Y) (g : Reln Y X)
    (h : Adj e d f g) (x x' : X) (y y' : Y)
    (hy : f x y ∧ g y x) (hy' : f x' y' ∧ g y' x') :
    Comp f g x x' ↔ d y y' := by
  constructor
  · rintro ⟨z,hfz,hgz⟩
    exact hd.2 ((adjoint_left_row e d he hd.1 f g h x y hy.1 hy.2 z).mp hfz)
      ((adjoint_right_row e d he hd.1 f g h x' y' hy'.1 hy'.2 z).mp hgz)
  · intro hyy
    exact ⟨y',(adjoint_left_row e d he hd.1 f g h x y hy.1 hy.2 y').mpr hyy,hy'.2⟩

theorem quotient_projection_adjoint {X : Type u} (i e : Reln X X)
    (hi : RPre i) (he : RPre e) (hie : RLe i e) :
    Adj i e e e := by
  have hcomp := preorder_idempotent e he
  have hleft : Comp i e=e := by
    apply rle_antisymm
    · rintro x y ⟨z,hz,hzy⟩
      exact he.2 (hie _ _ hz) hzy
    · exact fun x y h=>⟨x,hi.1 x,h⟩
  have hright : Comp e i=e := by
    apply rle_antisymm
    · rintro x y ⟨z,hxz,hzy⟩
      exact he.2 hxz (hie _ _ hzy)
    · exact fun x y h=>⟨y,h,hi.1 y⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold Sat; rw [hleft,hcomp]
  · unfold Sat; rw [hcomp,hright]
  · simpa [hcomp] using hie
  · simpa [hcomp] using rle_refl e

theorem compatible_adjoint_factor {X : Type u} {Y : Type v}
    (i e : Reln X X) (d : Reln Y Y) (hi : Reflexive i) (he : RPre e) (hd : RPre d)
    (f : Reln X Y) (g : Reln Y X) (h : Adj i d f g)
    (hk : RLe e (Comp f g)) : Adj e d f g := by
  have hf : Comp f d=f := saturated_right i d hi hd.1 f h.1
  have hg : Comp d g=g := saturated_left d i hd.1 hi g h.2.1
  refine ⟨?_,?_,hk,h.2.2.2⟩
  · apply rle_antisymm
    · rintro x y ⟨z,⟨x',hxx',hfx'⟩,hzy⟩
      obtain ⟨v,hfx,hgx'⟩ := hk x x' hxx'
      have hvz : d v z := h.2.2.2 v z ⟨x',hgx',hfx'⟩
      have hh : Comp f d x y := ⟨v,hfx,hd.2 hvz hzy⟩
      rwa [hf] at hh
    · exact sat_extensive e d he.1 hd.1 f
  · apply rle_antisymm
    · rintro y x ⟨z,⟨v,hyv,hgv⟩,hzx⟩
      obtain ⟨u,hfz,hgx⟩ := hk z x hzx
      have hvu := h.2.2.2 v u ⟨z,hgv,hfz⟩
      have hh : Comp d g y x := ⟨u,hd.2 hyv hvu,hgx⟩
      rwa [hg] at hh
    · exact sat_extensive d e hd.1 he.1 g

theorem quotient_factor_restrict {X : Type u} {Y : Type v}
    (i e : Reln X X) (d : Reln Y Y) (hi : Reflexive i) (hd : Reflexive d)
    (hie : RLe i e) (f : Reln X Y) (g : Reln Y X) (he : Adj e d f g) :
    Adj i d f g ∧ RLe e (Comp f g) := by
  refine ⟨⟨?_,?_,rle_trans _ _ _ hie he.2.2.1,he.2.2.2⟩,he.2.2.1⟩
  · exact saturated_shrink e i d d hi hd hie (rle_refl d) f he.1
  · exact saturated_shrink d d e i hd hi (rle_refl d) hie g he.2.1

theorem quotient_factor_left_unique {X : Type u} {Y : Type v}
    (e : Reln X X) (d : Reln Y Y) (he : Reflexive e) (hd : Reflexive d)
    (f f' : Reln X Y) (hs : Sat e d f=f) (hs' : Sat e d f'=f')
    (h : Comp e f=Comp e f') : f=f' := by
  rw [saturated_left e d he hd f hs,saturated_left e d he hd f' hs'] at h
  exact h

section NativeMaps
variable {X : Type u} {Y : Type v}

def LGraph (d : Reln Y Y) (f : X→Y) : Reln X Y := fun x y=>d (f x) y
def RGraph (d : Reln Y Y) (f : X→Y) : Reln Y X := fun y x=>d y (f x)

theorem native_graph_adjoint (e : Reln X X) (d : Reln Y Y) (he : RPre e) (hd : RPre d)
    (f : X→Y) (hm : ∀ x x',e x x' → d (f x) (f x')) :
    Adj e d (LGraph d f) (RGraph d f) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply rle_antisymm
    · rintro x y ⟨z,⟨x',hx,hf⟩,hzy⟩
      exact hd.2 (hm _ _ hx) (hd.2 hf hzy)
    · exact sat_extensive e d he.1 hd.1 _
  · apply rle_antisymm
    · rintro y x ⟨x',⟨u,hyu,huf⟩,hx⟩
      exact hd.2 hyu (hd.2 huf (hm _ _ hx))
    · exact sat_extensive d e hd.1 he.1 _
  · exact fun x x' h=>⟨f x,hd.1 _,hm _ _ h⟩
  · rintro y z ⟨x,hx,hxz⟩
    exact hd.2 hx hxz

theorem native_kernel_order (d : Reln Y Y) (hd : RPre d) (f : X→Y)
    (x x' : X) : Comp (LGraph d f) (RGraph d f) x x' ↔ d (f x) (f x') :=
  ⟨fun ⟨y,hy,hy'⟩=>hd.2 hy hy',fun h=>⟨f x,hd.1 _,h⟩⟩

theorem onto_native_counit_equal (d : Reln Y Y) (hd : RPre d) (f : X→Y)
    (hf : Function.Surjective f) : Comp (RGraph d f) (LGraph d f)=d := by
  funext y z
  apply propext
  constructor
  · rintro ⟨x,hx,hxz⟩
    exact hd.2 hx hxz
  · intro hyz
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,hd.1 _,hyz⟩

theorem native_whole_order_kernel (e : Reln X X) (d : Reln Y Y) (hd : RPre d)
    (f : X→Y) (h : ∀ x x',e x x'↔d (f x) (f x')) :
    Comp (LGraph d f) (RGraph d f)=e := by
  funext x x'
  exact propext ((native_kernel_order d hd f x x').trans (h x x').symm)

theorem reindex_chosen_record {X' : Type w} {Y' : Type z}
    (e' : Reln X' X') (d' : Reln Y' Y') (f : Reln X Y) (g : Reln Y X)
    (f' : Reln X' Y') (g' : Reln Y' X') (h' : Adj e' d' f' g')
    (u : X→X') (v : Y→Y')
    (hf : ∀ x y,f x y → f' (u x) (v y))
    (hg : ∀ y x,g y x → g' (v y) (u x))
    (x : X) (y : Y) (z : Y') (hy : f x y ∧ g y x)
    (hz : f' (u x) z ∧ g' z (u x)) :
    d' (v y) z ∧ d' z (v y) :=
  adjoint_choices_agree_mod e' d' f' g' h' (u x) (v y) z ⟨hf _ _ hy.1,hg _ _ hy.2⟩ hz

end NativeMaps


section AdjComposition
variable {X : Type u} {Y : Type v} {Z : Type w}

theorem right_adjoint_unique (e : Reln X X) (d : Reln Y Y)
    (he : Reflexive e) (hd : Reflexive d)
    (f : Reln X Y) (g g' : Reln Y X) (h : Adj e d f g) (h' : Adj e d f g') :
    g=g' := by
  apply rle_antisymm
  · intro y x hgy
    obtain ⟨z,hfz,hg'z⟩ := adjoint_choice_exists e d he f g' h' x
    have hyz : d y z := h.2.2.2 y z ⟨x,hgy,hfz⟩
    have hh : Comp d g' y x := ⟨z,hyz,hg'z⟩
    rwa [saturated_left d e hd he g' h'.2.1] at hh
  · intro y x hg'y
    obtain ⟨z,hfz,hgz⟩ := adjoint_choice_exists e d he f g h x
    have hyz : d y z := h'.2.2.2 y z ⟨x,hg'y,hfz⟩
    have hh : Comp d g y x := ⟨z,hyz,hgz⟩
    rwa [saturated_left d e hd he g h.2.1] at hh

theorem saturated_comp_closed (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : Reflexive e) (hd : Reflexive d) (hk : Reflexive k)
    (p : Reln X Y) (q : Reln Y Z) (hp : Sat e d p=p) (hq : Sat d k q=q) :
    Sat e k (Comp p q)=Comp p q := by
  refine (saturated_iff_two_sides e k he hk _).mpr ⟨?_,?_⟩
  · rw [←comp_assoc,saturated_left e d he hd p hp]
  · rw [comp_assoc,saturated_right d k hd hk q hq]

theorem adjoints_compose (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : Reflexive e) (hd : Reflexive d) (hk : Reflexive k)
    (p : Reln X Y) (p' : Reln Y X) (q : Reln Y Z) (q' : Reln Z Y)
    (hp : Adj e d p p') (hq : Adj d k q q') :
    Adj e k (Comp p q) (Comp q' p') := by
  refine ⟨saturated_comp_closed e d k he hd hk p q hp.1 hq.1,
    saturated_comp_closed k d e hk hd he q' p' hq.2.1 hp.2.1,?_,?_⟩
  · intro x x' hx
    obtain ⟨y,hy,hy'⟩ := hp.2.2.1 x x' hx
    obtain ⟨z,hz,hz'⟩ := hq.2.2.1 y y (hd y)
    exact ⟨z,⟨y,hy,hz⟩,⟨y,hz',hy'⟩⟩
  · rintro z z' ⟨x,⟨y,hy,hp'x⟩,⟨y',hpx,hqz⟩⟩
    have hdyy := hp.2.2.2 y y' ⟨x,hp'x,hpx⟩
    have hh : Comp d q y z' := ⟨y',hdyy,hqz⟩
    rw [saturated_left d k hd hk q hq.1] at hh
    exact hq.2.2.2 z z' ⟨y,hy,hh⟩

theorem stable_native_map_descends (i e : Reln X X) (hi : RPre i) (he : RPre e)
    (hie : RLe i e) (t : X→X)
    (ht : ∀ x y,e x y → e (t x) (t y)) :
    Adj e e (LGraph e t) (RGraph e t) :=
  native_graph_adjoint e e he he t ht

end AdjComposition

section LaxClosure
variable {X : Type u} {Y : Type v} {Z : Type w}

theorem lax_middle_insertion_exact (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : RPre e) (hd : RPre d) (hk : RPre k)
    (p : Reln X Y) (q : Reln Y Z) :
    Comp (Sat e d p) (Sat d k q)=Sat e k (Comp (Comp p d) q) := by
  apply rle_antisymm
  · rintro x z ⟨y,⟨y₀,⟨x₀,hx,hp⟩,hy₀⟩,
      ⟨z₀,⟨y₁,hy₁,hq⟩,hz⟩⟩
    exact ⟨z₀,⟨x₀,hx,⟨y₁,⟨y₀,hp,hd.2 hy₀ hy₁⟩,hq⟩⟩,hz⟩
  · rintro x z ⟨z₀,⟨x₀,hx,⟨y₁,⟨y₀,hp,hy⟩,hq⟩⟩,hz⟩
    exact ⟨y₀,⟨y₀,⟨x₀,hx,hp⟩,hd.1 _⟩,⟨z₀,⟨y₁,hy,hq⟩,hz⟩⟩

theorem saturating_composite_le (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : RPre e) (hd : RPre d) (hk : RPre k)
    (p : Reln X Y) (q : Reln Y Z) :
    RLe (Sat e k (Comp p q)) (Comp (Sat e d p) (Sat d k q)) := by
  rw [lax_middle_insertion_exact e d k he hd hk p q]
  apply sat_mono
  rintro x z ⟨y,hp,hq⟩
  exact ⟨y,⟨y,hp,hd.1 _⟩,hq⟩

theorem left_mid_saturation_suffices (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : RPre e) (hd : RPre d) (hk : RPre k)
    (p : Reln X Y) (q : Reln Y Z) (h : Comp (Comp e p) d=Comp e p) :
    Comp (Sat e d p) (Sat d k q)=Sat e k (Comp p q) := by
  rw [lax_middle_insertion_exact e d k he hd hk p q]
  unfold Sat
  rw [←comp_assoc e (Comp p d) q,←comp_assoc e p d,h,comp_assoc e p q]

theorem right_mid_saturation_suffices (e : Reln X X) (d : Reln Y Y) (k : Reln Z Z)
    (he : RPre e) (hd : RPre d) (hk : RPre k)
    (p : Reln X Y) (q : Reln Y Z) (h : Comp d (Comp q k)=Comp q k) :
    Comp (Sat e d p) (Sat d k q)=Sat e k (Comp p q) := by
  rw [lax_middle_insertion_exact e d k he hd hk p q]
  unfold Sat
  simp only [comp_assoc,h]

theorem identity_context_exact_iff (e : Reln X X) (d : Reln Y Y)
    (he : RPre e) (hd : RPre d) (p : Reln X Y) :
    Comp (Sat e d p) (Sat d (EqRel Y) (EqRel Y))=Sat e (EqRel Y) (Comp p (EqRel Y))
      ↔ Comp (Comp e p) d=Comp e p := by
  have hi : Sat d (EqRel Y) (EqRel Y)=d := by
    unfold Sat; rw [comp_eq_right,comp_eq_right]
  rw [hi,comp_eq_right]
  unfold Sat
  rw [comp_assoc (Comp e p) d d,preorder_idempotent d hd,comp_eq_right]

end LaxClosure

section PushPull
variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z}

def Push (p : Reln X Y) (aR : Reln A X) (bL : Reln Y B) := Comp (Comp aR p) bL
def Pull (p : Reln A B) (aL : Reln X A) (bR : Reln B Y) := Comp (Comp aL p) bR

theorem pull_push_saturates (p : Reln X Y)
    (aL : Reln X A) (aR : Reln A X) (bL : Reln Y B) (bR : Reln B Y)
    (e : Reln X X) (d : Reln Y Y)
    (ha : Comp aL aR=e) (hb : Comp bL bR=d) :
    Pull (Push p aR bL) aL bR=Sat e d p := by
  unfold Pull Push Sat
  rw [←comp_assoc aL (Comp aR p) bL,←comp_assoc aL aR p,
    ha,comp_assoc (Comp e p) bL bR,hb]

theorem push_pull_exact (p : Reln A B)
    (aL : Reln X A) (aR : Reln A X) (bL : Reln Y B) (bR : Reln B Y)
    (e : Reln A A) (d : Reln B B)
    (ha : Comp aR aL=e) (hb : Comp bR bL=d) (hp : Sat e d p=p) :
    Push (Pull p aL bR) aR bL=p := by
  unfold Push Pull
  rw [←comp_assoc aR (Comp aL p) bR,←comp_assoc aR aL p,
    ha,comp_assoc (Comp e p) bR bL,hb]
  exact hp

end PushPull


section NativeClosure
variable {A : Type u}

def ClosedRules (rules : Finset A→A→Prop) (C : Set A) : Prop :=
  ∀ F a,rules F a → (∀ b∈F,b∈C) → a∈C

inductive Derives (rules : Finset A→A→Prop) (S : Set A) : A→Prop
  | seed {a} (h : a∈S) : Derives rules S a
  | infer (F : Finset A) (a : A) (h : rules F a)
      (prem : ∀ b∈F,Derives rules S b) : Derives rules S a

def ClosureR (rules : Finset A→A→Prop) (S : Set A) : Set A :=
  {a | Derives rules S a}

theorem closure_seed (rules : Finset A→A→Prop) (S : Set A) : S⊆ClosureR rules S :=
  fun _ h=>Derives.seed h

theorem closure_closed (rules : Finset A→A→Prop) (S : Set A) :
    ClosedRules rules (ClosureR rules S) :=
  fun F a h hp=>Derives.infer F a h hp

theorem closure_least (rules : Finset A→A→Prop) (S C : Set A)
    (hS : S⊆C) (hC : ClosedRules rules C) : ClosureR rules S⊆C := by
  intro a ha
  change Derives rules S a at ha
  induction ha with
  | seed h => exact hS h
  | infer F a h prem ih => exact hC F a h ih

theorem closure_mono (rules : Finset A→A→Prop) (S T : Set A) (h : S⊆T) :
    ClosureR rules S⊆ClosureR rules T :=
  closure_least rules S _ (h.trans (closure_seed rules T)) (closure_closed rules T)

theorem closure_eq_if_closed (rules : Finset A→A→Prop) (C : Set A) (h : ClosedRules rules C) :
    ClosureR rules C=C :=
  Subset.antisymm (closure_least rules C C (Subset.refl _) h) (closure_seed rules C)

theorem closure_idempotent (rules : Finset A→A→Prop) (S : Set A) :
    ClosureR rules (ClosureR rules S)=ClosureR rules S :=
  closure_eq_if_closed rules _ (closure_closed rules S)

theorem closure_finite_support (rules : Finset A→A→Prop) (S : Set A) (a : A)
    (h : a∈ClosureR rules S) :
    ∃ T : Finset A,(T : Set A)⊆S ∧ a∈ClosureR rules (T : Set A) := by
  classical
  change Derives rules S a at h
  induction h with
  | @seed a h =>
    refine ⟨{a},by simpa,closure_seed rules _ (by simp)⟩
  | infer F a hr prem ih =>
    choose T hT hTa using ih
    let G := F.attach.biUnion fun x=>T x x.property
    have hGS : (G : Set A)⊆S := by
      intro x hx
      obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
      exact hT i i.property hxi
    refine ⟨G,hGS,closure_closed rules _ F a hr ?_⟩
    intro b hb
    apply closure_mono rules (T b hb : Set A) (G : Set A) ?_ (hTa b hb)
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨⟨b,hb⟩,Finset.mem_attach _ _,hz⟩

theorem finite_bad_support (rules : Finset A→A→Prop) (S : Set A) (F : Finset A)
    (h : (F : Set A)⊆ClosureR rules S) :
    ∃ T : Finset A,(T : Set A)⊆S ∧ (F : Set A)⊆ClosureR rules (T : Set A) := by
  classical
  have hp : ∀ a∈F,∃ T : Finset A,(T : Set A)⊆S ∧ a∈ClosureR rules (T : Set A) :=
    fun a ha=>closure_finite_support rules S a (h ha)
  choose T hT hTa using hp
  let G := F.attach.biUnion fun x=>T x x.property
  refine ⟨G,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
    exact hT i i.property hxi
  · intro b hb
    apply closure_mono rules (T b hb : Set A) (G : Set A) ?_ (hTa b hb)
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨⟨b,hb⟩,Finset.mem_attach _ _,hz⟩

theorem finite_subset_directed_union {I : Type*} [Nonempty I] (C : I→Set A)
    (hDir : ∀ i j,∃ k,C i⊆C k ∧ C j⊆C k) (F : Finset A)
    (h : (F : Set A)⊆⋃ i,C i) : ∃ i,(F : Set A)⊆C i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance,by simp⟩
  | @insert a F ha ih =>
    have hF : (F : Set A)⊆⋃ i,C i :=
      fun x hx=>h (Finset.mem_insert_of_mem hx)
    obtain ⟨i,hi⟩ := ih hF
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h (Finset.mem_insert_self _ _))
    obtain ⟨k,hik,hjk⟩ := hDir i j
    refine ⟨k,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hjk hj
    · exact hik (hi hx)

theorem directed_union_closed {I : Type*} [Nonempty I] (rules : Finset A→A→Prop)
    (C : I→Set A) (hDir : ∀ i j,∃ k,C i⊆C k ∧ C j⊆C k)
    (hC : ∀ i,ClosedRules rules (C i)) : ClosedRules rules (⋃ i,C i) := by
  intro F a hr hF
  obtain ⟨i,hi⟩ := finite_subset_directed_union C hDir F hF
  exact Set.mem_iUnion.mpr ⟨i,hC i F a hr (fun b hb=>hi hb)⟩

end NativeClosure

section JointWitnessGrade
variable {A : Type u} {W : Type v}

def NativeAdmitted (B : Set W) (req : W→Finset A) (H : Set A) : Set W :=
  {w | w∈B ∧ (req w : Set A)⊆H}

def BadEdges (B : Set W) (req : W→Finset A) (I L U : Set A) : Set (Finset A) :=
  {F | ∃ w∈B,¬ (req w : Set A)⊆I ∧ (req w : Set A)⊆U ∧
        (F : Set A)=(req w : Set A)\L}

theorem native_admitted_mono (B : Set W) (req : W→Finset A) (I H : Set A) (h : I⊆H) :
    NativeAdmitted B req I⊆NativeAdmitted B req H :=
  fun _ hw=>⟨hw.1,hw.2.trans h⟩

theorem exact_witness_iff_bad_edges (B : Set W) (req : W→Finset A)
    (I L U H : Set A) (hIL : I⊆L) (hLH : L⊆H) (hHU : H⊆U) :
    NativeAdmitted B req H=NativeAdmitted B req I ↔
      ∀ F∈BadEdges B req I L U,¬ (F : Set A)⊆H := by
  classical
  constructor
  · intro h F hF hsub
    obtain ⟨w,hw,hbad,hU,hF⟩ := hF
    have hreq : (req w : Set A)⊆H := by
      intro a ha
      by_cases hl : a∈L
      · exact hLH hl
      · exact hsub (by rw [hF]; exact ⟨ha,hl⟩)
    have hx : w∈NativeAdmitted B req H := ⟨hw,hreq⟩
    rw [h] at hx
    exact hbad hx.2
  · intro h
    apply Subset.antisymm _ (native_admitted_mono B req I H (hIL.trans hLH))
    intro w hw
    refine ⟨hw.1,?_⟩
    by_contra hn
    let F := (req w).filter fun a=>a∉L
    have hF : (F : Set A)=(req w : Set A)\L := by
      ext a; simp [F]
    exact h F ⟨w,hw.1,hn,hw.2.trans hHU,hF⟩
      (fun a ha=>hw.2 (by rw [hF] at ha; exact ha.1))

theorem extra_native_witness_changes_predicate (B C : Set W) (h : B⊆C)
    (w : W) (hw : w∈C) (hn : w∉B) :
    (∀ x∈B,x≠w) ∧ ¬ (∀ x∈C,x≠w) :=
  ⟨fun x hx he=>hn (he ▸ hx),fun he=>he w hw rfl⟩

noncomputable def WitnessCost (w x : W) : ℝ := by
  classical exact if x=w then 0 else 1

theorem extra_native_witness_changes_cost (B C : Set W)
    (w : W) (hw : w∈C) (hn : w∉B) :
    (∀ x∈B,WitnessCost w x=1) ∧
      (WitnessCost w w=0 ∧ ∀ x∈C,WitnessCost w w≤WitnessCost w x) := by
  classical
  refine ⟨?_,by simp [WitnessCost],?_⟩
  · intro x hx
    have hne : x≠w := fun h=>hn (h ▸ hx)
    simp [WitnessCost,hne]
  · intro x _
    unfold WitnessCost
    simp only [ite_true]
    split <;> norm_num

theorem bad_edge_empty_impossible (B : Set W) (req : W→Finset A)
    (I L U H : Set A) (hIL : I⊆L) (hLH : L⊆H) (hHU : H⊆U)
    (h : (∅ : Finset A)∈BadEdges B req I L U) :
    NativeAdmitted B req H≠NativeAdmitted B req I := by
  intro he
  exact (exact_witness_iff_bad_edges B req I L U H hIL hLH hHU).mp he ∅ h (by simp)

end JointWitnessGrade


section SafeClosure
variable {A : Type u}

def Safe (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) (H : Set A) : Prop :=
  L⊆H ∧ H⊆U ∧ ClosedRules rules H ∧ ∀ F∈Bad,¬ (F : Set A)⊆H

def CutConsistent (rules : Finset A→A→Prop) (U K : Set A) : Prop :=
  ∀ F a,rules F a→(F : Set A)⊆U→a∈K→∃ b∈F,b∈K

theorem cut_exact_iff (rules : Finset A→A→Prop) (L U K : Set A) (Bad : Set (Finset A))
    (hLU : L⊆U) (hU : ClosedRules rules U) (hBad : ∀ F∈Bad,(F : Set A)⊆U) :
    Safe rules L U Bad (U\K) ↔
      (∀ a∈L,a∉K) ∧ CutConsistent rules U K ∧ ∀ F∈Bad,∃ a∈F,a∈K := by
  classical
  constructor
  · rintro ⟨hL,_,hC,hS⟩
    refine ⟨fun a ha=>(hL ha).2,?_,?_⟩
    · intro F a hr hF ha
      by_contra hn
      have hsub : ∀ b∈F,b∈U\K := fun b hb=>⟨hF hb,fun hk=>hn ⟨b,hb,hk⟩⟩
      exact (hC F a hr hsub).2 ha
    · intro F hF
      by_contra hn
      exact hS F hF (fun a ha=>⟨hBad F hF ha,fun hk=>hn ⟨a,ha,hk⟩⟩)
  · rintro ⟨hL,hC,hS⟩
    refine ⟨fun a ha=>⟨hLU ha,hL a ha⟩,fun _ ha=>ha.1,?_,?_⟩
    · intro F a hr hF
      refine ⟨hU F a hr (fun b hb=>(hF b hb).1),?_⟩
      intro ha
      obtain ⟨b,hb,hk⟩ := hC F a hr (fun b hb=>(hF b hb).1) ha
      exact (hF b hb).2 hk
    · intro F hF hsub
      obtain ⟨a,ha,hk⟩ := hS F hF
      exact (hsub ha).2 hk

def SafeSeeds (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) : Set A :=
  {a | Safe rules L U Bad (ClosureR rules (L∪{a}))}

theorem closed_subset_safe (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) (C H : Set A)
    (hH : Safe rules L U Bad H) (hLC : L⊆C) (hCH : C⊆H)
    (hC : ClosedRules rules C) : Safe rules L U Bad C :=
  ⟨hLC,hCH.trans hH.2.1,hC,fun F hF hn=>hH.2.2.2 F hF (hn.trans hCH)⟩

theorem safe_member_individual (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) (H : Set A) (hH : Safe rules L U Bad H) :
    H⊆SafeSeeds rules L U Bad := by
  intro a ha
  apply closed_subset_safe rules L U Bad _ H hH
  · exact fun b hb=>closure_seed rules _ (Or.inl hb)
  · apply closure_least rules _ _ _ hH.2.2.1
    intro b hb
    rcases hb with hb | hb
    · exact hH.1 hb
    · have he : b=a := hb
      exact he ▸ ha
  · exact closure_closed rules _

theorem singleton_seed_present (rules : Finset A→A→Prop) (L : Set A) (a : A) :
    a∈ClosureR rules (L∪{a}) :=
  closure_seed rules _ (Or.inr rfl)

theorem safe_seeds_upper (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) : SafeSeeds rules L U Bad⊆U :=
  fun a ha=>ha.2.1 (singleton_seed_present rules L a)

theorem greatest_safe_iff (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) :
    (∃ H,Safe rules L U Bad H ∧ ∀ T,Safe rules L U Bad T→T⊆H) ↔
      Safe rules L U Bad (ClosureR rules (L∪SafeSeeds rules L U Bad)) := by
  constructor
  · rintro ⟨G,hG,hgreat⟩
    apply closed_subset_safe rules L U Bad _ G hG
    · exact fun b hb=>closure_seed rules _ (Or.inl hb)
    · apply closure_least rules _ _ _ hG.2.2.1
      intro b hb
      rcases hb with hb | hb
      · exact hG.1 hb
      · exact hgreat _ hb (singleton_seed_present rules L b)
    · exact closure_closed rules _
  · intro h
    refine ⟨_,h,fun T hT=>?_⟩
    intro a ha
    exact closure_seed rules _ (Or.inr (safe_member_individual rules L U Bad T hT ha))

theorem lack_greatest_finite_obstruction (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) (hLU : L⊆U) (hU : ClosedRules rules U)
    (hn : ¬ ∃ H,Safe rules L U Bad H ∧ ∀ T,Safe rules L U Bad T→T⊆H) :
    ∃ F∈Bad,∃ T : Finset A,(T : Set A)⊆SafeSeeds rules L U Bad ∧
      (F : Set A)⊆ClosureR rules (L∪(T : Set A)) := by
  classical
  let S := SafeSeeds rules L U Bad
  let H := ClosureR rules (L∪S)
  have hNH : ¬ Safe rules L U Bad H :=
    fun h=>hn ((greatest_safe_iff rules L U Bad).mpr h)
  have hLH : L⊆H := fun a ha=>closure_seed rules _ (Or.inl ha)
  have hHU : H⊆U := closure_least rules _ _ (fun _ ha=>ha.elim (fun hl=>hLU hl) (fun hs=>safe_seeds_upper rules L U Bad hs)) hU
  have hC : ClosedRules rules H := closure_closed rules _
  have hbad : ∃ F∈Bad,(F : Set A)⊆H := by
    by_contra hb
    exact hNH ⟨hLH,hHU,hC,fun F hF hf=>hb ⟨F,hF,hf⟩⟩
  obtain ⟨F,hF,hFH⟩ := hbad
  obtain ⟨T,hT,hFT⟩ := finite_bad_support rules (L∪S) F hFH
  let G := T.filter fun a=>a∉L
  refine ⟨F,hF,G,?_,?_⟩
  · intro a ha
    obtain ⟨ht,hnl⟩ := Finset.mem_filter.mp ha
    exact (hT ht).resolve_left hnl
  · exact hFT.trans (closure_mono rules _ _ (fun a ha=>by
      by_cases hl : a∈L
      · exact Or.inl hl
      · exact Or.inr (Finset.mem_filter.mpr ⟨ha,hl⟩)))

theorem directed_safe_union {J : Type*} [Nonempty J]
    (rules : Finset A→A→Prop) (L U : Set A) (Bad : Set (Finset A))
    (C : J→Set A) (hDir : ∀ i j,∃ k,C i⊆C k ∧ C j⊆C k)
    (hC : ∀ i,Safe rules L U Bad (C i)) :
    Safe rules L U Bad (⋃ i,C i) := by
  refine ⟨?_,?_,directed_union_closed rules C hDir (fun i=>(hC i).2.2.1),?_⟩
  · intro a ha
    let i := Classical.choice (inferInstance : Nonempty J)
    exact Set.mem_iUnion.mpr ⟨i,(hC i).1 ha⟩
  · intro a ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    exact (hC i).2.1 hi
  · intro F hF hsub
    obtain ⟨i,hi⟩ := finite_subset_directed_union C hDir F hsub
    exact (hC i).2.2.2 F hF hi

theorem safe_subset_preserves (rules : Finset A→A→Prop) (L U : Set A)
    (Bad : Set (Finset A)) (C H : Set A)
    (hH : Safe rules L U Bad H) (hLC : L⊆C) (hCH : C⊆H)
    (hC : ClosedRules rules C) : Safe rules L U Bad C :=
  closed_subset_safe rules L U Bad C H hH hLC hCH hC

theorem no_rules_closure (S : Set A) :
    ClosureR (fun (_ : Finset A) (_ : A)=>False) S=S :=
  closure_eq_if_closed _ _ (fun _ _ h _=>False.elim h)

theorem single_full_edge_safe [Fintype A] [DecidableEq A] (H : Set A) :
    Safe (fun (_ : Finset A) (_ : A)=>False) ∅ Set.univ {Finset.univ} H ↔ H≠Set.univ := by
  simp [Safe,ClosedRules,Set.univ_subset_iff]

end SafeClosure

section IndependentJoin
variable {X : Type u} {A : Type v} {B : Type w}

def PairJoin (p : A→X) (q : B→X) (e : X→X→Prop) : Set (A×B) :=
  {w | e (p w.1) (q w.2)}

theorem independent_join_exact_iff (p : A→X) (q : B→X) (e : X→X→Prop)
    (he : Reflexive e) :
    PairJoin p q e=PairJoin p q (EqRel X) ↔
      ∀ x∈Set.range p,∀ y∈Set.range q,e x y→x=y := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hm : (a,b)∈PairJoin p q e := hxy
    rw [h] at hm
    exact hm
  · intro h
    ext w
    change e (p w.1) (q w.2) ↔ p w.1=q w.2
    exact ⟨h _ ⟨_,rfl⟩ _ ⟨_,rfl⟩,fun heq=>by rw [heq];exact he _⟩

theorem endpoint_same_join_different :
    (∃ a b : Bool,a=b) ∧
      (∃ a b : Bool,True) ∧
      PairJoin (id : Bool→Bool) id (fun _ _=>True) ≠ PairJoin id id (EqRel Bool) := by
  refine ⟨⟨false,false,rfl⟩,⟨false,false,trivial⟩,?_⟩
  intro h
  have hm : (false,true)∈PairJoin (id : Bool→Bool) id (fun _ _=>True) := trivial
  rw [h] at hm
  exact Bool.false_ne_true hm

end IndependentJoin

end GradedRelationalQuotients
