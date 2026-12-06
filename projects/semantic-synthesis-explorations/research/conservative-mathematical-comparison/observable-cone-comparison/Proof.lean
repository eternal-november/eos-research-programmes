import Mathlib

namespace ConeObservables
open Classical
open Set
noncomputable section

section Hull
variable {X Y : Type*}

def hull (P : Set (Set X)) (S : Set X) : Set X :=
  {x | ∀ F∈P, S⊆F → x∈F}

def Closed (P : Set (Set X)) (S : Set X) := hull P S=S

def profile (P : Set (Set X)) (x y : X) := ∀ F∈P, (x∈F↔y∈F)

def pointHull (P : Set (Set X)) (x : X) := hull P {x}

theorem hull_extensive (P : Set (Set X)) (S : Set X) : S⊆hull P S := by
  intro x hx F hF hS; exact hS hx

theorem hull_mono (P : Set (Set X)) {S T : Set X} (h : S⊆T) : hull P S⊆hull P T := by
  intro x hx F hF hT; exact hx F hF (h.trans hT)

theorem hull_in_test (P : Set (Set X)) (S F : Set X) (hf:F∈P) (hs:S⊆F) :
    hull P S⊆F := by
  intro x hx; exact hx F hf hs

theorem hull_idem (P : Set (Set X)) (S : Set X) : hull P (hull P S)=hull P S := by
  apply Subset.antisymm
  · intro x hx F hF hS
    exact hx F hF (hull_in_test P S F hF hS)
  · exact hull_extensive P _

theorem hull_closed (P : Set (Set X)) (S : Set X) : Closed P (hull P S) := hull_idem P S

theorem test_closed (P : Set (Set X)) {F : Set X} (hf:F∈P) : Closed P F := by
  exact Subset.antisymm (hull_in_test P F F hf (by rfl)) (hull_extensive P F)

theorem pointHull_mem (P : Set (Set X)) (x : X) : x∈pointHull P x :=
  hull_extensive P {x} (by simp)

theorem pointHull_test (P : Set (Set X)) (x : X) {F : Set X} (hf:F∈P) :
    x∈F ↔ pointHull P x⊆F := by
  constructor
  · intro h
    apply hull_in_test P {x} F hf
    simpa
  · intro h; exact h (pointHull_mem P x)

theorem profile_hull_iff (P : Set (Set X)) (x y : X) :
    profile P x y ↔ pointHull P x=pointHull P y := by
  constructor
  · intro h
    ext z
    change (∀F∈P,{x}⊆F→z∈F) ↔ (∀F∈P,{y}⊆F→z∈F)
    simp only [singleton_subset_iff]
    constructor
    · intro hz F hf hy; exact hz F hf ((h F hf).mpr hy)
    · intro hz F hf hx; exact hz F hf ((h F hf).mp hx)
  · intro h F hf
    rw [pointHull_test P x hf,pointHull_test P y hf,h]

theorem closed_min (P : Set (Set X)) {S T : Set X} (ht:Closed P T) (h:S⊆T) :
    hull P S⊆T := by
  rw [←ht]
  exact hull_mono P h

theorem closed_point_membership (P : Set (Set X)) (x:X) {F : Set X} (hf:Closed P F) :
    x∈F ↔ pointHull P x⊆F := by
  constructor
  · intro h; exact closed_min P hf (by simpa)
  · intro h; exact h (pointHull_mem P x)

theorem closed_saturated (P : Set (Set X)) {F : Set X} (hf:Closed P F)
    (x y : X) (hp:profile P x y) : x∈F↔y∈F := by
  rw [closed_point_membership P x hf,closed_point_membership P y hf,
    (profile_hull_iff P x y).mp hp]

theorem closed_intersections (P : Set (Set X)) (S : Set (Set X))
    (hs:∀F∈S,Closed P F) : Closed P (⋂₀ S) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_sInter]
    intro F hf
    exact closed_min P (hs F hf) (sInter_subset_of_mem hf) hx
  · exact hull_extensive P _

def Generic (A : Set (Set X)) (F : Set X) (x:X) :=
  x∈F ∧ ∀ G∈A,(x∈G↔F⊆G)

theorem generic_hull (A P : Set (Set X)) (hp:P⊆A) {F : Set X} {x:X}
    (hx:Generic A F x) : pointHull P x=hull P F := by
  ext y
  change (∀G∈P,{x}⊆G→y∈G) ↔ (∀G∈P,F⊆G→y∈G)
  simp only [singleton_subset_iff]
  constructor
  · intro h G hg hF; exact h G hg ((hx.2 G (hp hg)).mpr hF)
  · intro h G hg hF; exact h G hg ((hx.2 G (hp hg)).mp hF)

theorem closed_realized (A P : Set (Set X)) (hp:P⊆A)
    (ha:∀F∈A,∃x,Generic A F x)
    (hc:∀F: Set X,Closed P F→F∈A) {F:Set X} (hf:Closed P F) :
    ∃x∈F,pointHull P x=F := by
  obtain ⟨x,hx⟩:=ha F (hc F hf)
  exact ⟨x,hx.1,(generic_hull A P hp hx).trans hf⟩

theorem saturated_exposed_iff (A P : Set (Set X)) (hp:P⊆A)
    (ha:∀F∈A,∃x,Generic A F x)
    (hc:∀F : Set X,Closed P F→F∈A) {F:Set X} (hf:F∈A) :
    Closed P F ↔ ∀ x y,profile P x y→(x∈F↔y∈F) := by
  constructor
  · intro h; exact closed_saturated P h
  · intro h
    obtain ⟨x,hx⟩:=ha F hf
    obtain ⟨y,hy⟩:=ha (hull P F) (hc _ (hull_closed P F))
    have he : pointHull P x=pointHull P y := by
      rw [generic_hull A P hp hx,generic_hull A P hp hy,hull_idem]
    have hyF: y∈F := (h x y ((profile_hull_iff P x y).mpr he)).mp hx.1
    have hle:= (hy.2 F hf).mp hyF
    exact Subset.antisymm hle (hull_extensive P F)

def descends (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y) :=
  ∀x y,profile P x y→profile Q (T x) (T y)

def pullsClosed (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y) :=
  ∀G∈Q,Closed P (T ⁻¹' G)

theorem descent_from_pullbacks (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T) : descends P Q T := by
  intro x y hp G hg
  exact closed_saturated P (h G hg) x y hp

theorem descent_iff_exposed_pullbacks (A P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (hp:P⊆A) (ha:∀F∈A,∃x,Generic A F x)
    (hc:∀F : Set X,Closed P F→F∈A)
    (he:∀G∈Q,T ⁻¹' G∈A) :
    descends P Q T ↔ pullsClosed P Q T := by
  constructor
  · intro h G hg
    apply (saturated_exposed_iff A P hp ha hc (he G hg)).mpr
    intro x y hxy; exact h x y hxy G hg
  · exact descent_from_pullbacks P Q T

theorem closed_pullbacks (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T) {G:Set Y} (hg:Closed Q G) : Closed P (T ⁻¹' G) := by
  apply Subset.antisymm
  · intro x hx
    change T x∈G
    rw [←hg]
    intro A ha hGA
    apply closed_min P (h A ha) (show T ⁻¹' G⊆T ⁻¹' A from preimage_mono hGA) hx
  · exact hull_extensive P _

def push (Q : Set (Set Y)) (T:X→Y) (F:Set X) := hull Q (T '' F)

theorem push_pull_adj (Q : Set (Set Y)) (T:X→Y) (F:Set X) {G:Set Y} (hg:Closed Q G) :
    push Q T F⊆G ↔ F⊆T ⁻¹' G := by
  constructor
  · intro h x hx; exact h (hull_extensive Q _ ⟨x,hx,rfl⟩)
  · intro h
    apply closed_min Q hg
    rintro y ⟨x,hx,rfl⟩
    exact h hx

theorem push_mono (Q : Set (Set Y)) (T:X→Y) {F G:Set X} (h:F⊆G) :
    push Q T F⊆push Q T G := hull_mono Q (image_mono h)

theorem pointHull_map (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T) (x:X) :
    pointHull Q (T x)=push Q T (pointHull P x) := by
  apply Subset.antisymm
  · apply hull_mono Q
    intro y hy
    have he:y=T x:=by simpa using hy
    exact ⟨x,pointHull_mem P x,he.symm⟩
  · apply (push_pull_adj Q T _ (hull_closed Q _)).mpr
    apply closed_min P (closed_pullbacks P Q T h (hull_closed Q _))
    intro a ha
    have he:a=x:=by simpa using ha
    subst a
    exact pointHull_mem Q (T x)

theorem unit_inclusion (Q : Set (Set Y)) (T:X→Y) (F:Set X) :
    F⊆T ⁻¹' (push Q T F) := by
  exact (push_pull_adj Q T F (hull_closed Q _)).mp (by rfl)

theorem counit_inclusion (Q : Set (Set Y)) (T:X→Y) {G:Set Y} (hg:Closed Q G) :
    push Q T (T ⁻¹' G)⊆G :=
  (push_pull_adj Q T _ hg).mpr (by rfl)

theorem unit_push_identity (Q : Set (Set Y)) (T:X→Y) (F:Set X) :
    push Q T (T ⁻¹' (push Q T F))=push Q T F := by
  exact Subset.antisymm (counit_inclusion Q T (hull_closed Q _))
    (push_mono Q T (unit_inclusion Q T F))

theorem reflection_unit (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T) (hr:∀F:Set X,Closed P F→∃x,pointHull P x=F) :
    (∀x y,profile Q (T x) (T y)→profile P x y) ↔
      ∀F:Set X,Closed P F→T ⁻¹' (push Q T F)=F := by
  constructor
  · intro refl F hf
    have hg:Closed P (T ⁻¹' (push Q T F)) :=
      closed_pullbacks P Q T h (hull_closed Q _)
    obtain ⟨x,hx⟩:=hr F hf
    obtain ⟨y,hy⟩:=hr _ hg
    have he:pointHull Q (T x)=pointHull Q (T y) := by
      rw [pointHull_map P Q T h x,pointHull_map P Q T h y,hx,hy,unit_push_identity]
    have hxy:pointHull P x=pointHull P y :=
      (profile_hull_iff P x y).mp (refl x y ((profile_hull_iff Q (T x) (T y)).mpr he))
    rw [hx,hy] at hxy
    exact hxy.symm
  · intro hu x y hxy
    have he:push Q T (pointHull P x)=push Q T (pointHull P y) := by
      rw [←pointHull_map P Q T h x,←pointHull_map P Q T h y]
      exact (profile_hull_iff Q (T x) (T y)).mp hxy
    apply (profile_hull_iff P x y).mpr
    have h1:=hu (pointHull P x) (hull_closed P {x})
    have h2:=hu (pointHull P y) (hull_closed P {y})
    exact h1.symm.trans ((congrArg (fun S=>T ⁻¹' S) he).trans h2)

theorem surjectivity_counit (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T)
    (hr:∀F:Set X,Closed P F→∃x,pointHull P x=F)
    (hs:∀G:Set Y,Closed Q G→∃y,pointHull Q y=G) :
    (∀y,∃x,profile Q (T x) y) ↔
      ∀G:Set Y,Closed Q G→push Q T (T ⁻¹' G)=G := by
  constructor
  · intro hsur G hg
    obtain ⟨y,hy⟩:=hs G hg
    obtain ⟨x,hx⟩:=hsur y
    have he:push Q T (pointHull P x)=G := by
      rw [←pointHull_map P Q T h]
      exact ((profile_hull_iff Q (T x) y).mp hx).trans hy
    rw [←he]
    exact unit_push_identity Q T _
  · intro hc y
    let G:=pointHull Q y
    have hg:Closed Q G:=hull_closed Q _
    obtain ⟨x,hx⟩:=hr _ (closed_pullbacks P Q T h hg)
    refine ⟨x,(profile_hull_iff Q (T x) y).mpr ?_⟩
    rw [pointHull_map P Q T h x,hx,hc G hg]

end Hull


section MeetBasis
variable {L : Type*} [SemilatticeInf L] [OrderTop L] [DecidableEq L]

def MeetIrred (m:L) := m≠⊤ ∧ ∀a b:L,a⊓b=m→a=m∨b=m

theorem meet_irred_finite_generator (m:L) (h:MeetIrred m) (F:Finset L)
    (hf:F.inf id=m) : m∈F := by
  induction F using Finset.induction_on with
  | empty => simp at hf; exact (h.1 hf.symm).elim
  | @insert a F ha ih =>
    rw [Finset.inf_insert] at hf
    have he : a⊓F.inf id=m := hf
    rcases h.2 _ _ he with hm|hm
    · exact Finset.mem_insert.mpr (Or.inl hm.symm)
    · exact Finset.mem_insert.mpr (Or.inr (ih hm))

theorem finite_meet_basis [Finite L] (x:L) :
    ∃ F:Finset L,(∀m∈F,MeetIrred m) ∧ F.inf id=x := by
  classical
  have wf:WellFounded (fun a b:L=>b<a):=Finite.wellFounded_of_trans_of_irrefl _
  apply wf.induction x
  intro x ih
  by_cases ht:x=⊤
  · exact ⟨∅,by simp,by simpa using ht.symm⟩
  by_cases hm:MeetIrred x
  · exact ⟨{x},by simpa using hm,by simp⟩
  have hn:¬∀a b:L,a⊓b=x→a=x∨b=x:=fun h=>hm ⟨ht,h⟩
  push_neg at hn
  obtain ⟨a,b,hab,ha,hb⟩:=hn
  have hxA:x<a:=lt_of_le_of_ne (hab ▸ inf_le_left) (Ne.symm ha)
  have hxB:x<b:=lt_of_le_of_ne (hab ▸ inf_le_right) (Ne.symm hb)
  obtain ⟨F,hF,hFa⟩:=ih a hxA
  obtain ⟨G,hG,hGb⟩:=ih b hxB
  refine ⟨F∪G,?_,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hh|hh
    · exact hF y hh
    · exact hG y hh
  · rw [Finset.inf_union,hFa,hGb,hab]

end MeetBasis

section Grades
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

def IsDual (C:Set V) (f:V→ₗ[ℝ]ℝ) := ∀x∈C,0≤f x

def ZeroEq (C:Set V) (x y:V) := ∀f:V→ₗ[ℝ]ℝ,IsDual C f→(f x=0↔f y=0)
def PosEq (C:Set V) (x y:V) := ∀f:V→ₗ[ℝ]ℝ,IsDual C f→(0<f x↔0<f y)
def ValueEq (C:Set V) (x y:V) := ∀f:V→ₗ[ℝ]ℝ,IsDual C f→f x=f y

theorem pos_zero_on_cone (C:Set V) {x y:V} (hx:x∈C) (hy:y∈C) :
    PosEq C x y↔ZeroEq C x y := by
  unfold PosEq ZeroEq
  constructor
  · intro h f hf
    have h1:=hf x hx
    have h2:=hf y hy
    have hh:=h f hf
    constructor <;> intro hz
    · by_contra hz'
      have hpos:0<f y:=lt_of_le_of_ne h2 (Ne.symm hz')
      have hn:=hh.mpr hpos
      linarith
    · by_contra hz'
      have hpos:0<f x:=lt_of_le_of_ne h1 (Ne.symm hz')
      have hn:=hh.mp hpos
      linarith
  · intro h f hf
    have h1:=hf x hx
    have h2:=hf y hy
    have hh:=h f hf
    constructor <;> intro hp
    · by_contra hn
      have hz:f y=0:=by linarith
      have hz' := hh.mpr hz
      linarith
    · by_contra hn
      have hz:f x=0:=by linarith
      have hz' := hh.mp hz
      linarith

theorem values_give_positivity (C:Set V) {x y:V} (h:ValueEq C x y) :
    PosEq C x y := by intro f hf; rw [h f hf]

theorem values_give_zero (C:Set V) {x y:V} (h:ValueEq C x y) :
    ZeroEq C x y := by intro f hf; rw [h f hf]

theorem positivity_sum (C:Set V) (f:V→ₗ[ℝ]ℝ) (hf:IsDual C f)
    {x y:V} (hx:x∈C) (hy:y∈C) :
    0<f (x+y)↔0<f x∨0<f y := by
  rw [map_add]
  have h1:=hf x hx
  have h2:=hf y hy
  constructor
  · intro h
    by_contra hp
    push_neg at hp
    linarith
  · rintro (h|h) <;> linarith

theorem zero_sum (C:Set V) (f:V→ₗ[ℝ]ℝ) (hf:IsDual C f)
    {x y:V} (hx:x∈C) (hy:y∈C) :
    f (x+y)=0↔f x=0∧f y=0 := by
  rw [map_add]
  have h1:=hf x hx
  have h2:=hf y hy
  constructor
  · intro hh; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩; simp [*]

theorem pos_add_congruence (C:Set V) {x x' y y':V}
    (hx:x∈C) (hx':x'∈C) (hy:y∈C) (hy':y'∈C)
    (hxx:PosEq C x x') (hyy:PosEq C y y') : PosEq C (x+y) (x'+y') := by
  intro f hf
  rw [positivity_sum C f hf hx hy,positivity_sum C f hf hx' hy',
      hxx f hf,hyy f hf]

theorem positive_scale_profile (C:Set V) (r:ℝ) (hr:0<r) (x:V) :
    PosEq C x (r • x) := by
  intro f hf
  rw [map_smul,smul_eq_mul]
  exact ⟨fun hp=>mul_pos hr hp,fun h=>pos_of_mul_pos_right h hr.le⟩

theorem zero_scale_profile (C:Set V) (r:ℝ) (hr:0<r) (x:V) :
    ZeroEq C x (r • x) := by
  intro f hf
  rw [map_smul,smul_eq_mul,mul_eq_zero]
  simp [ne_of_gt hr]

theorem positive_linear_pullback (C:Set V) (D:Set W) (T:V→ₗ[ℝ]W)
    (hp:∀x∈C,T x∈D) (g:W→ₗ[ℝ]ℝ) (hg:IsDual D g) :
    IsDual C (g.comp T) := by intro x hx; exact hg _ (hp x hx)

theorem linear_transports_pos (C:Set V) (D:Set W) (T:V→ₗ[ℝ]W)
    (hp:∀x∈C,T x∈D) {x y:V} (he:PosEq C x y) :
    PosEq D (T x) (T y) := by
  intro g hg
  exact he _ (positive_linear_pullback C D T hp g hg)

theorem linear_transports_value (C:Set V) (D:Set W) (T:V→ₗ[ℝ]W)
    (hp:∀x∈C,T x∈D) {x y:V} (he:ValueEq C x y) :
    ValueEq D (T x) (T y) := by
  intro g hg
  exact he _ (positive_linear_pullback C D T hp g hg)

theorem bilinear_left_profile (C:Set V) (D:Set W) (K:Set Z)
    (M:V→ₗ[ℝ]W→ₗ[ℝ]Z) (hm:∀v∈C,∀w∈D,M v w∈K)
    {x y:V} (h:PosEq C x y) {w:W} (hw:w∈D) :
    PosEq K (M x w) (M y w) :=
    linear_transports_pos C K (M.flip w) (fun v hv=>hm v hv w hw) h

theorem bilinear_right_profile (C:Set V) (D:Set W) (K:Set Z)
    (M:V→ₗ[ℝ]W→ₗ[ℝ]Z) (hm:∀v∈C,∀w∈D,M v w∈K)
    {w w':W} (h:PosEq D w w') {v:V} (hv:v∈C) :
    PosEq K (M v w) (M v w') :=
    linear_transports_pos D K (M v) (hm v hv) h

theorem bilinear_profile (C:Set V) (D:Set W) (K:Set Z)
    (M:V→ₗ[ℝ]W→ₗ[ℝ]Z) (hm:∀v∈C,∀w∈D,M v w∈K)
    {x y:V} (hx:x∈C) (hy:y∈C) {w w':W} (hw:w∈D) (hw':w'∈D)
    (h:PosEq C x y) (hh:PosEq D w w') : PosEq K (M x w) (M y w') := by
  intro f hf
  exact (bilinear_left_profile C D K M hm h hw f hf).trans
    (bilinear_right_profile C D K M hm hh hy f hf)

def ThresholdEq (C:Set V) (x y:V) :=
  ∀f:V→ₗ[ℝ]ℝ,IsDual C f→∀r:ℚ,((r:ℝ)<f x↔(r:ℝ)<f y)

theorem threshold_exact (C:Set V) (x y:V) :
    ThresholdEq C x y↔ValueEq C x y := by
  constructor
  · intro h f hf
    rcases lt_trichotomy (f x) (f y) with hlt|he|hgt
    · obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hlt
      have hn: (r:ℝ)<f x := (h f hf r).mpr hr2
      linarith
    · exact he
    · obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hgt
      have hn: (r:ℝ)<f y := (h f hf r).mp hr2
      linarith
  · intro h f hf r; rw [h f hf]

def TranslateEq (C:Set V) (x y:V) := ∀v:V,PosEq C (x+v) (y+v)

theorem translations_exact (C:Set V) (x y:V) :
    TranslateEq C x y↔ValueEq C x y := by
  constructor
  · intro h f hf
    have h1:=h (-x) f hf
    have h2:=h (-y) f hf
    simp only [map_add,map_neg,add_neg_cancel,map_zero] at h1 h2
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hg
    · have hh : 0<f y + -f x:=by linarith
      have hz:=h1.mpr hh
      linarith
    · have hh : 0<f x + -f y:=by linarith
      have hz:=h2.mp hh
      linarith
  · intro h v f hf
    rw [map_add,map_add,h f hf]

def Lineal (C:Set V) (v:V) := v∈C ∧ -v∈C

theorem lineal_annihilate (C:Set V) {v:V} (h:Lineal C v)
    (f:V→ₗ[ℝ]ℝ) (hf:IsDual C f) : f v=0 := by
  have h1:=hf v h.1
  have h2:=hf (-v) h.2
  rw [map_neg] at h2
  linarith

def BipolarLaw (C:Set V) := ∀x:V,(x∈C↔∀f:V→ₗ[ℝ]ℝ,IsDual C f→0≤f x)

theorem values_lineality_iff (C:Set V) (hb:BipolarLaw C) (x y:V) :
    ValueEq C x y↔Lineal C (x-y) := by
  constructor
  · intro h
    refine ⟨(hb _).mpr ?_,(hb _).mpr ?_⟩
    · intro f hf; rw [map_sub,h f hf]; simp
    · intro f hf; rw [map_neg,map_sub,h f hf]; simp
  · intro h f hf
    have he:=lineal_annihilate C h f hf
    rw [map_sub,sub_eq_zero] at he
    exact he

def ResidualEq (C:Set V) (x y:V) := ∀a∈C,(x-a∈C↔y-a∈C)

theorem residuals_lineality_iff (C:Set V) (hz:(0:V)∈C)
    (ha:∀v∈C,∀w∈C,v+w∈C) {x y:V} (hx:x∈C) (hy:y∈C) :
    ResidualEq C x y↔Lineal C (x-y) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply (h y hy).mpr
      simpa using hz
    · rw [neg_sub]
      apply (h x hx).mp
      simpa using hz
  · intro h a hac
    constructor
    · intro hxa
      have hh:=ha (x-a) hxa (-(x-y)) h.2
      have he:(x-a)+(-(x-y))=y-a:=by abel
      rwa [he] at hh
    · intro hya
      have hh:=ha (y-a) hya (x-y) h.1
      have he:(y-a)+(x-y)=x-a:=by abel
      rwa [he] at hh

theorem linear_kernel_value (C:Set V) (T:V→ₗ[ℝ]W)
    (h:∀v:T.ker,∀f:V→ₗ[ℝ]ℝ,IsDual C f→f v.val=0)
    {x y:V} (he:T x=T y) : ValueEq C x y := by
  intro f hf
  have hk:x-y∈T.ker:=by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hh:=h ⟨x-y,hk⟩ f hf
  simpa [map_sub,sub_eq_zero] using hh

theorem kernel_value_necessary (C:Set V) (T:V→ₗ[ℝ]W)
    (he:∀x y:V,T x=T y→ValueEq C x y) :
    ∀v:T.ker,∀f:V→ₗ[ℝ]ℝ,IsDual C f→f v.val=0 := by
  intro v f hf
  have hh:=he v.val 0 (by simp [LinearMap.mem_ker.mp v.property]) f hf
  simpa using hh

theorem boundary_shift_obstruction (C:Set V) (T:V→ₗ[ℝ]W)
    {x y:V} (he:T x=T y) (f:V→ₗ[ℝ]ℝ) (hf:IsDual C f)
    (hx:0<f x) (hy:f y=0) :
    ¬PosEq C x y := by
  intro h
  have hh:0<f y:=(h f hf).mp hx
  linarith

theorem scale_spurious_value_pair (C:Set V) (A B:Set V) (hB:∀y∈B,(2:ℝ)•y∈B)
    {x y:V} (hx:x∈A) (hy:y∈B) (hp:PosEq C x y)
    (f:V→ₗ[ℝ]ℝ) (hf:IsDual C f) (hne:0<f y) :
    ∃a∈A,∃b∈B,PosEq C a b∧¬ValueEq C a b := by
  by_cases hv:ValueEq C x y
  · refine ⟨x,hx,(2:ℝ)•y,hB y hy,?_,?_⟩
    · intro g hg
      exact (hp g hg).trans (positive_scale_profile C 2 (by norm_num) y g hg)
    · intro h
      have h1:=hv f hf
      have h2:=h f hf
      rw [map_smul,smul_eq_mul] at h2
      linarith
  · exact ⟨x,hx,y,hy,hp,hv⟩

end Grades

section BilinearFactor
variable {U V H W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup W] [Module ℝ W]

theorem bilinear_factor_iff (A:U→ₗ[ℝ]V) (B:H→ₗ[ℝ]W)
    (ha:A.range=⊤) (hb:B.range=⊤)
    (D:U→ₗ[ℝ]H→ₗ[ℝ]ℝ) :
    (∃F:V→ₗ[ℝ]W→ₗ[ℝ]ℝ,∀u h,D u h=F (A u) (B h)) ↔
      (∀u∈A.ker,∀h,D u h=0)∧(∀h∈B.ker,∀u,D u h=0) := by
  constructor
  · rintro ⟨F,hF⟩
    constructor
    · intro u hu h; rw [hF,LinearMap.mem_ker.mp hu,map_zero,LinearMap.zero_apply]
    · intro h hh u; rw [hF,LinearMap.mem_ker.mp hh,map_zero]
  · rintro ⟨hA,hB⟩
    obtain ⟨sA,hsA⟩:=LinearMap.exists_rightInverse_of_surjective A ha
    obtain ⟨sB,hsB⟩:=LinearMap.exists_rightInverse_of_surjective B hb
    let F:V→ₗ[ℝ] W→ₗ[ℝ]ℝ := (D.compl₂ sB).comp sA
    refine ⟨F,?_⟩
    intro u h
    have hea:A (sA (A u))=A u:=LinearMap.congr_fun hsA (A u)
    have heb:B (sB (B h))=B h:=LinearMap.congr_fun hsB (B h)
    have hka : u-sA (A u)∈A.ker:=by rw [LinearMap.mem_ker,map_sub,hea,sub_self]
    have hkb : h-sB (B h)∈B.ker:=by rw [LinearMap.mem_ker,map_sub,heb,sub_self]
    have h1:=hA _ hka h
    have h2:=hB _ hkb (sA (A u))
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h1
    rw [map_sub,sub_eq_zero] at h2
    change D u h=D (sA (A u)) (sB (B h))
    exact h1.trans h2

theorem bilinear_factor_unique (A:U→ₗ[ℝ]V) (B:H→ₗ[ℝ]W)
    (ha:A.range=⊤) (hb:B.range=⊤)
    (F G:V→ₗ[ℝ]W→ₗ[ℝ]ℝ) (he:∀u h,F (A u) (B h)=G (A u) (B h)) :
    F=G := by
  ext v w
  have hv:v∈A.range:=by rw [ha]; simp
  have hw:w∈B.range:=by rw [hb]; simp
  obtain ⟨u,hu⟩:=LinearMap.mem_range.mp hv
  obtain ⟨h,hh⟩:=LinearMap.mem_range.mp hw
  simpa [hu,hh] using he u h

end BilinearFactor

section MatrixSupport
variable {I J:Type*} [Fintype I] [Fintype J]

def matEval (M:I→J→ℝ) (a:I→ℝ) (b:J→ℝ) :=
    ∑i,∑j,a i*b j*M i j

theorem matEval_nonneg (M:I→J→ℝ) (a:I→ℝ) (b:J→ℝ)
    (hm:∀i j,0≤M i j) (ha:∀i,0≤a i) (hb:∀j,0≤b j) :
    0 ≤ matEval M a b := by
  unfold matEval
  exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (ha i) (hb j)) (hm i j)))

theorem matEval_positive (M:I→J→ℝ) (a:I→ℝ) (b:J→ℝ)
    (hm:∀i j,0≤M i j) (ha:∀i,0≤a i) (hb:∀j,0≤b j) :
    0 < matEval M a b↔∃i j,0<a i∧0<b j∧0<M i j := by
  unfold matEval
  rw [Finset.sum_pos_iff_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (ha i) (hb j)) (hm i j)))]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩:=(Finset.sum_pos_iff_of_nonneg (fun j _=>mul_nonneg (mul_nonneg (ha i) (hb j)) (hm i j))).mp hi
    have h1:0<a i*b j:=pos_of_mul_pos_left hj (hm i j)
    have h2:0<M i j:=pos_of_mul_pos_right hj (mul_nonneg (ha i) (hb j))
    exact ⟨i,j,pos_of_mul_pos_left h1 (hb j),pos_of_mul_pos_right h1 (ha i),h2⟩
  · rintro ⟨i,j,hi,hj,hij⟩
    exact ⟨i,Finset.sum_pos' (fun j _=>mul_nonneg (mul_nonneg (ha i) (hb j)) (hm i j))
      ⟨j,Finset.mem_univ _,mul_pos (mul_pos hi hj) hij⟩⟩

theorem matEval_zero_support (M:I→J→ℝ) (a:I→ℝ) (b:J→ℝ)
    (hm:∀i j,0≤M i j) (ha:∀i,0≤a i) (hb:∀j,0≤b j) :
    matEval M a b=0↔∀i j,0<a i→0<b j→M i j=0 := by
  constructor
  · intro h i j hi hj
    by_contra hn
    have hp:0<M i j:=lt_of_le_of_ne (hm i j) (Ne.symm hn)
    have hh:0 < matEval M a b:=(matEval_positive M a b hm ha hb).mpr ⟨i,j,hi,hj,hp⟩
    linarith
  · intro h
    have hn:=matEval_nonneg M a b hm ha hb
    by_contra hz
    have hp:0 < matEval M a b:=lt_of_le_of_ne hn (Ne.symm hz)
    obtain ⟨i,j,hi,hj,hmij⟩:=(matEval_positive M a b hm ha hb).mp hp
    linarith [h i j hi hj]

end MatrixSupport

section Square
def supportPattern (i j:Fin 4) : Prop :=
  (i.val < 2∧j.val < 2)∨(2 ≤ i.val∧2 ≤ j.val)∨(i.val = 0∧j.val = 2)

def rowWitness (i j:Fin 4) : ℝ :=
    if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 2 else if j.val = 2 then 1 else 0)
    else if i.val = 1 then (if j.val < 2 then 1 else 0)
    else (if 2 ≤ j.val then 1 else 0)

def colWitness (i j:Fin 4) : ℝ :=
    if j.val < 2 then (if i.val < 2 then 1 else 0)
    else if j.val = 2 then (if i.val = 1 then 0 else if i.val = 3 then 2 else 1)
    else (if 2 ≤ i.val then 1 else 0)

theorem row_witness_support (i j:Fin 4) :
    0<rowWitness i j↔supportPattern i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rowWitness,supportPattern]

theorem col_witness_support (i j:Fin 4) :
    0<colWitness i j↔supportPattern i j := by
  fin_cases i <;> fin_cases j <;> norm_num [colWitness,supportPattern]

theorem row_witness_nonneg (i j:Fin 4) : 0≤rowWitness i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rowWitness]

theorem col_witness_nonneg (i j:Fin 4) : 0≤colWitness i j := by
  fin_cases i <;> fin_cases j <;> norm_num [colWitness]

theorem row_witness_balance (i:Fin 4) :
    rowWitness i 0+rowWitness i 2=rowWitness i 1+rowWitness i 3 := by
  fin_cases i <;> norm_num [rowWitness]

theorem col_witness_balance (j:Fin 4) :
    colWitness 0 j+colWitness 2 j=colWitness 1 j+colWitness 3 j := by
  fin_cases j <;> norm_num [colWitness]

theorem bridge_forced_zero (M:Fin 4→Fin 4→ℝ)
    (hr:∀i,M i 0+M i 2=M i 1+M i 3)
    (hc:∀j,M 0 j+M 2 j=M 1 j+M 3 j)
    (h12:M 1 2=0) (h13:M 1 3=0) (h20:M 2 0=0) (h30:M 3 0=0)
    (h21:M 2 1=0) (h31:M 3 1=0) (h03:M 0 3=0) : M 0 2=0 := by
  linarith [hr 1,hc 0,hc 1,hr 0]

theorem square_pattern_not_realizable (M:Fin 4→Fin 4→ℝ)
    (hr:∀i,M i 0+M i 2=M i 1+M i 3)
    (hc:∀j,M 0 j+M 2 j=M 1 j+M 3 j)
    (hm:∀i j,0≤M i j) (hp:∀i j,0<M i j↔supportPattern i j) :
    False := by
  have hz:∀i j,¬supportPattern i j→M i j=0:=by
    intro i j hs
    have hn:¬0<M i j:=fun h=>hs ((hp i j).mp h)
    linarith [hm i j]
  have he:=bridge_forced_zero M hr hc
    (hz 1 2 (by norm_num [supportPattern]))
    (hz 1 3 (by norm_num [supportPattern]))
    (hz 2 0 (by norm_num [supportPattern]))
    (hz 3 0 (by norm_num [supportPattern]))
    (hz 2 1 (by norm_num [supportPattern]))
    (hz 3 1 (by norm_num [supportPattern]))
    (hz 0 3 (by norm_num [supportPattern]))
  have hpos:0<M 0 2:=(hp 0 2).mpr (by norm_num [supportPattern])
  linarith

end Square


section HullJoin
variable {X Y : Type*}

theorem push_join (P : Set (Set X)) (Q : Set (Set Y)) (T:X→Y)
    (h:pullsClosed P Q T) (F G:Set X) :
    push Q T (hull P (F∪G))=hull Q (push Q T F∪push Q T G) := by
  apply Subset.antisymm
  · apply (push_pull_adj Q T _ (hull_closed Q _)).mpr
    apply closed_min P (closed_pullbacks P Q T h (hull_closed Q _))
    intro x hx
    rcases hx with hx|hx
    · have h1:=unit_inclusion Q T F hx
      exact hull_extensive Q _ (Or.inl h1)
    · have h1:=unit_inclusion Q T G hx
      exact hull_extensive Q _ (Or.inr h1)
  · apply closed_min Q (hull_closed Q _)
    intro y hy
    rcases hy with hy|hy
    · exact push_mono Q T (fun x hx=>hull_extensive P _ (Or.inl hx)) hy
    · exact push_mono Q T (fun x hx=>hull_extensive P _ (Or.inr hx)) hy

theorem closed_system_equiv (A P Q : Set (Set X)) (hp:P⊆A) (hq:Q⊆A)
    (ha:∀F∈A,∃x,Generic A F x)
    (hP:∀F : Set X,Closed P F→F∈A)
    (hQ:∀F : Set X,Closed Q F→F∈A) :
    (∀x y,profile P x y↔profile Q x y) ↔
      (∀F:Set X,Closed P F↔Closed Q F) := by
  constructor
  · intro h F
    constructor
    · intro hc
      apply (saturated_exposed_iff A Q hq ha hQ (hP _ hc)).mpr
      intro x y hxy
      exact closed_saturated P hc x y ((h x y).mpr hxy)
    · intro hc
      apply (saturated_exposed_iff A P hp ha hP (hQ _ hc)).mpr
      intro x y hxy
      exact closed_saturated Q hc x y ((h x y).mp hxy)
  · intro h x y
    constructor <;> intro he F hF
    · exact closed_saturated P ((h F).mpr (test_closed Q hF)) x y he
    · exact closed_saturated Q ((h F).mp (test_closed P hF)) x y he

end HullJoin

section JoinTests
variable {L M : Type*} [SemilatticeSup L] [OrderBot L]

def joinTest (b x:L) : Bool := if x≤b then false else true

theorem joinTest_zero (b:L) : joinTest b ⊥=false := by simp [joinTest]

theorem joinTest_sup (b x y:L) :
    joinTest b (x⊔y)= (joinTest b x||joinTest b y) := by
  simp [joinTest,sup_le_iff]

theorem joinTest_false_iff (b x:L) : joinTest b x=false↔x≤b := by
  by_cases h:x≤b <;> simp [joinTest,h]

theorem join_tests_separate (x y:L)
    (h:∀b:L,joinTest b x=joinTest b y) : x=y := by
  apply le_antisymm
  · have hh:joinTest y x=false:=(h y).trans ((joinTest_false_iff y y).mpr le_rfl)
    exact (joinTest_false_iff y x).mp hh
  · have hh:joinTest x y=false:=(h x).symm.trans ((joinTest_false_iff x x).mpr le_rfl)
    exact (joinTest_false_iff x y).mp hh

theorem finite_join_test_principal [Fintype L] [DecidableEq L]
    (f:L→Bool) (h0:f ⊥=false)
    (hs:∀x y:L,f (x⊔y)=(f x||f y)) :
    ∃b:L,∀x:L,f x=joinTest b x := by
  classical
  have hjoin:∀F:Finset L,(∀x∈F,f x=false)→f (F.sup id)=false := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using h0
    | @insert x F hx ih =>
      intro h
      rw [Finset.sup_insert,hs]
      simp [h x (Finset.mem_insert_self _ _),ih (fun y hy=>h y (Finset.mem_insert_of_mem hy))]
  let F:Finset L:=Finset.univ.filter (fun x=>f x=false)
  let b:=F.sup id
  have hb:f b=false:=hjoin F (fun x hx=>(Finset.mem_filter.mp hx).2)
  refine ⟨b,?_⟩
  intro x
  by_cases h:f x=false
  · have hx:x∈F:=by simp [F,h]
    have hle:x≤b:=by
      change id x≤F.sup id
      exact Finset.le_sup hx
    rw [h,(joinTest_false_iff b x).mpr hle]
  · have hn:¬x≤b:=by
      intro hle
      have he:=hs x b
      rw [sup_eq_right.mpr hle,hb,Bool.or_false] at he
      exact h he.symm
    cases hx:f x <;> simp_all [joinTest]

theorem factors_all_join_tests_injective (T:L→M)
    (h:∀b:L,∃g:M→Bool,∀x:L,joinTest b x=g (T x)) :
    Function.Injective T := by
  intro x y he
  apply join_tests_separate
  intro b
  obtain ⟨g,hg⟩:=h b
  rw [hg,hg,he]

end JoinTests

section Compression
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def ShiftSupplier (C:Set V) :=
  ∀v∈Submodule.span ℝ C,¬Lineal C v→
    ∃x∈C,∃y∈C,∃t:ℝ,∃f:V→ₗ[ℝ]ℝ,IsDual C f∧y=x+t•v∧0<f x∧f y=0

theorem compression_iff_kernel (C:Set V) (hs:ShiftSupplier C)
    (T:V→ₗ[ℝ]W) :
    (∀x∈C,∀y∈C,T x=T y→PosEq C x y) ↔
      ∀v∈T.ker,v∈Submodule.span ℝ C→Lineal C v := by
  constructor
  · intro h v hv hspan
    by_contra hn
    obtain ⟨x,hx,y,hy,t,f,hf,he,hfx,hfy⟩:=hs v hspan hn
    have hT:T x=T y:=by rw [he,map_add,map_smul,LinearMap.mem_ker.mp hv,smul_zero,add_zero]
    exact boundary_shift_obstruction C T hT f hf hfx hfy (h x hx y hy hT)
  · intro h x hx y hy he f hf
    have hk:x-y∈T.ker:=by rw [LinearMap.mem_ker,map_sub,he,sub_self]
    have hspan:x-y∈Submodule.span ℝ C:=
      Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    have hh:=lineal_annihilate C (h _ hk hspan) f hf
    rw [map_sub,sub_eq_zero] at hh
    rw [hh]

theorem compression_value_on_cone (C:Set V) (T:V→ₗ[ℝ]W)
    (h:∀v∈T.ker,v∈Submodule.span ℝ C→Lineal C v)
    {x y:V} (hx:x∈C) (hy:y∈C) (he:T x=T y) : ValueEq C x y := by
  intro f hf
  have hk:x-y∈T.ker:=by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hh:=h _ hk (Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))
  exact sub_eq_zero.mp (by simpa using lineal_annihilate C hh f hf)

theorem compression_rank_bound [FiniteDimensional ℝ V]
    (C:Set V) (T:V→ₗ[ℝ]W) (L:Submodule ℝ V)
    (hL:∀v:V,v∈L↔Lineal C v) (hspan:Submodule.span ℝ C=⊤)
    (h:∀v∈T.ker,v∈Submodule.span ℝ C→Lineal C v) :
    Module.finrank ℝ V≤Module.finrank ℝ T.range+Module.finrank ℝ L := by
  have hk:T.ker≤L:=by
    intro v hv
    exact (hL v).mpr (h v hv (by rw [hspan]; simp))
  have hr:=T.finrank_range_add_finrank_ker
  have hl:=Submodule.finrank_mono hk
  omega

end Compression


section MixedGrade
variable {V W U Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]

def InteriorPairSupplier (C:Set V) :=
  ∀ v∈Submodule.span ℝ C,∃x∈C,∃t:ℝ,t≠0∧x+t•v∈C∧PosEq C x (x+t•v)

def MixedEq (C:Set V) (A:V→ₗ[ℝ]W) (x y:V) :=
  A x=A y∧PosEq C x y

theorem mixed_value_no_new_magnitude (C:Set V) (hC:InteriorPairSupplier C)
    (A:V→ₗ[ℝ]W) (f:V→ₗ[ℝ]ℝ) :
    (∀x∈C,∀y∈C,MixedEq C A x y→f x=f y) ↔
      ∀v∈A.ker,v∈Submodule.span ℝ C→f v=0 := by
  constructor
  · intro h v hv hs
    obtain ⟨x,hx,t,ht,hy,hp⟩:=hC v hs
    have he:A x=A (x+t•v):=by
      rw [map_add,map_smul,LinearMap.mem_ker.mp hv,smul_zero,add_zero]
    have hh:=h x hx (x+t•v) hy ⟨he,hp⟩
    rw [map_add,map_smul,smul_eq_mul] at hh
    have hmul:t*f v=0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ht
  · intro h x hx y hy hm
    have hk:x-y∈A.ker:=by rw [LinearMap.mem_ker,map_sub,hm.1,sub_self]
    have hs:x-y∈Submodule.span ℝ C:=
      Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    have hh:=h _ hk hs
    rwa [map_sub,sub_eq_zero] at hh

theorem bilinear_mixed_value_criterion (C:Set V) (D:Set U)
    (hC:InteriorPairSupplier C) (hD:InteriorPairSupplier D)
    (A:V→ₗ[ℝ]W) (B:U→ₗ[ℝ]Z) (M:V→ₗ[ℝ]U→ₗ[ℝ]ℝ) :
    (∀x∈C,∀x'∈C,∀y∈D,∀y'∈D,MixedEq C A x x'→MixedEq D B y y'→M x y=M x' y') ↔
      (∀v∈A.ker,v∈Submodule.span ℝ C→∀y∈D,M v y=0) ∧
      (∀v∈B.ker,v∈Submodule.span ℝ D→∀x∈C,M x v=0) := by
  constructor
  · intro h
    constructor
    · intro v hv hs y hy
      apply (mixed_value_no_new_magnitude C hC A (M.flip y)).mp _ v hv hs
      intro x hx x' hx' hm
      exact h x hx x' hx' y hy y hy hm ⟨rfl,fun f hf=>Iff.rfl⟩
    · intro v hv hs x hx
      apply (mixed_value_no_new_magnitude D hD B (M x)).mp _ v hv hs
      intro y hy y' hy' hm
      exact h x hx x hx y hy y' hy' ⟨rfl,fun f hf=>Iff.rfl⟩ hm
  · rintro ⟨hA,hB⟩ x hx x' hx' y hy y' hy' hxx hyy
    have h1:= (mixed_value_no_new_magnitude C hC A (M.flip y)).mpr
      (fun v hv hs=>hA v hv hs y hy) x hx x' hx' hxx
    have h2:= (mixed_value_no_new_magnitude D hD B (M x')).mpr
      (fun v hv hs=>hB v hv hs x' hx') y hy y' hy' hyy
    exact h1.trans h2

end MixedGrade

section FiniteParameters
variable {I V W Z : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

theorem nonnegative_sum_zero_support (a b : I→ℝ)
    (ha:∀i,0≤a i) (hb:∀i,0≤b i) :
    (∑i,a i*b i)=0↔∀i,0<a i→b i=0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _=>mul_nonneg (ha i) (hb i))]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i)).resolve_left (ne_of_gt hi)
  · intro h i
    by_cases hi:0<a i
    · simp [h i hi]
    · have he:a i=0:=by linarith [ha i]
      simp [he]

theorem finite_bilinear_parameter_zero (C:Set V) (D:Set W) (K:Set Z)
    (M:V→ₗ[ℝ]W→ₗ[ℝ]Z) (hm:∀v∈C,∀w∈D,M v w∈K)
    (f:Z→ₗ[ℝ]ℝ) (hf:IsDual K f) (x:V) (hx:x∈C)
    (r:I→W) (hr:∀i,r i∈D) (a:I→ℝ) (ha:∀i,0≤a i) :
    f (M x (∑i,a i•r i))=0↔∀i,0<a i→f (M x (r i))=0 := by
  simp only [map_sum,map_smul,smul_eq_mul]
  exact nonnegative_sum_zero_support a (fun i=>f (M x (r i))) ha
    (fun i=>hf _ (hm x hx (r i) (hr i)))

theorem finite_bilinear_parameter_span (M:V→ₗ[ℝ]W→ₗ[ℝ]Z)
    (f:Z→ₗ[ℝ]ℝ) (r:I→W) (a:I→ℝ) (x:V) :
    f (M x (∑i,a i•r i))=∑i,a i*f (M x (r i)) := by
  simp [map_sum,map_smul,smul_eq_mul]

end FiniteParameters

end
end ConeObservables

-- Fresh strict heterogeneous mixed-grade cone comparison verification
