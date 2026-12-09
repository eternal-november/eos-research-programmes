import Mathlib
open Set
namespace TangentB
def LocalCQ {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (A : X →+ Y) (K : AddSubmonoid Y) : Prop :=
  ∀ r : Y, ∃ v k, k ∈ K ∧ A v - k = r
section PiBlocks
variable {I : Type*} {X Y : I → Type*} {Z : Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [AddCommGroup Z]
def LocalTan (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (v : ∀ i, X i) : Prop :=
  ∀ i, A i (v i) ∈ K i
def SeamCQ (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z) : Prop :=
  ∀ r : Z, ∃ v k, LocalTan A K v ∧ k ∈ L ∧ W v - k = r
def JointCQ (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z) : Prop :=
  ∀ (r : ∀ i, Y i) (s : Z), ∃ (v : ∀ i, X i) (k : ∀ i, Y i) (l : Z),
    (∀ i, k i ∈ K i ∧ A i (v i) - k i = r i) ∧ l ∈ L ∧ W v - l = s

theorem localTan_zero (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i)) :
    LocalTan A K 0 := by
  intro i
  simp

theorem localTan_add (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    {v w : ∀ i, X i} (hv : LocalTan A K v) (hw : LocalTan A K w) :
    LocalTan A K (v + w) := by
  intro i
  simpa only [Pi.add_apply, map_add] using (K i).add_mem (hv i) (hw i)

theorem joint_implies_local (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z) (h : JointCQ A K W L) :
    ∀ i, LocalCQ (A i) (K i) := by
  classical
  intro i r
  obtain ⟨v,k,l,hk,hl,hs⟩ := h (Function.update 0 i r) 0
  exact ⟨v i,k i,(hk i).1,by simpa using (hk i).2⟩

theorem joint_implies_seam (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z) (h : JointCQ A K W L) :
    SeamCQ A K W L := by
  intro s
  obtain ⟨v,k,l,hk,hl,hs⟩ := h 0 s
  refine ⟨v,l,?_,hl,hs⟩
  intro i
  have he : A i (v i) = k i := sub_eq_zero.mp (hk i).2
  rw [he]
  exact (hk i).1

theorem retain_local_residual (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (r : ∀ i, Y i) (v w : ∀ i, X i) (k : ∀ i, Y i)
    (hv : ∀ i, k i ∈ K i ∧ A i (v i) - k i = r i)
    (hw : LocalTan A K w) :
    ∀ i, k i + A i (w i) ∈ K i ∧
      A i ((v+w) i) - (k i + A i (w i)) = r i := by
  intro i
  refine ⟨(K i).add_mem (hv i).1 (hw i),?_⟩
  rw [Pi.add_apply,map_add,← (hv i).2]
  abel

theorem local_seam_implies_joint (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z)
    (hA : ∀ i, LocalCQ (A i) (K i)) (hW : SeamCQ A K W L) :
    JointCQ A K W L := by
  intro r s
  choose v k hk he using (fun i => hA i (r i))
  obtain ⟨w,l,hw,hl,hs⟩ := hW (s-W v)
  refine ⟨v+w,(fun i => k i+A i (w i)),l,?_,hl,?_⟩
  · exact retain_local_residual A K r v w k (fun i => ⟨hk i, he i⟩) hw
  · rw [map_add]
    calc
      W v + W w-l = W v+(W w-l) := by abel
      _ = s := by rw [hs]; abel

theorem joint_iff_local_seam (A : ∀ i, X i →+ Y i) (K : ∀ i, AddSubmonoid (Y i))
    (W : (∀ i, X i) →+ Z) (L : AddSubmonoid Z) :
    JointCQ A K W L ↔ (∀ i, LocalCQ (A i) (K i)) ∧ SeamCQ A K W L := by
  constructor
  · intro h
    exact ⟨joint_implies_local A K W L h,joint_implies_seam A K W L h⟩
  · rintro ⟨hA,hW⟩
    exact local_seam_implies_joint A K W L hA hW
end PiBlocks

section Normed
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]
def CorrectionBound (A : X →+ Y) (K : AddSubmonoid Y) (k : ℝ) : Prop :=
  ∀ r : Y, ∃ v q, q ∈ K ∧ A v-q=r ∧ ‖v‖≤k*‖r‖
def SeamBound (A : X →+ Y) (K : AddSubmonoid Y)
    (W : X →+ Z) (L : AddSubmonoid Z) (k : ℝ) : Prop :=
  ∀ r : Z, ∃ v l, A v∈K ∧ l∈L ∧ W v-l=r ∧ ‖v‖≤k*‖r‖

theorem quantitative_joint (A : X →+ Y) (K : AddSubmonoid Y) (W : X →+ Z)
    (L : AddSubmonoid Z) {kL kW M : ℝ}
    (hkW : 0≤kW) (hM : 0≤M) (hA : CorrectionBound A K kL)
    (hW : SeamBound A K W L kW) (hOp : ∀ x, ‖W x‖≤M*‖x‖)
    (r : Y) (s : Z) :
    ∃ (v : X) (q : Y) (l : Z),
       q∈K ∧ A v-q=r ∧ l∈L ∧ W v-l=s ∧
       ‖v‖≤(1+kW*M)*kL*‖r‖+kW*‖s‖ := by
  obtain ⟨v,q,hq,hAr,hv⟩ := hA r
  obtain ⟨w,l,hw,hl,hWs,hwn⟩ := hW (s-W v)
  refine ⟨v+w,q+A w,l,K.add_mem hq hw,?_,hl,?_,?_⟩
  · rw [map_add,←hAr]; abel
  · rw [map_add]
    calc
      W v+W w-l=W v+(W w-l) := by abel
      _=s := by rw [hWs]; abel
  · have hs := norm_sub_le s (W v)
    have h1 : ‖s-W v‖≤‖s‖+M*‖v‖ := hs.trans (by gcongr; exact hOp v)
    have h2 := mul_le_mul_of_nonneg_left h1 hkW
    have h3 : 0≤1+kW*M := by positivity
    calc
      ‖v+w‖≤‖v‖+‖w‖ := norm_add_le _ _
      _≤‖v‖+kW*(‖s‖+M*‖v‖) := by gcongr; exact hwn.trans h2
      _=(1+kW*M)*‖v‖+kW*‖s‖ := by ring
      _≤(1+kW*M)*(kL*‖r‖)+kW*‖s‖ := by gcongr
      _=_ := by ring

theorem corrected_chord (A : X →+ Y) (K : AddSubmonoid Y) {k : ℝ}
    (hA : CorrectionBound A K k) (h : X) (z : Y) (hz : z∈K) :
    ∃ u : X, A u ∈ K ∧ ‖u-h‖≤k*‖A h-z‖ := by
  obtain ⟨w,q,hq,he,hn⟩ := hA (-(A h-z))
  refine ⟨h+w,?_,?_⟩
  · have hadd : A (h+w)=z+q := by
      rw [map_add]
      rw [sub_eq_iff_eq_add.mp he]
      abel
    rw [hadd]
    exact K.add_mem hz hq
  · rw [show h+w-h=w by abel]
    rw [norm_neg] at hn
    exact hn

theorem fixed_parameter_direction_adjust (A : X →+ Y) (B : Z →+ Y)
    (K : AddSubmonoid Y) {κ : ℝ} (hA : CorrectionBound A K κ)
    (h h' : Z) (v : X) (hv : B h'+A v∈K) :
    ∃ w : X, B h+A (v+w) ∈ K ∧ ‖w‖≤κ*‖B (h-h')‖ := by
  obtain ⟨w,q,hq,he,hn⟩ := hA (-B (h-h'))
  rw [norm_neg] at hn
  refine ⟨w,?_,hn⟩
  have hh : B h+A (v+w)=B h'+A v+q := by
    rw [map_sub,neg_sub] at he
    rw [map_add]
    rw [sub_eq_iff_eq_add.mp he]
    abel
  rw [hh]
  exact K.add_mem hv hq
end Normed
end TangentB

namespace TangentB
section Geometric
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def Adjacent (S : Set X) (a v : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0<t → t<δ →
    ∃ x∈S, ‖x-(a+t • v)‖ ≤ ε*t
def Contingent (S : Set X) (a v : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0<t ∧ t<ε ∧
    ∃ x∈S, ‖x-(a+t • v)‖ ≤ ε*t

omit [NormedSpace ℝ X] in
theorem norm_three_point (x y z : X) : ‖x-z‖≤‖x-y‖+‖y-z‖ := by
  rw [show x-z=(x-y)+(y-z) by abel]
  exact norm_add_le _ _

theorem adjacent_contingent {S : Set X} {a v : X}
    (h : Adjacent S a v) : Contingent S a v := by
  intro ε hε
  obtain ⟨δ,hδ,hrec⟩ := h ε hε
  let t := min δ ε / 2
  have ht : 0<t := by dsimp [t]; positivity
  have htd : t<δ := by dsimp [t]; have := min_le_left δ ε; linarith
  have hte : t<ε := by dsimp [t]; have := min_le_right δ ε; linarith
  exact ⟨t,ht,hte,hrec t ht htd⟩

theorem adjacent_closure {S : Set X} {a : X} {D : Set X}
    (hD : ∀ v∈D, Adjacent S a v) {v : X} (hv : v∈closure D) :
    Adjacent S a v := by
  intro ε hε
  obtain ⟨w,hw,hvw⟩ := Metric.mem_closure_iff.mp hv (ε/2) (by positivity)
  obtain ⟨δ,hδ,hrec⟩ := hD w hw (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  obtain ⟨x,hx,hn⟩ := hrec t ht htd
  refine ⟨x,hx,?_⟩
  have hdist : ‖w-v‖<ε/2 := by
    rw [norm_sub_rev,←dist_eq_norm]; exact hvw
  have hstep : ‖(a+t • w)-(a+t • v)‖=t*‖w-v‖ := by
    rw [show (a+t • w)-(a+t • v)=t • (w-v) by rw [smul_sub]; abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  calc
    ‖x-(a+t • v)‖≤‖x-(a+t • w)‖+‖(a+t • w)-(a+t • v)‖ := norm_three_point _ _ _
    _≤ε*t := by rw [hstep]; nlinarith

theorem adjacent_repair (C S : Set X) (a v : X) (g : X → ℝ) (K : ℝ)
    (hK : 0≤K) (hrepair : ∀ x∈C, ∃ y∈S, ‖y-x‖≤K*g x)
    (hproposal : ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ →
      ∃ x∈C, ‖x-(a+t • v)‖≤ε*t ∧ g x≤ε*t) :
    Adjacent S a v := by
  intro ε hε
  have hden : 0<1+K := by linarith
  let e := ε/(1+K)
  have he : 0<e := div_pos hε hden
  obtain ⟨δ,hδ,hprop⟩ := hproposal e he
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  obtain ⟨x,hx,hn,hg⟩ := hprop t ht htd
  obtain ⟨y,hy,hr⟩ := hrepair x hx
  refine ⟨y,hy,?_⟩
  have e_mul : e*(1+K)=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  calc
    ‖y-(a+t • v)‖≤‖y-x‖+‖x-(a+t • v)‖ := norm_three_point _ _ _
    _≤K*(e*t)+e*t := by have := mul_le_mul_of_nonneg_left hg hK; linarith
    _=ε*t := by rw [←e_mul]; ring

theorem fixed_context_repair (C S : ℝ → Set X) (a : X) (v : X) (g : ℝ → X → ℝ)
    (K : ℝ) (hK : 0≤K)
    (hrepair : ∀ t x, x∈C t → ∃ y∈S t, ‖y-x‖≤K*g t x)
    (hproposal : ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ →
      ∃ x∈C t, ‖x-(a+t • v)‖≤ε*t ∧ g t x≤ε*t) :
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ →
      ∃ y∈S t, ‖y-(a+t • v)‖≤ε*t := by
  intro ε hε
  have hden : 0<1+K := by linarith
  let e := ε/(1+K)
  have he : 0<e := div_pos hε hden
  obtain ⟨δ,hδ,hprop⟩ := hproposal e he
  refine ⟨δ,hδ,?_⟩
  intro t ht htd
  obtain ⟨x,hx,hn,hg⟩ := hprop t ht htd
  obtain ⟨y,hy,hr⟩ := hrepair t x hx
  refine ⟨y,hy,?_⟩
  have e_mul : e*(1+K)=ε := div_mul_cancel₀ ε (ne_of_gt hden)
  calc
    ‖y-(a+t • v)‖≤‖y-x‖+‖x-(a+t • v)‖ := norm_three_point _ _ _
    _≤K*(e*t)+e*t := by have := mul_le_mul_of_nonneg_left hg hK; linarith
    _=ε*t := by rw [←e_mul]; ring

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem actual_visible_closure (Z : Set X) (P : X → Y) (z : Y)
    (D : Set Y)
    (hinner : ∀ d∈D, Adjacent (P '' Z) z d)
    (houter : ∀ M>0, ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ →
      ∀ y∈P '' Z, ‖y-z‖≤M*t → ∃ d∈D, ‖d-(1/t) • (y-z)‖≤ε) :
    {v | Adjacent (P '' Z) z v}={v | Contingent (P '' Z) z v} ∧
    {v | Contingent (P '' Z) z v}=closure D := by
  have hC : ∀ v : Y, Contingent (P '' Z) z v → v∈closure D := by
    intro v hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M := 1+‖v‖
    have hM : 0<M := by dsimp [M]; positivity
    obtain ⟨δ,hδ,hout⟩ := houter M hM (ε/3) (by positivity)
    let e := min (min 1 (ε/3)) δ
    have he : 0<e := by dsimp [e]; positivity
    have hem : e≤1 := (min_le_left _ _).trans (min_le_left _ _)
    have heε : e≤ε/3 := (min_le_left _ _).trans (min_le_right _ _)
    have heδ : e≤δ := min_le_right _ _
    obtain ⟨t,ht,hte,y,hy,hn⟩ := hv e he
    have hyt : ‖y-z‖≤M*t := by
      calc
        ‖y-z‖≤‖y-(z+t • v)‖+‖(z+t • v)-z‖ := norm_three_point _ _ _
        _≤e*t+t*‖v‖ := by
          rw [show (z+t • v)-z=t • v by abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
          linarith
        _≤M*t := by dsimp [M]; nlinarith
    obtain ⟨d,hd,hnd⟩ := hout t ht (hte.trans_le heδ) y hy hyt
    refine ⟨d,hd,?_⟩
    rw [dist_eq_norm]
    have hscaled : ‖(1/t) • (y-z)-v‖≤e := by
      have hid : (1/t) • (y-z)-v=(1/t) • (y-(z+t • v)) := by
        rw [show y-(z+t • v)=(y-z)-t • v by abel]
        simp only [smul_sub,smul_smul]
        have h : 1/t*t=1 := by field_simp
        rw [h,one_smul]
      rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/t)]
      exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by field_simp)
    have h1 : ‖v-(1/t) • (y-z)‖≤e := by rw [norm_sub_rev]; exact hscaled
    have h2 : ‖(1/t) • (y-z)-d‖≤ε/3 := by rw [norm_sub_rev]; exact hnd
    have h := norm_three_point v ((1/t) • (y-z)) d
    linarith
  refine ⟨?_,?_⟩
  · ext v; exact ⟨fun h => adjacent_contingent h,fun h => adjacent_closure hinner (hC v h)⟩
  · ext v; exact ⟨hC v,fun h => adjacent_contingent (adjacent_closure hinner h)⟩
end Geometric

section Moving
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem moving_anchor_repair (A : X →+ Y) (h u : X) (b : Y)
    (γ M ω e : ℝ) (hγ : 0≤γ) (hM : 0≤M)
    (hclose : ‖u-h‖≤e*‖h‖)
    (hTaylor : ‖A h-b‖≤ω*‖h‖)
    (hOp : ∀ x, ‖A x‖≤M*‖x‖)
    (hHorizontal : ‖u‖≤γ*(‖A u‖+‖u-h‖)) :
    ‖h‖≤γ*‖b‖+(e*(1+γ*(M+1))+γ*ω)*‖h‖ := by
  have hA : ‖A u‖≤‖b‖+ω*‖h‖+M*‖u-h‖ := by
    calc
      ‖A u‖≤‖A h‖+‖A (u-h)‖ := by
        have ht := norm_three_point (A u) (A h) (0 : Y)
        rw [sub_zero,sub_zero,←map_sub] at ht
        linarith
      _≤‖b‖+ω*‖h‖+M*‖u-h‖ := by
        have hb : ‖A h‖≤‖b‖+‖A h-b‖ := by
          have := norm_three_point (A h) b (0 : Y)
          simpa [add_comm] using this
        have ho := hOp (u-h)
        linarith
  have hhu : ‖h‖≤‖u‖+‖u-h‖ := by
    have hh : ‖h‖≤‖h-u‖+‖u‖ := by
      have := norm_three_point h u (0 : X)
      simpa using this
    rw [norm_sub_rev] at hh
    linarith
  have hmul := mul_le_mul_of_nonneg_left hclose (show 0≤M+1 by linarith)
  have ha2 := mul_le_mul_of_nonneg_left
    (show ‖A u‖+‖u-h‖≤‖b‖+ω*‖h‖+(M+1)*(e*‖h‖) by nlinarith) hγ
  linarith [show γ*(‖b‖+ω*‖h‖+(M+1)*(e*‖h‖))+e*‖h‖ =
    γ*‖b‖+(e*(1+γ*(M+1))+γ*ω)*‖h‖ by ring]

theorem moving_anchor_absorb {r residual γ ε : ℝ} (he : ε<1)
    (h : r≤γ*residual+ε*r) :
    r≤γ*residual/(1-ε) := by
  apply (le_div_iff₀ (by linarith : 0<1-ε)).2
  nlinarith

theorem normal_margin_perturbation (base new : X →+ Y)
    (μ μ0 : X) (κ M εN εD : ℝ) (hκ : 0<κ)
    (hN : 1-εN≤‖μ0‖) (hbase : ‖base μ0‖≥‖μ0‖/κ)
    (hOp : ∀ x, ‖base x‖≤M*‖x‖) (hM : 0≤M)
    (hnear : ‖μ-μ0‖≤εN) (hder : ‖new μ-base μ‖≤εD) :
    (1-εN)/κ-M*εN-εD≤‖new μ‖ := by
  have h1 : ‖base μ0‖≤‖base μ‖+M*εN := by
    have ht : ‖base μ0‖≤‖base μ‖+‖base μ0-base μ‖ := by
      simpa [add_comm] using (norm_three_point (base μ0) (base μ) (0 : Y))
    have h2 := hOp (μ0-μ)
    rw [map_sub,norm_sub_rev μ0 μ] at h2
    have := mul_le_mul_of_nonneg_left hnear hM
    linarith
  have h2 : ‖base μ‖≤‖new μ‖+εD := by
    have ht := norm_three_point (base μ) (new μ) (0 : Y)
    rw [sub_zero,sub_zero,norm_sub_rev (base μ) (new μ)] at ht
    linarith
  have h3 := (div_le_div_iff_of_pos_right hκ).2 hN
  linarith
end Moving
end TangentB

namespace TangentB
section Dual
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
theorem abnormal_excludes (A : X →+ Y) (K : AddSubmonoid Y)
    (T : Set X) (ell : Y →+ ℝ) (hT : ∀ v∈T, ell (A v)≤0)
    (hK : ∀ q∈K, 0≤ell q) (r : Y) (hr : 0<ell r) :
    ¬ ∃ v q, v∈T ∧ q∈K ∧ A v-q=r := by
  rintro ⟨v,q,hv,hq,he⟩
  have h := congrArg ell he
  rw [map_sub] at h
  linarith [hT v hv,hK q hq]
end Dual

section Euclidean
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
theorem nearest_chord_normal (h w : X) (t : ℝ) (ht : 0<t)
    (hn : ‖h‖≤‖h-t • w‖) :
    inner ℝ h w ≤ t*‖w‖^2/2 := by
  have hsq : ‖h‖^2≤‖h-t • w‖^2 := by gcongr
  rw [norm_sub_sq_real, real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hsq
  by_contra! hc
  have h3 := mul_lt_mul_of_pos_left hc ht
  nlinarith

theorem horizontal_polar_trivial (v : X) (h : inner ℝ v v ≤ 0) : v=0 := by
  rw [real_inner_self_eq_norm_sq] at h
  have hv : ‖v‖=0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hv
end Euclidean

section Worked
def MoveFeasible : Set (ℝ×ℝ) := {x | 0≤x.2 ∧ x.2≤1 ∧ x.1≤x.2^2}
def MoveRead (x : ℝ×ℝ) : ℝ×ℝ := (x.1,x.2*x.1)
def FixedAnchorImage : Set (ℝ×ℝ) :=
  {d | ∃ u : ℝ, 0≤u ∧ u≤1 ∧ d.2=u*d.1 ∧ (u=0 → d.1≤0)}

theorem closure_missing_anchor : ((1,0) : ℝ×ℝ)∉FixedAnchorImage := by
  rintro ⟨u,hu,hu',he,h0⟩
  dsimp at he h0
  have hu0 : u=0 := by linarith
  linarith [h0 hu0]

theorem closure_limit_anchored : ((1,0) : ℝ×ℝ)∈closure FixedAnchorImage := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s : ℝ := min (ε/2) (1/2)
  have hs : 0<s := by dsimp [s]; positivity
  have hs1 : s≤1/2 := min_le_right _ _
  have hse : s≤ε/2 := min_le_left _ _
  refine ⟨(1,s),?_,?_⟩
  · refine ⟨s,hs.le,by linarith,by simp,?_⟩
    intro hz
    exact (ne_of_gt hs hz).elim
  · rw [Prod.dist_eq]
    simp [Real.dist_eq, abs_of_pos hs]
    constructor <;> linarith

theorem closure_limit_actual_adjacent :
    Adjacent (MoveRead '' MoveFeasible) ((0,0) : ℝ×ℝ) (1,0) := by
  intro ε hε
  let δ : ℝ := min 1 (ε^2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro t ht htt
  let s := Real.sqrt t
  have hs : 0≤s := Real.sqrt_nonneg _
  have hts : s^2=t := Real.sq_sqrt ht.le
  have ht1 : t<1 := htt.trans_le (min_le_left _ _)
  have hte : t<ε^2 := htt.trans_le (min_le_right _ _)
  have hs1 : s≤1 := by nlinarith
  have hse : s<ε := by nlinarith
  refine ⟨(t,s*t),⟨(t,s),?_,rfl⟩,?_⟩
  · exact ⟨hs,hs1,by dsimp; linarith⟩
  · change ‖(t,s*t) - ((0,0)+(t • (1,0) : ℝ×ℝ))‖ ≤ ε*t
    rw [Prod.norm_def]
    simp [Real.norm_eq_abs,abs_of_nonneg hs,abs_of_pos ht]
    exact ⟨mul_nonneg hε.le ht.le,mul_le_mul_of_nonneg_right hse.le ht.le⟩

theorem closure_fixture_strict :
    ((1,0):ℝ×ℝ) ∈ closure FixedAnchorImage ∧
    Adjacent (MoveRead '' MoveFeasible) ((0,0):ℝ×ℝ) (1,0) ∧
    ((1,0):ℝ×ℝ)∉FixedAnchorImage :=
  ⟨closure_limit_anchored,closure_limit_actual_adjacent,closure_missing_anchor⟩

theorem opposed_nonlinearity {t x c : ℝ} (hc : c<1)
    (h1 : t^2≤x) (h2 : x≤c*t^2) : t=0 ∧ x=0 := by
  have h : (1-c)*t^2≤0 := by nlinarith
  have hp : 0<1-c := by linarith
  have h0 : t^2≤0 := nonpos_of_mul_nonpos_right h hp
  have ht : t=0 := by nlinarith
  subst t
  simp at h1 h2
  exact ⟨rfl,le_antisymm h2 h1⟩

theorem aligned_nonlinearity (t : ℝ) : t^2≤t^2 ∧ t^2≤2*t^2 := by
  constructor
  · rfl
  · nlinarith [sq_nonneg t]

theorem seam_blocked_at_zero : ¬∃ x1 x2 : ℝ, 0≤x1 ∧ x2≤0 ∧ x1-x2=(-1:ℝ) := by
  rintro ⟨x1,x2,h1,h2,h3⟩
  linarith

theorem seam_correctable_nonzero (b : ℝ) (hb : b≠0) (rt rx : ℝ) :
    ∃ t1 t2 x1 x2 : ℝ, 0≤x1 ∧ x2≤b*t2 ∧ t1-t2=rt ∧ x1-x2=rx := by
  refine ⟨(-rx)/b+rt,(-rx)/b,0,-rx,le_rfl,?_,by ring,by ring⟩
  have h : b*((-rx)/b) = -rx := by field_simp
  rw [h]

theorem fold_no_linear_bound (K t u : ℝ) (hK : 0≤K) (ht : 0<t)
    (hu : u^2=t) (hsmall : t<1/(K+1)^2) : K*t< |u| := by
  have hab : 0< |u| := abs_pos.mpr (by rintro rfl; simp at hu; linarith)
  have habsq : |u|^2=t := by rw [sq_abs,hu]
  have hden : 0<(K+1)^2 := by positivity
  have h := (lt_div_iff₀ hden).mp hsmall
  have hK' : 0<K+1 := by linarith
  have h1 : (K+1)*|u|<1 := by
    by_contra! hn
    have hsq : 1^2≤((K+1)*|u|)^2 := by gcongr
    rw [mul_pow,habsq] at hsq
    nlinarith
  have h2 : K*|u|<1 := by linarith
  have h3 := mul_lt_mul_of_pos_right h2 hab
  rw [one_mul] at h3
  nlinarith

theorem quadratic_gap_not_sharp (K : ℝ) (hK : 0≤K) :
    ∀ ε>0, ∃ u : ℝ, 0<u ∧ u<ε ∧ K*u^2< |u| := by
  intro ε hε
  let u := min (ε/2) (1/(2*(K+1)))
  have hu : 0<u := by dsimp [u]; positivity
  have hue : u≤ε/2 := min_le_left _ _
  have huK : u≤1/(2*(K+1)) := min_le_right _ _
  refine ⟨u,hu,by linarith,?_⟩
  rw [abs_of_pos hu]
  have hm := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp huK
  have hKu : K*u<1 := by nlinarith
  have := mul_lt_mul_of_pos_right hKu hu
  nlinarith

def Dominates (x y : ℝ×ℝ) : Prop := x.1≤y.1 ∧ x.2≤y.2 ∧ x≠y
theorem two_pareto_paths {t : ℝ} (ht : 0<t) :
    ¬ Dominates (t,0) (0,t^2) ∧ ¬ Dominates (0,t^2) (t,0) := by
  constructor
  · rintro ⟨h,_,_⟩
    exact (not_le_of_gt ht) h
  · rintro ⟨_,h,_⟩
    have hp : 0<t^2 := by positivity
    exact (not_le_of_gt hp) h

theorem pareto_directions_dominate : Dominates (0,0) (1,0) := by
  norm_num [Dominates]
end Worked
end TangentB
