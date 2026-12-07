import Mathlib
namespace O7ApproxProfiles
open scoped ENNReal

section Profiles
variable {I B : Type*} {W : I → Type*}
variable (ok : B → ∀ i, Set (W i)) (c : ∀ i, W i → ℝ≥0∞)

def Joint := Σ b : B, ∀ i, {w : W i // w ∈ ok b i}
noncomputable def localInf (b : B) (i : I) : ℝ≥0∞ := ⨅ w : {w : W i // w ∈ ok b i}, c i w.1
noncomputable def jointInf : ℝ≥0∞ := ⨅ x : Joint ok, ⨆ i, c i (x.2 i).1

theorem inf_sup_independent {I : Type*} {A : I → Type*}
    (v : ∀ i, A i → ℝ≥0∞) :
    (⨅ a : (∀ i, A i), ⨆ i, v i (a i)) = ⨆ i, ⨅ w, v i w := by
  classical
  apply le_antisymm
  · by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨t,ht,ht'⟩ := exists_between hlt
    have hlocal : ∀ i, ∃ a, v i a < t := by
      intro i
      apply iInf_lt_iff.mp
      exact (le_iSup (fun i => ⨅ w, v i w) i).trans_lt ht
    choose a ha using hlocal
    have hu : (⨆ i, v i (a i)) ≤ t := iSup_le (fun i => (ha i).le)
    have hlow := iInf_le (fun a : ∀ i,A i => ⨆ i, v i (a i)) a
    exact (not_le_of_gt ht') (hlow.trans hu)
  · apply le_iInf
    intro a
    apply iSup_le
    intro i
    exact (iInf_le (fun w => v i w) (a i)).trans (le_iSup (fun j => v j (a j)) i)

theorem inf_sigma {B : Type*} {A : B → Type*} (v : ∀ b,A b → ℝ≥0∞) :
    (⨅ s : Sigma A, v s.1 s.2) = ⨅ b, ⨅ a, v b a := by
  apply le_antisymm
  · apply le_iInf
    intro b
    apply le_iInf
    intro a
    exact iInf_le (fun s : Sigma A => v s.1 s.2) ⟨b,a⟩
  · apply le_iInf
    intro s
    exact (iInf_le _ s.1).trans (iInf_le _ s.2)

theorem profile_composition :
    jointInf ok c = ⨅ b, ⨆ i, localInf ok c b i := by
  calc
    jointInf ok c = (⨅ b, ⨅ a : ∀ i,{w : W i // w ∈ ok b i}, ⨆ i,c i (a i).1) :=
      inf_sigma (fun (b : B) (a : ∀ i,{w : W i // w ∈ ok b i}) => ⨆ i,c i (a i).1)
    _ = _ := by
      congr 1
      funext b
      exact inf_sup_independent (fun i (w : {w : W i // w ∈ ok b i}) => c i w.1)

def Budget (b : B) (i : I) (t : ℝ≥0∞) : Prop := ∃ w ∈ ok b i,c i w ≤ t

theorem budget_monotone {b : B} {i : I} {t u : ℝ≥0∞} (h : t ≤ u) :
    Budget ok c b i t → Budget ok c b i u := by
  rintro ⟨w,hw,hc⟩
  exact ⟨w,hw,hc.trans h⟩

theorem budget_exact (t : I → ℝ≥0∞) :
    (∃ s : Joint ok, ∀ i,c i (s.2 i).1 ≤ t i) ↔
    ∃ b, ∀ i, Budget ok c b i (t i) := by
  classical
  constructor
  · rintro ⟨⟨b,s⟩,hs⟩
    exact ⟨b,fun i => ⟨(s i).1,(s i).2,hs i⟩⟩
  · rintro ⟨b,hb⟩
    choose w hw hc using hb
    exact ⟨⟨b,fun i => ⟨w i,hw i⟩⟩,hc⟩

theorem local_budget_lower {b : B} {i : I} {t : ℝ≥0∞} (h : Budget ok c b i t) :
    localInf ok c b i ≤ t := by
  obtain ⟨w,hw,hc⟩ := h
  exact (iInf_le (fun w : {w : W i // w ∈ ok b i} => c i w.1) ⟨w,hw⟩).trans hc

theorem local_strict_budget {b : B} {i : I} {t : ℝ≥0∞}
    (h : localInf ok c b i < t) :
    ∃ w ∈ ok b i,c i w < t := by
  obtain ⟨w,hw⟩ := iInf_lt_iff.mp h
  exact ⟨w.1,w.2,hw⟩

theorem local_inf_lt_iff {b : B} {i : I} {t : ℝ≥0∞} :
    localInf ok c b i < t ↔ ∃ w ∈ ok b i,c i w < t := by
  constructor
  · exact local_strict_budget ok c
  · rintro ⟨w,hw,hc⟩
    exact (iInf_le (fun w : {w : W i // w ∈ ok b i} => c i w.1) ⟨w,hw⟩).trans_lt hc

theorem strict_inf_budget {b : B} {i : I} {t : ℝ≥0∞} (h : localInf ok c b i < t) :
    Budget ok c b i t := by
  obtain ⟨w,hw,hc⟩ := local_strict_budget ok c h
  exact ⟨w,hw,hc.le⟩

theorem endpoint_budget_iff {b : B} {i : I} :
    Budget ok c b i (localInf ok c b i) ↔
    ∃ w ∈ ok b i,c i w = localInf ok c b i := by
  constructor
  · rintro ⟨w,hw,hc⟩
    have h := iInf_le (fun w : {w : W i // w ∈ ok b i} => c i w.1) ⟨w,hw⟩
    exact ⟨w,hw,le_antisymm hc h⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,he.le⟩

theorem joint_attain_iff :
    (∃ s : Joint ok, (⨆ i,c i (s.2 i).1) = jointInf ok c) ↔
    ∃ b,∀ i,Budget ok c b i (jointInf ok c) := by
  constructor
  · rintro ⟨⟨b,s⟩,hs⟩
    refine ⟨b,fun i => ⟨(s i).1,(s i).2,?_⟩⟩
    rw [← hs]
    exact le_iSup (fun j => c j (s j).1) i
  · intro h
    obtain ⟨s,hs⟩ := (budget_exact ok c (fun _ => jointInf ok c)).mpr h
    refine ⟨s,le_antisymm (iSup_le hs) ?_⟩
    exact iInf_le (fun x : Joint ok => ⨆ i,c i (x.2 i).1) s

theorem profile_lower (s : Joint ok) : jointInf ok c ≤ ⨆ i,c i (s.2 i).1 :=
  iInf_le (fun x : Joint ok => ⨆ i,c i (x.2 i).1) s

theorem budget_implies_joint_bound (t : ℝ≥0∞)
    (h : ∃ b,∀ i,Budget ok c b i t) : jointInf ok c ≤ t := by
  obtain ⟨s,hs⟩ := (budget_exact ok c (fun _ => t)).mpr h
  exact (profile_lower ok c s).trans (iSup_le hs)

theorem strict_profile_implies_budget (t : ℝ≥0∞) (h : jointInf ok c < t) :
    ∃ b,∀ i,Budget ok c b i t := by
  have hlt : (⨅ b, ⨆ i,localInf ok c b i) < t := by simpa [profile_composition] using h
  obtain ⟨b,hb⟩ := iInf_lt_iff.mp hlt
  refine ⟨b,fun i => strict_inf_budget ok c ?_⟩
  exact (le_iSup (fun j => localInf ok c b j) i).trans_lt hb

theorem nested_private_inf {G : Type*} {P : G → Type*} (h : ∀ g,P g → ℝ≥0∞) :
    (⨅ b : ∀ g,P g, ⨆ g,h g (b g)) = ⨆ g,⨅ b,h g b :=
  inf_sup_independent h

theorem nested_label_elimination {D G : Type*} {P : D → G → Type*}
    (h : ∀ d g,P d g → ℝ≥0∞) :
    (⨅ a : Σ d,∀ g,P d g, ⨆ g,h a.1 g (a.2 g)) =
      ⨅ d,⨆ g,⨅ b,h d g b := by
  calc
    (⨅ a : Σ d,∀ g,P d g, ⨆ g,h a.1 g (a.2 g)) =
        (⨅ d, ⨅ b : ∀ g,P d g, ⨆ g,h d g (b g)) :=
      inf_sigma (fun (d : D) (b : ∀ g,P d g) => ⨆ g,h d g (b g))
    _ = _ := by
      congr 1
      funext d
      exact inf_sup_independent (h d)

end Profiles

section Envelope
variable {B : Type*} (A : Set B) (d r : B → ℝ≥0∞)
def PosRadius := {e : ℝ≥0∞ // 0 < e ∧ e < ⊤}
noncomputable def LocalSup (e : ℝ≥0∞) :=
  ⨆ b : {b : B // b ∈ A ∧ d b < e}, r b.1
noncomputable def Envelope := ⨅ e : PosRadius, LocalSup A d r e.1

theorem envelope_le_neighborhood (e : PosRadius) :
    Envelope A d r ≤ LocalSup A d r e.1 :=
  iInf_le (fun e : PosRadius => LocalSup A d r e.1) e

theorem local_sup_point {e : ℝ≥0∞} {b : B} (hb : b ∈ A) (hd : d b < e) :
    r b ≤ LocalSup A d r e :=
  le_iSup (fun x : {b : B // b ∈ A ∧ d b < e} => r x.1) ⟨b,hb,hd⟩

theorem envelope_lt_iff (t : ℝ≥0∞) :
    Envelope A d r < t ↔ ∃ e : PosRadius, LocalSup A d r e.1 < t :=
  iInf_lt_iff

theorem envelope_bad_every_neighborhood (t : ℝ≥0∞) (ht : t < Envelope A d r)
    (e : PosRadius) : ∃ b ∈ A,d b < e.1 ∧ t < r b := by
  have hlt := ht.trans_le (envelope_le_neighborhood A d r e)
  obtain ⟨b,hb⟩ := lt_iSup_iff.mp hlt
  exact ⟨b.1,b.2.1,b.2.2,hb⟩

theorem envelope_zero_iff :
    Envelope A d r = 0 ↔
    ∀ t : ℝ≥0∞, 0 < t → ∃ e : PosRadius,∀ b ∈ A,d b < e.1 → r b < t := by
  constructor
  · intro h t ht
    obtain ⟨e,he⟩ := (envelope_lt_iff A d r t).mp (by rw [h]; exact ht)
    exact ⟨e,fun b hb hd => (local_sup_point A d r hb hd).trans_lt he⟩
  · intro h
    apply le_antisymm _ bot_le
    by_contra hn
    have ht : 0 < Envelope A d r := lt_of_not_ge hn
    obtain ⟨t,ht0,htR⟩ := exists_between ht
    obtain ⟨e,he⟩ := h t ht0
    have hs : LocalSup A d r e.1 ≤ t := iSup_le (fun b => (he b.1 b.2.1 b.2.2).le)
    exact (not_le_of_gt htR) ((envelope_le_neighborhood A d r e).trans hs)

theorem envelope_mono (r' : B → ℝ≥0∞) (h : ∀ b ∈ A,r b ≤ r' b) :
    Envelope A d r ≤ Envelope A d r' := by
  apply le_iInf
  intro e
  apply (envelope_le_neighborhood A d r e).trans
  apply iSup_le
  intro b
  exact (h b.1 b.2.1).trans (local_sup_point A d r' b.2.1 b.2.2)

end Envelope
end O7ApproxProfiles
