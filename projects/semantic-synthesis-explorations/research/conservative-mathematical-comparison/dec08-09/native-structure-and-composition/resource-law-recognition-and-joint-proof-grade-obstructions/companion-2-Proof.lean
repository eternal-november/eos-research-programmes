import Mathlib
open scoped BigOperators
namespace CopyGrade
section Algebra
variable {R : Type*} [CommSemiring R]

def OrthComp (a b : R) : Prop := a+b=1 ∧ a*b=0
def CentralPart (a : R) : Prop := ∃ b, OrthComp a b

theorem orthComp_symm {a b : R} (h : OrthComp a b) : OrthComp b a :=
  ⟨by simpa [add_comm] using h.1, by simpa [mul_comm] using h.2⟩

theorem orthComp_idem {a b : R} (h : OrthComp a b) : a*a=a := by
  calc
    a*a = a*a+a*b := by rw [h.2,add_zero]
    _ = a*(a+b) := by rw [mul_add]
    _ = a := by rw [h.1,mul_one]

theorem orthComp_unique {a b c : R} (h : OrthComp a b) (k : OrthComp a c) : b=c := by
  have hb : b=b*c := by
    calc
      b = b*(a+c) := by rw [k.1,mul_one]
      _ = b*a+b*c := by rw [mul_add]
      _ = b*c := by rw [mul_comm b a,h.2,zero_add]
  have hc : c=b*c := by
    calc
      c = (a+b)*c := by rw [h.1,one_mul]
      _ = a*c+b*c := by rw [add_mul]
      _ = b*c := by rw [k.2,zero_add]
  exact hb.trans hc.symm

theorem orthComp_mul {a b a' b' : R} (h : OrthComp a a') (k : OrthComp b b') :
    OrthComp (a*b) (a'+a*b') := by
  constructor
  · calc
      a*b+(a'+a*b') = a'+a*(b+b') := by ring
      _ = 1 := by rw [k.1,mul_one,add_comm,h.1]
  · calc
      (a*b)*(a'+a*b') = (a*a')*b+a*a*(b*b') := by ring
      _ = 0 := by rw [h.2,k.2,zero_mul,mul_zero,add_zero]

theorem centralPart_mul {a b : R} (h : CentralPart a) (k : CentralPart b) :
    CentralPart (a*b) := by
  obtain ⟨a',ha⟩ := h
  obtain ⟨b',hb⟩ := k
  exact ⟨a'+a*b',orthComp_mul ha hb⟩

theorem no_nontriv_center_iff (h : ∀ a : R, CentralPart a → a=0 ∨ a=1)
    {a b : R} (hab : OrthComp a b) : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
  rcases h a ⟨b,hab⟩ with ha | ha
  · exact Or.inl ⟨ha,by simpa [ha] using hab.1⟩
  · exact Or.inr ⟨ha,by simpa [ha] using hab.2⟩

def AddUnit (a : R) : Prop := ∃ b, a+b=0

theorem addUnit_zero : AddUnit (0:R) := ⟨0,by simp⟩

theorem addUnit_add {a b : R} (ha : AddUnit a) (hb : AddUnit b) : AddUnit (a+b) := by
  obtain ⟨a',ha⟩ := ha
  obtain ⟨b',hb⟩ := hb
  refine ⟨a'+b',?_⟩
  calc
    a+b+(a'+b') = (a+a')+(b+b') := by ring
    _ = 0 := by rw [ha,hb,add_zero]

theorem addUnit_mul {a b : R} (ha : AddUnit a) : AddUnit (a*b) := by
  obtain ⟨a',ha⟩ := ha
  exact ⟨a'*b,by rw [←add_mul,ha,zero_mul]⟩

theorem addUnit_of_double_zero {a : R} (h : a+a=0) : AddUnit a := ⟨a,h⟩

theorem addUnit_sum {I : Type*} (s : Finset I) (v : I→R)
    (h : ∀ i∈s, AddUnit (v i)) : AddUnit (∑ i∈s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (addUnit_zero (R:=R))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addUnit_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem addUnit_of_zero_sum {I : Type*} (s : Finset I) (v : I→R)
    (hz : ∑ i∈s, v i = 0) {i : I} (hi : i∈s) : AddUnit (v i) := by
  classical
  refine ⟨∑ j∈s.erase i, v j,?_⟩
  rw [add_comm,Finset.sum_erase_add _ _ hi,hz]

theorem zero_cover_addUnit {I K : Type*} [Fintype I] (v:I→R)
    (bad : K → Finset I) (hz : ∀ k, ∑ i∈bad k, v i = 0)
    (hcover : ∀ i, v i=0 ∨ ∃ k, i∈bad k) :
    AddUnit (∑ i, v i) := by
  apply addUnit_sum
  intro i hi
  rcases hcover i with he | ⟨k,hk⟩
  · simpa [he] using (addUnit_zero (R:=R))
  · exact addUnit_of_zero_sum (bad k) v (hz k) hk

theorem supported_joint_witness {I K : Type*} [Fintype I] (v:I→R)
    (bad : K → Finset I) (hz : ∀ k, ∑ i∈bad k, v i = 0)
    (hn : ¬ AddUnit (∑ i, v i)) :
    ∃ i, v i≠0 ∧ ∀ k, i∉bad k := by
  classical
  by_contra h
  push_neg at h
  apply hn
  apply zero_cover_addUnit v bad hz
  intro i
  by_cases hi : v i=0
  · exact Or.inl hi
  · exact Or.inr (h i hi)

def ZeroSumFree : Prop := ∀ a b : R, a+b=0 → a=0 ∧ b=0

theorem zerosumfree_term {I : Type*} (h : ZeroSumFree (R:=R)) (s : Finset I)
    (v : I→R) (hz : ∑ i∈s,v i=0) {i : I} (hi : i∈s) : v i=0 := by
  classical
  have hs := Finset.sum_erase_add s v hi
  rw [hz] at hs
  exact (h _ _ hs).2

theorem central_double_zero_of_binary {a b c : R}
    (ha : OrthComp a (b+c)) (hb : OrthComp b (a+c))
    (hc : OrthComp (a+b) c) :
    CentralPart (a*b) ∧ a*b+a*b=0 := by
  have haa := orthComp_idem ha
  have hbb := orthComp_idem hb
  have h1 : a*b+(a*b)*c=0 := by
    calc
      a*b+(a*b)*c = b*(a*(b+c)) := by
        calc
          a*b+a*b*c = a*(b*b)+a*b*c := by rw [hbb]
          _ = b*(a*(b+c)) := by ring
      _ = 0 := by rw [ha.2,mul_zero]
  have h2 : (a*b)*c+(a*b)*c=0 := by
    calc
      (a*b)*c+(a*b)*c = (a*a)*b*c+a*(b*b)*c := by rw [haa,hbb]
      _ = (a*b)*((a+b)*c) := by ring
      _ = 0 := by rw [hc.2,mul_zero]
  refine ⟨centralPart_mul ⟨_,ha⟩ ⟨_,hb⟩,?_⟩
  calc
    a*b+a*b = a*b+a*b+((a*b)*c+(a*b)*c) := by rw [h2,add_zero]
    _ = (a*b+(a*b)*c)+(a*b+(a*b)*c) := by ring
    _ = 0 := by rw [h1,add_zero]

theorem binary_detects_pair (h : ∀ a : R, CentralPart a → a+a=0 → a=0)
    {a b c : R} (ha : OrthComp a (b+c)) (hb : OrthComp b (a+c))
    (hc : OrthComp (a+b) c) : a*b=0 := by
  obtain ⟨hm,hz⟩ := central_double_zero_of_binary ha hb hc
  exact h _ hm hz

theorem charTwo_complement {a b : R} (h : OrthComp a b) (ha : a+a=0) : 1+a=b := by
  calc
    1+a = (a+b)+a := by rw [h.1]
    _ = (a+a)+b := by ring
    _ = b := by rw [ha,zero_add]

theorem charTwo_binary_counterexample {a b : R}
    (h : OrthComp a b) (ha : a+a=0) (hne : a≠0) :
    OrthComp 1 (a+a) ∧ OrthComp a (1+a) ∧ OrthComp a (1+a) ∧ (1:R)*a≠0 := by
  rw [ha,charTwo_complement h ha]
  exact ⟨⟨by simp,by simp⟩,h,h,by simpa using hne⟩

theorem missing_corner_marginals {a b z : R}
    (h : OrthComp a b) (hz : a+z=0) :
    OrthComp 1 (a+z) ∧ OrthComp a (1+z) := by
  have hc : 1+z=b := by
    calc
      1+z = (a+b)+z := by rw [h.1]
      _ = (a+z)+b := by ring
      _ = b := by rw [hz,zero_add]
  rw [hz,hc]
  exact ⟨⟨by simp,by simp⟩,h⟩

end Algebra

section Rows
variable {R : Type*} [CommSemiring R] {I J : Type*} [Fintype I]

def Normalized (p : I→R) : Prop := ∑ i, p i = 1
def CopyNatural (p : I→R) : Prop :=
  (∀ i, p i*p i=p i) ∧ ∀ i j, i≠j → p i*p j=0

theorem copy_of_orthogonal (p : I→R) (hn : Normalized p)
    (ho : ∀ i j, i≠j → p i*p j=0) : CopyNatural p := by
  classical
  refine ⟨fun i => ?_,ho⟩
  calc
    p i*p i = ∑ j, p i*p j := by
      symm
      apply Finset.sum_eq_single i
      · intro j hj hne
        exact ho i j hne.symm
      · simp
    _ = p i := by rw [←Finset.mul_sum,hn,mul_one]

theorem copy_entries_central (p : I→R) (hn : Normalized p) (hc : CopyNatural p)
    (i : I) : CentralPart (p i) := by
  classical
  refine ⟨∑ j∈Finset.univ.erase i,p j,?_⟩
  constructor
  · rw [add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact hn
  · rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j hj
    exact hc.2 i j (Finset.ne_of_mem_erase hj).symm

theorem trivial_center_copy_pure [Nontrivial R] (p : I→R) (hn : Normalized p)
    (hc : CopyNatural p) (h : ∀ a : R, CentralPart a → a=0 ∨ a=1) :
    ∃ i, p i=1 ∧ ∀ j, j≠i → p j=0 := by
  classical
  have ex : ∃ i, p i≠0 := by
    by_contra he
    push_neg at he
    have hz : ∑ i,p i=0 := Finset.sum_eq_zero (fun i hi => he i)
    exact zero_ne_one (hz.symm.trans hn)
  obtain ⟨i,hi⟩ := ex
  have h1 : p i=1 := (h _ (copy_entries_central p hn hc i)).resolve_left hi
  refine ⟨i,h1,?_⟩
  intro j hji
  simpa [h1] using hc.2 j i hji

theorem paired_binary_test_copy (p : I→R) (hn : Normalized p)
    (h : ∀ a : R, CentralPart a → a+a=0 → a=0)
    (ht : ∀ i j, i≠j → ∃ r,
      OrthComp (p i) (p j+r) ∧ OrthComp (p j) (p i+r) ∧ OrthComp (p i+p j) r) :
    CopyNatural p := by
  apply copy_of_orthogonal p hn
  intro i j hij
  obtain ⟨r,ha,hb,hc⟩ := ht i j hij
  exact binary_detects_pair h ha hb hc

theorem ternary_test_copy (p : I→R) (hn : Normalized p)
    (ht : ∀ i j, i≠j → p i*p j=0) : CopyNatural p :=
  copy_of_orthogonal p hn ht

variable [Fintype J]

def RowMarginal (t : I→J→R) (i : I) : R := ∑ j,t i j
def ColMarginal (t : I→J→R) (j : J) : R := ∑ i,t i j

omit [Fintype I] in
theorem copy_marginal_annihilates (hz : ZeroSumFree (R:=R))
    (t : I→J→R) (p:I→R) (hr : ∀ i, RowMarginal t i=p i)
    (hc : CopyNatural p) {i k : I} (hik : i≠k) (j:J) :
    p i*t k j=0 := by
  have he : ∑ j', p i*t k j'=0 := by
    rw [←Finset.mul_sum,←RowMarginal,hr,hc.2 i k hik]
  exact zerosumfree_term hz Finset.univ (fun j' => p i*t k j') he (Finset.mem_univ j)

theorem copy_marginal_acts_identity (hz : ZeroSumFree (R:=R))
    (t : I→J→R) (p:I→R) (hr : ∀ i, RowMarginal t i=p i)
    (hn : Normalized p) (hc : CopyNatural p) (i:I) (j:J) :
    p i*t i j=t i j := by
  classical
  calc
    p i*t i j = ∑ k, p k*t i j := by
      symm
      apply Finset.sum_eq_single i
      · intro k hk hki
        exact copy_marginal_annihilates hz t p hr hc hki j
      · simp
    _ = t i j := by rw [←Finset.sum_mul,hn,one_mul]

theorem deterministic_marginal_unique (hz : ZeroSumFree (R:=R))
    (t : I→J→R) (p:I→R) (hr : ∀ i, RowMarginal t i=p i)
    (hn : Normalized p) (hc : CopyNatural p) (i:I) (j:J) :
    t i j=p i*ColMarginal t j := by
  classical
  symm
  calc
    p i*ColMarginal t j = ∑ k, p i*t k j := by rw [ColMarginal,Finset.mul_sum]
    _ = p i*t i j := by
      apply Finset.sum_eq_single i
      · intro k hk hki
        exact copy_marginal_annihilates hz t p hr hc hki.symm j
      · simp
    _ = t i j := copy_marginal_acts_identity hz t p hr hn hc i j

def diagCoupling (p:I→R) [DecidableEq I] (i j:I) : R :=
  if i=j then p i else 0

def prodCoupling (p : I→R) (q:J→R) (i:I) (j:J) : R := p i*q j

theorem diag_left [DecidableEq I] (p:I→R) (i:I) :
    RowMarginal (diagCoupling p) i=p i := by
  unfold RowMarginal diagCoupling
  calc
    (∑ j, if i=j then p i else 0) = (if i=i then p i else 0) := by
      apply Finset.sum_eq_single i
      · intro j hj hn
        simp [hn.symm]
      · simp
    _ = p i := by simp
theorem diag_right [DecidableEq I] (p:I→R) (j:I) :
    ColMarginal (diagCoupling p) j=p j := by
  unfold ColMarginal diagCoupling
  calc
    (∑ i, if i=j then p i else 0) = (if j=j then p j else 0) := by
      apply Finset.sum_eq_single j
      · intro i hi hn
        simp [hn]
      · simp
    _ = p j := by simp
omit [Fintype I] in
theorem product_left (p:I→R) (q:J→R) (hn:Normalized q) (i:I) :
    RowMarginal (prodCoupling p q) i=p i := by
  change (∑ j,p i*q j)=p i
  rw [←Finset.mul_sum,show (∑ j,q j)=1 from hn,mul_one]
omit [Fintype J] in
theorem product_right (p:I→R) (q:J→R) (hn:Normalized p) (j:J) :
    ColMarginal (prodCoupling p q) j=q j := by
  change (∑ i,p i*q j)=q j
  rw [←Finset.sum_mul,show (∑ i,p i)=1 from hn,one_mul]

omit [Fintype I] in
theorem copy_iff_diagonal_product [DecidableEq I] (p:I→R) :
    CopyNatural p ↔ diagCoupling p=prodCoupling p p := by
  constructor
  · intro h
    funext i j
    by_cases he : i=j
    · subst j
      simp [diagCoupling,prodCoupling,h.1 i]
    · simp [diagCoupling,prodCoupling,he,h.2 i j he]
  · intro h
    constructor
    · intro i
      have hi := congrFun (congrFun h i) i
      simpa [diagCoupling,prodCoupling,eq_comm] using hi
    · intro i j hn
      have hi := congrFun (congrFun h i) j
      simpa [diagCoupling,prodCoupling,hn,eq_comm] using hi

theorem self_coupling_unique_iff [DecidableEq I] (hz:ZeroSumFree (R:=R))
    (p:I→R) (hn:Normalized p) :
    CopyNatural p ↔ ∀ t:I→I→R,
      (∀ i, RowMarginal t i=p i) → (∀ j, ColMarginal t j=p j) → t=prodCoupling p p := by
  constructor
  · intro h t hr hcol
    funext i j
    rw [deterministic_marginal_unique hz t p hr hn h, hcol, prodCoupling]
  · intro h
    apply (copy_iff_diagonal_product p).mpr
    exact h (diagCoupling p) (diag_left p) (diag_right p)

end Rows

section Cancel
variable {R : Type*} [CommSemiring R]
def cancelTable (a b:R) : Bool→Bool→R
  | false,false => 1
  | false,true => 0
  | true,false => a
  | true,true => b
def pureFalse : Bool→R := fun b => if b=false then 1 else 0

theorem cancelTable_rows {a b:R} (h:a+b=0) (i:Bool) :
    RowMarginal (cancelTable a b) i=pureFalse i := by
  cases i
  · simp [RowMarginal,cancelTable,pureFalse]
  · simpa [RowMarginal,cancelTable,pureFalse,add_comm] using h
theorem pureFalse_normalized : Normalized (pureFalse (R:=R)) := by
  simp [Normalized,pureFalse]
theorem pureFalse_copy : CopyNatural (pureFalse (R:=R)) := by
  constructor
  · intro i
    cases i <;> simp [pureFalse]
  · intro i j h
    cases i <;> cases j <;> simp_all [pureFalse]

theorem cancelTable_not_product {a b:R} (hne:a≠0) :
    cancelTable a b ≠ prodCoupling pureFalse (ColMarginal (cancelTable a b)) := by
  intro he
  have h := congrFun (congrFun he true) false
  exact hne (by simpa [cancelTable,prodCoupling,pureFalse] using h)

end Cancel


section Probes
variable {R : Type*} [CommSemiring R] {I J : Type*} [Fintype I] [DecidableEq I]

def AllBinaryTests (p:I→R) : Prop :=
  ∀ s : Finset I, OrthComp (∑ i∈s,p i) (∑ i∈Finset.univ\s,p i)

theorem allBinary_pair_groups (p:I→R) (h:AllBinaryTests p) (i j:I) (hne:i≠j) :
    ∃ r, OrthComp (p i) (p j+r) ∧ OrthComp (p j) (p i+r) ∧ OrthComp (p i+p j) r := by
  let r : R := ∑ k∈(Finset.univ.erase i).erase j,p k
  have hsi : (Finset.univ \ {i} : Finset I) = Finset.univ.erase i := by
    ext k
    simp
  have hsj : (Finset.univ \ {j} : Finset I) = Finset.univ.erase j := by
    ext k
    simp
  have hsij : (Finset.univ \ {i,j} : Finset I) = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  have hsji : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  have hi : (∑ k∈Finset.univ\{i},p k) = p j+r := by
    rw [hsi]
    have hh := Finset.sum_erase_add (Finset.univ.erase i) p (by simp [hne.symm] : j∈Finset.univ.erase i)
    exact hh.symm.trans (add_comm _ _)
  have hj : (∑ k∈Finset.univ\{j},p k) = p i+r := by
    rw [hsj]
    have hh := Finset.sum_erase_add (Finset.univ.erase j) p (by simp [hne] : i∈Finset.univ.erase j)
    rw [hsji] at hh
    exact hh.symm.trans (add_comm _ _)
  have hab := h {i,j}
  rw [Finset.sum_pair hne,hsij] at hab
  have ha := h {i}
  rw [Finset.sum_singleton,hi] at ha
  have hb := h {j}
  rw [Finset.sum_singleton,hj] at hb
  exact ⟨r,ha,hb,hab⟩

theorem binary_overlap_central_double (p:I→R) (h:AllBinaryTests p) {i j:I} (hne:i≠j) :
    CentralPart (p i*p j) ∧ p i*p j+p i*p j=0 := by
  obtain ⟨r,ha,hb,hc⟩ := allBinary_pair_groups p h i j hne
  exact central_double_zero_of_binary ha hb hc

theorem allBinary_detects_copy (p:I→R) (hn:Normalized p) (h:AllBinaryTests p)
    (h2:∀ a:R, CentralPart a → a+a=0 → a=0) : CopyNatural p := by
  apply copy_of_orthogonal p hn
  intro i j hne
  obtain ⟨hm,hz⟩ := binary_overlap_central_double p h hne
  exact h2 _ hm hz

theorem copy_allBinary (p:I→R) (hn:Normalized p) (hc:CopyNatural p) : AllBinaryTests p := by
  intro s
  constructor
  · rw [add_comm,Finset.sum_sdiff (Finset.subset_univ s)]
    exact hn
  · rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j hj
    apply hc.2 i j
    intro he
    subst j
    exact (Finset.mem_sdiff.mp hj).2 hi

def tripleCounter (a:R) : Fin 3→R := fun i => if i=0 then 1 else a

theorem tripleCounter_normalized {a:R} (ha:a+a=0) :
    Normalized (tripleCounter a) := by
  unfold Normalized tripleCounter
  rw [Fin.sum_univ_three]
  simp [add_assoc,ha]

theorem tripleCounter_not_copy {a:R} (ha:a≠0) :
    ¬ CopyNatural (tripleCounter a) := by
  intro h
  have he := h.2 (0:Fin 3) (1:Fin 3) (by decide)
  apply ha
  simpa [tripleCounter] using he

theorem tripleCounter_binary {a b:R} (h:OrthComp a b) (ha:a+a=0) :
    AllBinaryTests (tripleCounter a) := by
  have hc : 1+a=b := charTwo_complement h ha
  intro s
  by_cases h0 : (0:Fin 3)∈s <;> by_cases h1 : (1:Fin 3)∈s <;> by_cases h2 : (2:Fin 3)∈s
  · have hs : s=Finset.univ := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    simp [OrthComp,tripleCounter,Fin.sum_univ_three,add_assoc,ha]
  · have hs : s={0,1} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{0,1}:Finset (Fin 3))={2} := by ext i; fin_cases i <;> decide
    rw [hs']
    simpa [tripleCounter,hc] using orthComp_symm h
  · have hs : s={0,2} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{0,2}:Finset (Fin 3))={1} := by ext i; fin_cases i <;> decide
    rw [hs']
    simpa [tripleCounter,hc] using orthComp_symm h
  · have hs : s={0} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{0}:Finset (Fin 3))={1,2} := by ext i; fin_cases i <;> decide
    rw [hs']
    simp [OrthComp,tripleCounter,ha]
  · have hs : s={1,2} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{1,2}:Finset (Fin 3))={0} := by ext i; fin_cases i <;> decide
    rw [hs']
    simp [OrthComp,tripleCounter,ha]
  · have hs : s={1} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{1}:Finset (Fin 3))={0,2} := by ext i; fin_cases i <;> decide
    rw [hs']
    simpa [tripleCounter,hc] using h
  · have hs : s={2} := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    have hs' : (Finset.univ\{2}:Finset (Fin 3))={0,1} := by ext i; fin_cases i <;> decide
    rw [hs']
    simpa [tripleCounter,hc] using h
  · have hs : s=∅ := by ext i; fin_cases i <;> simp [h0,h1,h2]
    subst s
    simp [OrthComp,tripleCounter,Fin.sum_univ_three,add_assoc,ha]

def pushRow [DecidableEq J] (g:I→J) (p:I→R) (z:J) : R :=
  ∑ i, if g i=z then p i else 0

omit [DecidableEq I] in
theorem separated_zero_product [DecidableEq J] (hz:ZeroSumFree (R:=R))
    (g:I→J) (p:I→R) (h:CopyNatural (pushRow g p)) (i j:I) (hne:g i≠g j) :
    p i*p j=0 := by
  have he := h.2 (g i) (g j) hne
  unfold pushRow at he
  rw [Finset.sum_mul] at he
  have h1 := zerosumfree_term hz Finset.univ _ he (Finset.mem_univ i)
  rw [Finset.mul_sum] at h1
  have h2 := zerosumfree_term hz Finset.univ _ h1 (Finset.mem_univ j)
  simpa using h2

omit [DecidableEq I] in
theorem separating_probes_detect_copy {K : Type*} [DecidableEq J]
    (hz:ZeroSumFree (R:=R)) (p:I→R) (hn:Normalized p)
    (g:K→I→J) (hc:∀ k, CopyNatural (pushRow (g k) p))
    (hs:∀ i j, i≠j → ∃ k, g k i≠g k j) : CopyNatural p := by
  apply copy_of_orthogonal p hn
  intro i j hne
  obtain ⟨k,hk⟩ := hs i j hne
  exact separated_zero_product hz (g k) p (hc k) i j hk

def ternaryRead (i j:I) (k:I) : Fin 3 :=
  if k=i then 0 else if k=j then 1 else 2

theorem ternary_first (p:I→R) (i j:I) : pushRow (ternaryRead i j) p 0=p i := by
  unfold pushRow
  have h : ∀ k : I, (ternaryRead i j k = 0) ↔ k=i := by
    intro k
    unfold ternaryRead
    split <;> simp_all
    split <;> simp_all
  simp only [h]
  simp

theorem ternary_second (p:I→R) (i j:I) (hne:i≠j) :
    pushRow (ternaryRead i j) p 1=p j := by
  unfold pushRow
  have h : ∀ k : I, (ternaryRead i j k = 1) ↔ k=j := by
    intro k
    unfold ternaryRead
    split
    · simp_all
    · split <;> simp_all
  simp only [h]
  simp

theorem allTernary_detect_copy (p:I→R) (hn:Normalized p)
    (hc:∀ g:I→Fin 3, CopyNatural (pushRow g p)) : CopyNatural p := by
  apply copy_of_orthogonal p hn
  intro i j hne
  have h := (hc (ternaryRead i j)).2 0 1 (by decide)
  simpa [ternary_first,ternary_second p i j hne] using h

end Probes

section Boundary
variable {R : Type*} [CommSemiring R]

theorem binary_three_universal_iff :
    (∀ p : Fin 3→R, Normalized p → AllBinaryTests p → CopyNatural p) ↔
      (∀ a:R, CentralPart a → a+a=0 → a=0) := by
  constructor
  · intro h a hc ha
    by_contra hne
    obtain ⟨b,hb⟩ := hc
    exact tripleCounter_not_copy hne
      (h (tripleCounter a) (tripleCounter_normalized ha) (tripleCounter_binary hb ha))
  · intro h p hn hb
    exact allBinary_detects_copy p hn hb h

theorem dmi_universal_iff :
    (∀ (t:Bool→Bool→R) (p:Bool→R), Normalized p → CopyNatural p →
       (∀ i,RowMarginal t i=p i) → t=prodCoupling p (ColMarginal t)) ↔
    ZeroSumFree (R:=R) := by
  constructor
  · intro h a b hab
    constructor
    · by_contra hn
      exact cancelTable_not_product hn
        (h (cancelTable a b) pureFalse pureFalse_normalized pureFalse_copy (cancelTable_rows hab))
    · by_contra hn
      exact cancelTable_not_product hn
        (h (cancelTable b a) pureFalse pureFalse_normalized pureFalse_copy
          (cancelTable_rows (by simpa [add_comm] using hab)))
  · intro h t p hn hc hr
    funext i j
    exact deterministic_marginal_unique h t p hr hn hc i j
end Boundary

section JointPatterns
variable {R : Type*} [CommSemiring R] {I J K : Type*} [Fintype I] [DecidableEq J]

theorem pattern_supported (p:I→R) (hp:Normalized p) (e:R) (he:¬ AddUnit e)
    (g:K→I→J) (z:K→J)
    (hzero:∀ k j, j≠z k → e*pushRow (g k) p j=0) :
    ∃ i, e*p i≠0 ∧ ∀ k, g k i=z k := by
  classical
  let bad : (Σ k:K,{j:J // j≠z k}) → Finset I :=
    fun a => Finset.univ.filter (fun i => g a.1 i=a.2.val)
  have hz : ∀ a, ∑ i∈bad a,e*p i=0 := by
    intro a
    change (∑ i∈Finset.univ.filter (fun i => g a.1 i=a.2.val),e*p i)=0
    rw [←Finset.mul_sum,Finset.sum_filter]
    exact hzero a.1 a.2.val a.2.property
  have hn : ¬ AddUnit (∑ i,e*p i) := by
    rw [←Finset.mul_sum,show (∑ i,p i)=1 from hp,mul_one]
    exact he
  obtain ⟨i,hi,avoid⟩ := supported_joint_witness (fun i=>e*p i) bad hz hn
  refine ⟨i,hi,?_⟩
  intro k
  by_contra hbad
  have hmem : i∈bad ⟨k,⟨g k i,hbad⟩⟩ := by simp [bad]
  exact avoid _ hmem

theorem pushRow_normalized [Fintype J] (p:I→R) (hp:Normalized p) (g:I→J) :
    Normalized (pushRow g p) := by
  unfold Normalized pushRow
  rw [Finset.sum_comm]
  have he : ∀ i:I, (∑ j:J, if g i=j then p i else 0)=p i := by
    intro i
    calc
      (∑ j:J, if g i=j then p i else 0) = (if g i=g i then p i else 0) := by
        apply Finset.sum_eq_single (g i)
        · intro j hj hne
          simp [hne.symm]
        · simp
      _ = p i := by simp
  simpa only [he] using hp

theorem centralPart_prod {L : Type*} (s : Finset L) (v:L→R)
    (h:∀ l∈s, CentralPart (v l)) : CentralPart (∏ l∈s,v l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨0,by constructor <;> simp⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact centralPart_mul (h a (Finset.mem_insert_self _ _))
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem joint_pattern_supported [Fintype J] [Fintype K] [DecidableEq K]
    (p:I→R) (hp:Normalized p) (g:K→I→J) (z:K→J)
    (hc:∀ k, CopyNatural (pushRow (g k) p))
    (hNoRing:∀ e:R, CentralPart e → AddUnit e → e=0)
    (hne:(∏ k, pushRow (g k) p (z k))≠0) :
    ∃ i, (∏ k,pushRow (g k) p (z k))*p i≠0 ∧ ∀ k,g k i=z k := by
  let e:R := ∏ k,pushRow (g k) p (z k)
  have hcentral : CentralPart e := by
    apply centralPart_prod
    intro k hk
    exact copy_entries_central _ (pushRow_normalized p hp (g k)) (hc k) (z k)
  have hn : ¬ AddUnit e := fun h => hne (hNoRing e hcentral h)
  apply pattern_supported p hp e hn g z
  intro k j hkj
  have he : e=(∏ l∈Finset.univ.erase k,pushRow (g l) p (z l))*pushRow (g k) p (z k) := by
    symm
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  rw [he,mul_assoc,(hc k).2 _ _ hkj.symm,mul_zero]
end JointPatterns

section Spans
variable {W X Y : Type*} (p:W→X) (q:W→Y)
def FibSquare := {w:W×W // p w.1=p w.2}
def canonicalDiag (w:W) : FibSquare p := ⟨(w,w),rfl⟩

theorem canonicalDiag_surjective_iff :
    Function.Surjective (canonicalDiag p) ↔ Function.Injective p := by
  constructor
  · intro h a b hab
    obtain ⟨w,hw⟩ := h ⟨⟨a,b⟩,hab⟩
    have he := congrArg Subtype.val hw
    exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)
  · intro h s
    rcases s with ⟨⟨a,b⟩,hab⟩
    have he : a=b := h hab
    subst b
    exact ⟨a,rfl⟩

theorem canonicalDiag_injective : Function.Injective (canonicalDiag p) := by
  intro a b h
  exact congrArg (fun s:FibSquare p=>s.val.1) h

theorem canonicalDiag_bijective_iff :
    Function.Bijective (canonicalDiag p) ↔ Function.Injective p :=
  ⟨fun h=>(canonicalDiag_surjective_iff p).mp h.2,
    fun h=>⟨canonicalDiag_injective p,(canonicalDiag_surjective_iff p).mpr h⟩⟩

def CopyAfter (x:X) (y z:Y) : Prop := ∃ w:W,p w=x ∧ q w=y ∧ q w=z
def CopyBefore (x:X) (y z:Y) : Prop :=
  ∃ a b:W,p a=x ∧ p b=x ∧ q a=y ∧ q b=z

theorem relational_copy_iff :
    (∀ x y z, CopyAfter p q x y z ↔ CopyBefore p q x y z) ↔
      ∀ a b, p a=p b → q a=q b := by
  constructor
  · intro h a b hp
    obtain ⟨w,_,hw1,hw2⟩ := (h (p a) (q a) (q b)).mpr ⟨a,b,rfl,hp.symm,rfl,rfl⟩
    exact hw1.symm.trans hw2
  · intro h x y z
    constructor
    · rintro ⟨w,hw,hy,hz⟩
      exact ⟨w,w,hw,hw,hy,hz⟩
    · rintro ⟨a,b,ha,hb,hy,hz⟩
      exact ⟨a,ha,hy,(h a b (ha.trans hb.symm)).trans hz⟩

theorem proof_copy_implies_relational (h:Function.Injective p) :
    ∀ x y z, CopyAfter p q x y z ↔ CopyBefore p q x y z :=
  (relational_copy_iff p q).mpr (fun _ _ hp=>congrArg q (h hp))

theorem constant_rel_copy_not_proof :
    (∀ x y z, CopyAfter (fun _:Bool=>()) (fun _:Bool=>()) x y z ↔
      CopyBefore (fun _:Bool=>()) (fun _:Bool=>()) x y z) ∧
       ¬ Function.Surjective (canonicalDiag (fun _:Bool=>())) := by
  constructor
  · exact (relational_copy_iff _ _).mpr (fun _ _ _=>rfl)
  · intro h
    have hi := (canonicalDiag_surjective_iff _).mp h
    have he : false = true := hi (by rfl)
    exact Bool.false_ne_true he
end Spans
end CopyGrade
