namespace Residual

variable {H K O M N : Type}

/-- The holder of a complete history relation can export exactly the
conflict edges between already retained codes, without exporting the
histories. A self-loop means the codes are already insufficient. -/
def CodeEdge (req : H → K → Option O) (code : H → M) (x y : M) : Prop :=
  ∃ a b, code a = x ∧ code b = y ∧ Conflict req a b

theorem compaction_on_code_edges (req : H → K → Option O) (code : H → M) (f : M → N) :
    ArchiveOK req (f ∘ code) ↔ ∀ x y, CodeEdge req code x y → f x ≠ f y := by
  rw [archive_iff_no_conflict]
  constructor
  · intro h x y ⟨a,b,ha,hb,w⟩
    simpa [Function.comp_apply,ha,hb] using h a b w
  · intro h a b w
    exact h (code a) (code b) ⟨a,b,rfl,rfl,w⟩

theorem recoding_pushes_edges (req : H → K → Option O) (code : H → M) (f : M → N)
    (u v : N) :
    CodeEdge req (f ∘ code) u v ↔
      ∃ x y, f x = u ∧ f y = v ∧ CodeEdge req code x y := by
  constructor
  · rintro ⟨a,b,ha,hb,w⟩
    exact ⟨code a,code b,ha,hb,a,b,rfl,rfl,w⟩
  · rintro ⟨x,y,hx,hy,a,b,ha,hb,w⟩
    exact ⟨a,b,by simpa [Function.comp_apply,ha] using hx,
               by simpa [Function.comp_apply,hb] using hy,w⟩

theorem separate_valid_edits_interfere_iff (old new : H → K → Option O)
    (code : H → M) (f : M → N)
    (amendAlone : ArchiveOK new code) (compactAlone : ArchiveOK old (f ∘ code)) :
    (¬ ArchiveOK new (f ∘ code)) ↔
      ∃ a b, NewConflict old new a b ∧ code a ≠ code b ∧ f (code a) = f (code b) := by
  classical
  rw [delta_guard old new _ compactAlone]
  push Not
  constructor
  · rintro ⟨a,b,h,c⟩
    exact ⟨a,b,h,(archive_iff_no_conflict _ _).mp amendAlone a b h.1,c⟩
  · rintro ⟨a,b,h,_,c⟩
    exact ⟨a,b,h,c⟩

end Residual

namespace Residual

variable {H K O M : Type}

theorem edge_symm (req : H → K → Option O) (code : H → M) {x y : M}
    (w : CodeEdge req code x y) : CodeEdge req code y x := by
  rcases w with ⟨a,b,ha,hb,k,u,v,hu,hv,ne⟩
  exact ⟨b,a,hb,ha,k,v,u,hv,hu,Ne.symm ne⟩

theorem edge_no_loop (req : H → K → Option O) (code : H → M)
    (old : ArchiveOK req code) (x : M) : ¬ CodeEdge req code x x := by
  rintro ⟨a,b,ha,hb,w⟩
  exact ((archive_iff_no_conflict _ _).mp old a b w) (ha.trans hb.symm)

def mergePair [DecidableEq M] (x y z : M) : M := if z = y then x else z

theorem observe_edge [DecidableEq M] (req : H → K → Option O) (code : H → M)
    (old : ArchiveOK req code) (x y : M) (d : x ≠ y) :
    ArchiveOK req (mergePair x y ∘ code) ↔ ¬ CodeEdge req code x y := by
  rw [compaction_on_code_edges]
  constructor
  · intro h edge
    exact h x y edge (by simp [mergePair,d])
  · intro miss u v edge
    have uv : u ≠ v := by
      rintro rfl
      exact edge_no_loop req code old u edge
    intro same
    by_cases hu : u = y <;> by_cases hv : v = y
    · exact uv (hu.trans hv.symm)
    · have h : x = v := by simpa [mergePair,hu,hv] using same
      subst u
      subst v
      exact miss (edge_symm req code edge)
    · have h : u = x := by simpa [mergePair,hu,hv] using same
      subst v
      subst u
      exact miss edge
    · exact uv (by simpa [mergePair,hu,hv] using same)

theorem observable_graph_minimal [DecidableEq M]
    (left right : H → K → Option O) (code : H → M)
    (validL : ArchiveOK left code) (validR : ArchiveOK right code) :
    (∀ f : M → M, ArchiveOK left (f ∘ code) ↔ ArchiveOK right (f ∘ code)) ↔
    (∀ x y, CodeEdge left code x y ↔ CodeEdge right code x y) := by
  classical
  constructor
  · intro observable x y
    by_cases eq : x = y
    · subst y
      simp [edge_no_loop left code validL x,edge_no_loop right code validR x]
    · have h := observable (mergePair x y)
      rw [observe_edge left code validL x y eq, observe_edge right code validR x y eq] at h
      exact not_iff_not.mp h
  · intro e f
    simp only [compaction_on_code_edges]
    constructor
    · intro h x y w
      exact h x y ((e x y).mpr w)
    · intro h x y w
      exact h x y ((e x y).mp w)

end Residual

namespace Residual
variable {H M K O : Type}

def Profile (provides : H → K → O → Prop) (code : H → M)
    (c : M) (k : K) (a : O) : Prop :=
  ∃ h, code h = c ∧ provides h k a

def Cross (P Q : M → K → O → Prop) (c d : M) : Prop :=
  ∃ k a b, P c k a ∧ Q d k b ∧ a ≠ b

def joinProfile (P Q : M → K → O → Prop) (c : M) (k : K) (a : O) : Prop :=
  P c k a ∨ Q c k a

theorem projects_union (P Q : H → K → O → Prop) (code : H → M)
    (c : M) (k : K) (a : O) :
    Profile (joinProfile P Q) code c k a ↔ joinProfile (Profile P code) (Profile Q code) c k a := by
  constructor
  · rintro ⟨h,hc,side⟩
    rcases side with l | r
    · exact Or.inl ⟨h,hc,l⟩
    · exact Or.inr ⟨h,hc,r⟩
  · rintro (⟨h,hc,l⟩ | ⟨h,hc,r⟩)
    · exact ⟨h,hc,Or.inl l⟩
    · exact ⟨h,hc,Or.inr r⟩

theorem compose_edges (P Q : M → K → O → Prop) (c d : M) :
    Cross (joinProfile P Q) (joinProfile P Q) c d ↔
      (Cross P P c d ∨ Cross P Q c d) ∨ (Cross Q P c d ∨ Cross Q Q c d) := by
  constructor
  · rintro ⟨k,a,b,l,r,ne⟩
    rcases l with u | u <;> rcases r with v | v
    · exact Or.inl (Or.inl ⟨k,a,b,u,v,ne⟩)
    · exact Or.inl (Or.inr ⟨k,a,b,u,v,ne⟩)
    · exact Or.inr (Or.inl ⟨k,a,b,u,v,ne⟩)
    · exact Or.inr (Or.inr ⟨k,a,b,u,v,ne⟩)
  · rintro ((⟨k,a,b,l,r,ne⟩ | ⟨k,a,b,l,r,ne⟩) | (⟨k,a,b,l,r,ne⟩ | ⟨k,a,b,l,r,ne⟩))
    · exact ⟨k,a,b,Or.inl l,Or.inl r,ne⟩
    · exact ⟨k,a,b,Or.inl l,Or.inr r,ne⟩
    · exact ⟨k,a,b,Or.inr l,Or.inl r,ne⟩
    · exact ⟨k,a,b,Or.inr l,Or.inr r,ne⟩

theorem exact_code_edge (req : H → K → Option O) (code : H → M) (c d : M) :
    CodeEdge req code c d ↔
      Cross (Profile (fun h k a => req h k = some a) code)
        (Profile (fun h k a => req h k = some a) code) c d := by
  constructor
  · rintro ⟨h,j,hc,jd,k,a,b,ha,hb,ne⟩
    exact ⟨k,a,b,⟨h,hc,ha⟩,⟨j,jd,hb⟩,ne⟩
  · rintro ⟨k,a,b,⟨h,hc,ha⟩,⟨j,jd,hb⟩,ne⟩
    exact ⟨h,j,hc,jd,k,a,b,ha,hb,ne⟩

/-- The profile is functional when the presently retained archive is valid. -/
def Functional (P : M → K → O → Prop) : Prop :=
  ∀ c k a b, P c k a → P c k b → a = b

theorem functional_if_exact (req : H → K → Option O) (code : H → M)
    (valid : ArchiveOK req code) :
    Functional (Profile (fun h k a => req h k = some a) code) := by
  classical
  intro c k a b ha hb
  by_contra ne
  exact edge_no_loop req code valid c ((exact_code_edge req code c c).mpr ⟨k,a,b,ha,hb,ne⟩)

def probe (P : M → K → O → Prop) (c : M) (k : K) (b : O) : Prop :=
  ∃ a, P c k a ∧ a ≠ b

/-- If admissible single-row tests may ask every alternative answer at
the same typed cut, the cross-check verdicts determine the profile. -/
theorem minimal_profile_for_probes (P Q : M → K → O → Prop)
    (functionalP : Functional P) (functionalQ : Functional Q)
    (alternatives : ∀ a : O, ∃ b, a ≠ b)
    (same : ∀ c k b, probe P c k b ↔ probe Q c k b) :
    ∀ c k a, P c k a ↔ Q c k a := by
  classical
  have transport (L R : M → K → O → Prop) (funR : Functional R)
      (obs : ∀ c k b, probe L c k b ↔ probe R c k b) (c : M) (k : K) (a : O) :
      L c k a → R c k a := by
    intro h
    by_contra n
    by_cases s : ∃ b, R c k b
    · obtain ⟨b,hb⟩ := s
      have ab : a ≠ b := by
        rintro rfl
        exact n hb
      obtain ⟨z,hz,zb⟩ := (obs c k b).mp ⟨a,h,ab⟩
      exact zb (funR c k z b hz hb)
    · obtain ⟨b,ab⟩ := alternatives a
      obtain ⟨z,hz,_⟩ := (obs c k b).mp ⟨a,h,ab⟩
      exact s ⟨z,hz⟩
  intro c k a
  exact ⟨transport P Q functionalQ same c k a,
     transport Q P functionalP (fun c k b => (same c k b).symm) c k a⟩

def constantExample (b : Bool) (_ : Unit) (_ : Unit) (a : Bool) : Prop := a = b

theorem no_internal_example (b : Bool) :
    ¬ Cross (constantExample b) (constantExample b) () () := by
  rintro ⟨_,a,c,ha,hc,ne⟩
  exact ne (ha.trans hc.symm)

theorem distinct_profiles_same_internal_edges :
    Cross (joinProfile (constantExample false) (constantExample true))
          (joinProfile (constantExample false) (constantExample true)) () ()
    ∧ ¬ Cross (joinProfile (constantExample false) (constantExample false))
          (joinProfile (constantExample false) (constantExample false)) () () := by
  constructor
  · exact ⟨(),false,true,Or.inl rfl,Or.inr rfl,by decide⟩
  · rintro ⟨_,a,b,ha,hb,ne⟩
    exact ne ((ha.elim id id).trans (hb.elim id id).symm)

end Residual

namespace Residual

abbrev Cell (M K O : Type) := M × K × O

def projectRows [BEq M] [BEq K] [BEq O]
    (rows : List (Row H K O)) (code : H → M) : List (Cell M K O) :=
  (rows.map fun r => (code r.history, r.input, r.answer)).eraseDups

theorem projectRows_mem [BEq M] [BEq K] [BEq O]
    [LawfulBEq M] [LawfulBEq K] [LawfulBEq O]
    (rows : List (Row H K O)) (code : H → M) (z : Cell M K O) :
    z ∈ projectRows rows code ↔
      ∃ r ∈ rows, (code r.history,r.input,r.answer) = z := by
  simp [projectRows]

def pcClash [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (f : M → N) (x y : Cell M K O) : Bool :=
  decide (x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2 ∧ f x.1 = f y.1)

def scanCells [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (l r : List (Cell M K O)) (f : M → N) : Bool :=
  l.any fun x => r.any (pcClash f x)

theorem projected_scan_exact [BEq M] [BEq K] [BEq O]
    [LawfulBEq M] [LawfulBEq K] [LawfulBEq O]
    [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (left right : List (Row H K O)) (code : H → M) (f : M → N) :
    scanCells (projectRows left code) (projectRows right code) f =
      scans left right (f ∘ code) := by
  apply Bool.eq_iff_iff.mpr
  simp only [scanCells,scans,List.any_eq_true,projectRows_mem]
  constructor
  · rintro ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,check⟩
    exact ⟨a,ha,b,hb,check⟩
  · rintro ⟨a,ha,b,hb,check⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,check⟩

/-- The exported old and added tables must come from one source scope and
current code version. The caller certifies coverage; the gate sees no histories. -/
def recodingGate [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (current expected : Nat) (old added : List (Cell M K O)) (f : M → N) : Verdict :=
  if current != expected then .stale
  else if scanCells old old f then .losesOld
  else if scanCells old added f || scanCells added added f then .newConflict
  else .accept

theorem recoding_gate_exact [BEq M] [BEq K] [BEq O]
    [LawfulBEq M] [LawfulBEq K] [LawfulBEq O] [DecidableEq M]
    [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (current expected : Nat) (hs : List H) (old added : List (Row H K O))
    (code : H → M) (f : M → N) :
    recodingGate current expected (projectRows old code) (projectRows added code) f =
      gate current expected hs old added code (fun _ => ()) (f ∘ code) := by
  have enough : unavailable hs code (fun _ => ()) (f ∘ code) = false := by
    cases z : unavailable hs code (fun _ => ()) (f ∘ code) with
    | false => rfl
    | true =>
      simp only [unavailable,List.any_eq_true,decide_eq_true_eq,Function.comp_apply] at z
      rcases z with ⟨a,ha,b,hb,eq,_,ne⟩
      exact (ne (congrArg f eq)).elim
  simp [recodingGate,gate,enough,projected_scan_exact]

example : recodingGate 0 0 (projectRows baselineRows id) (projectRows amendmentRows id)
    (fun _ => ()) = .newConflict := by decide
example : recodingGate 0 1 (projectRows baselineRows id) (projectRows amendmentRows id)
    id = .stale := by decide

end Residual
