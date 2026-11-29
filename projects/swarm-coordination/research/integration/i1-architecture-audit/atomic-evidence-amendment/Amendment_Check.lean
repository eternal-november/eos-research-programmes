namespace Residual

variable {H K O M N V : Type}

def NewConflict (old new : H → K → Option O) (a b : H) : Prop :=
  Conflict new a b ∧ ¬ Conflict old a b

/-- The old context has already certified the proposed code.  The
combined transaction needs exactly the conflict delta of the amendment. -/
theorem delta_guard (old new : H → K → Option O) (code : H → M)
    (validOld : ArchiveOK old code) :
    ArchiveOK new code ↔ ∀ a b, NewConflict old new a b → code a ≠ code b := by
  rw [archive_iff_no_conflict] at validOld ⊢
  constructor
  · intro h a b d
    exact h a b d.1
  · intro d a b conflict
    by_cases before : Conflict old a b
    · exact validOld a b before
    · exact d a b ⟨conflict,before⟩

theorem coarsening_is_a_separate_check (old new : H → K → Option O)
    (keep : H → M) (drop : M → N)
    (validDrop : ArchiveOK old (drop ∘ keep)) :
    ArchiveOK new (drop ∘ keep) ↔
      ∀ a b, NewConflict old new a b → drop (keep a) ≠ drop (keep b) :=
  delta_guard old new (drop ∘ keep) validDrop

theorem attainable_from_view (req : H → K → Option O) (view : H → V) :
    (∃ encode : V → V, ArchiveOK req (encode ∘ view)) ↔
      ∀ a b, Conflict req a b → view a ≠ view b := by
  constructor
  · rintro ⟨encode,h⟩ a b conflict eq
    exact (archive_iff_no_conflict _ _).mp h a b conflict (congrArg encode eq)
  · intro h
    exact ⟨id,(archive_iff_no_conflict _ _).mpr h⟩

/-- An existing decoder and a newly permitted source view may be retained
together. A pair still conflated by both cannot be repaired at this cut. -/
theorem available_repair_iff (req : H → K → Option O) (keep : H → M) (view : H → V) :
    ArchiveOK req (fun h => (keep h, view h)) ↔
      ∀ a b, Conflict req a b → keep a ≠ keep b ∨ view a ≠ view b := by
  classical
  rw [archive_iff_no_conflict]
  constructor
  · intro h a b conflict
    by_cases q : keep a = keep b
    · right
      intro r
      exact h a b conflict (Prod.ext q r)
    · exact Or.inl q
  · intro h a b conflict eq
    rcases h a b conflict with l | r
    · exact l (congrArg Prod.fst eq)
    · exact r (congrArg Prod.snd eq)

def base (h : Bool) (k : Bool × Int) : Option Bool :=
  if k.1 then none else brakeReq h k

theorem example_drop_alone_valid :
    ArchiveOK base (fun _ => ()) := by
  apply (archive_iff_no_conflict _ _).mpr
  intro a b w same
  rcases w with ⟨⟨ctx,g⟩,u,v,hu,hv,ne⟩
  cases ctx
  · exact ((archive_iff_no_conflict _ _).mp open_order_no_archive a b
      ⟨g,u,v,by simpa [base] using hu,by simpa [base] using hv,ne⟩) same
  · simp [base] at hu

theorem example_amend_alone_valid :
    ArchiveOK brakeReq (fun h => h) := by
  apply (archive_iff_no_conflict _ _).mpr
  rintro a b ⟨k,u,v,hu,hv,ne⟩ rfl
  rw [hu] at hv
  exact ne (Option.some.inj hv)

theorem example_not_joint : ¬ ArchiveOK brakeReq (fun _ => ()) := by
  intro ok
  exact later_restriction_forces_archive _ ok rfl

end Residual

namespace Residual

structure Row (H K O : Type) where
  history : H
  input : K
  answer : O

def clashes [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (code : H → M) (r s : Row H K O) : Bool :=
  decide (r.input = s.input ∧ r.answer ≠ s.answer ∧ code r.history = code s.history)

def scans [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (l r : List (Row H K O)) (code : H → M) : Bool :=
  l.any fun x => r.any (clashes code x)

theorem symmetric_scan [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (l r : List (Row H K O)) (c : H → M) : scans l r c = scans r l c := by
  apply Bool.eq_iff_iff.mpr
  simp only [scans, List.any_eq_true, clashes, decide_eq_true_eq]
  constructor <;> rintro ⟨x,hx,y,hy,hk,ho,hc⟩ <;>
    exact ⟨y,hy,x,hx,hk.symm,Ne.symm ho,hc.symm⟩

theorem scan_add [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (old added : List (Row H K O)) (c : H → M) :
    scans (old ++ added) (old ++ added) c =
      ((scans old old c || scans old added c) || scans added added c) := by
  have expand : scans (old ++ added) (old ++ added) c =
      ((scans old old c || scans old added c) ||
        (scans added old c || scans added added c)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [scans, List.any_eq_true, List.mem_append, Bool.or_eq_true]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rcases hx with a | a <;> rcases hy with b | b
      · exact Or.inl (Or.inl ⟨x,a,y,b,h⟩)
      · exact Or.inl (Or.inr ⟨x,a,y,b,h⟩)
      · exact Or.inr (Or.inl ⟨x,a,y,b,h⟩)
      · exact Or.inr (Or.inr ⟨x,a,y,b,h⟩)
    · rintro ((⟨x,hx,y,hy,h⟩ | ⟨x,hx,y,hy,h⟩) | (⟨x,hx,y,hy,h⟩ | ⟨x,hx,y,hy,h⟩))
      · exact ⟨x,Or.inl hx,y,Or.inl hy,h⟩
      · exact ⟨x,Or.inl hx,y,Or.inr hy,h⟩
      · exact ⟨x,Or.inr hx,y,Or.inl hy,h⟩
      · exact ⟨x,Or.inr hx,y,Or.inr hy,h⟩
  rw [expand,symmetric_scan added old]
  cases scans old old c <;> cases scans old added c <;> cases scans added added c <;> rfl

theorem validate_delta [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (old added : List (Row H K O)) (c : H → M) (validOld : scans old old c = false) :
    scans (old ++ added) (old ++ added) c =
      (scans old added c || scans added added c) := by
  simp [scan_add,validOld]

def unavailable [DecidableEq M] [DecidableEq V] [DecidableEq N]
    (hs : List H) (old : H → M) (view : H → V) (proposed : H → N) : Bool :=
  hs.any fun a => hs.any fun b =>
    decide (old a = old b ∧ view a = view b ∧ proposed a ≠ proposed b)

inductive Verdict
  | stale | cannotEncode | losesOld | newConflict | accept
  deriving Repr, DecidableEq

/-- Atomic reference check, not a sourced-concurrency implementation.
The caller owns the completeness of histories and qualification of rows
and new view at the same version. A true commit must serialize validation
with publication of both the amended obligations and the new archive. -/
def gate [DecidableEq M] [DecidableEq V] [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (current expected : Nat) (hs : List H) (old added : List (Row H K O))
    (live : H → M) (view : H → V) (proposed : H → N) : Verdict :=
  if current != expected then .stale
  else if unavailable hs live view proposed then .cannotEncode
  else if scans old old proposed then .losesOld
  else if scans old added proposed || scans added added proposed then .newConflict
  else .accept

theorem gate_exact [DecidableEq M] [DecidableEq V] [DecidableEq N] [DecidableEq K] [DecidableEq O]
    (current expected : Nat) (hs : List H) (old added : List (Row H K O))
    (live : H → M) (view : H → V) (proposed : H → N) :
    gate current expected hs old added live view proposed = .accept ↔
      current = expected ∧ unavailable hs live view proposed = false ∧
      scans (old ++ added) (old ++ added) proposed = false := by
  rw [scan_add]
  by_cases rev : current = expected <;>
    cases hv : unavailable hs live view proposed <;>
    cases ho : scans old old proposed <;>
    cases hx : scans old added proposed <;>
    cases hn : scans added added proposed <;>
    simp [gate,rev,hv,ho,hx,hn]

def baselineRows : List (Row Bool (Bool × Int) Bool) :=
  [⟨false,(false,-4),false⟩,⟨false,(false,-2),false⟩,
   ⟨true,(false,2),true⟩,⟨true,(false,4),true⟩]

def amendmentRows : List (Row Bool (Bool × Int) Bool) :=
  [⟨false,(true,2),false⟩,⟨false,(true,4),false⟩,
   ⟨true,(true,4),true⟩,⟨true,(true,6),true⟩]

def subjects : List Bool := [false,true]

example : gate 0 0 subjects baselineRows [] id (fun _ => ()) (fun _ => ()) = .accept := by decide
example : gate 0 0 subjects baselineRows amendmentRows id (fun _ => ()) id = .accept := by decide
example : gate 0 0 subjects baselineRows amendmentRows id (fun _ => ()) (fun _ => ()) = .newConflict := by decide
example : gate 1 0 subjects baselineRows amendmentRows id (fun _ => ()) id = .stale := by decide
example : gate 1 1 subjects baselineRows amendmentRows (fun _ => ()) (fun _ => ()) id = .cannotEncode := by decide
example : gate 1 1 subjects baselineRows amendmentRows (fun _ => ()) id id = .accept := by decide

end Residual

namespace Residual

theorem rows_exact [DecidableEq K] [DecidableEq O] [DecidableEq M]
    (rows : List (Row H K O)) (req : H → K → Option O) (code : H → M)
    (exactRows : ∀ h k o, Row.mk h k o ∈ rows ↔ req h k = some o) :
    scans rows rows code = false ↔ ArchiveOK req code := by
  rw [archive_iff_no_conflict]
  constructor
  · intro good a b ⟨k,u,v,hu,hv,ne⟩ same
    have bad : scans rows rows code = true := by
      rw [scans,List.any_eq_true]
      refine ⟨⟨a,k,u⟩,(exactRows a k u).mpr hu,?_⟩
      rw [List.any_eq_true]
      refine ⟨⟨b,k,v⟩,(exactRows b k v).mpr hv,?_⟩
      simp [clashes,ne,same]
    rw [good] at bad
    contradiction
  · intro valid
    cases h : scans rows rows code with
    | false => rfl
    | true =>
      exfalso
      simp only [scans,List.any_eq_true,clashes,decide_eq_true_eq] at h
      rcases h with ⟨⟨a,k,u⟩,hl,⟨b,l,v⟩,hr,e,ne,same⟩
      change k = l at e
      subst l
      exact valid a b ⟨k,u,v,(exactRows a k u).mp hl,(exactRows b k v).mp hr,ne⟩ same

end Residual

namespace Residual

structure ArchiveState (H K O M : Type) where
  version : Nat
  rows : List (Row H K O)
  code : H → M

structure Proposal (H K O M V : Type) where
  expected : Nat
  added : List (Row H K O)
  view : H → V
  newCode : H → M

/-- Reference atomic step. Compare-and-publish belongs at the commit
boundary in a real port, not on a detached preflight snapshot. -/
def commit [DecidableEq K] [DecidableEq O] [DecidableEq M] [DecidableEq V]
    (histories : List H) (s : ArchiveState H K O M) (p : Proposal H K O M V) :
    ArchiveState H K O M :=
  if gate s.version p.expected histories s.rows p.added s.code p.view p.newCode = .accept
  then ⟨s.version + 1, s.rows ++ p.added, p.newCode⟩ else s

theorem commit_preserves [DecidableEq K] [DecidableEq O] [DecidableEq M] [DecidableEq V]
    (histories : List H) (s : ArchiveState H K O M) (p : Proposal H K O M V)
    (before : scans s.rows s.rows s.code = false) :
    let next := commit histories s p
    scans next.rows next.rows next.code = false := by
  unfold commit
  split
  · exact ((gate_exact _ _ _ _ _ _ _ _).mp ‹_›).2.2
  · exact before

theorem stale_unchanged [DecidableEq K] [DecidableEq O] [DecidableEq M] [DecidableEq V]
    (histories : List H) (s : ArchiveState H K O M) (p : Proposal H K O M V)
    (stale : s.version ≠ p.expected) :
    commit histories s p = s := by
  simp [commit,gate,stale]

theorem repeated_commits [DecidableEq K] [DecidableEq O] [DecidableEq M] [DecidableEq V]
    (histories : List H) (ps : List (Proposal H K O M V))
    (s : ArchiveState H K O M) (hs : scans s.rows s.rows s.code = false) :
    let t := ps.foldl (commit histories) s
    scans t.rows t.rows t.code = false := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih =>
    exact ih (commit histories s p) (commit_preserves histories s p hs)

end Residual

namespace Residual
def initialArchive : ArchiveState Bool (Bool × Int) Bool Bool :=
  ⟨0,baselineRows,id⟩
def dropProposal : Proposal Bool (Bool × Int) Bool Bool Unit :=
  ⟨0,[],(fun _ => ()),(fun _ => false)⟩
def extendProposal : Proposal Bool (Bool × Int) Bool Bool Unit :=
  ⟨0,amendmentRows,(fun _ => ()),id⟩

example : (commit subjects (commit subjects initialArchive dropProposal)
    extendProposal).version = 1 := by decide
example : (commit subjects (commit subjects initialArchive extendProposal)
    dropProposal).version = 1 := by decide
example : (commit subjects (commit subjects initialArchive dropProposal)
    {extendProposal with expected := 1}).version = 1 := by decide
example : (commit subjects (commit subjects initialArchive extendProposal)
    {dropProposal with expected := 1}).version = 1 := by decide

end Residual

