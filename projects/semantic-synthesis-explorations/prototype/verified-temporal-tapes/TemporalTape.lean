import Lean

namespace TemporalTape

inductive LiveStep | fail | done | keep
  deriving DecidableEq, Repr

variable {O P : Type}

/- A direct per-occurrence scan of the suffix after its trigger. If
the occurrence is still live at the end, prefix checking may leave
it outstanding but a complete settlement may not. -/
def survives (resolve : O → P → LiveStep) (complete : Bool) (o : O) : List P → Bool
| [] => !complete
| p :: ps => match resolve o p with
  | .fail => false
  | .done => true
  | .keep => survives resolve complete o ps

def direct (born : P → List O) (birthSafe : O → P → Bool)
    (resolve : O → P → LiveStep) (complete : Bool) : List P → Bool
| [] => true
| p :: ps =>
  ((born p).all fun o => birthSafe o p && survives resolve complete o ps) &&
  direct born birthSafe resolve complete ps

def advanceOld (resolve : O → P → LiveStep) (p : P) : List O → Option (List O)
| [] => some []
| o :: os =>
   match resolve o p with
   | .fail => none
   | .done => advanceOld resolve p os
   | .keep => (advanceOld resolve p os).map (o :: ·)

def step (born : P → List O) (birthSafe : O → P → Bool)
    (resolve : O → P → LiveStep) (live : Option (List O)) (p : P) : Option (List O) :=
  live.bind fun os => (advanceOld resolve p os).bind fun kept =>
    if (born p).all (birthSafe · p) then some (kept ++ born p) else none

def accept (complete : Bool) (live : Option (List O)) : Bool :=
  match live with
  | none => false
  | some os => !complete || os.isEmpty

private theorem all_and (xs : List O) (f g : O → Bool) :
    (xs.all fun o => f o && g o) = (xs.all f && xs.all g) := by
  induction xs with
  | nil => rfl
  | cons o os ih =>
    simp only [List.all_cons, ih]
    cases f o <;> cases g o <;> cases os.all f <;> cases os.all g <;> decide

private theorem all_noMore (complete : Bool) (os : List O) :
    (os.all fun _ => !complete) = (!complete || os.isEmpty) := by
  cases os with
  | nil => simp
  | cons o os => cases complete <;> simp

private theorem advanceOld_correct (resolve : O → P → LiveStep)
    (complete : Bool) (p : P) (ps : List P) (os : List O) :
    (os.all fun o => survives resolve complete o (p :: ps)) =
    (match advanceOld resolve p os with
    | none => false
    | some kept => kept.all fun o => survives resolve complete o ps) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.all_cons, ih]
    cases h : resolve o p <;> cases a : advanceOld resolve p os <;>
      simp [advanceOld, survives, h, a]

theorem fold_correct_from (born : P → List O) (birthSafe : O → P → Bool)
    (resolve : O → P → LiveStep) (complete : Bool) (ps : List P) (live : Option (List O)) :
    accept complete (ps.foldl (step born birthSafe resolve) live) =
    (match live with
     | none => false
     | some os => (os.all fun o => survives resolve complete o ps) &&
         direct born birthSafe resolve complete ps) := by
  induction ps generalizing live with
  | nil =>
    cases live with
    | none => rfl
    | some os => simp [accept, survives, direct, all_noMore]
  | cons p rest ih =>
    cases live with
    | none =>
      change accept complete (rest.foldl (step born birthSafe resolve)
         (step born birthSafe resolve none p)) = false
      simpa [step] using ih none
    | some os =>
      simp only [List.foldl_cons, ih, advanceOld_correct resolve complete p rest os]
      cases h : advanceOld resolve p os with
      | none => simp [step, h]
      | some kept =>
        simp only [step, h, Option.bind_some, direct, all_and]
        generalize ht : (born p).all (birthSafe · p) = b
        cases b <;> simp [List.all_append, Bool.and_comm, Bool.and_left_comm]

theorem fold_correct (born : P → List O) (birthSafe : O → P → Bool)
    (resolve : O → P → LiveStep) (complete : Bool) (ps : List P) :
    accept complete (ps.foldl (step born birthSafe resolve) (some [])) =
      direct born birthSafe resolve complete ps := by
  simpa using fold_correct_from born birthSafe resolve complete ps (some [])

theorem fold_restrict_glue (born : P → List O) (birthSafe : O → P → Bool)
    (resolve : O → P → LiveStep) (a b : List P) (live : Option (List O)) :
    (a ++ b).foldl (step born birthSafe resolve) live =
      b.foldl (step born birthSafe resolve) (a.foldl (step born birthSafe resolve) live) := by
  exact List.foldl_append

open Lean

/-- The wire is exact signed integers as strings; native rational values
are never rounded to floating precision or supplied as verdict bits. -/
structure WireQ where
  n : String
  d : String
  deriving FromJson

structure Q where
  n : Int
  d : Nat

def Q.ofWire (x : WireQ) : Except String Q := do
  let some n := x.n.toInt? | throw "bad rational numerator"
  let some d := x.d.toNat? | throw "bad rational denominator"
  if d == 0 || toString n != x.n || toString d != x.d then
    throw "nonpositive denominator or noncanonical numeral"
  pure ⟨n, d⟩

def Q.le (x y : Q) : Bool := decide (x.n * Int.ofNat y.d ≤ y.n * Int.ofNat x.d)
def Q.eqv (x y : Q) : Bool := x.le y && y.le x
def Q.plus (x y : Q) : Q :=
  ⟨x.n * Int.ofNat y.d + y.n * Int.ofNat x.d, x.d * y.d⟩
def Q.mul (x y : Q) : Q := ⟨x.n * y.n, x.d * y.d⟩
def Q.zero : Q := ⟨0, 1⟩

abbrev Selector := List (String × String)

structure WireHalf where
  a : List WireQ
  b : WireQ
  deriving FromJson

structure Half where
  a : List Q
  b : Q

structure WireRule where
  id : String
  trigger : Selector
  response : Selector
  min : WireQ
  max : WireQ
  safe : List WireHalf
  deriving FromJson

structure Rule where
  id : String
  trigger : Selector
  response : Selector
  min : Q
  max : Q
  safe : List Half

structure WirePiece where
  start : WireQ
  t : WireQ
  x : List WireQ
  l : List WireQ
  r : List WireQ
  atom : Option Selector
  deriving FromJson

structure Piece where
  start : Q
  t : Q
  x : List Q
  l : List Q
  r : List Q
  atom : Option Selector

structure WireEpisode where
  width : Nat
  clauses : List WireRule
  tape : List WirePiece
  complete : Bool
  deriving FromJson

structure Episode where
  width : Nat
  clauses : List Rule
  tape : List Piece
  complete : Bool

structure WireBatch where
  format : String
  scope : String
  episodes : List WireEpisode
  deriving FromJson

def lowerRule (w : WireRule) : Except String Rule := do
  let min ← Q.ofWire w.min
  let max ← Q.ofWire w.max
  let safe ← w.safe.mapM fun a => do pure (Half.mk (← a.a.mapM Q.ofWire) (← Q.ofWire a.b))
  pure ⟨w.id, w.trigger, w.response, min, max, safe⟩

def lowerPiece (w : WirePiece) : Except String Piece := do
  pure ⟨← Q.ofWire w.start, ← Q.ofWire w.t, ← w.x.mapM Q.ofWire,
       ← w.l.mapM Q.ofWire, ← w.r.mapM Q.ofWire, w.atom⟩

def lowerEpisode (w : WireEpisode) : Except String Episode := do
  pure ⟨w.width, ← w.clauses.mapM lowerRule, ← w.tape.mapM lowerPiece, w.complete⟩

def noRepetitions (xs : List String) : Bool := xs.eraseDups.length == xs.length
def wellKeyed (sel : Selector) : Bool :=
  (sel.any fun (k,v) => k == "kind" && !v.isEmpty) && noRepetitions (sel.map Prod.fst)
def selector (s : Selector) (a : Option Selector) : Bool :=
  match a with
  | none => false
  | some fields => s.all fun kv => fields.contains kv

def dot (a x : List Q) : Q := ((a.zip x).map fun (v,w) => v.mul w).foldl Q.plus Q.zero
def holds (hs : List Half) (x : List Q) : Bool := hs.all fun h => h.b.le (dot h.a x)

def vecEq (x y : List Q) : Bool :=
  x.length == y.length && (x.zip y).all fun (u,v) => u.eqv v

def tapeOK (width : Nat) (prev : Option Piece) : List Piece → Bool
| [] => true
| p :: ps =>
    Q.zero.le p.start && p.start.le p.t &&
    p.x.length == width && p.l.length == width && p.r.length == width &&
    (match p.atom with
      | none => vecEq p.l p.r
      | some a => wellKeyed a) &&
    (match prev with
      | none => true
      | some q => q.t.eqv p.start && vecEq q.r p.x) &&
    tapeOK width (some p) ps

def episodeOK (e : Episode) : Bool :=
    !e.clauses.isEmpty && (!e.complete || !e.tape.isEmpty) &&
    noRepetitions (e.clauses.map Rule.id) &&
    (e.clauses.all fun r => !r.id.isEmpty && wellKeyed r.trigger && wellKeyed r.response &&
        Q.zero.le r.min && r.min.le r.max && r.safe.all (fun h => h.a.length == e.width)) &&
    tapeOK e.width none e.tape

structure Outstanding where
  rule : Rule
  since : Q

def born (rules : List Rule) (p : Piece) : List Outstanding :=
  (rules.filter (selector ·.trigger p.atom)).map fun r => ⟨r, p.t⟩

def birthSafe (o : Outstanding) (p : Piece) : Bool := holds o.rule.safe p.r
def resolve (o : Outstanding) (p : Piece) : LiveStep :=
  if !(p.t.le (o.since.plus o.rule.max)) then .fail
  else if !(holds o.rule.safe p.x && holds o.rule.safe p.l) then .fail
  else if (o.since.plus o.rule.min).le p.t && selector o.rule.response p.atom then .done
  else if holds o.rule.safe p.r then .keep
  else .fail

def accepts (e : Episode) : Bool := episodeOK e &&
  accept e.complete (e.tape.foldl (step (born e.clauses) birthSafe resolve) (some []))

theorem accepted_occurrences (e : Episode) (h : accepts e = true) :
    episodeOK e = true ∧ direct (born e.clauses) birthSafe resolve e.complete e.tape = true := by
  simpa [accepts, fold_correct] using h


def decodeWire (raw : String) : Except String (String × List Episode) := do
  let encoded ← Json.parse raw
  let job : WireBatch ← fromJson? encoded
  if job.format != "qualified-temporal-tapes/v1" || job.scope.length != 64 ||
      !(job.scope.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) || job.episodes.isEmpty then
     throw "bad source-scoped episode envelope"
  pure (job.scope, ← job.episodes.mapM lowerEpisode)

def receipt (scope : String) (es : List Episode) : String :=
  "verified temporal " ++ scope ++ " " ++ toString es.length

def checkBatch (scope : String) (es : List Episode) : Except String String :=
  if es.all (fun e => e.complete && accepts e) then .ok (receipt scope es)
  else .error "unfulfilled or unqualified ordered temporal occurrence"

def validateWire (raw : String) : Except String String := do
  let (scope, es) ← decodeWire raw
  checkBatch scope es

theorem accepted_wire (raw value : String) (h : validateWire raw = .ok value) :
    ∃ scope es, decodeWire raw = .ok (scope, es) ∧ value = receipt scope es ∧
      ∀ e ∈ es, e.complete = true ∧ episodeOK e = true ∧
        direct (born e.clauses) birthSafe resolve true e.tape = true := by
  cases hd : decodeWire raw with
  | error err =>
    have bad : validateWire raw = .error err := by
      unfold validateWire
      rw [hd]
      rfl
    rw [bad] at h
    cases h
  | ok pair =>
    obtain ⟨scope, es⟩ := pair
    have hb : checkBatch scope es = .ok value := by simpa [validateWire, hd] using h
    unfold checkBatch at hb
    split at hb
    next good =>
      refine ⟨scope, es, rfl, (Except.ok.inj hb).symm, ?_⟩
      intro e he
      have hl := List.all_eq_true.mp good e he

      cases complete : e.complete with
      | false => simp [complete] at hl
      | true =>
        have hit : accepts e = true := by simpa [complete] using hl
        obtain ⟨well, directOK⟩ := accepted_occurrences e hit
        exact ⟨rfl, well, by simpa only [complete] using directOK⟩
    next bad => cases hb

end TemporalTape

def main : IO UInt32 := do
  let raw ← (← IO.getStdin).readToEnd
  match TemporalTape.validateWire raw with
  | .error reason =>
    (← IO.getStderr).putStrLn ("rejected " ++ reason)
    pure 1
  | .ok receipt =>
    (← IO.getStdout).putStrLn receipt
    pure 0
