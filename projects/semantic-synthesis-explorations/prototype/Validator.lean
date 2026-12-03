import Lean

namespace SemanticSynthesis.Validator

abbrev State := List (String × Bool)
abbrev Command := String
abbrev Report := String

-- Data accepted at the first typed boundary. The JSON decoder still needs
-- to establish that these rows are the denotation of the original files.
structure Outcome where
  state : State
  report : Report
  mass : Nat
  deriving Repr, BEq

structure Kernel where
  denominator : Nat
  outcomes : List Outcome
  deriving Repr, BEq

abbrev World := State → Command → Option Kernel

structure Instruction where
  command : Option String
  exits : List (Report × Nat)
  deriving Repr, BEq

structure Image where
  start : Nat
  rows : Array Instruction
  deriving Repr

inductive Clause where
  | required (cmd : Command)
  | openChoice (cmds : List Command)
  deriving Repr

def Clause.permits : Clause → Command → Prop
  | .required a, b => a = b
  | .openChoice as, b => b ∈ as

def Clause.permitsB : Clause → Command → Bool
  | .required a, b => a == b
  | .openChoice as, b => as.contains b

structure Target where
  commandForAddress : String → Option Command
  -- This first fragment accepts immediate delivery only.
  delivery : Command → Report → Option Report

structure Contract where
  source : List Clause
  accept : State → Bool
  score : State → Int
  floor : Int

structure Atom where
  state : State
  mass : Nat
  deriving Repr

structure Trace where
  actions : List (Command × Report)
  final : State
  mass : Nat
  deriving Repr

inductive Failure where
  | missingCode | wrongCommand | nonterminal | notAccepted
  | missingWorld | invalidKernel | missingReport | badBranch
  | threshold
  deriving Repr, BEq

structure Subrun where
  delivered : Report
  next : Nat
  tails : List Trace

def prependAction (c : Command) (b : Subrun) : List Trace :=
  b.tails.map fun t => {t with actions := (c,b.delivered) :: t.actions}

def kernelMass (k : Kernel) : Nat := k.outcomes.foldl (fun n o => n + o.mass) 0
def massValue (spec : Contract) (traces : List Trace) : Int :=
  traces.foldl (fun n t => n + Int.ofNat t.mass * spec.score t.final) 0

-- Declarative observation of a fixed image. The row-wise coverage equation
-- is a multiset-of-weighted-atoms obligation, not merely a sampling claim.
def CompleteAt (world : World) (target : Target) (image : Image)
    (spec : Contract) : List Clause → Nat → Atom → List Trace → Prop
  | [], pc, atom, traces =>
    ∃ row, image.rows[pc]? = some row ∧ row.command = none ∧ row.exits = [] ∧
      spec.accept atom.state = true ∧
      traces = [{actions := [], final := atom.state, mass := atom.mass}]
  | clause :: rest, pc, atom, traces =>
    ∃ (row : Instruction) (port : String) (command : Command) (k : Kernel)
      (branches : List (Outcome × Subrun)),
      image.rows[pc]? = some row ∧ row.command = some port ∧
      target.commandForAddress port = some command ∧ clause.permits command ∧
      world atom.state command = some k ∧ k.denominator > 0 ∧ kernelMass k = k.denominator ∧
      branches.map Prod.fst = k.outcomes.filter (fun o => o.mass > 0) ∧
      (∀ p ∈ branches,
        target.delivery command p.1.report = some p.2.delivered ∧
        row.exits.filter (fun x => x.1 == p.2.delivered) = [(p.2.delivered,p.2.next)] ∧
        atom.mass * p.1.mass % k.denominator = 0 ∧
        CompleteAt world target image spec rest p.2.next
          {state := p.1.state, mass := atom.mass * p.1.mass / k.denominator} p.2.tails) ∧
      traces = branches.flatMap (fun p => prependAction command p.2)

def Validated (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) (value : Int) : Prop :=
  initial ≠ [] ∧ (∀ a ∈ initial, a.mass > 0) ∧
  ∃ branches : List (Atom × List Trace), branches.map Prod.fst = initial ∧
    (∀ p ∈ branches, CompleteAt world target image spec spec.source image.start p.1 p.2) ∧
    value = massValue spec (branches.flatMap Prod.snd) ∧ value ≥ spec.floor

private def collect {α β : Type} {R : α → β → Prop} (xs : List α)
    (run : (x : α) → Except Failure {y : β // R x y}) :
    Except Failure {ys : List (α × β) // ys.map Prod.fst = xs ∧ (∀ p ∈ ys, R p.1 p.2)} :=
  match xs with
  | [] => .ok ⟨[], by simp⟩
  | x::rest => do
    let ⟨y, hy⟩ ← run x
    let ⟨ys, hmap, hrest⟩ ← collect rest run
    pure ⟨(x,y)::ys, by
      constructor
      · simp [hmap]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hr
        · exact hy
        · exact hrest _ hr⟩

private theorem permits_sound (c : Clause) (cmd : Command)
    (h : c.permitsB cmd = true) : c.permits cmd := by
  cases c with
  | required a => exact beq_iff_eq.mp h
  | openChoice cs => exact List.contains_iff_mem.mp h

def observe (world : World) (target : Target) (image : Image) (spec : Contract)
    (source : List Clause) (pc : Nat) (atom : Atom) :
    Except Failure {ts : List Trace // CompleteAt world target image spec source pc atom ts} := do
  let row ← match h : image.rows[pc]? with
    | none => throw .missingCode
    | some row => pure (⟨row,h⟩ : {r // image.rows[pc]? = some r})
  match source with
  | [] =>
    if hcmd : row.val.command = none then
      if hex : row.val.exits = [] then
        if ha : spec.accept atom.state = true then
          pure ⟨_, by
            exact ⟨row.val,row.property,hcmd,hex,ha,rfl⟩⟩
        else throw .notAccepted
      else throw .nonterminal
    else throw .nonterminal
  | clause :: rest =>
    let address ← match h : row.val.command with
      | none => throw .wrongCommand
      | some address => pure (⟨address,h⟩ : {a // row.val.command = some a})
    let cmd ← match h : target.commandForAddress address.val with
      | none => throw .wrongCommand
      | some cmd => pure (⟨cmd,h⟩ : {c // target.commandForAddress address.val = some c})
    if hperm : clause.permitsB cmd.val = true then
      let k ← match h : world atom.state cmd.val with
        | none => throw .missingWorld
        | some k => pure (⟨k,h⟩ : {r // world atom.state cmd.val = some r})
      if hnorm : k.val.denominator > 0 ∧ kernelMass k.val = k.val.denominator then
        let branches ← collect (k.val.outcomes.filter fun o => o.mass > 0) fun o => do
          let numer := atom.mass * o.mass
          if hdiv : numer % k.val.denominator = 0 then
            let report ← match h : target.delivery cmd.val o.report with
              | none => throw .missingReport
              | some report => pure (⟨report,h⟩ : {r // target.delivery cmd.val o.report = some r})
            let exit ← match h : row.val.exits.filter (fun x => x.1 == report.val) with
              | [(label, nx)] =>
                if hl : label = report.val then
                  pure (⟨nx,by simpa [hl] using h⟩ :
                    {next // row.val.exits.filter (fun x => x.1 == report.val) = [(report.val,next)]})
                else throw .badBranch
              | _ => throw .badBranch
            let tails ← observe world target image spec rest exit.val
              {state := o.state, mass := numer / k.val.denominator}
            pure (⟨{delivered:=report.val,next:=exit.val,tails:=tails.val},
              ⟨report.property,exit.property,hdiv,tails.property⟩⟩ :
                {r : Subrun //
                    target.delivery cmd.val o.report = some r.delivered ∧
                    row.val.exits.filter (fun x => x.1 == r.delivered) = [(r.delivered,r.next)] ∧
                    numer % k.val.denominator = 0 ∧
                    CompleteAt world target image spec rest r.next
                      {state := o.state, mass := numer / k.val.denominator} r.tails})
          else throw .invalidKernel
        pure ⟨branches.val.flatMap (fun p => prependAction cmd.val p.2), by
          exact ⟨row.val,address.val,cmd.val,k.val,branches.val,row.property,
            address.property,cmd.property,permits_sound _ _ hperm,k.property,hnorm.1,hnorm.2,
            branches.property.1,branches.property.2,rfl⟩⟩
      else throw .invalidKernel
    else throw .wrongCommand

def validateCertified (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) :
    Except Failure {v : Int // Validated world target image spec initial v} := do
  if hnonempty : initial ≠ [] then
    if hpositive : (initial.all fun a => 0 < a.mass) = true then
      let branches ← collect initial (observe world target image spec spec.source image.start)
      let value := massValue spec (branches.val.flatMap Prod.snd)
      if hfloor : value ≥ spec.floor then
        pure ⟨value,by
          refine ⟨hnonempty, ?_, branches.val, branches.property.1, branches.property.2, rfl, hfloor⟩
          intro a ha
          have h := (List.all_eq_true.mp hpositive) a ha
          exact of_decide_eq_true h⟩
      else throw .threshold
    else throw .invalidKernel
  else throw .invalidKernel

def validate (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) : Except Failure Int :=
  (validateCertified world target image spec initial).map Subtype.val

theorem accepted_image_realizes (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) (v : Int)
    (h : validate world target image spec initial = .ok v) :
    Validated world target image spec initial v := by
  unfold validate at h
  generalize he : validateCertified world target image spec initial = proof at h
  cases proof with
  | error e => cases h
  | ok witness =>
    change Except.ok witness.val = Except.ok v at h
    have hv : witness.val = v := Except.ok.inj h
    exact hv ▸ witness.property

open Lean
abbrev Decode := Except String

def jitem (j : Json) (key : String) : Decode Json := j.getObjVal? key
def jtext (j : Json) (key : String) : Decode String := (jitem j key).bind Json.getStr?
def jarray (j : Json) : Decode (List Json) := j.getArr?.map Array.toList
def jentries (j : Json) : Decode (List (String × Json)) := j.getObj?.map fun v => v.toList
def positive (n : Nat) : Bool := n > 0
def need (p : Bool) (why : String) : Decode Unit := if p then pure () else throw why
def byName (xs : List (String × α)) (k : String) : Option α :=
  xs.findSome? fun (name, v) => if name == k then some v else none
def parseWeight (j : Json) : Decode Nat := do
  let source ← j.getStr?
  let some w := source.toNat? | throw "nondecimal mass"
  need (toString w == source) "noncanonical mass"
  pure w
def stateOf (j : Json) : Decode State := do
  (← jentries j).mapM fun (name, v) => return (name, ← v.getBool?)
def setFields (s patch : State) : State :=
  s.map fun (k, v) => (k, (byName patch k).getD v)
def sameNames (a b : List String) : Bool := a.length == b.length && a.all b.contains
def distinctNames (a : List String) : Bool := a.eraseDups.length == a.length

structure ComponentStep where
  scale : Nat
  boundReads : List (String × String)
  boundWrites : List (String × String)
  reads : List String
  cases : List (State × Option (List Outcome))
  deriving Repr

def oneStep (op : ComponentStep) (s : State) : Option Kernel := do
  let input ← op.boundReads.mapM fun (field, cell) =>
    (byName s cell).map fun b => (field, b)
  let [(_, some rows)] := op.cases.filter fun x => x.1 == input | none
  pure { denominator := op.scale, outcomes := rows.map fun result =>
    { result with state := setFields s result.state } }

def checkBooleanDomain (sorts kind : Json) : Decode Unit := do
  let sortName ← kind.getStr?
  let domain ← (jitem sorts sortName).bind jarray
  need ((domain == [Json.bool false,Json.bool true])||(domain == [Json.bool true,Json.bool false])) "non-Boolean cell domain"

def parseOp (sorts : Json) (cells : List (String × Json))
    (modules wiring syn : Json) : Decode ComponentStep := do
  let [one] ← (jitem syn "with").bind jarray | throw "singleton command required"
  let [c,t] ← jarray one | throw "component reference"
  let component ← c.getStr?
  let command ← t.getStr?
  let componentDef ← jitem modules component
  let entry ← jitem componentDef command
  let bind ← jitem wiring component
  let provider ← jitem syn "report"
  need (provider == Json.null || provider == Json.str component) "report must come from the command component"
  let slot := fun key => (jitem entry key).bind jentries
  let reads ← slot "read"
  let writes ← slot "write"
  let bindSlots := fun (slots : List (String × Json)) => slots.mapM fun (name, kind) => do
    checkBooleanDomain sorts kind
    let bound ← jtext bind name
    need (byName cells bound == some kind) "ill-sorted binding"
    pure (name,bound)
  let boundReads ← bindSlots reads
  let boundWrites ← bindSlots writes
  need (distinctNames (boundWrites.map Prod.snd)) "conflicting writes"
  let scale ← (jitem entry "scale").bind parseWeight
  need (positive scale) "zero scale"
  let cases ← (← (jitem entry "cases").bind jarray).mapM fun clause => do
    let args ← (jitem clause "when").bind stateOf
    need (sameNames (args.map Prod.fst) (reads.map Prod.fst)) "malformed argument row"
    let flag ← match jitem clause "disabled" with
      | .ok f => f.getBool?
      | .error _ => pure false
    if flag then
      need ((jitem clause "outcomes").isOk == false) "disabled case has outcomes"
      pure (args,none)
    else
      let rows ← (← (jitem clause "outcomes").bind jarray).mapM fun data => do
        let prototype ← (jitem data "patch").bind stateOf
        let mass ← (jitem data "mass").bind parseWeight
        let raw ← jtext data "label"
        let patch ← prototype.mapM fun (localName, value) => do
          let some cell := byName boundWrites localName | throw "write outside interface"
          pure (cell,value)
        pure ({state:=patch, report:=if provider == Json.null then "ack" else raw,mass}:Outcome)
      need ((rows.foldl (fun a r => a+r.mass) 0) == scale) "unbalanced table"
      pure (args,some rows)
  need (cases.length == 2 ^ reads.length && (cases.map Prod.fst).eraseDups.length == cases.length)
    "incomplete or duplicate cases"
  pure {scale,boundReads,boundWrites,reads:=reads.map Prod.fst,cases}

def parseWorld (j : Json) : Decode (World × List String) := do
  need ((← jtext j "semantics") == "weighted") "weighted world required"
  let sorts ← jitem j "sorts"
  let cells ← (jitem j "cells").bind jentries
  for (_, kind) in cells do
    checkBooleanDomain sorts kind
  let modules ← jitem j "modules"
  let wiring ← jitem j "bind"
  let commands ← (← (jitem j "sync").bind jentries).mapM fun (name, syn) => do
    return (name, ← parseOp sorts cells modules wiring syn)
  pure ((fun s name => (byName commands name).bind fun defn => oneStep defn s),cells.map Prod.fst)

def parseImage (j : Json) : Decode Image := do
  let pc ← (jitem j "start").bind Json.getNat?
  let instrs ← (← (jitem j "rows").bind jarray).mapM fun row => do
    if (jitem row "done").isOk then
      need ((← (jitem row "done").bind Json.getBool?) && (← jentries row).length == 1) "invalid terminal"
      return {command := none, exits := []}
    else
      need ((← jentries row).length == 2) "invalid instruction schema"
      let port ← jtext row "port"
      let edges ← (← (jitem row "exits").bind jentries).mapM fun (event, address) => do
        pure (event, ← address.getNat?)
      return {command := some port, exits := edges}
  pure {start := pc, rows := instrs.toArray}

def parseTarget (j : Json) : Decode Target := do
  let addresses ← (← (jitem j "ports").bind jarray).mapM fun p => do
    need ((← jtext p "kind") == "command") "only command ports supported"
    pure ((← jtext p "address"), (← jtext p "op"))
  need (distinctNames (addresses.map Prod.fst) && distinctNames (addresses.map Prod.snd)) "ambiguous ports"
  let delivered ← (← (jitem j "delivered").bind jentries).mapM fun (name, values) => do
    let ds ← (← jarray values).mapM fun rule => do
      need ((← (jitem rule "delay").bind Json.getNat?) == 0) "only immediate delivery supported"
      let report ← jtext rule "report"
      let raw ← jtext rule "raw"
      pure (raw, (Json.arr #[Json.str report]).compress)
    need (distinctNames (ds.map Prod.fst)) "ambiguous delivery"
    pure (name,ds)
  pure {commandForAddress:=byName addresses,delivery := fun cmd raw =>
    (byName delivered cmd).bind fun reports => byName reports raw}

def parseSource (j : Json) : Decode (List Clause) := do
  need ((← jtext j "op") == "seq") "expected a flat sequence"
  (← (jitem j "terms").bind jarray).mapM fun p => do
    match ← jtext p "op" with
    | "act" => return Clause.required (← jtext p "name")
    | "choose" =>
      let cs ← (← (jitem p "names").bind jarray).mapM Json.getStr?
      need (!cs.isEmpty && distinctNames cs) "invalid choice"
      return Clause.openChoice cs
    | _ => throw "unsupported source form"

def allFields (fields : List String) (j : Json) : Decode (List String) := do
  let op :: reads ← jarray j | throw "missing assertion"
  need ((← op.getStr?) == "and" && !reads.isEmpty) "expected a conjunction"
  reads.mapM fun t => do
    let [head,key,ty] ← jarray t | throw "field assertion"
    let k ← key.getStr?
    need ((← head.getStr?) == "field" && (← ty.getStr?) == "bool" && fields.contains k) "untyped field assertion"
    pure k

def parseSpec (fields : List String) (j : Json) : Decode Contract := do
  need (sameNames ((← jentries j).map Prod.fst) ["procedure","accept","score","floors"]) "unsupported specification clause"
  need ((← (jitem j "accept").bind Json.getBool?)) "only true terminal acceptance in this profile"
  let source ← (jitem j "procedure").bind parseSource
  let [head,p] ← (jitem j "score").bind jarray | throw "indicator score required"
  need ((← head.getStr?) == "indicator") "expected indicator"
  let scored ← allFields fields p
  let [f] ← (jitem j "floors").bind jarray | throw "one floor required"
  let some floor := (← f.getStr?).toInt? | throw "bad floor"
  pure {source, accept := fun _ => true,score := fun s => if scored.all (fun k => byName s k == some true) then 1 else 0, floor}

def checkJson (bundle : Json) : Decode Int := do
  need ((← jtext bundle "semantics") == "weighted" && (← jtext bundle "interpretation") == "exact") "exact weighted profile required"
  let (world, names) ← (jitem bundle "worldDescription").bind parseWorld
  let spec ← (jitem bundle "specification").bind (parseSpec names)
  let target ← (jitem bundle "target").bind parseTarget
  let image ← (jitem bundle "image").bind parseImage
  let initial ← (← (jitem bundle "initial").bind jarray).mapM fun a => do
    need ((← (jitem a "g").bind Json.getNat?) == 0) "one initial population"
    let state ← (jitem a "x").bind stateOf
    need (sameNames (state.map Prod.fst) names) "incomplete initial state"
    pure {state, mass := ← (jitem a "w").bind parseWeight}
  (validate world target image spec initial).mapError (fun failure => reprStr failure)

end SemanticSynthesis.Validator

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match (Lean.Json.parse input).bind SemanticSynthesis.Validator.checkJson with
  | .ok score =>
    (← IO.getStdout).putStrLn ("validated " ++ toString score)
    pure 0
  | .error reason =>
    (← IO.getStderr).putStrLn ("rejected " ++ reason)
    pure 1
