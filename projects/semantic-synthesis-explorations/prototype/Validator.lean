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

private def collect {α β ε : Type} {R : α → β → Prop} (xs : List α)
    (run : (x : α) → Except ε {y : β // R x y}) :
    Except ε {ys : List (α × β) // ys.map Prod.fst = xs ∧ (∀ p ∈ ys, R p.1 p.2)} :=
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

private def parsed {α : Type} (x : Decode α) : Decode {a // x = .ok a} :=
  match x with
  | .error msg => .error msg
  | .ok a => .ok ⟨a,rfl⟩

def ExitDenotes (raw : String × Json) (decoded : Report × Nat) : Prop :=
  raw.1 = decoded.1 ∧ raw.2.getNat? = .ok decoded.2

def InstructionDenotes (j : Json) (row : Instruction) : Prop :=
  (jitem j "done" = .ok (Json.bool true) ∧ ((jentries j).toOption.getD []).length = 1 ∧
    row.command = none ∧ row.exits = []) ∨
  ∃ (port : String) (exits : List ((String × Json) × (Report × Nat))),
    ((jentries j).toOption.getD []).length = 2 ∧
    jtext j "port" = .ok port ∧ row.command = some port ∧
    (jitem j "exits").bind jentries = .ok (exits.map Prod.fst) ∧
    row.exits = exits.map Prod.snd ∧ ∀ pair ∈ exits, ExitDenotes pair.1 pair.2

def ImageDenotes (j : Json) (image : Image) : Prop :=
  (jitem j "start").bind Json.getNat? = .ok image.start ∧
  ∃ rows : List (Json × Instruction),
    (jitem j "rows").bind jarray = .ok (rows.map Prod.fst) ∧
    image.rows = (rows.map Prod.snd).toArray ∧
    ∀ p ∈ rows, InstructionDenotes p.1 p.2

def parseInstruction (row : Json) : Decode {i // InstructionDenotes row i} := do
  let members ← parsed (jentries row)
  match terminal : jitem row "done" with
  | .ok (Json.bool true) =>
    if one : members.val.length = 1 then
      pure ⟨{command := none, exits := []}, Or.inl
        ⟨terminal, by rw [members.property]; exact one, rfl, rfl⟩⟩
    else throw "invalid terminal schema"
  | .ok _ => throw "invalid terminal"
  | .error _ =>
    if two : members.val.length = 2 then
      let port ← parsed (jtext row "port")
      let effects ← parsed ((jitem row "exits").bind jentries)
      let exits ← collect (R := ExitDenotes) effects.val fun pair => do
        let next ← parsed pair.2.getNat?
        pure ⟨(pair.1,next.val),rfl,next.property⟩
      pure ⟨{command:=some port.val,exits:=exits.val.map Prod.snd}, by
        refine Or.inr ⟨port.val,exits.val,?_,port.property,rfl,?_,rfl,exits.property.2⟩
        · rw [members.property]; exact two
        · rw [exits.property.1]; exact effects.property⟩
    else throw "invalid instruction schema"

def parseImage (j : Json) : Decode {i // ImageDenotes j i} := do
  let pc ← parsed ((jitem j "start").bind Json.getNat?)
  let rows ← parsed ((jitem j "rows").bind jarray)
  let typed ← collect (R := InstructionDenotes) rows.val parseInstruction
  pure ⟨{start:=pc.val,rows:=(typed.val.map Prod.snd).toArray}, by
    refine ⟨pc.property,typed.val,?_,rfl,typed.property.2⟩
    rw [typed.property.1]
    exact rows.property⟩

def PortDenotes (j : Json) (port : String × Command) : Prop :=
  jtext j "kind" = .ok "command" ∧ jtext j "address" = .ok port.1 ∧ jtext j "op" = .ok port.2

def WireReportDenotes (j : Json) (wire : Report × Report) : Prop :=
  (jitem j "delay").bind Json.getNat? = .ok 0 ∧ jtext j "raw" = .ok wire.1 ∧
  ∃ delivered, jtext j "report" = .ok delivered ∧ wire.2 = (Json.arr #[Json.str delivered]).compress

def DeliveryDenotes (j : String × Json) (entry : Command × List (Report × Report)) : Prop :=
  j.1 = entry.1 ∧
  ∃ wires : List (Json × (Report × Report)),
    jarray j.2 = .ok (wires.map Prod.fst) ∧ wires.map Prod.snd = entry.2 ∧
    distinctNames (entry.2.map Prod.fst) = true ∧
    ∀ p ∈ wires, WireReportDenotes p.1 p.2

def TargetDenotes (j : Json) (target : Target) : Prop :=
  ∃ (ports : List (Json × (String × Command))) (delivery : List ((String × Json) × (Command × List (Report × Report)))),
    (jitem j "ports").bind jarray = .ok (ports.map Prod.fst) ∧
    distinctNames ((ports.map Prod.snd).map Prod.fst) = true ∧
    distinctNames ((ports.map Prod.snd).map Prod.snd) = true ∧
    (∀ p ∈ ports, PortDenotes p.1 p.2) ∧
    (jitem j "delivered").bind jentries = .ok (delivery.map Prod.fst) ∧
    (∀ p ∈ delivery, DeliveryDenotes p.1 p.2) ∧
    (∀ a, target.commandForAddress a = byName (ports.map Prod.snd) a) ∧
    ∀ cmd raw, target.delivery cmd raw =
      (byName (delivery.map Prod.snd) cmd).bind fun wires => byName wires raw

def parseTarget (j : Json) : Decode {t // TargetDenotes j t} := do
  let ports ← parsed ((jitem j "ports").bind jarray)
  let addresses ← collect (R := PortDenotes) ports.val fun p => do
    match hk : jtext p "kind" with
    | .ok "command" =>
      let address ← parsed (jtext p "address")
      let op ← parsed (jtext p "op")
      pure ⟨(address.val,op.val),hk,address.property,op.property⟩
    | _ => throw "only command ports supported"
  let actual := addresses.val.map Prod.snd
  if unique : distinctNames (actual.map Prod.fst) = true ∧ distinctNames (actual.map Prod.snd) = true then
    let records ← parsed ((jitem j "delivered").bind jentries)
    let deliveries ← collect (R := DeliveryDenotes) records.val fun (name, values) => do
      let rules ← parsed (jarray values)
      let decoded ← collect (R := WireReportDenotes) rules.val fun rule => do
        match hdelay : (jitem rule "delay").bind Json.getNat? with
        | .ok 0 =>
          let report ← parsed (jtext rule "report")
          let raw ← parsed (jtext rule "raw")
          pure ⟨(raw.val, (Json.arr #[Json.str report.val]).compress),
            hdelay,raw.property,report.val,report.property,rfl⟩
        | _ => throw "only immediate delivery supported"
      let labels := decoded.val.map Prod.snd
      if complete : distinctNames (labels.map Prod.fst) = true then
        pure ⟨(name,labels), by
          refine ⟨rfl,decoded.val,?_,rfl,complete,decoded.property.2⟩
          rw [decoded.property.1]; exact rules.property⟩
      else throw "ambiguous delivery"
    pure ⟨{commandForAddress:=byName actual,delivery:=fun cmd raw =>
        (byName (deliveries.val.map Prod.snd) cmd).bind fun wires => byName wires raw}, by
      refine ⟨addresses.val,deliveries.val,?_,unique.1,unique.2,addresses.property.2,
        ?_,deliveries.property.2,fun _ => rfl,fun _ _ => rfl⟩
      · rw [addresses.property.1]; exact ports.property
      · rw [deliveries.property.1]; exact records.property⟩
  else throw "ambiguous ports"

def StringsAt (j : Json) (key : String) (xs : List String) : Prop :=
  (((jitem j key).bind jarray).bind fun a => a.mapM Json.getStr?) = .ok xs

def ClauseDenotes (j : Json) : Clause → Prop
  | .required cmd => jtext j "op" = .ok "act" ∧ jtext j "name" = .ok cmd
  | .openChoice names => jtext j "op" = .ok "choose" ∧ StringsAt j "names" names ∧
    names ≠ [] ∧ distinctNames names = true

def ProcedureDenotes (j : Json) (clauses : List Clause) : Prop :=
  jtext j "op" = .ok "seq" ∧
  ∃ terms : List (Json × Clause),
    (jitem j "terms").bind jarray = .ok (terms.map Prod.fst) ∧
    terms.map Prod.snd = clauses ∧ ∀ p ∈ terms, ClauseDenotes p.1 p.2

def FieldDenotes (fields : List String) (j : Json) (name : String) : Prop :=
  jarray j = .ok [Json.str "field", Json.str name, Json.str "bool"] ∧ name ∈ fields

def ScoreDenotes (fields : List String) (j : Json) (score : State → Int) : Prop :=
  ∃ key : Json, ∃ fieldsWithSyntax : List (Json × String),
    jarray j = .ok [Json.str "indicator",key] ∧
    jarray key = .ok (Json.str "and" :: fieldsWithSyntax.map Prod.fst) ∧
    fieldsWithSyntax.length ≥ 2 ∧
    (∀ p ∈ fieldsWithSyntax, FieldDenotes fields p.1 p.2) ∧
    ∀ x, score x = if (fieldsWithSyntax.map Prod.snd).all
      (fun k => byName x k == some true) then 1 else 0

def SourceDenotes (fields : List String) (j : Json) (spec : Contract) : Prop :=
  sameNames (((jentries j).toOption.getD []).map Prod.fst) ["procedure","accept","score","floors"] = true ∧
  (jitem j "accept").bind Json.getBool? = .ok true ∧ (∀ x, spec.accept x = true) ∧
  (∃ p, jitem j "procedure" = .ok p ∧ ProcedureDenotes p spec.source) ∧
  (∃ score, jitem j "score" = .ok score ∧ ScoreDenotes fields score spec.score) ∧
  ∃ f, (jitem j "floors").bind jarray = .ok [Json.str f] ∧
    f.toInt? = some spec.floor ∧ toString spec.floor = f


def parseSource (j : Json) : Decode {cs // ProcedureDenotes j cs} := do
  match ho : jtext j "op" with
  | .ok "seq" =>
    let terms ← parsed ((jitem j "terms").bind jarray)
    let selected ← collect (R := ClauseDenotes) terms.val fun p => do
      match h : jtext p "op" with
      | .ok "act" =>
        let n ← parsed (jtext p "name")
        pure ⟨.required n.val, ⟨h,n.property⟩⟩
      | .ok "choose" =>
        let names ← parsed (((jitem p "names").bind jarray).bind fun a => a.mapM Json.getStr?)
        if valid : names.val ≠ [] ∧ distinctNames names.val = true then
          pure ⟨.openChoice names.val,⟨h,names.property,valid.1,valid.2⟩⟩
        else throw "invalid choice"
      | _ => throw "unsupported source form"
    pure ⟨selected.val.map Prod.snd, ⟨ho,selected.val,
      by rw [selected.property.1]; exact terms.property,rfl,selected.property.2⟩⟩
  | _ => throw "expected a flat sequence"

def scoreField (fields : List String) (j : Json) : Decode {k // FieldDenotes fields j k} := do
  match h : jarray j with
  | .ok [Json.str "field",Json.str k,Json.str "bool"] =>
    if member : k ∈ fields then
      pure ⟨k,⟨h,member⟩⟩
    else throw "undeclared score field"
  | _ => throw "expected Boolean field assertion"

def parseScore (fields : List String) (j : Json) : Decode {f // ScoreDenotes fields j f} := do
  match h : jarray j with
  | .ok [Json.str "indicator", key] =>
    match hk : jarray key with
    | .ok (Json.str "and" :: reads) =>
      if hc : reads.length ≥ 2 then
        let selected ← collect (R := FieldDenotes fields) reads (scoreField fields)
        pure ⟨fun x => if (selected.val.map Prod.snd).all
          (fun k => byName x k == some true) then 1 else 0,by
          refine ⟨key,selected.val,h,?_,?_,selected.property.2,fun _ => rfl⟩
          · rw [selected.property.1]; exact hk
          · have hlen : selected.val.length = reads.length := by simpa using congrArg List.length selected.property.1
            exact hlen.symm ▸ hc⟩
      else throw "expected at least two conjuncts"
    | _ => throw "expected a conjunction"
  | _ => throw "expected indicator score"

def parseSpec (fields : List String) (j : Json) : Decode {s // SourceDenotes fields j s} := do
  if ht : sameNames (((jentries j).toOption.getD []).map Prod.fst) ["procedure","accept","score","floors"] = true then
    match ha : (jitem j "accept").bind Json.getBool? with
    | .ok true =>
      let p ← parsed (jitem j "procedure")
      let source ← parseSource p.val
      let scoreSyntax ← parsed (jitem j "score")
      let score ← parseScore fields scoreSyntax.val
      match hfloor : (jitem j "floors").bind jarray with
      | .ok [Json.str f] =>
        match hf : f.toInt? with
        | some floor =>
          if canonical : toString floor = f then
            pure ⟨{source:=source.val,accept:=fun _=>true,score:=score.val,floor}, by
              exact ⟨ht,ha,fun _ => rfl,⟨p.val,p.property,source.property⟩,
                ⟨scoreSyntax.val,scoreSyntax.property,score.property⟩,⟨f,hfloor,hf,canonical⟩⟩⟩
          else throw "noncanonical floor"
        | none => throw "bad floor"
      | _ => throw "one floor required"
    | _ => throw "only true terminal acceptance in this profile"
  else throw "unsupported specification clause"

def decodeInitial (names : List String) (j : Json) : Decode (List Atom) := do
  (← jarray j).mapM fun a => do
    need ((← (jitem a "g").bind Json.getNat?) == 0) "one initial population"
    let state ← (jitem a "x").bind stateOf
    need (sameNames (state.map Prod.fst) names) "incomplete initial state"
    pure {state, mass := ← (jitem a "w").bind parseWeight}

def RawSourceRealizes (bundle : Json) (value : Int) : Prop :=
  ∃ world names source spec target image initial,
    (jitem bundle "worldDescription").bind parseWorld = .ok (world,names) ∧
    jitem bundle "specification" = .ok source ∧ SourceDenotes names source spec ∧
    (∃ rawTarget, jitem bundle "target" = .ok rawTarget ∧ TargetDenotes rawTarget target) ∧
    (∃ rawImage, jitem bundle "image" = .ok rawImage ∧ ImageDenotes rawImage image) ∧
    (jitem bundle "initial").bind (decodeInitial names) = .ok initial ∧
    Validated world target image spec initial value

def certifyJson (bundle : Json) : Decode {v // RawSourceRealizes bundle v} := do
  need ((← jtext bundle "semantics") == "weighted" && (← jtext bundle "interpretation") == "exact") "exact weighted profile required"
  let material ← parsed ((jitem bundle "worldDescription").bind parseWorld)
  let source ← parsed (jitem bundle "specification")
  let spec ← parseSpec material.val.2 source.val
  let rawTarget ← parsed (jitem bundle "target")
  let target ← parseTarget rawTarget.val
  let rawImage ← parsed (jitem bundle "image")
  let image ← parseImage rawImage.val
  let initial ← parsed ((jitem bundle "initial").bind (decodeInitial material.val.2))
  let validated ← (validateCertified material.val.1 target.val image.val spec.val initial.val)
    |>.mapError (fun failure => reprStr failure)
  pure ⟨validated.val, ⟨material.val.1,material.val.2,source.val,spec.val,target.val,image.val,initial.val,
    material.property,source.property,spec.property,⟨rawTarget.val,rawTarget.property,target.property⟩,
    ⟨rawImage.val,rawImage.property,image.property⟩,initial.property,validated.property⟩⟩

def checkJson (bundle : Json) : Decode Int := (certifyJson bundle).map Subtype.val

theorem accepted_json_realizes_authored_source (bundle : Json) (value : Int)
    (h : checkJson bundle = .ok value) : RawSourceRealizes bundle value := by
  unfold checkJson at h
  generalize certifyJson bundle = proof at h
  cases proof with
  | error e => cases h
  | ok witness =>
    change Except.ok witness.val = Except.ok value at h
    exact (Except.ok.inj h) ▸ witness.property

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
