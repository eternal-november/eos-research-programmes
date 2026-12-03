import Lean

namespace SemanticSynthesis.Validator

inductive Scalar where
  | flag (b : Bool)
  | integer (n : Int)
  | text (s : String)
  deriving Repr, BEq, DecidableEq

def Scalar.kind : Scalar → String
  | .flag _ => "bool"
  | .integer _ => "int"
  | .text _ => "text"

abbrev State := List (String × Scalar)

structure Domain where
  kind : String
  values : List Scalar
  deriving Repr

abbrev CellDomains := List (String × Domain)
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

inductive Mode where
  | weighted | support
  deriving BEq, DecidableEq, Repr

def Mode.name : Mode → String
  | .weighted => "weighted"
  | .support => "support"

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

-- The runtime uses JSON.stringify on the ordered batch delivered at this cut.
-- Use the ECMAScript string quoting rule on Unicode scalar values rather than
-- Lean's general-purpose JSON printer, whose equivalent spellings can differ.
private def eventHex (x : Nat) : Char :=
  Char.ofNat (if x < 10 then 48 + x else 87 + x)

private def eventQuoteChar (c : Char) : String :=
  match c.toNat with
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 12 => "\\f"
  | 13 => "\\r"
  | 34 => "\\\""
  | 92 => "\\\\"
  | n =>
    if n < 32 then "\\u00" ++ String.ofList [eventHex (n / 16), eventHex (n % 16)]
    else String.singleton c

def eventKey (reports : List String) : String :=
  "[" ++ String.intercalate "," (reports.map fun report =>
    "\"" ++ String.join (report.toList.map eventQuoteChar) ++ "\"") ++ "]"

def canonicalEventKey (key : String) : Bool :=
  match Lean.Json.parse key with
  | .ok (.arr entries) =>
    match entries.toList.mapM Lean.Json.getStr? with
    | .ok reports => key == eventKey reports
    | .error _ => false
  | _ => false

structure ScheduledReport where
  remaining : Nat
  report : Report
  deriving Repr, BEq

structure DeliveryRule where
  report : Option Report
  delay : Nat

structure Target where
  commandForAddress : String → Option Command
  delivery : Command → Report → Option DeliveryRule
  maxRows : Option Nat := none

-- Deliveries are counted in completed command cuts. The queue is part of the
-- execution history, never a world cell the source or controller can inspect.
def deliveryAt (target : Target) (command : Command) (raw : Report)
    (pending : List ScheduledReport) : Option (Report × List ScheduledReport) := do
  let rule ← target.delivery command raw
  let aged : List ScheduledReport := pending.map fun entry => {entry with remaining := entry.remaining - 1}
  let queue : List ScheduledReport := match rule.report with
    | none => aged
    | some report => aged ++ [{remaining := rule.delay, report := report}]
  pure (eventKey ((queue.filter (fun entry => entry.remaining == 0)).map ScheduledReport.report),
        queue.filter (fun entry => entry.remaining > 0))


structure Contract where
  source : List Clause
  accept : State → Bool
  invariant : State → Bool
  score : State → Int
  floors : List Int

structure Atom where
  group : Nat
  state : State
  mass : Nat
  pending : List ScheduledReport
  deriving Repr

structure Trace where
  actions : List (Command × Report)
  final : State
  mass : Nat
  deriving Repr

inductive Failure where
  | missingCode | wrongCommand | nonterminal | notAccepted
  | missingWorld | invalidKernel | missingReport | badBranch
  | threshold | cutInvariant | targetStorageExceeded
  deriving Repr, BEq

structure Subrun where
  delivered : Report
  pending : List ScheduledReport
  next : Nat
  tails : List Trace

def prependAction (c : Command) (b : Subrun) : List Trace :=
  b.tails.map fun t => {t with actions := (c,b.delivered) :: t.actions}

def kernelMass (k : Kernel) : Nat := k.outcomes.foldl (fun n o => n + o.mass) 0
def massValue (spec : Contract) (traces : List Trace) : Int :=
  traces.foldl (fun n t => n + Int.ofNat t.mass * spec.score t.final) 0

def kernelAdmitted (mode : Mode) (k : Kernel) : Bool :=
  match mode with
  | .weighted => k.denominator > 0 && kernelMass k == k.denominator
  | .support => k.denominator == 1 && !k.outcomes.isEmpty && k.outcomes.all (fun o => o.mass == 1)

def activeOutcomes (mode : Mode) (k : Kernel) : List Outcome :=
  match mode with
  | .weighted => k.outcomes.filter (fun o => o.mass > 0)
  | .support => k.outcomes

def branchRepresentable (mode : Mode) (k : Kernel) (input : Atom) (o : Outcome) : Bool :=
  match mode with
  | .weighted => input.mass * o.mass % k.denominator == 0
  | .support => true

def branchTag (mode : Mode) (k : Kernel) (input : Atom) (o : Outcome) : Nat :=
  match mode with
  | .weighted => input.mass * o.mass / k.denominator
  | .support => input.mass

-- Every active branch must be checked. In the support mode the tags do not
-- distribute mass between branches; duplicating a path gives no extra score.
def CompleteAt (mode : Mode) (world : World) (target : Target) (image : Image)
    (spec : Contract) : List Clause → Nat → Atom → List Trace → Prop
  | [], pc, atom, traces =>
    spec.invariant atom.state = true ∧
    ∃ row, image.rows[pc]? = some row ∧ row.command = none ∧ row.exits = [] ∧
      spec.accept atom.state = true ∧
      traces = [{actions := [], final := atom.state, mass := atom.mass}]
  | clause :: rest, pc, atom, traces =>
    spec.invariant atom.state = true ∧
    ∃ (row : Instruction) (port : String) (command : Command) (k : Kernel)
      (branches : List (Outcome × Subrun)),
      image.rows[pc]? = some row ∧ row.command = some port ∧
      target.commandForAddress port = some command ∧ clause.permits command ∧
      world atom.state command = some k ∧ kernelAdmitted mode k = true ∧
      branches.map Prod.fst = activeOutcomes mode k ∧
      (∀ p ∈ branches,
        deliveryAt target command p.1.report atom.pending = some (p.2.delivered,p.2.pending) ∧
        row.exits.filter (fun x => x.1 == p.2.delivered) = [(p.2.delivered,p.2.next)] ∧
        branchRepresentable mode k atom p.1 = true ∧
        CompleteAt mode world target image spec rest p.2.next
          {group := atom.group, state := p.1.state, mass := branchTag mode k atom p.1,
            pending := p.2.pending} p.2.tails) ∧
      traces = branches.flatMap (fun p => prependAction command p.2)

-- Scenario groups are bookkeeping on initial populations. Neither the
-- installed program nor the world kernel can read the group number.
def groupsAdmitted (spec : Contract) (initial : List Atom) : Bool :=
  !spec.floors.isEmpty &&
  initial.all (fun a => a.group < spec.floors.length) &&
  (List.range spec.floors.length).all (fun g => initial.any (fun a => a.group == g))

def groupValues (mode : Mode) (spec : Contract) (branches : List (Atom × List Trace)) : List Int :=
  match mode with
  | .weighted =>
    (List.range spec.floors.length).map fun g =>
      massValue spec ((branches.filter fun b => b.1.group == g).flatMap Prod.snd)
  | .support => List.replicate spec.floors.length 0

def floorsMet (values floors : List Int) : Bool :=
  values.length == floors.length && (values.zip floors).all (fun (v,f) => v ≥ f)

def imageFitsTarget (target : Target) (image : Image) : Prop :=
  match target.maxRows with
  | none => True
  | some n => image.rows.size ≤ n

def imageFitsTargetB (target : Target) (image : Image) : Bool :=
  match target.maxRows with
  | none => true
  | some n => image.rows.size ≤ n

def Validated (mode : Mode) (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) (value : List Int) : Prop :=
  imageFitsTarget target image ∧ initial ≠ [] ∧ (∀ a ∈ initial, a.mass > 0) ∧ groupsAdmitted spec initial = true ∧
  ∃ branches : List (Atom × List Trace), branches.map Prod.fst = initial ∧
    (∀ p ∈ branches, CompleteAt mode world target image spec spec.source image.start p.1 p.2) ∧
    value = groupValues mode spec branches ∧ floorsMet value spec.floors = true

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

def observe (mode : Mode) (world : World) (target : Target) (image : Image) (spec : Contract)
    (source : List Clause) (pc : Nat) (atom : Atom) :
    Except Failure {ts : List Trace // CompleteAt mode world target image spec source pc atom ts} := do
  let safe ← if h : spec.invariant atom.state = true then
    pure (⟨(),h⟩ : {_u : Unit // spec.invariant atom.state = true})
    else throw .cutInvariant
  let row ← match h : image.rows[pc]? with
    | none => throw .missingCode
    | some row => pure (⟨row,h⟩ : {r // image.rows[pc]? = some r})
  match source with
  | [] =>
    if hcmd : row.val.command = none then
      if hex : row.val.exits = [] then
        if ha : spec.accept atom.state = true then
          pure ⟨_, by
            exact ⟨safe.property,row.val,row.property,hcmd,hex,ha,rfl⟩⟩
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
      if hnorm : kernelAdmitted mode k.val = true then
        let branches ← collect (activeOutcomes mode k.val) fun o => do
          if hdiv : branchRepresentable mode k.val atom o = true then
            let packet ← match h : deliveryAt target cmd.val o.report atom.pending with
              | none => throw .missingReport
              | some delivered => pure (⟨delivered,h⟩ :
                {r // deliveryAt target cmd.val o.report atom.pending = some r})
            let label := packet.val.1
            let exit ← match h : row.val.exits.filter (fun x => x.1 == label) with
              | [(name, nx)] =>
                if hl : name = label then
                  pure (⟨nx,by simpa [hl] using h⟩ :
                    {next // row.val.exits.filter (fun x => x.1 == label) = [(label,next)]})
                else throw .badBranch
              | _ => throw .badBranch
            let tails ← observe mode world target image spec rest exit.val
              {group := atom.group, state := o.state, mass := branchTag mode k.val atom o, pending := packet.val.2}
            pure (⟨{delivered:=label,pending:=packet.val.2,next:=exit.val,tails:=tails.val},
              ⟨packet.property,exit.property,hdiv,tails.property⟩⟩ :
                {r : Subrun //
                    deliveryAt target cmd.val o.report atom.pending = some (r.delivered,r.pending) ∧
                    row.val.exits.filter (fun x => x.1 == r.delivered) = [(r.delivered,r.next)] ∧
                    branchRepresentable mode k.val atom o = true ∧
                    CompleteAt mode world target image spec rest r.next
                      {group := atom.group, state := o.state, mass := branchTag mode k.val atom o, pending := r.pending} r.tails})
          else throw .invalidKernel
        pure ⟨branches.val.flatMap (fun p => prependAction cmd.val p.2), by
          exact ⟨safe.property,row.val,address.val,cmd.val,k.val,branches.val,row.property,
            address.property,cmd.property,permits_sound _ _ hperm,k.property,hnorm,
            branches.property.1,branches.property.2,rfl⟩⟩
      else throw .invalidKernel
    else throw .wrongCommand

def validateCertified (mode : Mode) (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) :
    Except Failure {v : List Int // Validated mode world target image spec initial v} := do
  let fits ← if ok : imageFitsTargetB target image = true then
    pure (⟨(),by
      cases h : target.maxRows with
      | none => simp [imageFitsTarget,h]
      | some n => simpa [imageFitsTarget,imageFitsTargetB,h] using ok⟩ :
      {_u : Unit // imageFitsTarget target image})
    else throw .targetStorageExceeded
  if hgroups : groupsAdmitted spec initial = true then
    if hnonempty : initial ≠ [] then
      if hpositive : (initial.all fun a => 0 < a.mass) = true then
        let branches ← collect initial (observe mode world target image spec spec.source image.start)
        let value := groupValues mode spec branches.val
        if hfloor : floorsMet value spec.floors = true then
          pure ⟨value,by
            refine ⟨fits.property, hnonempty, ?_, hgroups, branches.val, branches.property.1, branches.property.2, rfl, hfloor⟩
            intro a ha
            have h := (List.all_eq_true.mp hpositive) a ha
            exact of_decide_eq_true h⟩
        else throw .threshold
      else throw .invalidKernel
    else throw .invalidKernel
  else throw .invalidKernel

def validate (mode : Mode) (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) : Except Failure (List Int) :=
  (validateCertified mode world target image spec initial).map Subtype.val

theorem accepted_image_realizes (mode : Mode) (world : World) (target : Target) (image : Image)
    (spec : Contract) (initial : List Atom) (v : List Int)
    (h : validate mode world target image spec initial = .ok v) :
    Validated mode world target image spec initial v := by
  unfold validate at h
  generalize he : validateCertified mode world target image spec initial = proof at h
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
def need (p : Bool) (why : String) : Decode Unit := if p then pure () else throw why
def byName (xs : List (String × α)) (k : String) : Option α :=
  xs.findSome? fun (name, v) => if name == k then some v else none
private def parsed {α : Type} (x : Decode α) : Decode {a // x = .ok a} :=
  match x with
  | .error msg => .error msg
  | .ok a => .ok ⟨a,rfl⟩

def SmallInt (n : Int) : Prop := -9007199254740991 ≤ n ∧ n ≤ 9007199254740991

def ScalarDenotes (j : Json) : Scalar → Prop
  | .flag b => j = Json.bool b
  | .text a => j = Json.str a
  | .integer n => j.getInt? = .ok n ∧ SmallInt n

def parseScalar (j : Json) : Decode {v // ScalarDenotes j v} :=
  match j with
  | .bool b => .ok ⟨.flag b,rfl⟩
  | .str a => .ok ⟨.text a,rfl⟩
  | j =>
    match h : j.getInt? with
    | .ok n =>
      if safe : -9007199254740991 ≤ n ∧ n ≤ 9007199254740991 then
        .ok ⟨.integer n,h,safe⟩
      else .error "outside exact integer range"
    | .error _ => .error "expected a scalar"

def RawStateDenotes (j : Json) (s : State) : Prop :=
  ∃ rows : List ((String × Json) × (String × Scalar)),
   jentries j = .ok (rows.map Prod.fst) ∧ s = rows.map Prod.snd ∧
   ∀ r ∈ rows, r.1.1 = r.2.1 ∧ ScalarDenotes r.1.2 r.2.2

def stateOf (j : Json) : Decode {s // RawStateDenotes j s} := do
  let entries ← parsed (jentries j)
  let fields ← collect (R := fun (p : String × Json) (q : String × Scalar) =>
    p.1 = q.1 ∧ ScalarDenotes p.2 q.2) entries.val fun (name,v) => do
    let b ← parseScalar v
    pure ⟨(name,b.val),rfl,b.property⟩
  pure ⟨fields.val.map Prod.snd,⟨fields.val,by rw [fields.property.1]; exact entries.property,rfl,fields.property.2⟩⟩

def sameNames (a b : List String) : Bool := a.length == b.length && a.all b.contains
def distinctNames (a : List String) : Bool := a.eraseDups.length == a.length

def WeightDenotes (j : Json) (n : Nat) : Prop :=
  j.getStr? = .ok (toString n) ∧ (toString n).toNat? = some n

def checkedWeight (j : Json) : Decode {n // WeightDenotes j n} := do
  let word ← parsed j.getStr?
  match natural : word.val.toNat? with
  | some n =>
    if canonical : toString n = word.val then
      pure ⟨n, by simp only [WeightDenotes,canonical]; exact ⟨word.property,natural⟩⟩
    else throw "noncanonical mass"
  | none => throw "nondecimal mass"

def setFields (s patch : State) : State :=
  s.map fun (k, v) => (k, (byName patch k).getD v)

structure DrawLaw where
  sortName : String
  domain : Domain
  scale : Nat
  rows : List (Scalar × Nat)
  deriving Repr

structure SamplePort where
  slot : String
  source : String
  domain : Domain
  deriving Repr

structure ComponentStep where
  scale : Nat
  boundReads : List (String × String)
  boundWrites : List (String × String)
  reads : List String
  sample : Option SamplePort
  cases : List (State × Option (List Outcome))
  deriving Repr

-- Each participant reads the original state and (if declared) the sample
-- bound to its own input. The sample is not a state cell or a report.
def lookupCase (op : ComponentStep) (s draws : State) : Option Kernel := do
  let base ← op.boundReads.mapM fun (field, cell) =>
    (byName s cell).map fun b => (field, b)
  let input ← match op.sample with
    | none => some base
    | some p => (byName draws p.source).map fun v => (p.slot,v) :: base
  let [(_, some rows)] := op.cases.filter fun x =>
    x.1.length == input.length && x.1.all (fun (k,v) => byName input k == some v) | none
  pure {denominator:=op.scale,outcomes:=rows}

structure SyncStep where
  participants : List (String × ComponentStep)
  owner : Option String
  draws : List (String × DrawLaw)
  deriving Repr

def simultaneousWrites (parts : List (String × ComponentStep)) : List String :=
  parts.flatMap fun p => p.2.boundWrites.map Prod.snd

def productKernel (before draws : State) (owner : Option String) :
    List (String × ComponentStep) → Option Kernel
  | [] => some {denominator:=1,outcomes:=[{state:=[],report:="ack",mass:=1}]}
  | (component,p)::parts => do
    let left ← lookupCase p before draws
    let right ← productKernel before draws owner parts
    let rows := left.outcomes.flatMap fun x =>
      right.outcomes.map fun y =>
        { state := x.state ++ y.state, report := if owner == some component then x.report else y.report,
          mass := x.mass * y.mass }
    pure {denominator:=left.denominator*right.denominator,outcomes:=rows}

def drawAssignments : List (String × DrawLaw) → List (State × Nat)
  | [] => [([],1)]
  | (name,law)::rest =>
    (law.rows.filter fun p => p.2 > 0).flatMap fun (sample,n) =>
      (drawAssignments rest).map fun (values,w) => ((name,sample)::values,n*w)

def oneStep (sync : SyncStep) (before : State) : Option Kernel := do
  let scale := sync.draws.foldl (fun n d => n * d.2.scale) 1
  let componentScale := sync.participants.foldl (fun n p => n * p.2.scale) 1
  let chunks ← (drawAssignments sync.draws).mapM fun (draws,weight) => do
    let joint ← productKernel before draws sync.owner sync.participants
    if joint.denominator != componentScale then none else
    pure (joint.outcomes.map fun row =>
      {row with state:=setFields before row.state,mass:=weight*row.mass})
  pure {denominator:=scale*componentScale,outcomes:=chunks.flatten}

def DomainDenotes (sorts kind : Json) (domain : Domain) : Prop :=
  ∃ (name : String) (rows : List (Json × Scalar)), kind.getStr? = .ok name ∧
    (jitem sorts name).bind jarray = .ok (rows.map Prod.fst) ∧ domain.values = rows.map Prod.snd ∧
    domain.values ≠ [] ∧ domain.values.eraseDups.length = domain.values.length ∧
    domain.values.all (fun v => v.kind == domain.kind) = true ∧
    ∀ p ∈ rows, ScalarDenotes p.1 p.2

def checkDomain (sorts kind : Json) : Decode {d // DomainDenotes sorts kind d} := do
  let name ← parsed kind.getStr?
  let entries ← parsed ((jitem sorts name.val).bind jarray)
  let rows ← collect (R := ScalarDenotes) entries.val parseScalar
  match live : rows.val.map Prod.snd with
  | [] => throw "empty finite domain"
  | first :: rest =>
    let values := first :: rest
    if good : values.eraseDups.length = values.length ∧ values.all (fun v => v.kind == first.kind) = true then
      pure ⟨{kind:=first.kind,values}, by
        refine ⟨name.val,rows.val,name.property,?_,?_,by simp [values],good.1,good.2,rows.property.2⟩
        · rw [rows.property.1]; exact entries.property
        · exact live.symm⟩
    else throw "heterogeneous or duplicate finite domain"

def within (cells : CellDomains) (state : State) : Bool :=
  state.all fun (key, v) => ((byName cells key).map fun domain => domain.values.contains v).getD false

def scopeOf (cells : CellDomains) (links : List (String × String)) : CellDomains :=
  links.filterMap fun (localName, globalName) => (byName cells globalName).map fun d => (localName,d)

def inputScope (cells : CellDomains) (r : List (String × String)) (sample : Option SamplePort) : CellDomains :=
  scopeOf cells r ++ (sample.map fun p => [(p.slot,p.domain)]).getD []

def caseSpace (scope : CellDomains) : Nat :=
  scope.foldl (fun n (_, d) => n * d.values.length) 1

def casesWithin (cells scope : CellDomains)
    (cases : List (State × Option (List Outcome))) : Bool :=
  cases.all fun (args, choices) =>
    within scope args &&
    (choices.map fun rows => rows.all fun o => within cells o.state).getD true

def BindingDenotes (sorts : Json) (cells : List (String × Json)) (bind : Json)
    (raw : String × Json) (decoded : String × String) : Prop :=
  raw.1 = decoded.1 ∧ (∃ d, DomainDenotes sorts raw.2 d) ∧
  jtext bind raw.1 = .ok decoded.2 ∧
  ∃ declared, byName cells decoded.2 = some declared ∧ declared.getStr?.toOption = raw.2.getStr?.toOption

def InterfaceDenotes (sorts : Json) (cells : List (String × Json)) (bind op : Json)
    (role : String) (decoded : List (String × String)) : Prop :=
  ∃ rows : List ((String × Json) × (String × String)),
    (jitem op role).bind jentries = .ok (rows.map Prod.fst) ∧ decoded = rows.map Prod.snd ∧
    ∀ p ∈ rows, BindingDenotes sorts cells bind p.1 p.2

def parseInterface (sorts : Json) (cells : List (String × Json)) (bind op : Json)
    (role : String) : Decode {links // InterfaceDenotes sorts cells bind op role links} := do
  let slots ← parsed ((jitem op role).bind jentries)
  let checked ← collect (R := BindingDenotes sorts cells bind) slots.val fun (name, kind) => do
    let domain ← checkDomain sorts kind
    let link ← parsed (jtext bind name)
    match binding : byName cells link.val with
    | some actual =>
      if same : actual.getStr?.toOption = kind.getStr?.toOption then
        pure ⟨(name,link.val),rfl,⟨domain.val,domain.property⟩,link.property,actual,binding,same⟩
      else throw "ill-sorted binding"
    | none => throw "undeclared cell binding"
  pure ⟨checked.val.map Prod.snd,checked.val,by rw [checked.property.1]; exact slots.property,
    rfl,checked.property.2⟩

def PatchDenotes (wiring : List (String × String)) (j : Json) (patch : State) : Prop :=
  ∃ src : State, RawStateDenotes j src ∧
    src.mapM (fun p => (byName wiring p.1).map fun cell => (cell,p.2)) = some patch

def parsePatch (wiring : List (String × String)) (j : Json) :
    Decode {q // PatchDenotes wiring j q} := do
  let src ← stateOf j
  match h : src.val.mapM (fun p => (byName wiring p.1).map fun cell => (cell,p.2)) with
  | some resolved => pure ⟨resolved,src.val,src.property,h⟩
  | none => throw "write outside interface"

def FieldMassDenotes (mode : Mode) (j : Json) (field : String) (n : Nat) : Prop :=
  match mode with
  | .weighted => ∃ raw, jitem j field = .ok raw ∧ WeightDenotes raw n
  | .support => (jitem j field).isOk = false ∧ n = 1

def parseFieldMass (mode : Mode) (j : Json) (field : String) :
    Decode {n // FieldMassDenotes mode j field n} := do
  match mode with
  | .weighted =>
    let raw ← parsed (jitem j field)
    let n ← checkedWeight raw.val
    pure ⟨n.val,raw.val,raw.property,n.property⟩
  | .support =>
    if empty : (jitem j field).isOk = false then pure ⟨1,empty,rfl⟩
    else throw "weights not admitted in a support table"

def OutcomeDenotes (mode : Mode) (wiring : List (String × String)) (provider : Json)
    (j : Json) (row : Outcome) : Prop :=
  (∃ patch, jitem j "patch" = .ok patch ∧ PatchDenotes wiring patch row.state) ∧
  FieldMassDenotes mode j "mass" row.mass ∧
  ∃ label, jtext j "label" = .ok label ∧ row.report = (if provider == Json.null then "ack" else label)

def parseOutcome (mode : Mode) (wiring : List (String × String)) (provider j : Json) :
    Decode {row // OutcomeDenotes mode wiring provider j row} := do
  let patchSyntax ← parsed (jitem j "patch")
  let patch ← parsePatch wiring patchSyntax.val
  let mass ← parseFieldMass mode j "mass"
  let label ← parsed (jtext j "label")
  pure ⟨{state:=patch.val,report:=if provider == Json.null then "ack" else label.val,mass:=mass.val},
    ⟨patchSyntax.val,patchSyntax.property,patch.property⟩,
    mass.property,⟨label.val,label.property,rfl⟩⟩

def CaseDenotes (mode : Mode) (r : List String) (w : List (String × String)) (p : Json) (scale : Nat)
    (j : Json) (entry : State × Option (List Outcome)) : Prop :=
  (∃ args, jitem j "when" = .ok args ∧ RawStateDenotes args entry.1) ∧
  sameNames (entry.1.map Prod.fst) r = true ∧
  (((jitem j "disabled").bind Json.getBool? = .ok true ∧
    (jitem j "outcomes").isOk = false ∧ entry.2 = none) ∨
   (((jitem j "disabled").isOk = false ∨ (jitem j "disabled").bind Json.getBool? = .ok false) ∧
    ∃ rows : List (Json × Outcome),
     (jitem j "outcomes").bind jarray = .ok (rows.map Prod.fst) ∧
     entry.2 = some (rows.map Prod.snd) ∧ kernelAdmitted mode {denominator:=scale,outcomes:=rows.map Prod.snd} = true ∧
     ∀ p' ∈ rows, OutcomeDenotes mode w p p'.1 p'.2))

def parseLiveCase (mode : Mode) (r : List String) (w : List (String × String)) (p : Json) (scale : Nat)
    (j : Json) (args : State)
    (hargs : ∃ a, jitem j "when" = .ok a ∧ RawStateDenotes a args)
    (okNames : sameNames (args.map Prod.fst) r = true)
    (live : (jitem j "disabled").isOk = false ∨ (jitem j "disabled").bind Json.getBool? = .ok false) :
    Decode {row // CaseDenotes mode r w p scale j row} := do
  let data ← parsed ((jitem j "outcomes").bind jarray)
  let rows ← collect (R := OutcomeDenotes mode w p) data.val (parseOutcome mode w p)
  let outs := rows.val.map Prod.snd
  if norm : kernelAdmitted mode {denominator:=scale,outcomes:=outs} = true then
    pure ⟨(args,some outs),hargs,okNames,
      Or.inr ⟨live,rows.val,by rw [rows.property.1]; exact data.property,rfl,norm,rows.property.2⟩⟩
  else throw "unbalanced table"

def parseCase (mode : Mode) (r : List String) (w : List (String × String)) (p : Json) (scale : Nat)
    (j : Json) : Decode {row // CaseDenotes mode r w p scale j row} := do
  let argsJson ← parsed (jitem j "when")
  let args ← stateOf argsJson.val
  let hargs : ∃ a, jitem j "when" = .ok a ∧ RawStateDenotes a args.val :=
    ⟨argsJson.val,argsJson.property,args.property⟩
  if okNames : sameNames (args.val.map Prod.fst) r = true then
    match rawFlag : jitem j "disabled" with
    | .error _ => parseLiveCase mode r w p scale j args.val hargs okNames (Or.inl (by rw [rawFlag]; rfl))
    | .ok value =>
      match parsedFlag : value.getBool? with
      | .ok true =>
        if noOutcomes : (jitem j "outcomes").isOk = false then
          pure ⟨(args.val,none),hargs,okNames,
            Or.inl ⟨by simpa [rawFlag,Except.bind] using parsedFlag,noOutcomes,rfl⟩⟩
        else throw "disabled case has outcomes"
      | .ok false =>
        have hl : (jitem j "disabled").bind Json.getBool? = .ok false := by
          simpa [rawFlag,Except.bind] using parsedFlag
        parseLiveCase mode r w p scale j args.val hargs okNames (Or.inr hl)
      | .error _ => throw "invalid disabled flag"
  else throw "malformed argument row"

def DrawRowDenotes (j : Json) (row : Scalar × Nat) : Prop :=
  (∃ raw, jitem j "value" = .ok raw ∧ ScalarDenotes raw row.1) ∧
  (∃ raw, jitem j "mass" = .ok raw ∧ WeightDenotes raw row.2)

def DrawDenotes (sorts j : Json) (law : DrawLaw) : Prop :=
  ∃ (rawScale : Json) (rows : List (Json × (Scalar × Nat))),
    jtext j "sort" = .ok law.sortName ∧ DomainDenotes sorts (.str law.sortName) law.domain ∧
    jitem j "scale" = .ok rawScale ∧ WeightDenotes rawScale law.scale ∧ law.scale > 0 ∧
    (jitem j "weights").bind jarray = .ok (rows.map Prod.fst) ∧ law.rows = rows.map Prod.snd ∧
    law.rows.length = law.domain.values.length ∧
    (law.rows.map Prod.fst).eraseDups.length = law.rows.length ∧
    law.rows.all (fun r => law.domain.values.contains r.1) = true ∧
    law.rows.foldl (fun n r => n + r.2) 0 = law.scale ∧
    ∀ p ∈ rows, DrawRowDenotes p.1 p.2

def parseDraw (sorts j : Json) : Decode {law // DrawDenotes sorts j law} := do
  let kind ← parsed (jtext j "sort")
  let domain ← checkDomain sorts (.str kind.val)
  let rawScale ← parsed (jitem j "scale")
  let size ← checkedWeight rawScale.val
  let table ← parsed ((jitem j "weights").bind jarray)
  let entries ← collect (R := DrawRowDenotes) table.val fun row => do
    let raw ← parsed (jitem row "value")
    let value ← parseScalar raw.val
    let rawMass ← parsed (jitem row "mass")
    let mass ← checkedWeight rawMass.val
    pure ⟨(value.val,mass.val),⟨raw.val,raw.property,value.property⟩,⟨rawMass.val,rawMass.property,mass.property⟩⟩
  let rows := entries.val.map Prod.snd
  if ok : size.val > 0 ∧ rows.length = domain.val.values.length ∧
      (rows.map Prod.fst).eraseDups.length = rows.length ∧ rows.all (fun r => domain.val.values.contains r.1) = true ∧
      rows.foldl (fun n r => n + r.2) 0 = size.val then
    pure ⟨{sortName:=kind.val,domain:=domain.val,scale:=size.val,rows}, by
      refine ⟨rawScale.val,entries.val,kind.property,domain.property,rawScale.property,size.property,ok.1,
        ?_,rfl,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,entries.property.2⟩
      rw [entries.property.1]; exact table.property⟩
  else throw "incomplete or unbalanced named draw law"

def SupportDrawDenotes (sorts j : Json) (law : DrawLaw) : Prop :=
  ∃ rows : List (Json × Scalar),
    jtext j "sort" = .ok law.sortName ∧ DomainDenotes sorts (.str law.sortName) law.domain ∧
    (jitem j "scale").isOk = false ∧ (jitem j "weights").isOk = false ∧
    (jitem j "values").bind jarray = .ok (rows.map Prod.fst) ∧ law.scale = 1 ∧
    law.rows = rows.map (fun p => (p.2,1)) ∧ rows ≠ [] ∧
    (rows.map Prod.snd).eraseDups.length = rows.length ∧
    rows.all (fun p => law.domain.values.contains p.2) = true ∧
    ∀ p ∈ rows, ScalarDenotes p.1 p.2

def SourceLawDenotes (mode : Mode) (sorts j : Json) (law : DrawLaw) : Prop :=
  match mode with
  | .weighted => DrawDenotes sorts j law
  | .support => SupportDrawDenotes sorts j law

def parseSourceLaw (mode : Mode) (sorts j : Json) : Decode {law // SourceLawDenotes mode sorts j law} := do
  match mode with
  | .weighted => parseDraw sorts j
  | .support =>
    let kind ← parsed (jtext j "sort")
    let domain ← checkDomain sorts (.str kind.val)
    let data ← parsed ((jitem j "values").bind jarray)
    let rows ← collect (R := ScalarDenotes) data.val parseScalar
    if ok : (jitem j "scale").isOk = false ∧ (jitem j "weights").isOk = false ∧
        rows.val ≠ [] ∧ (rows.val.map Prod.snd).eraseDups.length = rows.val.length ∧
        rows.val.all (fun p => domain.val.values.contains p.2) = true then
      pure ⟨{sortName:=kind.val,domain:=domain.val,scale:=1,rows:=rows.val.map (fun p => (p.2,1))},by
        refine ⟨rows.val,kind.property,domain.property,ok.1,ok.2.1,?_,rfl,rfl,
          ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,rows.property.2⟩
        rw [rows.property.1]; exact data.property⟩
    else throw "invalid unweighted draw support"

structure LocalWire where
  component : String
  command : String
  source : Option String

def LocalWireDenotes (j : Json) (w : LocalWire) : Prop :=
  jarray j = .ok ([.str w.component,.str w.command] ++ (w.source.map fun n => [.str n]).getD [])

def parseLocalWire (j : Json) : Decode {w // LocalWireDenotes j w} :=
  match h : jarray j with
  | .ok [.str component,.str cmd] => .ok ⟨⟨component,cmd,none⟩,h⟩
  | .ok [.str component,.str cmd,.str draw] => .ok ⟨⟨component,cmd,some draw⟩,h⟩
  | _ => .error "invalid component reference"

def SampleDenotes (draws : List (String × DrawLaw)) (entry : Json)
    (source : Option String) (used : List String) (sample : Option SamplePort) : Prop :=
  match source with
  | none => (jitem entry "sample").isOk = false ∧ sample = none
  | some name =>
    ∃ law slot, byName draws name = some law ∧
      (jitem entry "sample").bind jarray = .ok [.str slot,.str law.sortName] ∧
      (!slot.isEmpty && !used.contains slot) = true ∧
      sample = some {slot,source:=name,domain:=law.domain}

def parseSample (draws : List (String × DrawLaw)) (entry : Json)
    (source : Option String) (used : List String) :
    Decode {s // SampleDenotes draws entry source used s} := do
  match source with
  | none =>
    if h : (jitem entry "sample").isOk = false then pure ⟨none,h,rfl⟩
    else throw "missing named draw binding"
  | some name =>
    match lawEq : byName draws name with
    | none => throw "missing declared draw law"
    | some law =>
      match argEq : (jitem entry "sample").bind jarray with
      | .ok [.str slot,.str sortName] =>
        if sortEq : sortName = law.sortName then
          if fresh : (!slot.isEmpty && !used.contains slot) = true then
            pure ⟨some {slot,source:=name,domain:=law.domain}, law,slot,lawEq,
              by simpa [sortEq] using argEq,fresh,rfl⟩
          else throw "sample aliases a read or write port"
        else throw "draw has wrong sort"
      | _ => throw "invalid sample port"

-- Omission means an incomplete law only when the author says so.
-- Disabled rows are still explicit and retain their original meaning.
def CaseCoverageDenotes (mode : Mode) (entry : Json) (present required : Nat) : Prop :=
  match jitem entry "openCases" with
  | .error _ => present = required
  | .ok (.bool true) => mode = .weighted ∧ present ≤ required
  | _ => False

def checkCaseCoverage (mode : Mode) (entry : Json) (present required : Nat) :
    Decode {_u : Unit // CaseCoverageDenotes mode entry present required} :=
  match h : jitem entry "openCases" with
  | .error _ =>
    if same : present = required then pure ⟨(),by simpa [CaseCoverageDenotes,h] using same⟩
    else throw "incomplete case table without explicit open cases"
  | .ok (.bool true) =>
    if fits : mode = .weighted ∧ present ≤ required then pure ⟨(),by simpa [CaseCoverageDenotes,h] using fits⟩
    else throw "too many local cases"
  | _ => throw "invalid open-case declaration"

def ParticipantDenotes (mode : Mode) (sorts : Json) (cells : List (String × Json))
    (domains : CellDomains) (modules wiring provider : Json) (draws : List (String × DrawLaw))
    (wire : Json) (entryOut : String × ComponentStep) : Prop :=
  let out := entryOut.2
  let scope := inputScope domains out.boundReads out.sample
  ∃ (selected : LocalWire) (bind entry : Json) (cases : List (Json × (State × Option (List Outcome)))),
    LocalWireDenotes wire selected ∧ selected.component = entryOut.1 ∧
    (jitem modules entryOut.1).bind (fun j => jitem j selected.command) = .ok entry ∧
    jitem wiring entryOut.1 = .ok bind ∧
    InterfaceDenotes sorts cells bind entry "read" out.boundReads ∧
    InterfaceDenotes sorts cells bind entry "write" out.boundWrites ∧
    SampleDenotes draws entry selected.source ((out.boundReads ++ out.boundWrites).map Prod.fst) out.sample ∧
    out.reads = scope.map Prod.fst ∧
    distinctNames (out.boundWrites.map Prod.snd) = true ∧
    FieldMassDenotes mode entry "scale" out.scale ∧ out.scale > 0 ∧
    (jitem entry "cases").bind jarray = .ok (cases.map Prod.fst) ∧ out.cases = cases.map Prod.snd ∧
    CaseCoverageDenotes mode entry out.cases.length (caseSpace scope) ∧
    (out.cases.map Prod.fst).eraseDups.length = out.cases.length ∧
    casesWithin domains scope out.cases = true ∧
    ∀ r ∈ cases, CaseDenotes mode out.reads out.boundWrites provider out.scale r.1 r.2

def parseParticipant (mode : Mode) (sorts : Json) (cells : List (String × Json)) (domains : CellDomains)
    (modules wiring provider : Json) (draws : List (String × DrawLaw)) (wire : Json) :
    Decode {step // ParticipantDenotes mode sorts cells domains modules wiring provider draws wire step} := do
  let selected ← parseLocalWire wire
  let component := selected.val.component
  let entry ← parsed ((jitem modules component).bind (fun j => jitem j selected.val.command))
  let bind ← parsed (jitem wiring component)
  let r ← parseInterface sorts cells bind.val entry.val "read"
  let w ← parseInterface sorts cells bind.val entry.val "write"
  let sample ← parseSample draws entry.val selected.val.source ((r.val ++ w.val).map Prod.fst)
  if writable : distinctNames (w.val.map Prod.snd) = true then
    let scale ← parseFieldMass mode entry.val "scale"
    if positive : scale.val > 0 then
      let cases ← parsed ((jitem entry.val "cases").bind jarray)
      let scope := inputScope domains r.val sample.val
      let reads := scope.map Prod.fst
      let pairs ← collect (R := CaseDenotes mode reads w.val provider scale.val) cases.val
        (parseCase mode reads w.val provider scale.val)
      let loaded := pairs.val.map Prod.snd
      let coverage ← checkCaseCoverage mode entry.val loaded.length (caseSpace scope)
      if total : (loaded.map Prod.fst).eraseDups.length = loaded.length ∧
          casesWithin domains scope loaded = true then
        pure ⟨(component,{scale:=scale.val,boundReads:=r.val,boundWrites:=w.val,reads,sample:=sample.val,cases:=loaded}), by
          refine ⟨selected.val,bind.val,entry.val,pairs.val,selected.property,rfl,entry.property,bind.property,
            r.property,w.property,sample.property,rfl,writable,scale.property,positive,
            ?_,rfl,coverage.property,total.1,total.2,pairs.property.2⟩
          rw [pairs.property.1]; exact cases.property⟩
      else throw "incomplete or duplicate cases"
    else throw "zero scale"
  else throw "conflicting writes"

def ProviderDenotes (j : Json) : Option String → Prop
  | none => j = Json.null
  | some component => j = Json.str component

def OwnerValid (parts : List (String × ComponentStep)) : Option String → Prop
  | none => True
  | some name => (parts.filter fun p => p.1 == name).length = 1

def namedDrawMode (syn : Json) : Bool :=
  (jtext syn "joint").toOption == some "named-draw-product"

def DrawModeDenotes (mode : Mode) (sorts syn : Json) (n : Nat) (draws : List (String × DrawLaw)) : Prop :=
  if namedDrawMode syn then
    ∃ rows : List ((String × Json) × (String × DrawLaw)),
      (jitem syn "draws").bind jentries = .ok (rows.map Prod.fst) ∧
      draws = rows.map Prod.snd ∧ draws ≠ [] ∧
      ∀ p ∈ rows, p.1.1 = p.2.1 ∧ SourceLawDenotes mode sorts p.1.2 p.2.2
  else
    draws = [] ∧ (jitem syn "draws").isOk = false ∧
      (n > 1 → jtext syn "joint" = .ok "product")

def checkProduct (syn : Json) (n : Nat) :
    Decode (Subtype (fun (_ : Unit) => n > 1 → jtext syn "joint" = .ok "product")) :=
  if many : n > 1 then
    match jtext syn "joint" with
    | .ok "product" => .ok ⟨(),fun _ => rfl⟩
    | _ => .error "joint product law required"
  else .ok ⟨(),fun premise => False.elim (many premise)⟩

def parseDrawMode (mode : Mode) (sorts syn : Json) (n : Nat) : Decode {ds // DrawModeDenotes mode sorts syn n ds} := do
  if isNamed : namedDrawMode syn = true then
    let raw ← parsed ((jitem syn "draws").bind jentries)
    let rows ← collect (R := fun (p : String × Json) (q : String × DrawLaw) =>
        p.1 = q.1 ∧ SourceLawDenotes mode sorts p.2 q.2) raw.val fun (name,j) => do
      let law ← parseSourceLaw mode sorts j
      pure ⟨(name,law.val),rfl,law.property⟩
    let ds := rows.val.map Prod.snd
    if live : ds ≠ [] then
      pure ⟨ds,by
        simp only [DrawModeDenotes,isNamed,↓reduceIte]
        refine ⟨rows.val,?_,rfl,live,rows.property.2⟩
        rw [rows.property.1]; exact raw.property⟩
    else throw "empty named draw law"
  else
    let product ← checkProduct syn n
    if absent : (jitem syn "draws").isOk = false then
      pure ⟨[],by
        simp [DrawModeDenotes,isNamed,absent]
        exact product.property⟩
    else throw "draws require the named joint law"

def drawNamesUsed (parts : List (String × ComponentStep)) : List String :=
  (parts.filterMap fun p => p.2.sample.map SamplePort.source).eraseDups

def SyncDenotes (mode : Mode) (sorts : Json) (cells : List (String × Json)) (domains : CellDomains)
    (modules wiring syn : Json) (step : SyncStep) : Prop :=
  ∃ (provider : Json) (parts : List (Json × (String × ComponentStep))),
    jitem syn "report" = .ok provider ∧ ProviderDenotes provider step.owner ∧
    (jitem syn "with").bind jarray = .ok (parts.map Prod.fst) ∧ step.participants = parts.map Prod.snd ∧
    step.participants ≠ [] ∧
    DrawModeDenotes mode sorts syn step.participants.length step.draws ∧
    sameNames (step.draws.map Prod.fst) (drawNamesUsed step.participants) = true ∧
    distinctNames (simultaneousWrites step.participants) = true ∧ OwnerValid step.participants step.owner ∧
    ∀ p ∈ parts, ParticipantDenotes mode sorts cells domains modules wiring provider step.draws p.1 p.2

def chooseOwner (p : Json) : Decode {owner // ProviderDenotes p owner} :=
  match p with
  | .null => .ok ⟨none,rfl⟩
  | .str a => .ok ⟨some a,rfl⟩
  | _ => .error "invalid report provider"

def checkOwner (parts : List (String × ComponentStep)) (o : Option String) :
    Decode (Subtype (fun (_ : Unit) => OwnerValid parts o)) :=
  match o with
  | none => .ok ⟨(),True.intro⟩
  | some name =>
    if h : (parts.filter fun p => p.1 == name).length = 1 then .ok ⟨(),h⟩
    else .error "ambiguous report provider"

def parseSync (mode : Mode) (sorts : Json) (cells : List (String × Json)) (domains : CellDomains)
    (modules wiring syn : Json) : Decode {step // SyncDenotes mode sorts cells domains modules wiring syn step} := do
  let provider ← parsed (jitem syn "report")
  let owner ← chooseOwner provider.val
  let rawParts ← parsed ((jitem syn "with").bind jarray)
  let joint ← parseDrawMode mode sorts syn rawParts.val.length
  let catalog ← collect (R := ParticipantDenotes mode sorts cells domains modules wiring provider.val joint.val)
    rawParts.val (parseParticipant mode sorts cells domains modules wiring provider.val joint.val)
  let parts := catalog.val.map Prod.snd
  have count : parts.length = rawParts.val.length := by
    simpa [parts] using congrArg List.length catalog.property.1
  if live : parts ≠ [] then
    let reportSource ← checkOwner parts owner.val
    if safe : distinctNames (simultaneousWrites parts) = true then
      if used : sameNames (joint.val.map Prod.fst) (drawNamesUsed parts) = true then
        pure ⟨{participants:=parts,owner:=owner.val,draws:=joint.val},by
          refine ⟨provider.val,catalog.val,provider.property,owner.property,?_,rfl,live,?_,used,
            safe,reportSource.property,catalog.property.2⟩
          · rw [catalog.property.1]; exact rawParts.property
          · rw [count]; exact joint.property⟩
      else throw "unused or missing draw at synchronization"
    else throw "conflicting writes"
  else throw "empty synchronization"

def CellDenotes (sorts : Json) (raw : String × Json) (cell : String × Domain) : Prop :=
  raw.1 = cell.1 ∧ DomainDenotes sorts raw.2 cell.2

abbrev LocalPort := String × String
abbrev PortEquation := LocalPort × LocalPort

def readLocalPort (j : Json) : Decode LocalPort := do
  match ← jarray j with
  | [.str component, .str slot] =>
    need (!component.isEmpty && !slot.isEmpty) "empty local port"
    pure (component, slot)
  | _ => throw "invalid local port"

def readPortEquation (j : Json) : Decode PortEquation := do
  match ← jarray j with
  | [a,b] => pure (← readLocalPort a, ← readLocalPort b)
  | _ => throw "invalid same-cell equation"

def portSort (sorts modules : Json) (port : LocalPort) : Decode String := do
  let ops ← (jitem modules port.1).bind jentries
  let kinds ← ops.flatMapM fun (_,op) =>
    ["read","write"].filterMapM fun face => do
      let fields ← (jitem op face).bind jentries
      (byName fields port.2).mapM Json.getStr?
  match kinds.eraseDups with
  | [kind] =>
    let _ ← checkDomain sorts (.str kind)
    pure kind
  | _ => throw "undeclared or multiply sorted same-cell port"

def nextPorts (edges : List PortEquation) (ports : List LocalPort) : List LocalPort :=
  (ports ++ edges.flatMap (fun (a,b) =>
    (if ports.contains a then [b] else []) ++ (if ports.contains b then [a] else []))).eraseDups

def namedAnchor (cells wiring : Json) (port : LocalPort) (kind : String) : Decode (Option String) := do
  match jitem wiring port.1 with
  | .error _ => pure none
  | .ok component =>
    let slots ← jentries component
    match byName slots port.2 with
    | none => pure none
    | some raw =>
      let cell ← raw.getStr?
      need ((jtext cells cell).toOption == some kind) "invalid same-cell anchor"
      pure (some cell)

def extendPort (wiring : Json) (port : LocalPort) (cell : String) : Decode Json := do
  let modules ← jentries wiring
  let slots ← (byName modules port.1).mapM jentries
  match byName (slots.getD []) port.2 with
  | some _ => pure wiring
  | none =>
    pure (Json.mkObj ((modules.filter fun p => p.1 != port.1) ++
      [(port.1, Json.mkObj ((slots.getD []) ++ [(port.2, .str cell)]))]))

-- This is checked by Lean from the authored world, never a completed JS copy.
-- Each supplied equation has a single sort. All original anchors reachable
-- by its edges must name exactly one cell, including for ports unused today.
def effectiveWiring (world : Json) : Decode Json := do
  let wiring ← jitem world "bind"
  match jitem world "sameCells" with
  | .error _ => pure wiring
  | .ok equations =>
    let _ ← jentries wiring
    let sorts ← jitem world "sorts"
    let cells ← jitem world "cells"
    let modules ← jitem world "modules"
    let edges ← (← jarray equations).mapM readPortEquation
    let ports := (edges.flatMap fun (a,b) => [a,b]).eraseDups
    let kinds ← ports.mapM fun p => do pure (p, ← portSort sorts modules p)
    for (a,b) in edges do
      need ((kinds.lookup a) == (kinds.lookup b)) "incompatible same-cell sorts"
    let claims ← kinds.mapM fun (p,kind) => do
      let reachable := (List.range ports.length).foldl (fun acc _ => nextPorts edges acc) [p]
      need ((nextPorts edges reachable).all reachable.contains) "unclosed same-cell class"
      let cells ← reachable.filterMapM fun q => namedAnchor cells wiring q kind
      match cells.eraseDups with
      | [cell] => pure (p,cell)
      | [] => throw "unresolved same-cell class"
      | _ => throw "conflicting same-cell anchors"
    claims.foldlM (fun w (p,c) => extendPort w p c) wiring

def WorldDenotes (mode : Mode) (j : Json) (value : World × CellDomains) : Prop :=
  ∃ (sorts modules wiring : Json) (fields : List ((String × Json) × (String × Domain)))
    (commands : List ((String × Json) × (String × SyncStep))),
    jtext j "semantics" = .ok mode.name ∧ jitem j "sorts" = .ok sorts ∧
    jitem j "modules" = .ok modules ∧ effectiveWiring j = .ok wiring ∧
    (jitem j "cells").bind jentries = .ok (fields.map Prod.fst) ∧ value.2 = fields.map Prod.snd ∧
    (∀ p ∈ fields, CellDenotes sorts p.1 p.2) ∧
    (jitem j "sync").bind jentries = .ok (commands.map Prod.fst) ∧
    (∀ pair ∈ commands, pair.1.1 = pair.2.1 ∧
      SyncDenotes mode sorts (fields.map Prod.fst) value.2 modules wiring pair.1.2 pair.2.2) ∧
    ∀ state command, value.1 state command = ((byName (commands.map Prod.snd) command).bind fun step => oneStep step state)

def parseWorld (mode : Mode) (j : Json) : Decode {w // WorldDenotes mode j w} := do
  let worldMode ← parsed (jtext j "semantics")
  if agree : worldMode.val = mode.name then
    have hm : jtext j "semantics" = .ok mode.name := by rw [worldMode.property,agree]
    let sorts ← parsed (jitem j "sorts")
    let cells ← parsed ((jitem j "cells").bind jentries)
    let fields ← collect (R := CellDenotes sorts.val) cells.val fun (name, kind) => do
      let d ← checkDomain sorts.val kind
      pure ⟨(name,d.val),rfl,d.property⟩
    let domains := fields.val.map Prod.snd
    let modules ← parsed (jitem j "modules")
    let wiring ← parsed (effectiveWiring j)
    let operations ← parsed ((jitem j "sync").bind jentries)
    let commands ← collect
      (R := fun (p : String × Json) (q : String × SyncStep) =>
        p.1 = q.1 ∧ SyncDenotes mode sorts.val cells.val domains modules.val wiring.val p.2 q.2)
      operations.val fun (name,syn) => do
        let op ← parseSync mode sorts.val cells.val domains modules.val wiring.val syn
        pure ⟨(name,op.val),rfl,op.property⟩
    pure ⟨((fun s name => (byName (commands.val.map Prod.snd) name).bind fun defn => oneStep defn s),domains), by
      refine ⟨sorts.val,modules.val,wiring.val,fields.val,commands.val,hm,sorts.property,modules.property,wiring.property,
        ?_,rfl,fields.property.2,?_,?_,fun _ _ => rfl⟩
      · rw [fields.property.1]; exact cells.property
      · rw [commands.property.1]; exact operations.property
      · rw [fields.property.1]; exact commands.property.2⟩
  else throw "world semantics does not match the selected interpretation"

def boolNames (domains : CellDomains) : List String :=
  (domains.filter fun p => p.2.kind == "bool").map Prod.fst


def ExitDenotes (raw : String × Json) (decoded : Report × Nat) : Prop :=
  raw.1 = decoded.1 ∧ raw.2.getNat? = .ok decoded.2 ∧ canonicalEventKey raw.1 = true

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
        if h : canonicalEventKey pair.1 = true then
          pure ⟨(pair.1,next.val),rfl,next.property,h⟩
        else throw "invalid event key"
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

def WireReportDenotes (j : Json) (wire : Report × DeliveryRule) : Prop :=
  (jitem j "delay").bind Json.getNat? = .ok wire.2.delay ∧
  wire.2.delay ≤ 9007199254740991 ∧ jtext j "raw" = .ok wire.1 ∧
  jitem j "report" = .ok ((wire.2.report.map Json.str).getD Json.null)

def DeliveryDenotes (j : String × Json) (entry : Command × List (Report × DeliveryRule)) : Prop :=
  j.1 = entry.1 ∧
  ∃ wires : List (Json × (Report × DeliveryRule)),
    jarray j.2 = .ok (wires.map Prod.fst) ∧ wires.map Prod.snd = entry.2 ∧
    distinctNames (entry.2.map Prod.fst) = true ∧
    ∀ p ∈ wires, WireReportDenotes p.1 p.2

def StorageDenotes (j : Json) (bound : Option Nat) : Prop :=
  match jitem j "maxRows" with
  | .error _ => bound = none
  | .ok v => ∃ n, v.getNat? = .ok n ∧ n ≤ 9007199254740991 ∧ bound = some n

def parseStorage (j : Json) : Decode {bound // StorageDenotes j bound} := do
  match h : jitem j "maxRows" with
  | .error _ => pure ⟨none,by simp [StorageDenotes,h]⟩
  | .ok v =>
    let n ← parsed v.getNat?
    if hn : n.val ≤ 9007199254740991 then
      pure ⟨some n.val, by simpa [StorageDenotes,h] using (show ∃ k, v.getNat? = .ok k ∧ k ≤ 9007199254740991 ∧ some n.val = some k from ⟨n.val,n.property,hn,rfl⟩)⟩
    else throw "instruction row bound outside exact range"

def TargetDenotes (j : Json) (target : Target) : Prop :=
  StorageDenotes j target.maxRows ∧
  ∃ (ports : List (Json × (String × Command))) (delivery : List ((String × Json) × (Command × List (Report × DeliveryRule)))),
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
  let storage ← parseStorage j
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
        let lag ← parsed ((jitem rule "delay").bind Json.getNat?)
        let raw ← parsed (jtext rule "raw")
        if bounded : lag.val ≤ 9007199254740991 then
          match h : jitem rule "report" with
          | .ok (.str report) =>
            pure ⟨(raw.val,{report:=some report,delay:=lag.val}),lag.property,bounded,raw.property,h⟩
          | .ok .null =>
            pure ⟨(raw.val,{report:=none,delay:=lag.val}),lag.property,bounded,raw.property,h⟩
          | _ => throw "invalid delivered report"
        else throw "report delay outside target profile"
      let labels := decoded.val.map Prod.snd
      if complete : distinctNames (labels.map Prod.fst) = true then
        pure ⟨(name,labels), by
          refine ⟨rfl,decoded.val,?_,rfl,complete,decoded.property.2⟩
          rw [decoded.property.1]; exact rules.property⟩
      else throw "ambiguous delivery"
    pure ⟨{commandForAddress:=byName actual,maxRows:=storage.val,delivery:=fun cmd raw =>
        (byName (deliveries.val.map Prod.snd) cmd).bind fun wires => byName wires raw}, by
      refine ⟨storage.property,addresses.val,deliveries.val,?_,unique.1,unique.2,addresses.property.2,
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

structure ValueTerm where
  kind : String
  eval : State → Option Scalar

inductive ValueDenotes (fields : CellDomains) : Json → ValueTerm → Prop where
  | constant {j v} : ScalarDenotes j v →
      ValueDenotes fields j {kind:=v.kind,eval:=fun _ => some v}
  | field {j k t d} : jarray j = .ok [Json.str "field",Json.str k,Json.str t] →
      byName fields k = some d → d.kind = t →
      ValueDenotes fields j {kind:=t,eval:=fun x => byName x k}

def parseValue (fields : CellDomains) (j : Json) : Decode {v // ValueDenotes fields j v} :=
  match h : jarray j with
  | .ok [Json.str "field",Json.str k,Json.str t] =>
    match hd : byName fields k with
    | some d =>
      if typed : d.kind = t then .ok ⟨_,ValueDenotes.field h hd typed⟩
      else .error "incorrect field sort"
    | none => .error "undeclared field"
  | _ => do
    let value ← parseScalar j
    pure ⟨_,ValueDenotes.constant value.property⟩

def valueEq (l r : ValueTerm) (x : State) : Bool :=
  match l.eval x,r.eval x with
  | some a, some b => a == b
  | _,_ => false

def valueLE (l r : ValueTerm) (x : State) : Bool :=
  match l.eval x,r.eval x with
  | some (.integer a), some (.integer b) => a ≤ b
  | _,_ => false

inductive PDenotes (fields : CellDomains) : Json → (State → Bool) → Prop where
  | literal (b) : PDenotes fields (.bool b) (fun _ => b)
  | field {j k} : FieldDenotes (boolNames fields) j k → PDenotes fields j (fun x => byName x k == some (.flag true))
  | negate {j p f} : jarray j = .ok [Json.str "not",p] → PDenotes fields p f →
      PDenotes fields j (fun x => !(f x))
  | combine {j : Json} {children : List (Json × (State → Bool))} (all : Bool) :
      jarray j = .ok (Json.str (if all then "and" else "or") :: children.map Prod.fst) →
      children.length ≥ 2 → (∀ p ∈ children, PDenotes fields p.1 p.2) →
      PDenotes fields j (fun x => if all then children.all (fun p => p.2 x) else children.any (fun p => p.2 x))
  | eq {j l r f g} : jarray j = .ok [Json.str "eq",l,r] → PDenotes fields l f → PDenotes fields r g →
      PDenotes fields j (fun x => f x == g x)

  | scalarEq {j l r f g} : jarray j = .ok [Json.str "eq",l,r] →
      ValueDenotes fields l f → ValueDenotes fields r g → f.kind = g.kind →
      PDenotes fields j (valueEq f g)
  | scalarLe {j l r f g} : jarray j = .ok [Json.str "le",l,r] →
      ValueDenotes fields l f → ValueDenotes fields r g → f.kind = "int" → g.kind = "int" →
      PDenotes fields j (valueLE f g)

inductive ScoreDenotes (fields : CellDomains) : Json → (State → Int) → Prop where
  | indicator {j p f} : jarray j = .ok [Json.str "indicator",p] → PDenotes fields p f →
      ScoreDenotes fields j (fun x => if f x then 1 else 0)
  | literal {j n} : j.getInt? = .ok n → SmallInt n → ScoreDenotes fields j (fun _ => n)

def specKeys (j : Json) : List String :=
  ["procedure","accept","score","floors"] ++ if (jitem j "invariant").isOk then ["invariant"] else []

def InvariantDenotes (fields : CellDomains) (j : Json) (f : State → Bool) : Prop :=
  match jitem j "invariant" with
  | .error _ => f = (fun _ => true)
  | .ok raw => PDenotes fields raw f

def SourceDenotes (fields : CellDomains) (j : Json) (spec : Contract) : Prop :=
  sameNames (((jentries j).toOption.getD []).map Prod.fst) (specKeys j) = true ∧
  InvariantDenotes fields j spec.invariant ∧
  (∃ accept, jitem j "accept" = .ok accept ∧ PDenotes fields accept spec.accept) ∧
  (∃ p, jitem j "procedure" = .ok p ∧ ProcedureDenotes p spec.source) ∧
  (∃ score, jitem j "score" = .ok score ∧ ScoreDenotes fields score spec.score) ∧
  ∃ fs : List (Json × Int), (jitem j "floors").bind jarray = .ok (fs.map Prod.fst) ∧
    spec.floors = fs.map Prod.snd ∧ ∀ p ∈ fs, p.1 = Json.str (toString p.2)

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

private def parseConnective (fields : CellDomains) (j : Json) (all : Bool) (terms : List Json)
    (shape : jarray j = .ok (Json.str (if all then "and" else "or") :: terms))
    (parse : (p : Json) → Decode {f // PDenotes fields p f}) : Decode {f // PDenotes fields j f} := do
  if size : terms.length ≥ 2 then
    let sub ← collect (R := PDenotes fields) terms parse
    have hc : sub.val.length = terms.length := by simpa using congrArg List.length sub.property.1
    pure ⟨_,PDenotes.combine all (by rw [sub.property.1]; exact shape) (hc.symm ▸ size) sub.property.2⟩
  else throw "expected at least two operands"

def parsePredicate (fields : CellDomains) : Nat → (j : Json) → Decode {f // PDenotes fields j f}
  | 0, _ => throw "predicate nesting limit"
  | depth + 1, j => do
    match j with
    | .bool b => pure ⟨_,PDenotes.literal b⟩
    | j =>
      match h : jarray j with
      | .ok [Json.str "field",Json.str k,Json.str "bool"] =>
        if member : (boolNames fields).contains k = true then
          pure ⟨_,PDenotes.field ⟨h,List.contains_iff_mem.mp member⟩⟩
        else throw "undeclared Boolean field"
      | .ok [Json.str "not",p] =>
        let sub ← parsePredicate fields depth p
        pure ⟨_,PDenotes.negate h sub.property⟩
      | .ok [Json.str "eq",l,r] =>
        match parseValue fields l,parseValue fields r with
        | .ok lhs,.ok rhs =>
          if agree : lhs.val.kind = rhs.val.kind then
            pure ⟨_,PDenotes.scalarEq h lhs.property rhs.property agree⟩
          else throw "incompatible equality operands"
        | _,_ =>
          let lhs ← parsePredicate fields depth l
          let rhs ← parsePredicate fields depth r
          pure ⟨_,PDenotes.eq h lhs.property rhs.property⟩
      | .ok [Json.str "le",l,r] =>
        let lhs ← parseValue fields l
        let rhs ← parseValue fields r
        if ints : lhs.val.kind = "int" ∧ rhs.val.kind = "int" then
          pure ⟨_,PDenotes.scalarLe h lhs.property rhs.property ints.1 ints.2⟩
        else throw "integer comparison required"
      | .ok (Json.str "and" :: terms) =>
        parseConnective fields j true terms h (parsePredicate fields depth)
      | .ok (Json.str "or" :: terms) =>
        parseConnective fields j false terms h (parsePredicate fields depth)
      | _ => throw "unsupported predicate form"

def parseScore (fields : CellDomains) (j : Json) : Decode {f // ScoreDenotes fields j f} := do
  match hn : j.getInt? with
  | .ok n =>
    if safe : -9007199254740991 ≤ n ∧ n ≤ 9007199254740991 then
      pure ⟨fun _ => n,ScoreDenotes.literal hn safe⟩
    else throw "score outside exact integer range"
  | .error _ =>
    match h : jarray j with
    | .ok [Json.str "indicator",p] =>
      let sub ← parsePredicate fields 64 p
      pure ⟨_,ScoreDenotes.indicator h sub.property⟩
    | _ => throw "expected integer score or indicator"

def parseInvariant (fields : CellDomains) (j : Json) :
    Decode {f // InvariantDenotes fields j f} := do
  match read : jitem j "invariant" with
  | .error _ => pure ⟨fun _ => true, by simp [InvariantDenotes, read]⟩
  | .ok raw =>
    let pred ← parsePredicate fields 64 raw
    pure ⟨pred.val, by simpa [InvariantDenotes, read] using pred.property⟩

def parseSpec (fields : CellDomains) (j : Json) : Decode {s // SourceDenotes fields j s} := do
  if ht : sameNames (((jentries j).toOption.getD []).map Prod.fst) (specKeys j) = true then
    let inv ← parseInvariant fields j
    let rawAccept ← parsed (jitem j "accept")
    let accept ← parsePredicate fields 64 rawAccept.val
    let p ← parsed (jitem j "procedure")
    let source ← parseSource p.val
    let scoreSyntax ← parsed (jitem j "score")
    let score ← parseScore fields scoreSyntax.val
    let fs ← parsed ((jitem j "floors").bind jarray)
    let parsedFloors ← collect (R := fun j f => j = Json.str (toString f)) fs.val fun j => do
      match j with
      | .str raw =>
        match raw.toInt? with
        | some floor =>
          if h : toString floor = raw then pure ⟨floor,congrArg Json.str h.symm⟩
          else throw "noncanonical floor"
        | none => throw "bad floor"
      | _ => throw "expected decimal floor"
    pure ⟨{source:=source.val,accept:=accept.val,invariant:=inv.val,score:=score.val,floors:=parsedFloors.val.map Prod.snd}, by
      refine ⟨ht,inv.property,⟨rawAccept.val,rawAccept.property,accept.property⟩,⟨p.val,p.property,source.property⟩,
        ⟨scoreSyntax.val,scoreSyntax.property,score.property⟩,parsedFloors.val,?_,rfl,parsedFloors.property.2⟩
      rw [parsedFloors.property.1]
      exact fs.property⟩
  else throw "unsupported specification clause"

def AtomDenotes (names : CellDomains) (j : Json) (a : Atom) : Prop :=
  (jitem j "g").bind Json.getNat? = .ok a.group ∧
  (∃ source, jitem j "x" = .ok source ∧ RawStateDenotes source a.state) ∧
  sameNames (a.state.map Prod.fst) (names.map Prod.fst) = true ∧ within names a.state = true ∧
  a.pending = [] ∧ ∃ w, jitem j "w" = .ok w ∧ WeightDenotes w a.mass

def InitialDenotes (names : CellDomains) (j : Json) (atoms : List Atom) : Prop :=
  ∃ rows : List (Json × Atom), jarray j = .ok (rows.map Prod.fst) ∧
    atoms = rows.map Prod.snd ∧ ∀ p ∈ rows, AtomDenotes names p.1 p.2

def decodeInitial (names : CellDomains) (j : Json) : Decode {xs // InitialDenotes names j xs} := do
  let population ← parsed (jarray j)
  let pairs ← collect (R := AtomDenotes names) population.val fun atom => do
    match hg : (jitem atom "g").bind Json.getNat? with
    | .ok g =>
      let source ← parsed (jitem atom "x")
      let state ← stateOf source.val
      if total : sameNames (state.val.map Prod.fst) (names.map Prod.fst) = true ∧ within names state.val = true then
        let w ← parsed (jitem atom "w")
        let mass ← checkedWeight w.val
        pure ⟨{group:=g,state:=state.val,mass:=mass.val,pending:=[]},hg,⟨source.val,source.property,state.property⟩,
          total.1,total.2,rfl,⟨w.val,w.property,mass.property⟩⟩
      else throw "incomplete initial state"
    | _ => throw "missing or invalid initial group"
  pure ⟨pairs.val.map Prod.snd,pairs.val,by rw [pairs.property.1]; exact population.property,rfl,pairs.property.2⟩

def flavorAdmitted (j : Json) (mode : Mode) : Bool :=
  match mode with
  | .weighted => (jtext j "interpretation").toOption == some "exact"
  | .support => ["exact","outer"].contains ((jtext j "interpretation").toOption.getD "")

def ModeDenotes (j : Json) (mode : Mode) : Prop :=
  jtext j "semantics" = .ok mode.name ∧ flavorAdmitted j mode = true

def selectMode (j : Json) : Decode {m // ModeDenotes j m} := do
  let chosen ← match h : jtext j "semantics" with
    | .ok "weighted" => pure (⟨Mode.weighted,h⟩ : {m : Mode // jtext j "semantics" = .ok m.name})
    | .ok "support" => pure (⟨Mode.support,h⟩ : {m : Mode // jtext j "semantics" = .ok m.name})
    | _ => throw "unsupported world semantics"
  if ok : flavorAdmitted j chosen.val = true then pure ⟨chosen.val,chosen.property,ok⟩
  else throw "unsupported interpretation profile"

def ObjectiveDenotes (mode : Mode) (source : Json) (spec : Contract) : Prop :=
  match mode with
  | .weighted => True
  | .support => (jitem source "score").bind Json.getInt? = .ok 0 ∧
      spec.floors.all (· == 0) = true

def checkObjective (mode : Mode) (source : Json) (spec : Contract) :
    Decode {_u : Unit // ObjectiveDenotes mode source spec} :=
  match mode with
  | .weighted => .ok ⟨(),True.intro⟩
  | .support =>
    match h : (jitem source "score").bind Json.getInt? with
    | .ok 0 =>
      if zero : spec.floors.all (· == 0) = true then .ok ⟨(),h,zero⟩
      else .error "support has no quantitative floors"
    | _ => .error "support has no weighted score"

def RawSourceRealizes (bundle : Json) (value : List Int) : Prop :=
  ∃ mode world names source spec target image initial, ModeDenotes bundle mode ∧
    (∃ rawWorld, jitem bundle "worldDescription" = .ok rawWorld ∧ WorldDenotes mode rawWorld (world,names)) ∧
    jitem bundle "specification" = .ok source ∧ SourceDenotes names source spec ∧ ObjectiveDenotes mode source spec ∧
    (∃ rawTarget, jitem bundle "target" = .ok rawTarget ∧ TargetDenotes rawTarget target) ∧
    (∃ rawImage, jitem bundle "image" = .ok rawImage ∧ ImageDenotes rawImage image) ∧
    (∃ rawInitial, jitem bundle "initial" = .ok rawInitial ∧ InitialDenotes names rawInitial initial) ∧
    Validated mode world target image spec initial value

def certifyJson (bundle : Json) : Decode {v // RawSourceRealizes bundle v} := do
  let mode ← selectMode bundle
  let rawWorld ← parsed (jitem bundle "worldDescription")
  let material ← parseWorld mode.val rawWorld.val
  let source ← parsed (jitem bundle "specification")
  let spec ← parseSpec material.val.2 source.val
  let objective ← checkObjective mode.val source.val spec.val
  let rawTarget ← parsed (jitem bundle "target")
  let target ← parseTarget rawTarget.val
  let rawImage ← parsed (jitem bundle "image")
  let image ← parseImage rawImage.val
  let rawInitial ← parsed (jitem bundle "initial")
  let initial ← decodeInitial material.val.2 rawInitial.val
  let validated ← (validateCertified mode.val material.val.1 target.val image.val spec.val initial.val)
    |>.mapError (fun failure => reprStr failure)
  pure ⟨validated.val, ⟨mode.val,material.val.1,material.val.2,source.val,spec.val,target.val,image.val,initial.val,mode.property,
    ⟨rawWorld.val,rawWorld.property,material.property⟩,source.property,spec.property,objective.property,⟨rawTarget.val,rawTarget.property,target.property⟩,
    ⟨rawImage.val,rawImage.property,image.property⟩,⟨rawInitial.val,rawInitial.property,initial.property⟩,validated.property⟩⟩

def checkJson (bundle : Json) : Decode (List Int) := (certifyJson bundle).map Subtype.val

theorem accepted_json_realizes_authored_source (bundle : Json) (value : List Int)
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
    (← IO.getStdout).putStrLn ("validated " ++ String.intercalate " " (score.map toString))
    pure 0
  | .error reason =>
    (← IO.getStderr).putStrLn ("rejected " ++ reason)
    pure 1
