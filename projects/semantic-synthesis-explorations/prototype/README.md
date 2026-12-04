# Finite source-to-controller prototype

This prototype uses one compiler and event runtime for two development fixtures and a separately selected published transfer. The fixtures supply a finite world, one specification, and target command bindings. They do not supply the controller.

```sh
cd projects/semantic-synthesis-explorations/prototype
node check.mjs
node check-buridan.mjs
node check-target.mjs
node check-sqlite.mjs
```

No package install is required. The checks were run with Node 24.

## Portable job and controller

The [portable entry point](portable.mjs) accepts a UTF-8 JSON job with `worldDescription`, `specification`, `target`, `semantics`, `interpretation`, and `initial`. Each initial atom supplies `x` (state), `g` (scenario index), and `w` (positive decimal-string mass). It uses the existing checked world and specification presentations. A file cannot import host callbacks or supply its own premise identifiers.

```sh
node portable.mjs compile job.json > image.json
# For a declared shared-row target, use the optional external solver:
# node portable.mjs compile job.json --table > image.json
node portable.mjs check job.json image.json
node portable.mjs run job.json image.json
```

Compile writes a portable image only after the installed-image check accepts it. Check reads the original job and the saved image; it does not search for a policy. The image binds to the exact job bytes, so even a formatting edit requires rebinding. This is not proof of the world model, authentication, or a reason to trust a modified controller.

The stream runner rechecks the image before emitting an address. It prints `{"status":"command","address":"…","step":0}` and waits for one line such as `{"delivered":["bad"]}`. A driver must actually realize the declared command and delivery semantics. The runner never executes a shell command, connects to a device, or infers a missing observation. Unsupported vectors stop the stream. The portable runner uses the JavaScript installed checker; it does not package registered opaque providers or a Lean-certified runtime.

Run `node check-buridan.mjs --portable` or `node check-mastermind.mjs --portable` for complete file-to-runtime checks. Separate oracles replay what was compiled, live test drivers respond to emitted addresses, and the runner refuses a different input file or an invalid image before issuing its first command.

The [runtime guard](installed-stream.mjs) checks admissible delivery at the reached history, not only in the current instruction row. This distinction matters for compact images whose rows combine exits used in different histories. The verifier derives a private report tree from the original model when installing the image. The tree lives on the host, outside the target instruction-row allowance; this does not establish a bound on standalone runtime memory or authenticate supplied observations.

In [the native compact SQLite check](check-table.mjs), the first commit can report uncertainty and the retry cannot. The two commits reuse the same instruction. An injected second uncertain result would pass a bare row lookup, but the guarded stream refuses it and emits no further command. The actual direct SQLite replay still succeeds. The portable file test also builds, checks and streams a compact controller for the existing manufacturing support model.

## Checking a proposed controller without rerunning search

`node portable.mjs accept JOB PROPOSAL > IMAGE` accepts an external data-only proposal in the same `{start, rows}` image representation used by this target. The proposal does not supply a score, premise receipt, policy code, or extra device capabilities. [The original-model checker](verify-installed.mjs) checks authored commands, delivered observations, effects and results, derives the score and binds the exact job. It does not substitute a controller synthesized elsewhere. An accepted image uses the ordinary `check` and `run` paths. The JavaScript API `checkProposedImage(input, proposal)` also supports the registered effect-analysis providers available to ordinary checking.

A missing branch after an admitted report produces a typed continuation demand at the reached instruction, with its observed prefix and the authored continuation's surface choices. These are not certified controls or a guarantee that filling the branch will succeed. Unavailable effect evidence stays uncertified. This is a checker/proposer interface, not an LLM integration, a completeness claim about search, or authorization to treat a modeled transition as physical truth.

`node check-proposed-image.mjs` exercises checked values, continuation demands, effect evidence, stale premises, and accepting and running the same proposed image through the portable interface.

## Open controller assemblies with shared effects

An `open-controller-assembly` job verifies **fixed local controllers** against
one original finite component world. It reuses the existing exact support
world description and assertion language. It does not wrap each controller
as a sealed operation, synthesize an assembly, or assume its local certificates
compose. The [composition argument and checker proof](Open_Controller_Assembly.tex)
separate those claims; [the independent checker](open-assembly.mjs) explores
all original shared effects and all declared schedules.

The job has `kind`, `worldDescription`, `initial`, `target` and `specification`.
Each initial entry is `{x,delivered}`, with one ordered label list per actor.
The specification is `{invariant,accept,completion}` using the existing
assertions and `completion: "safety"` or `"sure"`. Safety permits infinite
execution but rejects nonterminal deadlock; sure additionally rejects
reachable cycles. Neither adds fairness or a wall-clock bound.

The target is `{actors,protocol,delivery}`. Each actor has an `id` and a
`ports` object mapping permitted operations to native addresses. The protocol
has `start` and `rows`; each row has `grants: {actor:nextProtocolRow}` and
`events: [{name,op,next}]` for uncontrollable native events. Ready actors are
scheduled externally; an offered command is chosen by that actor's own row.
An environment event with no native outcome is disabled, not an erased
possible transition. All enabled events remain in the check.

`delivery[op]` gives `{raw,alternatives}` rows. Each alternative is a whole
array of `{actor,report,delay}` messages, preserving joint dependence.
Delay counts subsequent global native-command completions. Old pending
messages advance before the new tuple is appended; delivered messages retain
that order. No report of silence or hidden state is added.

The proposal is `{kind: "local-controller-assembly/v1", actors: {id:program}}`.
A program has `start` and `rows`; each row has `{command,after,on,final}`.
`command` is a permitted logical operation or `null` (waiting); `after` is
the row entered at issue, or `null` when waiting. `on` maps actual local
report labels to rows. A final row issues no command and may react only to
final rows. Peer reports never drive that actor unless expressly delivered
to it. Peer commands can run while an earlier report is pending.

```
node portable.mjs accept JOB PROPOSAL > IMAGE
node portable.mjs check JOB IMAGE
node portable.mjs run JOB IMAGE
node check-open-assembly.mjs --portable
```

`compile` requires a sketch via the `synthesize` command below. `accept` and `check`
verify the model, not whether the driver can recognize completion. Before
any dispatch, `run` separately checks that completed-cut state pairs with
the same initial deliveries and sequence of grants/events and joint deliveries
agree on quiescence. In particular, a hidden native event may be possible
on one branch but absent on a terminal branch with the same trace. If so,
installation is unresolved on this target, even if semantic sure completion
was verified. Exceeding the independent observation-pair budget is unresolved
without such a witness. No stop report or observation of silence is inferred.

The installed runtime initially waits for `{"initial":[...]}`. It then lists
available local addresses and declared uncontrollable event names without
selecting one. The event names do not assert hidden native enabledness. `{"grant":"actor"}` emits
that actor's command; `{"event":"name"}` records an externally occurring
event without emitting a command. The driver replies with
`{"delivered":[...]}`, ordered by declared actors. Original-law guards reject
inconsistent input; they neither fabricate reports nor alter local choices.
The artifact binds the original job bytes and installation snapshots inputs.

The checker handles finite plant sorts, finite local programs and bounded
report-delay queues for an unbounded number of command steps. It reports an
exploration budget as unresolved. Missing delivery laws likewise stay open;
a concrete violation refutes only the proposed assembly. Native commands
are atomic at these cuts. No overlapping continuous effects, quantitative
probability claim, distributed deployment, physical hot swap or device validation
is established. The same finite component interpreter is reused; mixing
rational, counter or stochastic-runner controllers needs further laws.

#### Proof scopes and private policy sketches

The [theorem and executable boundary](Open_Assembly_Reasoning.tex) splits
two analyses. For fixed local programs, use
[open-assembly-projection.mjs](open-assembly-projection.mjs):
* `generateProjectionCertificate(job,image,scopes,options)` finds the
  least inductive region expressible by the listed projections, or
  derives a bad point using original steps and projection recombinations.
  Proof coordinates are `plant:<cell>`, `protocol`, `memory:<actor>`,
  and `pending` (the whole ordered addressed queue). Each scope is
  a list of coordinates. No proof coordinate becomes a sensor.
* `replayProjectionCertificate(job,image,scopes,certificate,options)`
  checks initial inclusion, original-step closure and finite safety for
  a factor cover, or checks the obstruction derivation directly.
  `classifyProjectionObstruction(...)` additionally runs the original
  fixed-image verifier. A bad recombination can refute the proof format
  while the actual controller passes. A native countertrace separately
  refutes the fixed tuple. Neither rules out other controllers.
  Finite carrier/work budgets and missing original laws are unresolved.

To synthesize a tuple, pass an `open-local-sketch/v1` whose `actors`
map has one `{start,rows}` program per declared actor. Each row has
`{final,issues,reports}`: `issues` is the allowed list of
`{command,after}` pairs, including the null/null wait if permitted;
`reports` maps selected addressed labels to allowed next rows.
Unconstrained addressed labels can go to any valid local row; final
rows cannot reactivate. Synthesis consults only those choice slots
the original joint graph actually demands. A chosen slot is fixed for
all equal actor/row/label indices. The emitted ordinary image is checked
and installed without a resolver or a proof certificate.

```
node portable.mjs synthesize JOB SKETCH > IMAGE
node portable.mjs check JOB IMAGE
node portable.mjs run JOB IMAGE
node check-open-assembly-reasoning.mjs --portable
```

Programmatic `synthesizeOpenAssembly(job,sketch,options)` returns
the image and both acceptance results, or structured diagnostics.
`no-installable-policy-in-local-sketch` means the exact declared
finite grammar was exhausted relative to this target and install
interface. It can include a tuple that is semantically valid but
cannot signal completion with the supplied observations. A search
budget, install analysis budget, or unresolved source law is not
a negative verdict. Neither a factor invariant nor finite grammar
exhaustion establishes fairness, physical timing, unrestricted
distributed synthesis, or a hardware result.

#### Derive local memory from a native report hierarchy

`node portable.mjs compile JOB > IMAGE` now supports a scoped memory-deriving
solver for `open-controller-assembly`. The explicit `synthesize JOB SKETCH`
route is unchanged for a caller who wants a private-row grammar or whose
interaction is outside the new profile. The image, `check` and `run`
semantics are the ordinary original-law open assembly, not a game runner.

This is a provisional source profile of the current finite interpreter, not a
requirement on the general world-modeling language. The profile attaches to
interpreted native cuts, reports, and authority; other source presentations
would have to supply those facts through their own justified semantics.

The solver derives a finite nested knowledge game from the authored plant,
scheduler and joint report law, following the [epistemic tracking
construction](https://doi.org/10.4230/LIPIcs.FSTTCS.2011.387). It explores
current prescriptions, not row tables of guessed size. It emits one local
program per actor; that program sees only its actual ordered packets and
uses no centralized coordinator. It then passes the same emitted image to
the original fixed-image checker and terminal-observability preflight.

This is exact finite support and **sure completion**, with the following
checked profile. Each open grant must be answered by its actor, and the
original scheduler still selects only one native move. Terminality
is grant-free, pending-free and with no enabled uncontrollable event.
At each original cut, including initialization, every actor must actually
receive the same closing label as the last report. The least-informed
actor receives only that label. The full words above it must form a fixed
erasure-projection hierarchy. The closing label also determines who issued
the command (or no issue) and whether this is terminal. The compiler infers
a candidate order from actual report alphabets and checks the whole
supported native envelope, retaining recipient, order, pending deliveries
and allowed alternatives. It does not invent a clock, finality report,
event name, peer message, issue permission, initiative, or fairness.

`no-policy-in-framed-hierarchy` is a complete negative for that forced
grant/terminal profile after full analysis, without a row count or horizon
premise. It does not rule out a controller that suppresses an offered
grant or chooses its own early finality, a dynamic hierarchy or another
interface. An unrecognized information structure gives
`outside-framed-hierarchy`; unknown native law, explored state/prescription
budget, target row capacity or failure of native certification gives
`epistemic-open-synthesis-unresolved`. Native installability is separate
from winning existence. There is no scalability or probabilistic claim.

Use `synthesizeEpistemicOpenAssembly(job,options)` for the diagnostics
and `node check-epistemic-open-synthesis.mjs` for structural conformance
and portable compile/check/run. The [reduction and proof](Epistemic_Native_Synthesis.tex)
compare static, dynamic and recurring hierarchy without assuming
an elapsed round is observable just because a game is synchronous.

#### Live revision at an actual completed cut

[The handoff theorem, limits, and original-law realization](Live_Open_Assembly_Handoff.tex)
separate an admissible running cut from a fresh start and from terminal
quiescence. An optional in-process host capability enables one revision:

```js
const authority = Symbol(); // Keep this unshared with ordinary drivers.
const stream = installOpenAssembly(job, image, {
  liveRevision: {authority, actors: replaceableActorIds},
});
// During this same execution, after a completed native step:
const cut = stream.revisionCut(authority);
const result = stream.revise(authority, cut.ticket, {
  actors: {/* actor id: {program, migrate} */},
});
```

The code sketch omits checking `ready` and `live-revision-cut` before
their respective use. `migrate` has one target row per old row of that
actor, and must preserve finality of already final rows. The new program's
declared start is not replayed. The driver does not send a post-state,
initial observation, phase, report, or new world/specification as part
of revision. The stream retains the old observed frontier, native state,
protocol state, ordered pending reports, unchanged actors, and original
mission. Only the selected private rows and code change.

A native begin invalidates the cut ticket. The preflight and commit are in
one serialized in-process call; the host must actually honor that serialization
and authentic driver delivery. A pending report from a completed primitive
does not disqualify a cut; a primitive whose completion has not been
reported does. The unmodified original-law verifier checks the new suffix
from every still-possible live state before activation, and the original
installation rule separately checks terminal observability. No automatic
transition controller, new operating permissions, external pause or
deadline is implied.

`live-revision-refused` can report missing authority, an invalid or stale
cut, a concrete continuation violation, or ambiguous terminality.
`live-revision-unresolved` means the proposed handoff was not established,
e.g. because an authored law or proof capacity is missing. These outcomes
do not install a new program and do not prove that no other revision works.
The ordinary portable `run` stream has no revision authority.

Run `node check-live-open-assembly.mjs` for the structural live cut,
inherited-report and native-debt test, plus preserved-old-program,
authority, freshness and observable-completion refusals.

#### Open runner summaries for interleaved synthesis

The [open-cut substitution argument](Interleaved_Open_Runner_Summaries.tex)
separates a summary of private runner state from a sealed first-return
law. The [compiler](open-runner-summary.mjs) uses a verified quotient of
a fixed lower runner in upper sketch search, then restores and checks the
original runner against the original job before dispatch. Every native
lower primitive and peer cut remains present, with the original grant,
addressed delivery, timing by completed steps, and shared effects.

An `open-runner-assembly` source supplies five fields:

* `kind`, and `assembly`, the original `open-controller-assembly`
  job with all participants, native laws, target and specification.
* `runner: {actor,program}`, the fixed original local program and its
  native actor. This profile requires a total lower program on its
  actually declared addressed report alphabet.
* `upperSketch`, an `open-local-sketch/v1` over every other actor.
  Lower memory is not an observation of any other actor.
* `summary`, either a separately derived, checked open-cut runner
  summary or null to derive one. `deriveOpenRunnerSummary(assembly,runner)`
  and `replayOpenRunnerSummary(assembly,runner,summary)` expose the
  separate proof interface. It preserves command and finality and
  commutes with own issue and addressed report transitions.

```
node portable.mjs compile JOB > IMAGE
node portable.mjs check JOB IMAGE
node portable.mjs run JOB IMAGE
node check-open-runner-summary.mjs --portable
```

The stream uses the original assembly's initial, grant/event and
addressed-delivery protocol. The summary has no adapter authority to
perform a native act and supplies no additional observation. It binds
the exact lower source, native world, its ports, joint delivery law,
and addressed alphabet. A changed peer policy or scheduler can reuse
the same witness when those bound laws agree; a changed interim
effect or report interpretation must not borrow it.

Independent acceptance checks the exact original lower program,
upper sketch and original primitive product. Terminal observability
is still a separate installation gate. A failed original candidate,
incomplete native law, stale summary and search without a candidate
are not an impossibility result for the original task. All reachable
lower cuts remain: the check reports a reduction of private
distinctions in the analysis, not fewer issued commands, a wall-clock
guarantee, or faster planning.

## Passive observation design for an authored native assembly

The [causal interface theorem](Causal_Observation_Interfaces.tex) separates
knowing a fact at the next action from receiving the same packet eventually.
The [design compiler](observation-design.mjs) selects from supplied passive
routing choices and verifies the emitted controller on the selected original
interface. It does not discover sensors, world laws or new permissions.

A `passive-observation-design` source contains `kind`, the original
`assembly` job, its `sketch`, and a `family`. The family declares
`contract: "passive-copy-at-completed-cuts"`, a vector `capacities`,
and `modules`. Each module is `{name,pickup,options}` where the pickup
is an existing actor's emitted packet stream. Each option is
`{name,route,use}`. The resource vector `use` has the same keys as the
capacities. A null route copies nothing; `{to,labels,delay}` copies only
those original labels to the named recipient with the additional number
of completed steps specified by delay. The source author supplies these
realizable choices, not hypothetical peeks at hidden state.

Compose options by choosing one per module and checking shared capacities.
Routing appends ordered copies to the original joint delivery alternative
without splitting it or feeding copies into other taps. Native dynamics,
commands, grants, original packet deliveries and the mission stay as
authored. Initial injections, active sensor effects and congestion not
represented by the declared passive law are outside this profile.
The upper sketch's constraints on present report labels are unchanged;
constraints on physically absent labels have no use.

```
node portable.mjs compile JOB > BUNDLE
node portable.mjs check JOB BUNDLE
node portable.mjs run JOB BUNDLE INDEX
node check-observation-design.mjs --portable
```

Use a zero-based index to install one verified option when a bundle has
several. The driver is the original assembly stream; no information
about the chosen proof or unobserved packets is passed to a participant.
Rechecking a bundle verifies the listed choices, not the completeness
of its search metadata. The compiler reports the Pareto cost front
only within the supplied designs and local grammar. Pruning is by
shared capacities, equal derived native delivery laws, and strict
dominance by a verified design. Budgets and unresolved branches leave
a partial front of confirmed choices.

`compareObservationDesignPrefixes(raw,left,right)` can return paired
prefix witnesses of failed exact reconstruction in both directions.
These are actor-private ordered observation and issue histories at
actual aligned decision cuts under the checked images, not an order
defined by cost or eventual message sets. Absence of a witness does
not certify a decoder. `diagnoseObservationDesign(raw)` separately
checks an optimistic effect reachability graph for sure-completion
jobs. If no allowed effect can reach the goal even after removing
the information/readiness limits, the obstruction is not missing
observations. An optimistic path does not diagnose information need,
safety, or implementability.

## Held affine lotteries: one executable, two kinds of reasoning

The [gluing theorem and score proof](Gluing_Native_Reasoning.tex) separate
joining witness fibers over a native execution from projecting two
successful searches onto the same command label. The
[held-stochastic compiler/checker](held-stochastic.mjs) derives both
sure inter-cut safety and a lower bound on stochastic service for one
emitted deterministic program.

An exact-format `held-affine-lotteries` job has `kind`, `world`,
`specification`, `target`, and `initial`. The world includes:

* `authority: "lottery-after-command-then-adversarial-hold"`: after the
  issued command, the full-state environment chooses a whole lottery,
  then chance realizes one row, then the environment may condition the
  duration and disturbance on that row. No new decision occurs during
  the held primitive.
* `plant` (closed finite weighted component laws), `menus` (allowed
  native primitive lotteries per command), and `branchModes`
  (native primitive and raw label to affine mode). Raw names and mode
  selection do not become observations.
* `flow` (the existing sampled affine declaration). The target
  provides command `ports`, zero-delay authored `delivered` rules,
  and the `flowInterface` with mode-specific windows and declared
  quantizer axes.

The source has authored `procedure`, sure discrete `accept` and
optional `invariant`, continuous halfspaces `flowSafety` and
`flowGoal`, a Boolean finite-state `service` expression, and one
rational probability floor per scenario. Sure safety covers each
whole hold; the probabilistic service event is `service` and
`flowGoal` at the end. Each initial atom `{x,cell,g,w}` gives joint
finite state and continuous cell, scenario, and positive decimal-string
mass. The same controller must meet each floor without seeing the
scenario index.

```
node portable.mjs compile JOB > IMAGE
node portable.mjs accept JOB PROPOSAL > IMAGE
node portable.mjs check JOB IMAGE
node portable.mjs run JOB IMAGE
node check-held-stochastic.mjs --portable
```

The driver reports `{report,sample,elapsed}` together at the one
declared completed cut: finite delivered label (or null), reported
coordinate cell indices, and rational-string duration. The executable
branches on the joint label and sample, never on elapsed, phase,
hidden state or the selected lottery. The guard filters supported
report/window pairs against the actual prefix; it does not
authenticate the device, enforce a time window retroactively, or
validate a sample exactly at a particular instant within its window.

Each checked image is bound to the original parsed job and its exact
image digest (portable mode also binds job bytes). The acceptance
path re-derives whole-hold enclosures separately from candidate
search, verifies the native-addressed image, and checks the
weighted value for those same cut decisions. An exact rational lower
value on the outer cover is not an exact native optimum.
`no-certified-held-stochastic-image` reports only the checked
enumerator and conservative covers, with blocked obligations for
unavailable bounds. It is not native unrealizability. The
[structural checks](check-held-stochastic.mjs) distinguish a blocked
interior from its endpoints, changed joint assignments with unchanged
marginals, and a missing causal observation or unsupported timing
pair from a lawful execution. No planner win or hardware test.

## Unbounded counter safety

The portable profile with `kind: "presburger-counter-safety"` uses a finite
set of hidden modes and unbounded natural-number counters. The target supplies
initial report labels, subsequent delivered report labels, and a `ports`
object mapping logical commands to distinct native addresses. Initialization
chooses a state jointly with its actual initial report; each command jointly
produces a new state and one actual report. No time horizon, counter bound,
hidden-state read, or extra observation is added. The specification forbids
states at interaction cuts; a disabled command loses, and there is no stop
action.

The job has `world: {dimension,modes,initial,rules}`,
`target: {initialReports,reports,ports}`, and `specification: {bad}`.
Initial fibers have `{mode,report,where}`, bad fibers have `{mode,where}`,
and rules have `{command,report,from,to,where}`. A `where` is a
disjunction of conjunctions of `{coef,op,bound}` rows; rule coordinates are
the old counters followed by the new counters. Coefficients and bounds
are exact decimal integer strings. Operations are `=`, `<=`, `<`,
`>=`, `>`, and `!=`; a congruence uses `op: "congruent"`
and a positive decimal-string `modulus`. Empty disjunction means false;
empty conjunction means true.

`node portable.mjs compile JOB` emits a **checked** controller image or a
**checked** ranked obstruction bound to the original job bytes. The compiler
first establishes upward bad states, downward enabledness from actual
transitions, and simulation that preserves each delivered report within
enabled states. It then computes an exact finite obstruction basis or
an earlier loss proof. `check JOB ARTIFACT` rechecks the emitted object
against the source, not the synthesis search; `accept JOB PROPOSAL`
also accepts a bare controller image or bare obstruction for that check.

`run JOB IMAGE` rechecks before releasing any native address, waits for an
initial `{"report":"..."}`, then emits a command and waits for the command's
actual report before advancing. The runtime carries just a finite memory
index. A driver must faithfully execute the address and deliver the
corresponding report. Non-executable proofs, stale artifacts, unexpected
reports, and checker failure do not produce further commands. The runner
does not control hardware by itself; it does not certify timing or behavior
between reports.

This optional profile uses Python 3 and a local Z3 shared library as a trusted
Presburger decision engine. If unavailable or an implementation budget is
exhausted, it returns an unresolved status rather than a negative proof.
There is no solver dependency for the ordinary profile. The
[written proof](Unbounded_Counter_Safety.tex) gives the exact scope and
related work. Run `node check-counter-safety.mjs` for structural conformance,
including partial reports, disabledness, a checked loss rank, and portable
compile/check/install and byte binding.

## Rational argument feedback

The portable `kind: "rational-feedback"` profile has a finite sequence of
native addresses, with typed rational arguments and partial reports at each
cut. The authored world supplies a joint initial state/report relation and
a joint transition for each phase. The target declares its address and
argument domain; the specification supplies per-phase safety and the
terminal requirement. The controllers branch only on reports actually
received and arguments already issued. They do not enumerate a state grid
or select from a finite list of argument values.

A relation is a disjunction of conjunctions of rows `{coef,bound,strict}`
representing linear comparisons. Coefficients and bounds are exact
rational strings; an empty disjunction is false, an empty conjunction
true. Coordinate order is state then initial report in `world.initial`;
old state, argument, successor state and next report in each
`world.steps` and `specification.safe`; actual history (initial report
followed by alternating issued arguments and reports) then proposed
argument in each `target.allowed`; final state in `specification.goal`.
The dimensions `world.state`, `target.argument` and `target.report`
are common to every phase. The lengths of `world.steps`,
`target.addresses`, `target.allowed` and `specification.safe` agree.

`portable.mjs compile` derives the guarded affine image and evidence.
`accept` also permits a separately proposed image. `check` rebuilds the
original closed-loop path obligations and replays exact contradiction
certificates, without using the synthesis winning sets. Nonblocking is
checked at each compatible hidden state, not inferred from completed
traces. `run` first checks the byte-bound job and image; it reads
`{"report":[...]}` with rational strings, starting at the initial report,
and emits the native address and rational argument vector on each command.
The device must implement the submitted relations and exact encoding.
No rounding, real-time progress, stochastic score or arbitrary
continuous-time dynamics are certified.

The [written proof](Rational_Feedback.tex) explains completeness for the
finite exact game, the actual executable, and the arithmetic trust
boundary. Run `node check-rational-feedback.mjs` for structural
conformance of native command parameters, original-law validation and
portable dispatch.

## Causal reuse across changed observations

`buildCausalTransport(reference, oldImage, native, comparison)` constrains
native synthesis with the concrete paths of an already accepted reference
image. The comparison declares native-to-reference command names, the
ordered protected field pairs, and report projections (explicit `null`
omits a label without omitting the cut). It matches each native path with
one full reference path at the same scenario and protected entry. The new
controller still branches on the native reports it actually receives.

`checkCausalTransport(reference, oldImage, native, newImage, comparison)`
checks the original native job and compares complete projected words without
using the search cursor. `installCausalTransport` repeats that comparison
and executes through the ordinary native stream. This is behavioral reuse
for finite exact support jobs with settled cuts, not reuse of old image
bytes, a quantified comparison of probabilities, or preservation of facts
left out of the comparison.

The [written proof](Causal_Trace_Reuse.tex) states the exact transport
constraint. Run `node check-causal-transport.mjs` for structural
conformance, including direct candidate enumeration and the native
report-only installation path.

## Sealed stochastic runners

A stochastic authority world may additionally supply a fixed lower runner.
The existing `menus` then name **lower** commands; upper target command
names come from `runner.calls`. The runner supplies its `return` requirement
(`sure` or `almost-sure`), a `ports` map from lower command names to distinct
primitive addresses, and a `calls` map. Each call has an `entry` and `nodes`.
Each node names a `primitive`; its `on` map interprets a real lower reply
as either a `go` to another node or a `return` letter. No plant state or
lottery choice is passed to the transducer. The upper target still defines
delivery from that return letter; its delay counts completed upper calls.
The optional source predicate `duringRunner` is checked at the original
primitive state boundaries, not just on the exit.

The product with the supplied primitive laws generates both a support
check and a worst-expected-continuation query. The latter checks an exact
Bellman certificate on the full joint return/next-state graph. A hidden
cycle can pass probability-one return and fail sure return. A blocked
reachable call is not compiled as an empty or successful outcome.

The portable stream issues the lower addresses and reads
`{"reply":"…"}` at each lower step rather than accepting a fabricated
upper `delivered` event. It assumes the driver implements the supplied
primitive contracts and associates each reply with its command. No wall
clock, external intervention during a call, live replacement or hardware
validation is implied. The upper program remains bounded; internal native
repetition need not have a finite deterministic bound.

The [written proof](Sealed_Stochastic_Runners.tex) gives the termination,
value and composition arguments. Run `node check-sealed-runner.mjs` for
compiler, verifier and streamed lower-dispatch conformance and
`node check-runner-cut.mjs` for direct rational and support comparisons.

## Environment choice and chance on one installed controller

The [stochastic authority profile](stochastic-authority.mjs) takes a
finite weighted plant and a menu of its joint lotteries for each
command. The environment sees the state and issued command, chooses
a lottery before that draw, and can choose again at the next command.
The target, not the environment's choice index, determines what
report is delivered to the controller and when.

The finite event solver generates candidates under all positive-support
outcomes. Each image is checked for the authored hard requirements on
that support. The checker then computes the exact worst-case expectation
on the **same** image, taking the minimum of the lottery expectations at
each reachable native state. Values use the authored initial mass units,
with separate floors by scenario. The portable installer uses the
checked delivery tree, not the hidden state or minimizing strategy.

See the [proof and scope](Stochastic_Authority.tex), and run
`node check-stochastic-authority.mjs` for rational
enumeration on the conformance families and portable compile, check and
run. The profile does not cover simultaneous choices, a fixed unknown law,
or an environment with restricted information.

## Sampled affine dynamics and intersample safety

A sampled-flow job describes rational affine held modes, an initial cell
and finite coordinate grid, and a convex hull of allowable additive
disturbances. The separate target supplies each command's hold window and
which quantized coordinates it actually reports at the next decision. The
single specification supplies the source procedure, affine requirements
throughout a hold, and a terminal region. See the [support and transport
argument](Sampled_Affine_Flow.tex) and the [world elaborator](sampled-flow.mjs).

The compiler derives the reachable tube and joint cell/report outcomes
from those declarations. It reuses the existing event reasoning, search
and original-model acceptance. A command without a continuous safety proof
or a qualified endpoint cover stays uncertified, even if an endpoint alone
would be acceptable. The emitted image uses delivered vectors, not the
proof's hidden cell. This is conservative universal support: wrapping
reachable endpoints in a box can prevent certification of a feasible policy.

In portable mode the driver receives a command with its admitted hold
window and returns the delivered vector together with a rational
`elapsed` string. The runner refuses dispatch after a report outside that
window. Driver timing/actuation and quantization remain premises; the
program does not independently measure them or undo a hold already outside
the model. Export as a nested untimed fragment is not supported.

Run `node check-affine-flow.mjs --sampled-controller` for algebraic
conformance, original-model rechecking and the native stream test.

## Revalidating a controller across a native law change

`installNativeLawTransport(previous, revised, artifact)` offers a
separate fresh installation path for the stochastic-authority and
sampled-affine profiles. It rechecks the old image and compares revised
laws at the command and entry states used by that proof. This includes
hidden possible states and need not include every state of a used
operation. The local comparison must keep revised execution within
the checked scope; it is not a general component replacement license.

The [stochastic comparison](native-law-transport.mjs) checks mixtures of
whole joint lotteries. The affine comparison instead checks change in
drift against old disturbance margin on an old whole-hold enclosure.
The [transport proof](Native_Law_Transport.tex) explains which guarantees
these warrants carry through the same installation boundary.

The unchanged image runs with the revised hold contract where applicable,
and the old admitted report tree remains a conservative guard. The
reported stochastic value is a guaranteed lower bound, not a new exact
score. Direct revised-job checking or resynthesis remains available if
this transport test fails. No mid-run update or speed improvement is
claimed.

## Retaining a controller prefix when the modeled environment changes

`buildRetainedPrefix(previous, revised, accepted, frontier, solveSMTTable)`
in [the original-model checker](verify-installed.mjs) accepts a frontier
of nonempty, prefix-free **delivered histories** of the old execution.
Each history is an array of vectors of reports delivered together.
The caller names a boundary in observable execution, not a list of
instruction numbers or a predicate on hidden plant state.

The old job and image are verified before [the cut is derived](retained-prefix.mjs).
The compiler fixes the native instructions reached before the cut and
synthesizes the open continuations together under the revised job and the
same row-allocation discipline. Branches that previously finished without
hitting the frontier remain retained. A native instruction shared between
retained and open histories prevents this particular cut; the compiler
does not duplicate code or add memory to obtain the split. Reaching a new
pre-cut report not supported by the checked old prefix also prevents this
preservation claim, even if ordinary full synthesis succeeds.

The old checked execution supplies reusable raw command outcomes only
when [the authored operation slice](world-tables.mjs), including its wiring
and joint draw, and the complete pre-command record match. At a newly
reached entry or a changed law the compiler recomputes
rather than reuse one of those outcomes. Target delivery, specification
monitoring, and independent acceptance all use the revised original job.
The ordinary guarded installer runs the new image; it does not get the
proof-time observation tree as any new source of world information.

This is fresh compilation for bounded support tables, using the existing
optional table solver. It preserves literal stored instructions and some
conditional command analysis, not all proofs about the old controller,
live replacement, weighted feedback, or independence of multiple holes.
Opaque jobs do not use the command-outcome cache.
Failure under a retained prefix does not show that no controller for the
revised job exists. Run `node check-proposed-image.mjs --retained-prefix` for interface
conformance: retained bytes, changed law and newly reached entry,
incompatible reports, shared instructions and an untrusted proposal.

## Checked transport at a fragment boundary

[`synthesizeFragmentTransport`](fragment-transport.mjs) compares two presented finite fragments at a declared return boundary. It builds a reference image and enumerates native candidates from the authored native source and target, retaining distinct witnesses even when their standalone scores tie. It rechecks original inputs and images for both sides, derives ordered delivered observations and terminal laws per entry, and chooses one native image across all declared entry pairs. The existing [settled operation export](operation.mjs) also consumes this [verified fragment-law producer](fragment-law.mjs), with its narrower return view.

The scope declares how native and reference reports map to the observable return, which proof-only scalar fields the comparison retains, and how entry contexts correspond. The support check requires inclusion of projected outcomes. The weighted check requires exact equality of the projected conditional laws and proportional initial mass per scenario; a failed exit comparison returns a projected event with its two exact masses. The installed stream issues native addresses and returns only observations derived from delivered reports, not the proof-only fields. Pending events at return are refused. This is a check relative to the declared view, not preservation of arbitrary source predicates or a proof that a device implements its model. The current profile uses exact finite laws and does not support approximate transport, sampling over controllers, wall-clock timing, or authority conversion. Failure against the selected reference is not infeasibility of native synthesis or of transport against another reference.

`node check-fragment-transport.mjs` checks solver-to-execution interface laws, including rejection when separate hidden entries each admit a different candidate but share one installed decision.

## What runs

[The core](core.mjs) builds a continuation expression from authored sequencing, required commands, finite choices and a bounded repetition fragment. The solver consumes those expressions, groups joint successors by delivered event, and holds each control decision common across states in the same observed branch. Finite support enclosures and exact integer-weight stochastic rows are interpreted separately. Only the weighted mode supports numeric terminal scores; weights cannot silently lose mass. In support mode terminal acceptance and transition obligations quantify over the possible outcomes, without assigning scores by counting rows. A numeric objective outside that interpretation is unresolved. The generated command names determine which addresses must be bound on the target. An emitted instruction table receives only delivered event labels at execution.

Inspection and battery are development fixtures, not held-out capability tests. Their [joint check](check.mjs) exercises both through the same entry point. Their models and execution oracles are separated from the compiler: inspection independently drives the emitted instruction table from packets and probe outcomes, and the battery check runs numerical trajectories. Binding checks preserve a missing or ambiguous resolution rather than supplying it as a control choice. A no-plan result on a conservative enclosure is not an impossibility claim.

[The event pullback](event-pullback.mjs) interprets a generated event and its effect obligations against the bound world and delivered report interface. It applies an observation-indexed continuation to each whole population that shares a delivered report, then combines those results in the chosen logic. Exact weighted synthesis and synthesis against support enclosures use this same operation. Weighted outcomes conserve mass; support outcomes do not become probabilities. A missing qualified bound stays distinct from an unavailable command. The manufacturing check also applies the operation to two fixed continuations without searching and checks both scores against the independent forward replay. This is a reusable operation in the finite model, not evidence of transfer to arbitrary dynamics.

## Checking an analysis view of the world

A caller may supply `buildChecked(input, {worldView: {retain: [...]}})` for a closed finite world. The [view checker](world-view.mjs) tests the requested projection on the **assembled joint command laws** before synthesis. States with the same retained cells must agree on enabledness and on the law of the raw report and retained successor together. In support mode this compares sets; in weighted mode it compares exact rational masses. A common draw stays common: equality of each participant's marginal law would not warrant projecting away a cell that changes their joint effect.

The compiler refuses to forget fields used by authored assertions. A valid projection is used by the existing backward solver or, for support targets, the forward constraint solver. Target delivery remains unchanged, and the emitted image is checked against the original world and source before acceptance. Effects requiring a separate opaque bound, an open law, or a view beyond the finite enumeration limit do not get a preservation claim. This is an exact analysis view of the authored command footprint, not automatic structure discovery or an efficiency guarantee.

`node check-world-view.mjs` checks the joint-law and original-source conditions. With `--bounded-table` it also checks the forward constraint path using the existing optional solver.

## Observation gated offers

A target with `eventProtocol.kind: "observation-gated-offers"` uses grant ports instead of command ports. The [offer interpreter](offer-target.mjs) checks a complete partition of the assembled plant events into automatic and grantable. For a selected grant it derives every allowed segment up to the next delivered observation, including automatic events regardless of the issued grant. Silent events are included in the analysis but do not notify the controller. A finite deadlock, a reachable silent cycle, or violation of an authored invariant during a silent segment prevents certification. The source names the declared offers; the existing observation-conditioned synthesis and image checker consume their derived laws.

The installed stream emits `{status:"offer", address, events, step}`, not a choice of which plant event to fire. This exact finite support profile requires the supplied target to provide atomic handoff at observation cuts: old grants do not race with new grants at a cut, and the verified scope ends at handoff. It does not claim arbitrary asynchronous timing, physical enforcement, liveness without a report, maximal permissiveness, or command-mode prefix recovery under a changed interface.

`node check-offer-target.mjs` checks the interface, including autonomous report branches, silent noncompletion, intermediate invariants, and refusal to install an image that omits an admitted report.

## Partial world laws with an admitted model context

The [finite parameter elaborator](world-parameters.mjs) allows deterministic law arguments to refer to a declared world parameter instead of giving a literal. The context declares finite sorts and either an explicit joint list of admitted bindings or `"all"`. A binding is used throughout the run. It is not sampled, reselected at each command, or exposed to the controller. This profile explicitly requires the same supplied initial population in each completion of the model description; that is a model premise, not an inference about a device.

The compiler derives one controller across the admitted completions and checks the authored guarantee in every completion and original scenario. It can branch on actual delivered observations, not on a completion number. The checker re-elaborates the original context and separates scenario floors instead of averaging them. A report mapping that hides the necessary distinction can make a shared policy unavailable even when each completed world alone has a valid policy. Receipts bind the joint admissible list and initial population; a revised context requires checking again.

`node check-world-parameters.mjs` checks the elaboration, common controller, runtime observations, rebinding refusal, and portable weighted build/check path. The finite profile covers declared deterministic-law arguments with a common command interface, not arbitrary missing dynamics, automatic identification, or proof reuse after a revision. See also [Multi-Environment Markov Decision Processes](https://arxiv.org/abs/1405.4733) for the underlying fixed-but-unknown environment distinction.

### Revalidating an existing image after model narrowing

`installRestrictedStream(previous, revised, artifact)` is a separate gate for restricting an exact persistent model family before a fresh run. It checks the original artifact and verifies that the revised set of bindings is a subset with the same authored laws, specification, target, and initial populations. It then verifies the unchanged image against the revised input and derives a fresh report guard. Extra image exits from discarded worlds remain in the image but the new stream refuses them. The ordinary installer still rejects the old receipt for the new problem.

The narrower family is a supplied premise, not inferred from an observed report or established by this check. This does not authorize mid-run replacement, a target change, or an unguarded installation with a different physical interface. `node check-world-parameters.mjs` checks the restricted stream, changed target and model widening, and an invalid prior image.

## Connected affine laws at native cuts

An experimental source kind, `connected-affine-open-assembly`, supplies
separate exact rational component equations, typed connection constraints
and a finite operational boundary. It is not a world-language standard
or a requirement that all worlds be presented as algebraic equations.
[Which variables can an open law hide?](Open_Affine_Elimination.tex)
separates contextual sufficiency, exact projection and recoverability.

The `world` has `profile: "exact-rational-boundary/v1"`, declared
`quantities`, finite integer-register `sorts` and `cells`, `components` and
`operations`. This profile interprets each quantity as a typed scalar in
a fixed coordinate/unit convention, not as a physical dimension inference
engine. A sort names a `quantity` and finite `values`. Components have
`ports` and `latent` maps to quantities and a list of `laws`. Each law
has `quantity`, `terms` (variable to coefficient) and a rational
`equals`. An ordinary rational text coefficient works within its quantity;
a cross-quantity coefficient explicitly states `{from,to,scalar}` as
an authored linear map. No checks establish that it is physically correct.

An operation names its component `instances`, and `connect` constrains
their `[instance,port]` endpoints: `identify` uses one common value;
`balance` imposes an oriented sum with `{at,sign}` terms, all in one
quantity. These solve a simultaneous relation, not a directed signal loop.
`read` and `write` bind endpoints to current and next finite cells.
`report:{at,codes}` declares finite rational to raw-label coding.
`disabled` lists explicit typed pre-state patterns where the operation
is unavailable; an empty list disables nothing. `behavior` is either
`functional` on the exposed `(writes, raw report)` tuple or explicit
`demonic-support` of all those jointly correlated tuples. The target,
initial relation and specification have the normal open assembly shape.
Only existing declared recipients and delivery timing reach the actor.

Intermediate coefficient values need not lie in the finite exterior.
Latent variables are freshly scoped to that primitive interpretation.
A persistent or shared parameter must be bound to an actual retained
register or connection, never implicitly resampled. Two code values
may name the same raw label; that does not merge distinct writes.

Compile first projects out internal coordinates by rational elimination.
The same complete boundary law must agree with an independent direct
membership test: fix the boundary and solve the unprojected equations
using integer row operations. The source law is then fed to the existing
epistemic compiler, or to the existing sketch solver if requested. The
original verifier and installer check the emitted image on the direct
law. The stored image does not certify the compiler's projected table.

```sh
node portable.mjs compile JOB > IMAGE
node portable.mjs synthesize JOB SKETCH > IMAGE
node portable.mjs check JOB IMAGE
node portable.mjs run JOB IMAGE
node check-connected-affine.mjs
```

`inconsistent-affine-connection` means some non-disabled typed pre-state
cannot satisfy the equations. `no-typed-affine-boundary` means there
are rational solutions but no admitted finite output/report tuple.
`underdetermined-affine-boundary` means multiple exposed outcomes were
found under functional intent. A degree of freedom invisible at the
entire declared boundary may remain. A math or enumeration budget gives
`connected-affine-unresolved`, not a missing solution. The declared
finite boundary is part of this exact law, not an enclosure of a
continuous device. This does not establish progress between physical
cuts, DAE or feedback well-posedness, a probability measure, or any
hardware guarantee.

### Checked retained-register handoffs

Either connected affine source can optionally supply `world.registerBindings`
with `slots`, `anchors`, and `equalities`. A slot is a named
`{sort,at:[operation,"read"|"write",instance,port]}` occurrence. An
anchor names that slot's **exact** retained cell; each equality names two
declared slots of the same retained sort. Keep distinct unshared reads and
writes explicit as before. This hook is provisional; it does not decide
what general world-language binding or proof contexts will look like.

`deriveRetainedBindings(world)` proposes a forest. Independently,
`checkRetainedBindings(world,witness)` replays each authored equality
edge, scoped root anchor, and all equality obligations, including
non-tree edges. Each branch's rank decreases to its root. Conflicting
anchors have a recheckable equality path. An unanchored component
stays one typed class of shared holes, not an implicit guess by sort.
Changing the authored source requires a new check. These are source
interpretation obligations, not controller choices.

The same gate runs before support and weighted affine elaboration,
including `compile`, `check` and installation. An external
`bindingWitness` option can supply a candidate instead of invoking
inference. A checked residual is not successful law elaboration:
no law reaches the solver here until every declared occurrence is
grounded and representable in its exact native read/write role.
Two same-role pins of one register in the same native operation are
an unresolved layout for this map representation, not a false equation.

`proposeConnectedLaw(source)` and `checkConnectedLaw(source, artifact)`
from `checked-connected-elaboration.mjs` support optional interchange.
The serializable artifact includes the binding proof, source identity
and proposed entire lowered law. The checker uses the original source
plus the supplied forest, then recomputes the direct affine interpretation;
it does not trust a lowered world table or invoke binding inference. Both
support and weighted laws preserve native report/timing, effect, authority
and original specification. This check does not substitute for verifying
the emitted controller.

[Handoff semantics and scope](Checked_Elaboration_Handoffs.tex)
gives the dependent matching and coverage conditions. Run
`node check-checked-connected-elaboration.mjs` for structural conformance,
including a good local forest that omits an authored global equality.

## Stochastic connected affine laws

`stochastic-connected-affine` is a provisional client of the same typed
connection semantics, not a new general world language. The law of
exogenous data and the equations that constrain their consequences have
different roles. [The proof and limits](Stochastic_Connected_Pushforward.tex)
give qualified measurable pushforward and a fixed-consumer test for
when finite marginal information is enough.

The job has `world`, `uncertainty`, `initial`, `target` and
`specification`. The affine `world` has the preceding profile and declares
only fixed-input `functional` boundaries. `uncertainty.persistent` names
retained cells which no primitive may write. `initial` is a list of
positive `{x,g,w}` atoms over **whole** state assignments, with decimal
text mass `w`. Each score scenario has its own starting law. The existing
weighted checker uses mass-score units; no cross-scenario averaging.

`uncertainty.authority` is `full-state-after-command`. `menus` assigns
each native command its admitted primitive lottery names. A singleton
menu has no environmental choice; a larger menu is not a random mixture.
For each primitive, `uncertainty.lotteries` supplies `given` (retained
cells the fresh law conditions on), `draws` (fresh name to `{sort,port}`),
positive decimal `scale` and `cases`. A case has `when` on exactly the
`given` cells and `atoms` with a **single joint** `draw` tuple and positive
decimal `mass`. Atoms with identical exposed outcomes coalesce and their masses add;
the supplied total must hold. No unspecified independence or probability
over latent equation solutions is assumed. Fresh draw names never become
retained fields or observations. If later choices require a dependence,
it must be carried in actual state and delivered reports, not a new
anonymous draw that happens to use the same distribution.

Only source-authored explicit disablement bypasses a primitive's draw.
For each enabled entry in this profile's declared finite input envelope,
all positive atoms must give exactly one exposed joint `(writes, raw
report)` tuple. `unrealizable-connected-positive-atom` distinguishes no
equation solution, no typed boundary value, and nonunique exposed result;
latent nonuniqueness alone is harmless. A missing conditional law or
analysis limit remains unresolved. A malformed or unbalanced mass row is
invalid. No renormalizing over compatible atoms; absence from a finite
authored law is distinct from a supplied positive mass that cannot execute.

`compile JOB` projects the affine relations, compares the whole weighted
law against direct fixed-boundary solving, and uses the existing native
synthesis/verifier. `accept`, `check`, and `run` independently reconstruct
the direct interpretation from the original job, not the lowered table
or a caller-provided score. Staging and deterministic report delays are
the original weighted target's, with no extra access to hidden parameters
or the selected lottery. The profile does not add an asynchronous
scheduler, continuous feedback solution, or measured hardware law.

Run `node check-stochastic-connected-affine.mjs` for structural
conformance and the matched direct-law replay.

## Supplied world composition

[World assembly](world.mjs) binds local reading and writing ports to explicit shared cells and interprets declared synchronous commands. Every participant reads the same pre-state; only declared local writes are applied. Conflicting writers and missing bindings stay unresolved. A command with multiple participants must declare its coupling; it is not inferred from their separate marginals. Support products and probability products use distinct interpretations. The synchronization presentation borrows from [JANI](https://www.stormchecker.org/files/BDHHJT17.pdf); this prototype is not a JANI importer.

The manufacturing model binds its inspector to surface blemish rather than the hidden flaw. A wrong binding can preserve the shape of an executable while inventing a passing score; the separate plant replay rejects that score. The station supply composes two pack enclosures and a duty monitor in the same action, with both packs reading the one supplied health assignment, rather than independently selecting initial pack types. Existing source and ODE interpreters remain the comparison.

A component can declare the local read and write paths on which a bound depends. Assembly maps those paths through the same wiring as the transition itself, and binds returned evidence to the operation that actually ran. Missing scope and multiple producers for the same measure are not inferred as a joint bound. The battery test renames shared cells without changing the provider or source; the emitted controller is unchanged, while replacing the derived scope with its pre-rebind version makes the build uncertified. The numerical provider remains a supplied premise, not a verified physical law.

### Presenting a deterministic world law once

A local operation can reference a finite deterministic law and supply literal parameters instead of listing cases or importing a callback. A law declares finite read, parameter and write sorts. Its scalar terms compute the report and conditional writes; an inactive write is absent, not replaced with an assignment of the old value. The elaborator checks the types and evaluates the law across the declared finite input product before installing the induced one-outcome kernel. Missing parameters remain typed holes, and invalid or non-total terms are rejected. The author need not produce the expansion; this prototype still enumerates it internally.

Run `node check-mastermind.mjs --deterministic-law` and `node check-buridan.mjs --deterministic-law`. One loadable Mastermind scoring law with 27 literal guess instances replaces 729 supplied reply rows. Independent scoring checks all 729 pairs and the emitted two-probe controller still identifies 26 of 27 secrets. The manufacturing source uses the same term interpreter for two disposition operations; their writes match the old tables and the independently replayed controller still scores 1,843. Changing which parts one disposition accepts makes the unchanged score requirement infeasible. A missing literal and a wrongly typed write are refused distinctly.

This expression profile is not a cost-saving claim about the compiler or a language for arbitrary dynamics. The separate Lean original-source path still accepts the enumerated presentation, not the new term syntax.

### Deriving joint outcome queries from continuations

A support provider may advertise `mode: "projected-support"` and supply `projectOutcomes` instead of a full successor table. The [demand pass](projection-demand.mjs) derives which cells the authored assertions or later commands can use from the original source and wired read signatures. It requests the raw report jointly with only the provider's writes to those cells. It includes possible authored branches conservatively; it does not find a smallest projection. Returned coverage is checked for the exact operation, revision, local input region and requested outputs. A wrong or absent qualification leaves a typed obligation.

Only the declared outer support interpretation is accepted here. Coverage of the reply is a supplied modeling premise, not inferred from samples. Analysis may see the local region; the controller receives only the ordinary target reports. The original-source verifier regenerates the demand. This profile does not certify opaque intermediate effects or let a fragment exporter claim omitted fields never changed.

`node check-projection-demand.mjs` checks that adding a following read changes the requested projection, that replacing the joint answer by its separate marginals loses the shared policy, and that the eager full-outcome interpretation and the projected query yield the same checked image under the matched law. The regional provider in this interface check derives the outcomes from interval endpoints rather than a table of input points. No performance or physical-validity claim follows.

### Checking a regional projection certificate

The `proof-regional-support` provider mode supplies evidence about a declared guarded affine law, not a replacement output table. Each authored split covers both closed halfspaces, so either branch may apply on the boundary. The request includes the actual closed input box and path constraints from that law. The provider may claim that a leaf is unreachable, but must supply nonnegative rational multipliers whose weighted sum cancels all variable coefficients and gives a strictly negative bound. The [certificate checker](regional-evidence.mjs) reconstructs the constraints and checks that contradiction exactly. The projected report and write rows come from the original leaves, never from the provider's proposed result.

Unproved leaves remain in the outer coverage. A bad certificate is an unresolved obligation, not a proof of impossibility. The artifact records which regional providers use checked affine coverage versus an assumed outer reply. This checks the analysis against the authored mathematical relation, not whether a device or arbitrary executable faithfully implements that relation.

`node check-regional-evidence.mjs` exercises this path, including incorrect certificates and intervals that touch a closed split. The checker does not depend on the conformance test's certificate search procedure.

### Requesting an opaque bound rather than eagerly producing it

A registered provider can supply both a successor law and an optional analyzer for its declared numeric effects. The world assembler attaches a query capability to the actual transition, with the local operation and revision and the specified entry and successor projections. The generated effect check asks it for a qualified range only when it needs that measure. The resulting range is checked under the same operation, revision and scope as a supplied eager bound. The query does not see the whole specification, choose the action, add an observation, or become part of the installed table. It is an analysis interface, not proof that a supplied opaque law is physically sound. Bound vocabulary is supplied, not inferred for arbitrary expressions; the engine may issue requests for candidate actions it eventually rejects.

Run [`node check-effect-rules.mjs`](check-effect-rules.mjs). On the same battery transition law, a source with no voltage obligation issues no bound queries. With its voltage obligation it emits the same controller as the eager provider, and lowering the floor selects the same alternative checked against the independent numerical model. Withdrawing the analysis or returning the old revision leaves the proposal uncertified without changing successor states or reports. The installed-image checker makes its own local requests.

The same interface is used by [`node check-operation.mjs`](check-operation.mjs): the caller of the sealed SQLite reservation requests cost evidence from the checked return table, not from a new execution of the underlying world model. Removing that evidence leaves the modeled dispatch budget uncertified. The eager comparison and the native SQLite replay agree on ordinary versus priority dispatch at both budgets. These are scoped numeric requests over declared edge projections. They do not establish arbitrary continuation-directed queries, independent Lean certification of opaque code, or computational improvement.

### Synthesizing with an open local case

An exact table can explicitly say `openCases: true` on a local operation. The supplied rows must still be well-typed, normalized and distinct. A missing row in that table is neither an unsuccessful outcome nor a disabled command. It is an open world premise. When the generated reasoning reaches that row, it records a typed obligation for the local command and arguments rather than guessing a distribution or renormalizing what remains. If another policy uses only supplied rows and meets the stated floor, the checked build can return it with the unresolved alternatives. This does not establish a global optimum. Unmarked incomplete tables and missing structural bindings retain the prior checks.

In the [manufacturing validator check](check-buridan.mjs), withholding the shipping rule for a flawed, unprocessed part still permits a controller scoring 570 when the specification asks for 500. It uses the fully supplied reject operation. The original higher floor remains unresolved, not impossible. Completing the rule as explicitly disabled rules out the higher floor in this model; restoring the original row instead allows 1,843. The [independent Lean gate](Validator.lean) checks the original partial table and the emitted behavior: it accepts the 570 policy and rejects the old controller that would reach the omitted row. Because all positive-mass steps of the accepted controller already use supplied rows, filling only the omitted cases cannot introduce a new reachable execution of that controller without changing a row or another premise already used. This is checked finite execution from open cases, not synthesis of missing world laws.

### Fresh uncertainty shared within one command

An exact weighted command can supply named finite draws. Component tables describe their ordinary state inputs and, optionally, a typed sample argument. Wiring multiple arguments to one name uses the same draw, not separate samples from the same distribution. Distinct names are independent under the declared joint product law. The assembly samples each distinct name once, copies it to its bound inputs, combines the local kernels conditionally on those values and the common pre-state, and then forgets the draws. Only the chosen report source supplies an event. No separate sampling command, world cell, or controller observation is introduced. This applies the [conditional independence structure](https://arxiv.org/pdf/1908.07021#page=58) to explicitly supplied finite kernels, not inferred dependence.

The [development check](check-buridan.mjs) extends the manufacturing fixture with a synchronous witness for the paint command. One local table says when paint takes effect; the other says when the witness can read the pre-paint part. With the same 19/20 marginal laws, reported evidence is differently correlated with the actual effect. One shared draw admits 3,800 successes in 4,000; two independent draws admit at most 3,743, below the unchanged floor of 3,770. A direct interpreter of the original local outcomes exhausts all eight disposition policies. Only the source wiring changes between the two models. The lower floor of 3,700 provides a positive check in the independent model; it is not used for the main comparison. The [independent Lean acceptance theorem](Validator.lean) `accepted_json_realizes_authored_source` checks the original draw declarations and controller rather than accepting a lowered joint table from synthesis. The change is a development check for the reusable composition law, not a claim about a real manufacturing sensor or an independent held-out test.

The finite fragment supplies exact draw weights or declared sets of possible draw values independently of the pre-state; local effects may depend on the pre-state. Active inputs with a disabled participant disable the atomic command, instead of silently conditioning on availability. Zero-mass weighted inputs are not executed. Persistent hidden state, state-dependent draw laws, approximate providers for these draws, and arbitrary supplied couplings are distinct from this fragment.

### Checking sure requirements without assigning probabilities

The independent Lean checker accepts transparent finite support descriptions as well as exact weighted tables. A support description gives the possible outcomes, not a frequency for each outcome. Row weights and expected-score objectives are refused in this checked profile. The checker follows every allowed branch with the declared delivery rules and verifies the initial and intermediate invariants and the terminal requirement. Repeating a supported row does not improve a guarantee. The wire reply uses zero as bookkeeping. The launcher reports an all-admitted-executions guarantee and labels its interpretation without returning a numeric score. A support enclosure can certify a positive result relative to its admitted behaviors; failure within the enclosure does not prove physical unrealizability.

The [same synchronous manufacturing check](check-buridan.mjs) runs without weights. Its requirement is now that every painted part be correctly processed and notified, regardless of which cases occur. With a shared draw, a painted part always has an informative readout. With separate draws, a painted part can have a blank readout, leaving two cases that need opposite commands. The original-source oracle exhausts all eight disposition policies and agrees with the solver. Lean accepts the emitted shared-draw controller and rejects it on the expanded support. No fit in the expanded model is a negative result only if that model was supplied as exact, not when supplied as an outer enclosure. This extends the checked assurance path, not the ability to infer probabilities or certify the opaque battery model.

## Structural transfer

[The transfer check](check-buridan.mjs) uses Draper, Hanks and Weld's [C-BURIDAN model, Figures 1–3 and 6 and footnote 6](https://arxiv.org/pdf/1302.6801v1). The first transfer ran against the [frozen #1443 snapshot and checksum manifest](https://github.com/eternal-november/eos-research-programmes/tree/26650f810504456bd8eb508027351b1b69e5809d/projects/semantic-synthesis-explorations/prototype). Only the challenge adapter and test were added for that run. The author prescribes inspection, painting and notification and delegates a single disposition choice; the original planner's freedom to synthesize more general orders is not claimed here.

The unchanged compiler emits reject on a bad reading and ship on an OK reading, reproducing 1,843 successes in 2,000 equiprobable cases (92.15%). Reversing the two authored operations removes the cue in the executions that can succeed; the best policy in that same envelope reaches 1,330/2,000. A separate source interpreter exhausts all four disposition tables per order. Removing the live bad-reading branch from the emitted program is rejected at execution. The reported outcome uses the published probabilities, not hardware data or privileged knowledge of flaws.

## Target delivery and installed-image checks

[Target delivery](target.mjs) composes a declared event interface with the world before synthesis. The same command addresses can give different observation histories. This finite interface specifies delivery at command completions: the controller only sees the events delivered by that cut. A missing or incomplete delivery rule produces an unresolved typed requirement, not an optimistic observation.

[Installed-image verification](verify-installed.mjs) checks a fixed program against the source, event interface, declared semantic premises and required score or safety condition without synthesizing another program. A check records which premises it uses. This is not authentication of the target or proof that the supplied world and event laws describe physical devices. The verifier shares the source-to-obligation interpretation, so the [target regression](check-target.mjs) also runs the image against separate plant executions.

The regression holds the world and source fixed. When a target delivers the manufacturing cue before the decision, the emitted policy uses it; if the target delivers it afterward, the compiler emits a different policy and cannot meet the original score. In the support-valued battery check, a syntactically valid change to the emitted service command fails verification and independently violates the modeled voltage floor. No plan on the enclosure remains `uncertified`, not a claim of physical impossibility.

This is a finite integration result, not a new planning algorithm or discharge of the research contract. The program syntax is provisional; exactness of a physical interpretation is supplied, not discovered or certified by these checks. No general elaboration theorem, arbitrary world model, continuous target installation, or physical trial is claimed.

The installed-image and device replays reject premature termination even when no unsafe command is issued. The supply's background-action enclosure checks the loaded pack; earlier fixture code checked the other pack. The repeated-background regression exposes the difference. The original emitted schedules still pass the separate trajectory checks.

**Can a controller recover the endpoint while violating safety along the way?** An optional `invariant` in the authored specification is a Boolean assertion over declared world state. The generated reasoning checks it at the initial cut and across every positive-weight successor (or every support outcome) of every executed command. It does not filter lost probability mass, turn the property into a report, or infer what happens inside a command. The existing endpoint acceptance and score remain separate.

Run [`node check-sqlite.mjs`](check-sqlite.mjs) for native trajectory evidence. With the endpoint-only specification and autocommit, the reservation finished even though an outside reader observed a stock debit without its reservation record. With both requirements and the same autocommit interface no controller is admitted by the finite model. The transactional interface with both requirements finished in all three modeled disconnect replays without exposing a partial state. The new source does not read the legacy world's accumulated `bad` flag, so the temporal requirement is not hidden in the world. This checks command boundaries, not isolation against arbitrary concurrent schedules or unobserved microsteps.

In the finite exact weighted profile, [`node check-buridan.mjs --validated`](check-buridan.mjs) checks the same distinction using the [Lean acceptance theorem](Validator.lean) `accepted_json_realizes_authored_source`. The original image reaches 1,843 but is independently rejected when the authored invariant forbids processing an unpainted part: a failed paint still has positive mass. A preserved invariant and the original floor validate at 1,843. Node and the Lean entry point were exercised separately on the exact serialized requests. The checked meaning is a universal command-cut predicate, not a full temporal language.

### Distinguishing a rejected execution from missing evidence

`checkInstalled(input, candidate, {diagnose: true})` can attach the sequence of commands and delivered events used in a rejection. For a violated trace requirement, this is an execution admitted by the supplied model. It is not a report of something that happened on the device, and for an outer enclosure it may be an extra behavior of that enclosure. If compatible interpretations of the authored procedure do not support the same diagnosis, the checker withholds the trace. Stale receipts and malformed inputs are not evidence about executions.

The SQLite audit check independently replays the reported four-command witness: the reservation is durable, but the old controller stops before the required later audit. The manufacturing check also reproduces an actual missing inspection branch. By contrast, the battery check's missing voltage bound is classified as **unjustified**; this is not a voltage violation. When the issue is the aggregate manufacturing score, the diagnostic gives the attained total and floor by scenario, not a single path that purports to refute an average.

### Variable delivery without invented probabilities

A support-valued target can declare `delay: [0, 1]` on a delivery rule. At each actual command completion, either listed lag is possible, without assigning weights or requiring the choice to be the same on successive commands. The target still delivers only its event vector: the pending queue and the chosen delay are not extra observations. All compatible queues survive when two branches produce the same delivery. Scalar delays retain their previous meaning; the weighted and Lean paths require their own supported delivery laws and do not interpret a list as a distribution.

The [SQLite response check](check-responses.mjs) now allows either audit result to arrive at its own cut or one cut later, without changing the database law. A controller checked for fixed immediate delivery is rejected under the expanded target even with the new receipt. The earlier ten-command allowance no longer suffices. With a specified initial transaction and up to seven further commands, both synthesis routes produce a single controller for immediate, late, and mixed histories. After an empty audit cut, the controller can safely start a transaction before knowing the prior result, but must not reserve again if the queued audit says the old reservation already exists. A direct hand policy can do the same. The native test independently enumerates the delay choices actually reached, checks the later audit requirement, and inspects durable SQLite state. These delays count completed commands, not seconds or network measurements.

### Synthesizing the target table directly

A finite support profile can target a bounded table with `rowSemantics: "admitted-delivery"`. A row may be visited at distinct points of the authored procedure and may have exits used in only some of those contexts. This changes the target contract: an exit does not license an observation outside the supplied delivery model. The default exact-branch verifier and suffix-sharing compiler are unchanged.

The [constraint generator](table-constraints.mjs) explores the finite combinations of authored continuation, world state, target delivery state, and remaining allowances. At each such combination, the proposed row must select a permitted command or a justified stop. For every possible delivered event, the successor row must meet the obligations of every compatible successor context. One row assignment is shared across contexts; the controller never receives those hidden states. This path uses structured forward exploration rather than constructing full policy trees through the event pullback. The idea of constraining a small controller directly has [precedent in symbolic POMDP synthesis](https://arxiv.org/abs/1511.08456); here the checks are on every admitted finite execution of the authored procedure, not unbounded almost-sure reachability.

The optional [Z3 adapter](solve-smt2.mjs) needs Python 3 and a discoverable Z3 shared library. It is not used by the default compiler. Its assignment is only a proposal: the stack emits the reachable instruction table and checks it independently of the solver. No answer is not an impossibility proof. The JavaScript installed-image checker covers the admitted-delivery profile; the Lean acceptance route still requires exact branch domains.

Run [`node check-table.mjs`](check-table.mjs) and [`node check-buridan.mjs --bounded-table`](check-buridan.mjs). The SQLite reservation uses six rows and independently completes native execution in 4, 9, or 5 commands for no disconnect, disconnect before commit, or disconnect after commit. Without a trustworthy result, the audit can send execution back to a reused row, not a copy of the entire retry. Ten rows are needed in the original exact-suffix layout. A direct hand construction can use the same six rows under the new semantics, so this is an integration result, not a solver or policy advantage. A changed branch that stops on an uncertain commit is rejected. The transparent manufacturing support test independently replays five emitted rows under the shared draw; splitting that draw defeats the policy without giving either candidate more information.

### Quotienting the derived support graph

The table path can set `quotientContexts: true` to reduce the graph sent to the solver. The [refinement](table-constraints.mjs) starts after source, world, target delivery, and effect obligations have been combined. Two contexts can share a class only if they allow the same commands and stops, and each command has the same set of delivered labels paired with successor classes. This is a small action-and-report instance of [behavioral partition refinement](https://lmcs.episciences.org/6064), not an implementation or performance claim about that paper's algorithm.

Only the generated solver clauses are reduced. The original graph, typed holes and bound diagnostics are still present; decoding and installed validation use the unreduced problem. The calculation does not modify the supplied world, combine probabilistic weights, or expose hidden state to the controller.

In the existing manufacturing test, the quotient reduces the shared-draw synthesis graph from 22 contexts to 9, and the constraints from 272 to 146. Both versions pass the original support oracle; neither proposes a table when the draw is split. Swapping two delivered results in the emitted controller still fails. In the existing battery test, 599 contexts become 51 and 7,202 constraints become 2,012. Both versions fit in six rows and pass the separate numerical replay, and a missing or wrong-revision bound is still rejected. The same reduction lets the variable-delivery SQLite check leave the initial transaction open to synthesis instead of prescribing its commands: 813 derived contexts become 236, and a seven-row controller passes the full verifier and native replay. These are counts and successful bounded runs, not claims of faster search in general or lower cost of obtaining primitive facts.

### Using qualified opaque bounds in table synthesis

The bounded-table path also accepts conservative finite support enclosures. It can certify an image for every behavior the supplied enclosure admits. An infeasible query over that enclosure is not evidence that a controller is impossible for the underlying device. Missing world or delivery laws remain typed holes; an insufficient, expired, or missing effect bound leaves the request uncertified. The checker queries the actual bound provider again for the installed image; no analysis result becomes a target observation.

With [the existing battery model](check-effect-rules.mjs), both the bounded-table and exact-suffix paths pass at six rows on the same service requirement. The table replays in the separate numerical model on 1,024 trajectories. Removing the provider's service bound or returning a bound with the wrong revision defeats both construction and recheck; the successor law is unchanged. A one-row cap yields no certificate, not a claim about what a physical battery could do.

The [existing SQLite dispatcher](check-operation.mjs) uses the same interface with an exact effect source: the command count of a sealed, checked reservation call. Both dispatch budgets still hit their distinct checked routes in six native runs. Removing the count analyzer leaves the caller uncertified although the call's result is unchanged. Run both checks with `--bounded-table` to enable the optional solver. These checks qualify the evidence and its use, not the truth of an arbitrary provider's enclosure or the execution speed of one backend against the other.

### Target limits can change the chosen controller

A target can supply `maxRows` for its resident instruction table (including terminal and unreachable rows). This is a count of rows in a stated target layout, not bytes, runtime RAM, or the search budget. Equal action address and equal delivered-event-to-continuation map permit a row to be shared. The layout uses the ordinary bottom-up equivalence idea from [acyclic automaton construction](https://aclanthology.org/J00-1002/), here applied only to exact controller suffixes. Distinct report domains are not merged. Score-only dominance is therefore disabled when a row ceiling is supplied: the realization stage considers the complete candidate witnesses before selecting a passing image that fits. This currently uses exhaustive witness enumeration, not a scalable memory-bounded solver.

In [`node check-buridan.mjs`](check-buridan.mjs), the world, delivered reports, and source are the same at both row ceilings. Seven rows allow the observation-dependent policy scored at 1,843; five rows allow a fixed disposition scored at 1,330, still above the authored floor of 1,300. A direct enumeration of the four source policies and an independent plant replay agree. Shrinking the old winning image after discarding lower-scoring candidates cannot find the valid five-row policy. The result without a fitting image is explicitly limited to the exact-suffix layout; other representations can sometimes merge histories with different enabled report domains.

The [independent Lean acceptance theorem](Validator.lean) `accepted_json_realizes_authored_source` checks the declared row ceiling against the exact instruction array. With Lean available, `node check-buridan.mjs --validated` accepts the compact image and rejects the old image or an added resident row at the five-row limit. The real Lean entry point was checked on the Node launcher's exact bytes separately; no native combined invocation or hardware metric is claimed.

## Native SQLite driver

[Run `node check-sqlite.mjs`](check-sqlite.mjs) with Node 24 and its built-in SQLite module. This check uses temporary file-backed databases. The [world and source](reservation-world.mjs) declare a single inventory reservation whose stock update and order record must become visible together. The source leaves the order of primitive actions and response to a lost reply open. Synthesis chooses an executable transaction and the continuation after ambiguity. The [driver](sqlite-driver.mjs) implements individual database commands, not the policy.

The same emitted controller finishes the reservation without duplication in ordinary execution and when the driver closes its connection either before commit or after commit but before reporting success. A separate database connection checks the stock and log after each action. A driver that immediately commits individual writes exposes the partial update. Without the qualified durable read, no policy in the supplied finite command and fault model meets the same requirements.

SQLite's [transaction](https://sqlite.org/lang_transaction.html) and [isolation](https://sqlite.org/isolation.html) documentation motivates the declarations. The injected disconnects are controlled tests, not power-loss, storage, or concurrent-writer fault tests. The installed-image check is relative to these premises. No third-party package or new planner is involved.

### Continuing after a specification revision

[`buildContinuation` and `checkContinuation`](verify-installed.mjs) take a previously checked image, a supplied record of its completed command addresses and delivered observations, and the new specification. Forward replay retains all compatible states of the world **and target**, including reports still queued for delivery. The suffix compiler consumes that population instead of the initial one. The checker reconstructs the same entry and verifies the candidate without searching for a new one. It refuses impossible records, an image bound to a different prefix, and an ill-fitting image with a replaced receipt. This checks a supplied record against the model and previous image; it cannot authenticate a plausible record as the one actually observed.

Run [`node check-continuation.mjs`](check-continuation.mjs). On the existing native SQLite driver, a disconnect before or after commit produces the same reply. The same revised requirement, exactly one reservation and record with at most four further commands, cannot be guaranteed at that ambiguous cut or by starting over. After the audit arrives, the emitted suffix retries if the reservation is absent and does nothing if it is already recorded. When the target delivers the audit one command later, the controller can begin a transaction and use the older audit on that cut. Erasing the target queue in the prefix replay makes the four-command continuation fail synthesis. The direct comparison needs no new solver: with the audit in flight, begin to receive it, then either reserve, record, and commit, or commit with no changes. The compiler is not minimizing command count. The native replay preserves the same database connection and modeled observation queue across the cut and checks the durable result in both histories.

The unweighted continuation above uses exact finite support and a fixed world and target. The caller supplies the suffix specification and the journal for an already completed command cut. Old specifications with an ongoing invariant or transition-effect requirements are refused until an explicit rule accounts for their survival or replacement. This is a JavaScript installed-image check plus native replay; it does not extend the Lean source checker, authenticate the journal, or implement atomic replacement of a running target.

### Checking a score conditional on an executed prefix

A weighted continuation must supply `conditionalFloors: [{numerator: "9", denominator: "10"}]` in place of absolute floors, with one threshold per prior scenario. Replay of the accepted prefix computes the surviving mass in each scenario from the supplied transition laws. To check the average score is at least the requested fraction, the suffix compares its exact integer score total with that fraction times the surviving mass, rounded upward. The primitive weights, scenario identities and pending target events are unchanged. No new likelihood is estimated, and a scenario with zero mass after the prefix leaves an explicit unresolved conditioning requirement instead of being dropped or assigned score zero.

In [the manufacturing check](check-conditional.mjs), the two inspection reports leave 540 and 1,460 of the original 2,000 units. The emitted continuations attain scores of 513 and 1,330 respectively. A conditional floor of 19/20 passes after the first report but not after the second; 9/10 admits both. With the floor and denominator recalculated from each exact delivered history, the separate 2,000-run evaluator agrees with both continuations and checks the other legal disposition in each branch. A new receipt cannot make the wrong image pass, and changing the recorded denominator is rejected.

This uses the same exact world and target at a completed cut and the same outstanding-obligation restrictions as the support continuation. The result is relative to the supplied execution journal and probability laws. It neither authenticates a journal nor establishes a guarantee before knowing which prefix will occur. The independent Lean profile still starts with an unconditioned population and declines this continuation.

## Given robot controllers

[Run the robot and station check](check-station.mjs) to compare given position and pose controllers against two station mount orientations. The same source asks for a usable station sample. The station's geometry and reports are specified separately from robot motion. The three starting poses and one-motion-command budget define a finite test, not a guarantee for nearby starts.

Use Node 24, Python with NumPy and Matplotlib, and the [pinned Robotarium source](https://github.com/robotarium/robotarium_python_simulator/tree/2b1b6136a242c164e53081b794ebf10d904cbaae) on Python's import path. From this directory:

```sh
PYTHONPATH=/path/to/robotarium_python_simulator MPLBACKEND=Agg node check-station.mjs
```

The [driver probe](driver_probe.py) calls the unmodified upstream controller functions and wheel-clamping code, with the published simulator's discrete unicycle update. It does not import the full simulator or connect to a robot. It produces finite endpoint poses, not preselected actions or station-success labels. The world description binds those poses to the station model. An independently written [station execution harness](station-driver.py) runs the emitted instruction table against fresh controller calls and real-valued contact checks in that simulation. The controller sees only tag, command acknowledgement and sample events.

The position controller works for the east-facing station in this fixture. It cannot meet the north-facing requirement with the admitted operations and starts. The given pose controller works with either station, and synthesis branches on the tag when the mount is unknown. This is evidence about the compiler's separation of world description, given controller and source; it is not hardware validation, a new robot-control law, or a new independently selected transfer.

## A synthesized controller used as an operation

[Run `node check-operation.mjs`](check-operation.mjs) to call the installed SQLite reservation controller from a separate, synthesized dispatch program. The [exporter](operation.mjs) checks the controller, copies its image, and represents each admitted call by its joint successor and an observable return count. It does not choose a new controller at the call site. This fragment covers finite support interpretations, exact qualified entry witnesses (scalar state fields, group, and weight), serial execution, and no pending events on entry or exit. The caller uses the finite successor table captured by verification, not a fresh query of the original model. Changing primitive callbacks afterward cannot change a prior table, and a new export checks the changed world rather than reusing old proof. The table is relative to the model checked at export; it does not certify that a deployed world cannot change.

The caller observes how many primitive commands actually ran, not whether an unobserved commit took effect. With the authored modeled deadline and priority restriction, normal and commit-before-reply calls take the ordinary route; the rollback-and-retry call takes the priority route. Collapsing the return to a bare success event leaves this caller without a valid policy in the same finite model. The native check runs the copied inner image against SQLite, reads the durable reservation, and checks the caller's queue file. The durations are logical command costs, not measured time or production guarantees.

[The component export](operation.mjs) also exposes a settled checked call to the same revisioned provider interface used by declared worlds. It requires a fully specified finite support entry and a checked return projection. The command count comes from the lower controller's accepted execution, not an upper model of its internal steps; it is a logical cost, not a timing guarantee. In the SQLite check, the declared outer world uses this component and generates the same two independently replayed dispatch controllers as before. A different entry or requested revision cannot reuse the same accepted call. This is scoped serial composition, not arbitrary recursive calls or transparent preservation of unexported internal effects.

## A specification that can be loaded and checked

[`dispatch-specification.json`](dispatch-specification.json) puts the authored procedure, open command choice, terminal acceptance, and score in one input. The [elaborator](specification.mjs) checks the terminal expressions against the world's declared scalar fields. An absent field stays unresolved; inconsistent sorts are rejected. It neither invents state values nor infers physical facts. This small finite presentation does not cover trajectory assertions, general dependent types, or the semantics inside opaque world primitives.

`node check-operation.mjs` runs the emitted programs against SQLite and checks the queue files. A change to the source deadline from 10 to 12 makes the retry branch use ordinary dispatch instead of priority. The verifier rejects the old image even if its receipt is replaced with the receipt for the revised source. The checked path records the authored procedure and the assertions actually used by synthesis; legacy callback inputs still depend on supplied premise IDs and are not serialized.

### Prescribing a procedure after a report

A source can use `receive` to prescribe a command and select an authored continuation from the actual delivered event vector. Each case pairs an exact vector (including possibly `[]`) with a procedure. An explicitly written `otherwise` handles unlisted vectors. A reachable vector with neither is an unresolved source obligation, not permission to stop or to invent a controller branch. The chosen case then follows the rest of the authored procedure. Open choices inside a case are still synthesized.

Both reasoning paths and installed-image verification use the same report-indexed residual. In [the existing manufacturing check](check-buridan.mjs), a fixed ship-only controller passes the aggregate floor at 1,330 but fails the revised source: after a bad inspection report the author requires rejection. The other report leaves the disposition open; the emitted controller still attains 1,843 in the independent replay. Delaying either report gives an empty vector at the first cut and leaves that source branch unresolved rather than revealing the raw report to the controller. The exact support variant also consumes authored cases in the bounded-table path, independently replaying the shared-draw policy and retaining a typed hole if its reachable blank report has no continuation.

Run `node check-buridan.mjs --authored-reports` with the optional table solver available for the support variant. This finite source form does not change the world model or the target's report vocabulary. The independent Lean raw-source route does not yet check it.

### Response obligations use delivered events

The same specification can require `responses: [{after: "commit", thenDelivered: "recorded"}]`. Every completion of that command, including one with an uncertain outcome, requires a matching delivery at a **strictly later** command cut before stopping. An already queued report counts only when it arrives. One matching delivery may discharge several earlier triggers for that clause. The rule concerns the delivered event name; the supplied world and target must give it the right meaning. It does not identify separate jobs or require a distinct receipt for each trigger.

The compiler derives a [finite trace monitor](response-monitor.mjs) from the clause and composes it *after* the target delivery relation. The monitor remembers whether a response is owed; it adds neither a world state field nor a controller observation. Both the backward and bounded-table paths must satisfy the trace monitor as well as the authored endpoint and cut requirements. The installed checker reconstructs the same obligation. The direct form is a bounded instance of the [response specification pattern](https://matthewbdwyer.github.io/psp/papers.html).

In [the native SQLite check](check-responses.mjs), the world, target, and reservation requirements are fixed. The original nine-command controller could stop on a successful commit; the new clause requires an audit even after that success. Under the new clause, nine commands cannot guarantee completion. A separately stated limit of ten permits both synthesis paths to emit controllers that use 5, 10, and 5 commands with no disconnect, disconnect before commit, and disconnect after commit. The separate replay checks the recorded trace directly and checks what persisted in SQLite. Delaying delivery of the successful audit by one more command defeats the same ten-command limit; a successful reply at the commit cut itself does not satisfy a strictly later response.

Run `node check-responses.mjs`, or add `--bounded-table` with the optional Z3 bridge. This is a finite response clause, not open-ended liveness. The Lean checker and the continuation handoff currently reject response clauses rather than silently forgetting their obligations.

## Supplied finite component laws

The C-BURIDAN program now consumes [`manufacture-world.json`](manufacture-world.json). Its local tables declare finite argument sorts, allowed writes, and joint successor/report rows, with weights where applicable. [Elaboration](world-tables.mjs) checks coverage, bindings, and normalization before passing the resulting kernels to the existing world assembler. A missing case is a hole, not a disabled command; a declared disabled case is explicit. The file supplies the component laws, not a policy. Initial populations, premises and the physical interpretation are supplied separately.

`node check-buridan.mjs` checks the emitted program against the unchanged original-source interpreter. Retargeting a report to a same-typed but different cell still type-checks and can produce a falsely optimistic controller for the original device. Removing the informative outcome from the supplied table changes what the compiler can establish. This is an exact finite presentation, not inference of component laws or a required encoding for opaque primitives.

The same command also runs the [checked entry point](verify-installed.mjs) on **both** the world file and [`manufacture-specification.json`](manufacture-specification.json). The installed receipt records the concrete finite world presentation as well as the authored specification. The test renames the sensor reports while keeping the premise identifiers unchanged. The old image then scores 57 out of 2,000 in the independent interpreter, even if given a current receipt; a newly emitted image restores 1,843. This checks the modeled report interface and does not authenticate a physical device.

The same world elaborator can link an explicitly registered, revisioned support primitive in place of a local table. A declaration checks the provider's input and output interface and uses the same wiring and effect qualification as table components. A missing implementation or a revision mismatch leaves a world hole. The mixed battery presentation uses registered interval computations for the two packs and literal Boolean tables for the duty component; its JSON world enters the same build as manufacturing. The provider receives local state and does not get the mission or make a control decision. Its law is still a supplied premise. This is not general external code loading. The independent Lean route covers transparent finite tables, not the registered interval providers.

A partial world may declare that two local ports name the same shared cell. [Wiring elaboration](world-wiring.mjs) propagates a named binding along the declared equalities and records the path to its anchor. An unanchored class stays open even if there is only one named cell of that sort; conflicting anchors are rejected. The same rule is exercised on the manufacturing sensor and the shared hidden battery parameter. Both emitted images match their explicitly wired, independently replayed counterparts. The JavaScript and independent Lean routes both consume the original declarations on the exact weighted path, including partial weighted cases. See the independent check below; no Lean claim is made for the opaque battery.

## Generated obligations on transitions

A specification may now require a lower or upper bound on a named quantity during a command. The world declares which evidence contract can supply that quantity, together with its model revision and the before/after fields it depends on. The bound must answer that actual query; a valid bound for a different transition does not count. The supplied dependency list and validity of the bound still belong to the model premises. Elaboration generates the comparison on the appropriate endpoint and puts it at the command node, so it is evaluated on every admitted joint outcome before proceeding to the report-indexed continuation. The checked image verifier uses the same obligation. The bound is evidence about that transition only, not a state variable, a report to the controller, or an assertion of device authenticity.

`node check-effect-rules.mjs` uses the same stationary-supply model, driver interface and opaque interval calculation for two different service voltage floors. Only the source changes. The emitted programs choose different orders; independent numerical runs see a minimum service voltage of about 3.163 V with a 3.15 V floor and 3.135 V with a 3.13 V floor. A missing or insufficient bound gives an uncertified result, not a finding of physical impossibility. The native `node check-operation.mjs` also exercises the same rule in the other direction: it checks an upper bound on the reservation call's executed command count. Proof-producing arbitrary solvers, composition of multiple bounds on the same quantity, and general temporal assertions are not supported by this interface.

## Composing command costs

The checked source can also require an additive budget (`sum-at-most`) over specified commands with nonnegative integer effects. The generated continuation subtracts each checked upper bound from the remaining allowance on that same history, before grouping histories by the delivered report. Neither the driver nor the emitted policy is given the analysis budget as a sensor. This does not infer costs of commands outside the source clause, and bounds can be conservative.

The native SQLite caller now gets its modeled deadline from this rule rather than from a final timestamp assembled by world code. The source still separately says when the priority route is permitted. Each of the retry and ordinary dispatch commands costs less than 10 individually, but their costs add to 12. The verifier accepts that sequence if only an individual bound is requested and rejects it under the cumulative budget of 10, even when its receipt is replaced. `node check-operation.mjs` checks the actual inner command count and outer queue effect. Logical costs are not measured time.

## Independent checked acceptance

With Lean 4.28.0 on the path, run `node check-buridan.mjs --validated`. [The launcher](validated-build.mjs) treats the JavaScript compiler's image as a proposal. It passes the original world, specification, target, initial population, and image to [the Lean validator](Validator.lean), without the compiler's continuation representation. The launcher returns the checked image only on explicit validator success; unavailable or unsupported inputs never fall back to the shared JavaScript checker.

Both documented `--validated` suites ran end to end on the [#1479 snapshot](https://github.com/eternal-november/eos-research-programmes/tree/b304261f780dc45707b0460e476deddae07e6df7/projects/semantic-synthesis-explorations/prototype) with Node 24.22.3 and the official Linux Lean 4.28.0 release. The manufacturing gate reported 1,843; Mastermind verified 27, 26 and 8 under its stated variants. The separate AXLE runs described below are historical checks. The external Lean toolchain is not bundled in this repository.

**Can a controller be certified from a partial world?** The Lean validator independently reconstructs the effective wiring from the original `sameCells` edges and original anchors. It closes each finite class under its supplied links and requires exactly one named, well-sorted cell per class; a missing anchor is not inferred from the set of declarations of that sort. The [source acceptance theorem](Validator.lean) `accepted_json_realizes_authored_source` now uses that effective wiring in `WorldDenotes`. It does not depend on the JavaScript binding result or its receipt. `node check-buridan.mjs --validated` checks the same result (1,843) and executable with the inspection port explicit or inferred. Removing the equation or sole anchor or introducing conflicting anchors is rejected. Replacing the equation by a well-typed reference to the painted cell changes the world and fails the old controller's score floor. The Node replay and Lean entry point were exercised separately, using the launcher's exact serialized proposals in Lean. This covers supplied equality classes for finite exact tables, not general semantic elaboration.

`SemanticSynthesis.Validator.accepted_image_realizes` proves that accepted images realize the typed finite semantics: authored command eligibility, exact delivered reports, all positive-mass branches, and the stated weighted floor. This route supports single-component or explicitly product-coupled synchronous commands over declared finite Boolean, safe integer, or text domains, completed-command delivery queues, and flat authored sequences and choices. It accepts a terminal predicate with Boolean operations, typed equality and integer bounds, and one or more separately weighted scenario populations with a constant or indicator score. Each group must have positive input mass; group labels are not available to the installed controller. The top-level `accepted_json_realizes_authored_source` theorem additionally relates the accepted run to the original JSON specification: exact authored command positions and choices, Boolean indicator, and the authored vector of numeric floors. The same theorem relates the image's raw instructions and exits to the typed execution and preserves the declared target addresses and per-command report and delay rules. It also relates the supplied world to the actual finite command tables: component selection, cell sorts, read and write wiring, outcome patches, report ownership and weights. It preserves the declared initial states, masses and group assignments, and checks each group's score separately. The statement begins at a parsed JSON value, and leaves agreement of the wire encoding with external runtimes and physical correspondence outside scope. Wall-clock delivery, opaque procedures, and the general synthesis contract are not covered.

The six normal Node checks run without Lean. The subprocess wiring was checked with a stand-in process that recorded the exact inputs, then those same inputs ran through the real Lean `main` with stdout, stderr and exit status checked in AXLE. The native `lean --run` process was not available in the test environment. The real Lean evaluator returns 1,843 for the original and mass-split inputs, and rejects the swapped reports and premature stop.

The validated run also retests the existing manufacturing behavior with a three-value text surface description and an integer notification field. A typed terminal comparison now checks that notification agrees with processing. The emitted image is exercised against the same independent plant interpreter; a state outside its declared domain or a violated terminal assertion does not pass. This tests the widened type and predicate semantics, not an independent transfer to a second problem.

The same proof now admits a synchronous command with several participants when the source world explicitly declares a product law, nonconflicting shared writes and at most one report provider. Local kernels all read the same pre-state; their patches and mass are combined before applying writes. The validated paint-and-snapshot variant exercises two weighted participants: the snapshot sees the pre-paint item, while the robot alone reports. The independent replay checks that a post-paint read would disagree on some executions. Missing product, conflicting writers, wrong read wiring and selecting the wrong reporting component are rejected. This tests the shared composition law within the existing benchmark; it is not an independent transfer or a claim of arbitrary coupled noise.


The independent checker uses the runtime's [ECMAScript JSON quoting](https://tc39.es/ecma262/multipage/structured-data.html#sec-quotejsonstring) for ordered dispatch batches, including empty batches. It checks that image keys use that exact framing rather than accepting other JSON spellings of the same report. The manufacturing suite preserves the original score after a report relabeling involving control characters, quotation marks and Unicode; its validated mode checks the same emitted image against the original inputs. Pending reports are kept per execution and cannot be read by the source or controller before delivery. At each completed command, earlier queued reports age first; reports due at that cut are delivered in queue order. A report scheduled beyond the final command does not become an observation within the checked run.

The manufacturing validated mode also shifts the inspection report to the completion cut of the disposition command. An independent replay emits no event at the two earlier cuts and emits the delayed report before the new acknowledgment when both arrive together. The same world reaches 1,843 with immediate evidence but only 1,330 under the delayed target. The old image is rejected on the new target. A freshly emitted delayed image meets a separately stated floor of 1,300; it does not meet the original 1,601 floor.

The manufacturing test also supplies two possible initial laws for the relationship between flaw and visible blemish. The world dynamics and controller interface are fixed; the law is not handed to the controller as an observation. Separate policies can pass their own scenario floors, and a pooled objective passes while missing one of those floors. The independent checker rejects the pooled image under the separate floors. A single policy meets the lower pair of floors, with scores 11,970 and 1,330 in the separately declared mass units. This is a finite family over one modeled world, not a solver for arbitrary probabilistic uncertainty.

## Frozen transfer to adaptive Mastermind

Run [`node check-mastermind.mjs`](check-mastermind.mjs) for the source oracle and the emitted-controller replay; append `--validated` with Lean 4.28.0 available to require the independent Lean gate. The compiler, target interpretation, and validator were frozen at [6e23dff](https://github.com/eternal-november/eos-research-programmes/tree/6e23dff83c99611f1503c25b9461d38c70aa2b0f/projects/semantic-synthesis-explorations/prototype) before this different problem was selected. The new file supplies only the rules, allowed choices, deadline, port bindings, and checks.

The test uses the three-position, three-color instance listed in [Bonet's Table 9.2](https://ftp.cs.ucla.edu/pub/stat_ser/r315.pdf#page=123) with the [standard black-and-white scoring rule](https://arxiv.org/pdf/1207.0773v2#page=2). All 27 secrets and guesses are allowed, including repeated colors. The secret persists and every reply is determined by that same secret and the chosen guess. Each secret has unit weight, so a floor of 27 means success on every secret, not a claim about how people choose secrets. Two or three open probes are followed by a separate final declaration. The source oracle computes matching colors from multiplicities and checks all 729 secret/guess pairs against the supplied rows. For any pair of probe choices, each final distinguishable group can contribute at most one correct declaration. Counting those groups independently establishes the matched scores.

| Probe and report conditions | Secrets that can be correctly declared |
| --- | ---: |
| Two probes fixed in advance, both reports available | 25 |
| Two adaptive probes, both reports available | 26 |
| Two adaptive probes, first report blanked | 8 |
| Three adaptive probes, all reports available | 27 |

The two-probe all-secret target was tested and rejected, not silently replaced. The accepted three-probe controller was replayed against all 27 secrets. With two probes the compiler found a controller achieving 26 using different second guesses on different reports; deleting an actually used branch caused rejection. The benchmark's published worst-case cost of two does not carry over to this scoring rule. [Bonet's illustrative encoding in Fig. 4.2](https://ftp.cs.ucla.edu/pub/stat_ser/r315.pdf#page=55) counts a guessed color whenever it appears anywhere in the secret; its natural extension to three colors gives 27 under two probes in the direct check. That is an alternative explanation of the discrepancy, not evidence that the historical executable used precisely this extension.

The exact proposals and altered claims sent at the Node launcher boundary were exercised through the unchanged Lean `main` in AXLE. It accepted 27, 26 and 8 under their stated inputs and rejected the stricter scores and missing branch. That historical run did not include the native combined command; the later snapshot check above did. This transfer exercises adaptive evidence about a shared persistent state; it does not exercise synchronous products in a second domain or show a planning speedup.
