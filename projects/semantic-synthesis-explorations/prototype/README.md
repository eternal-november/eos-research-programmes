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

## What runs

[The core](core.mjs) builds a continuation expression from authored sequencing, required commands, finite choices and a bounded repetition fragment. The solver consumes those expressions, groups joint successors by delivered event, and holds each control decision common across states in the same observed branch. Finite support enclosures and exact integer-weight stochastic rows are interpreted separately. Only the weighted mode supports numeric terminal scores; weights cannot silently lose mass. In support mode terminal acceptance and transition obligations quantify over the possible outcomes, without assigning scores by counting rows. A numeric objective outside that interpretation is unresolved. The generated command names determine which addresses must be bound on the target. An emitted instruction table receives only delivered event labels at execution.

Inspection and battery are development fixtures, not held-out capability tests. Their [joint check](check.mjs) exercises both through the same entry point. Their models and execution oracles are separated from the compiler: inspection independently drives the emitted instruction table from packets and probe outcomes, and the battery check runs numerical trajectories. Binding checks preserve a missing or ambiguous resolution rather than supplying it as a control choice. A no-plan result on a conservative enclosure is not an impossibility claim.

[The event pullback](event-pullback.mjs) interprets a generated event and its effect obligations against the bound world and delivered report interface. It applies an observation-indexed continuation to each whole population that shares a delivered report, then combines those results in the chosen logic. Exact weighted synthesis and synthesis against support enclosures use this same operation. Weighted outcomes conserve mass; support outcomes do not become probabilities. A missing qualified bound stays distinct from an unavailable command. The manufacturing check also applies the operation to two fixed continuations without searching and checks both scores against the independent forward replay. This is a reusable operation in the finite model, not evidence of transfer to arbitrary dynamics.

## Supplied world composition

[World assembly](world.mjs) binds local reading and writing ports to explicit shared cells and interprets declared synchronous commands. Every participant reads the same pre-state; only declared local writes are applied. Conflicting writers and missing bindings stay unresolved. A command with multiple participants must declare product coupling in this fragment; it is not inferred merely from the availability of separate marginals. Support products and probability products use distinct interpretations. The synchronization presentation borrows from [JANI](https://www.stormchecker.org/files/BDHHJT17.pdf); this prototype is not a JANI importer.

The manufacturing model binds its inspector to surface blemish rather than the hidden flaw. A wrong binding can preserve the shape of an executable while inventing a passing score; the separate plant replay rejects that score. The station supply composes two pack enclosures and a duty monitor in the same action, with both packs reading the one supplied health assignment, rather than independently selecting initial pack types. Existing source and ODE interpreters remain the comparison.

A component can declare the local read and write paths on which a bound depends. Assembly maps those paths through the same wiring as the transition itself, and binds returned evidence to the operation that actually ran. Missing scope and multiple producers for the same measure are not inferred as a joint bound. The battery test renames shared cells without changing the provider or source; the emitted controller is unchanged, while replacing the derived scope with its pre-rebind version makes the build uncertified. The numerical provider remains a supplied premise, not a verified physical law.

## Structural transfer

[The transfer check](check-buridan.mjs) uses Draper, Hanks and Weld's [C-BURIDAN model, Figures 1–3 and 6 and footnote 6](https://arxiv.org/pdf/1302.6801v1). The first transfer ran against the [frozen #1443 snapshot and checksum manifest](https://github.com/eternal-november/eos-research-programmes/tree/26650f810504456bd8eb508027351b1b69e5809d/projects/semantic-synthesis-explorations/prototype). Only the challenge adapter and test were added for that run. The author prescribes inspection, painting and notification and delegates a single disposition choice; the original planner's freedom to synthesize more general orders is not claimed here.

The unchanged compiler emits reject on a bad reading and ship on an OK reading, reproducing 1,843 successes in 2,000 equiprobable cases (92.15%). Reversing the two authored operations removes the cue in the executions that can succeed; the best policy in that same envelope reaches 1,330/2,000. A separate source interpreter exhausts all four disposition tables per order. Removing the live bad-reading branch from the emitted program is rejected at execution. The reported outcome uses the published probabilities, not hardware data or privileged knowledge of flaws.

## Target delivery and installed-image checks

[Target delivery](target.mjs) composes a declared event interface with the world before synthesis. The same command addresses can give different observation histories. This finite interface specifies delivery at command completions: the controller only sees the events delivered by that cut. A missing or incomplete delivery rule produces an unresolved typed requirement, not an optimistic observation.

[Installed-image verification](verify-installed.mjs) checks a fixed program against the source, event interface, declared semantic premises and required score or safety condition without synthesizing another program. A check records which premises it uses. This is not authentication of the target or proof that the supplied world and event laws describe physical devices. The verifier shares the source-to-obligation interpretation, so the [target regression](check-target.mjs) also runs the image against separate plant executions.

The regression holds the world and source fixed. When a target delivers the manufacturing cue before the decision, the emitted policy uses it; if the target delivers it afterward, the compiler emits a different policy and cannot meet the original score. In the support-valued battery check, a syntactically valid change to the emitted service command fails verification and independently violates the modeled voltage floor. No plan on the enclosure remains `uncertified`, not a claim of physical impossibility.

This is a finite integration result, not a new planning algorithm or discharge of the research contract. The program syntax is provisional; exactness of a physical interpretation is supplied, not discovered or certified by these checks. No general elaboration theorem, arbitrary world model, continuous target installation, or physical trial is claimed.

The installed-image and device replays reject premature termination even when no unsafe command is issued. The supply's background-action enclosure checks the loaded pack; earlier fixture code checked the other pack. The repeated-background regression exposes the difference. The original emitted schedules still pass the separate trajectory checks.

## Native SQLite driver

[Run `node check-sqlite.mjs`](check-sqlite.mjs) with Node 24 and its built-in SQLite module. This check uses temporary file-backed databases. The [world and source](reservation-world.mjs) declare a single inventory reservation whose stock update and order record must become visible together. The source leaves the order of primitive actions and response to a lost reply open. Synthesis chooses an executable transaction and the continuation after ambiguity. The [driver](sqlite-driver.mjs) implements individual database commands, not the policy.

The same emitted controller finishes the reservation without duplication in ordinary execution and when the driver closes its connection either before commit or after commit but before reporting success. A separate database connection checks the stock and log after each action. A driver that immediately commits individual writes exposes the partial update. Without the qualified durable read, no policy in the supplied finite command and fault model meets the same requirements.

SQLite's [transaction](https://sqlite.org/lang_transaction.html) and [isolation](https://sqlite.org/isolation.html) documentation motivates the declarations. The injected disconnects are controlled tests, not power-loss, storage, or concurrent-writer fault tests. The installed-image check is relative to these premises. No third-party package or new planner is involved.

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

## A specification that can be loaded and checked

[`dispatch-specification.json`](dispatch-specification.json) puts the authored procedure, open command choice, terminal acceptance, and score in one input. The [elaborator](specification.mjs) checks the terminal expressions against the world's declared scalar fields. An absent field stays unresolved; inconsistent sorts are rejected. It neither invents state values nor infers physical facts. This small finite presentation does not cover trajectory assertions, general dependent types, or the semantics inside opaque world primitives.

`node check-operation.mjs` runs the emitted programs against SQLite and checks the queue files. A change to the source deadline from 10 to 12 makes the retry branch use ordinary dispatch instead of priority. The verifier rejects the old image even if its receipt is replaced with the receipt for the revised source. The checked path records the authored procedure and the assertions actually used by synthesis; legacy callback inputs still depend on supplied premise IDs and are not serialized.

## Supplied finite component laws

The C-BURIDAN program now consumes [`manufacture-world.json`](manufacture-world.json). Its local tables declare finite argument sorts, allowed writes, and joint successor/report rows, with weights where applicable. [Elaboration](world-tables.mjs) checks coverage, bindings, and normalization before passing the resulting kernels to the existing world assembler. A missing case is a hole, not a disabled command; a declared disabled case is explicit. The file supplies the component laws, not a policy. Initial populations, premises and the physical interpretation are supplied separately.

`node check-buridan.mjs` checks the emitted program against the unchanged original-source interpreter. Retargeting a report to a same-typed but different cell still type-checks and can produce a falsely optimistic controller for the original device. Removing the informative outcome from the supplied table changes what the compiler can establish. This is an exact finite presentation, not inference of component laws or a required encoding for opaque primitives.

The same command also runs the [checked entry point](verify-installed.mjs) on **both** the world file and [`manufacture-specification.json`](manufacture-specification.json). The installed receipt records the concrete finite world presentation as well as the authored specification. The test renames the sensor reports while keeping the premise identifiers unchanged. The old image then scores 57 out of 2,000 in the independent interpreter, even if given a current receipt; a newly emitted image restores 1,843. This checks the modeled report interface and does not authenticate a physical device.

The same world elaborator can link an explicitly registered, revisioned support primitive in place of a local table. A declaration checks the provider's input and output interface and uses the same wiring and effect qualification as table components. A missing implementation or a revision mismatch leaves a world hole. The mixed battery presentation uses registered interval computations for the two packs and literal Boolean tables for the duty component; its JSON world enters the same build as manufacturing. The provider receives local state and does not get the mission or make a control decision. Its law is still a supplied premise. This is not general external code loading, and the independent Lean route still covers only its explicit exact weighted tables.

## Generated obligations on transitions

A specification may now require a lower or upper bound on a named quantity during a command. The world declares which evidence contract can supply that quantity, together with its model revision and the before/after fields it depends on. The bound must answer that actual query; a valid bound for a different transition does not count. The supplied dependency list and validity of the bound still belong to the model premises. Elaboration generates the comparison on the appropriate endpoint and puts it at the command node, so it is evaluated on every admitted joint outcome before proceeding to the report-indexed continuation. The checked image verifier uses the same obligation. The bound is evidence about that transition only, not a state variable, a report to the controller, or an assertion of device authenticity.

`node check-effect-rules.mjs` uses the same stationary-supply model, driver interface and opaque interval calculation for two different service voltage floors. Only the source changes. The emitted programs choose different orders; independent numerical runs see a minimum service voltage of about 3.163 V with a 3.15 V floor and 3.135 V with a 3.13 V floor. A missing or insufficient bound gives an uncertified result, not a finding of physical impossibility. The native `node check-operation.mjs` also exercises the same rule in the other direction: it checks an upper bound on the reservation call's executed command count. Proof-producing arbitrary solvers, composition of multiple bounds on the same quantity, and general temporal assertions are not supported by this interface.

## Composing command costs

The checked source can also require an additive budget (`sum-at-most`) over specified commands with nonnegative integer effects. The generated continuation subtracts each checked upper bound from the remaining allowance on that same history, before grouping histories by the delivered report. Neither the driver nor the emitted policy is given the analysis budget as a sensor. This does not infer costs of commands outside the source clause, and bounds can be conservative.

The native SQLite caller now gets its modeled deadline from this rule rather than from a final timestamp assembled by world code. The source still separately says when the priority route is permitted. Each of the retry and ordinary dispatch commands costs less than 10 individually, but their costs add to 12. The verifier accepts that sequence if only an individual bound is requested and rejects it under the cumulative budget of 10, even when its receipt is replaced. `node check-operation.mjs` checks the actual inner command count and outer queue effect. Logical costs are not measured time.

## Independent checked acceptance

With Lean 4.28.0 on the path, run `node check-buridan.mjs --validated`. [The launcher](validated-build.mjs) treats the JavaScript compiler's image as a proposal. It passes the original world, specification, target, initial population, and image to [the Lean validator](Validator.lean), without the compiler's continuation representation. The launcher returns the checked image only on explicit validator success; unavailable or unsupported inputs never fall back to the shared JavaScript checker.

`SemanticSynthesis.Validator.accepted_image_realizes` proves that accepted images realize the typed finite semantics: authored command eligibility, exact delivered reports, all positive-mass branches, and the stated weighted floor. This route supports single-component or explicitly product-coupled synchronous commands over declared finite Boolean, safe integer, or text domains, completed-command delivery queues, and flat authored sequences and choices. It accepts a terminal predicate with Boolean operations, typed equality and integer bounds, and one weighted population with a constant or indicator score. The top-level `accepted_json_realizes_authored_source` theorem additionally relates the accepted run to the original JSON specification: exact authored command positions and choices, Boolean indicator, and numeric floor. The same theorem relates the image's raw instructions and exits to the typed execution and preserves the declared target addresses and per-command report and delay rules. It also relates the supplied world to the actual finite command tables: component selection, cell sorts, read and write wiring, outcome patches, report ownership and weights. It preserves the declared initial states and masses. The statement begins at a parsed JSON value, and leaves agreement of the wire encoding with external runtimes and physical correspondence outside scope. Wall-clock delivery, opaque procedures, and the general synthesis contract are not covered.

The six normal Node checks run without Lean. The subprocess wiring was checked with a stand-in process that recorded the exact inputs, then those same inputs ran through the real Lean `main` with stdout, stderr and exit status checked in AXLE. The native `lean --run` process was not available in the test environment. The real Lean evaluator returns 1,843 for the original and mass-split inputs, and rejects the swapped reports and premature stop.

The validated run also retests the existing manufacturing behavior with a three-value text surface description and an integer notification field. A typed terminal comparison now checks that notification agrees with processing. The emitted image is exercised against the same independent plant interpreter; a state outside its declared domain or a violated terminal assertion does not pass. This tests the widened type and predicate semantics, not an independent transfer to a second problem.

The same proof now admits a synchronous command with several participants when the source world explicitly declares a product law, nonconflicting shared writes and at most one report provider. Local kernels all read the same pre-state; their patches and mass are combined before applying writes. The validated paint-and-snapshot variant exercises two weighted participants: the snapshot sees the pre-paint item, while the robot alone reports. The independent replay checks that a post-paint read would disagree on some executions. Missing product, conflicting writers, wrong read wiring and selecting the wrong reporting component are rejected. This tests the shared composition law within the existing benchmark; it is not an independent transfer or a claim of arbitrary coupled noise.


The independent checker uses the runtime's [ECMAScript JSON quoting](https://tc39.es/ecma262/multipage/structured-data.html#sec-quotejsonstring) for ordered dispatch batches, including empty batches. It checks that image keys use that exact framing rather than accepting other JSON spellings of the same report. The manufacturing suite preserves the original score after a report relabeling involving control characters, quotation marks and Unicode; its validated mode checks the same emitted image against the original inputs. Pending reports are kept per execution and cannot be read by the source or controller before delivery. At each completed command, earlier queued reports age first; reports due at that cut are delivered in queue order. A report scheduled beyond the final command does not become an observation within the checked run.

The manufacturing validated mode also shifts the inspection report to the completion cut of the disposition command. An independent replay emits no event at the two earlier cuts and emits the delayed report before the new acknowledgment when both arrive together. The same world reaches 1,843 with immediate evidence but only 1,330 under the delayed target. The old image is rejected on the new target. A freshly emitted delayed image meets a separately stated floor of 1,300; it does not meet the original 1,601 floor.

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

The exact proposals and altered claims sent at the Node launcher boundary were exercised through the unchanged Lean `main` in AXLE. It accepted 27, 26 and 8 under their stated inputs and rejected the stricter scores and missing branch. A single native process-chain invocation still needs a machine with Lean installed. This transfer exercises adaptive evidence about a shared persistent state; it does not exercise synchronous products in a second domain or show a planning speedup.
