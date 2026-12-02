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

[The core](core.mjs) builds a continuation expression from authored sequencing, required commands, finite choices and a bounded repetition fragment. The solver consumes those expressions, groups joint successors by delivered event, and holds each control decision common across states in the same observed branch. Finite support enclosures and exact integer-weight stochastic rows are interpreted separately; weighted primitives cannot silently lose mass. The generated command names determine which addresses must be bound on the target. An emitted instruction table receives only delivered event labels at execution.

Inspection and battery are development fixtures, not held-out capability tests. Their [joint check](check.mjs) exercises both through the same entry point. Their models and execution oracles are separated from the compiler: inspection independently drives the emitted instruction table from packets and probe outcomes, and the battery check runs numerical trajectories. Binding checks preserve a missing or ambiguous resolution rather than supplying it as a control choice. A no-plan result on a conservative enclosure is not an impossibility claim.

## Supplied world composition

[World assembly](world.mjs) binds local reading and writing ports to explicit shared cells and interprets declared synchronous commands. Every participant reads the same pre-state; only declared local writes are applied. Conflicting writers and missing bindings stay unresolved. A command with multiple participants must declare product coupling in this fragment; it is not inferred merely from the availability of separate marginals. Support products and probability products use distinct interpretations. The synchronization presentation borrows from [JANI](https://www.stormchecker.org/files/BDHHJT17.pdf); this prototype is not a JANI importer.

The manufacturing model binds its inspector to surface blemish rather than the hidden flaw. A wrong binding can preserve the shape of an executable while inventing a passing score; the separate plant replay rejects that score. The station supply composes two pack enclosures and a duty monitor in the same action, with both packs reading the one supplied health assignment, rather than independently selecting initial pack types. Existing source and ODE interpreters remain the comparison.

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
