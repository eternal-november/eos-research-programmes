# Interruptible affine race synthesis

**New interaction law:** the program can arm a timer, then cancel it in a handler
before the timer submits an irrevocable command. Meanwhile the plant follows
continuous dynamics and can cross a guard and reset without waking the program.
A guard occurrence, delivered interrupt, timer firing, and actuator commit are
different cuts. Synthesis derives their race from the supplied dynamics and
target, and the acceptance gate replays the emitted program against the
original laws.

This is a provisional executable family, not a common world representation.
[Race-prefix transport](Race_Prefix_Transport.tex) gives the semantic law, exact
scope, and the obstruction to negative reflection through approximations.

## Interfaces

* **Plant:** a finite set of modes, a rational constant vector field in each,
  and a finite nonempty set of exact, potentially hidden initial states.
  Physical time and the flow stay continuous. Each autonomous edge has an affine
  closed guard, minimum residence time, affine reset and optional report.
  It is urgent at the first admissible hit. A zero-residence edge must strictly
  decrease a declared natural-valued instantaneous rank; a positive-residence
  edge can recur. Command commit, not its request or timer callback, checks the
  operation's source guard and applies its physical reset and optional report.
* **Target:** one timer slot, one irrevocable command slot, a finite set of
  allowable positive alarm delays, explicit arm/dispatch capability by name,
  positive commit latency support, addressed report delivery-delay support
  including optional loss, optional firing notification, and one or more
  admitted priority orders for simultaneous events. This one-recipient target
  chooses a fresh listed support member whenever its rule is invoked. In the
  present profile, separate latency and report selections are unrestricted
  jointly; the Cartesian support is part of these supplied target laws, not
  an inference from marginal evidence. A persistent or coupled timing
  envelope would need a distinct supplied law. A fired timer has handed the
  operation to the command slot even if its callback has not arrived. Cancel
  removes only a currently armed timer, not a submitted action. The native
  contract serializes one handler with each selected delivery; the program
  may take exactly one instruction there (or at start). A handler's action
  is issued before selecting another event at that time. Its only inputs
  are a delivered label and the target's declared stamp (exact, bucket, or
  no clock); two distinct deliveries of identical payload/stamp are still
  two genuine invocations.
* **Specification:** affine invariants over the whole run through an inclusive
  physical deadline; a settled, explicit finish in a permitted mode/region,
  then safety through and satisfaction of that region at the deadline. Initial
  states, pre-/post-event states, and time between events all count. Pending
  work cannot be quietly abandoned. The deadline is checked by the
  verification host, not delivered as extra feedback to the program. The
  guarantee ends at that deadline.
* **Analysis:** exact first-hit calculation, enclosure-free affine segment
  checks, then the constructive knowledge subset game of
  [Chatterjee, Doyen, Henzinger and Raskin, §3.1, Theorem 3.4](https://lmcs.episciences.org/1094),
  specialized here to the least sure-completion attractor. Hidden failures
  across a cut are absorbing losses even if other possibilities deliver a
  report. There is no guessed controller row budget. The exact finite search
  can be expensive; a resource cap returns unresolved.
* **Realization and check:** the image contains instructions and a map from
  actual next report keys to instruction indices. The executable has no
  plant state, proof graph, queue, or clock read of its own. Before dispatch
  native verification independently recomputes absolute-time guard roots and
  race priority from the original plant/target; it checks the supplied image,
  including all actual report branches, its command authority, inter-cut
  effects and deadline. The reference host then executes that same image.

Unlike the existing sampled affine held-command path, a silent plant reset
or a delivery can preempt a scheduled actuation **during** the interval.
Unlike the atomic open-assembly path, physical time does not count command
completions. Unlike the held-stochastic path, there are no probabilities or
continuous disturbance tubes. These claims do not supersede those profiles.

## Program and boundaries

Use [source.mjs](source.mjs) for the exact source schema, with rationals encoded
as strings. The authored format tag is **interruptible-affine-race-v0**.
[compiler.mjs](compiler.mjs) composes the [prefix interpreter](race-prefix.mjs)
and [knowledge game](knowledge-game.mjs).
[native.mjs](native.mjs) implements the independent original-law gate and
reference host; [program.mjs](program.mjs) is the observation-only executable
interpreter. Public functions take parsed data. The image binds the canonical
parsed original source, not its JSON whitespace or an unchecked lowering.

From this directory, with Node:

```sh
node cli.mjs compile job.json > controller.json
node cli.mjs check job.json controller.json
node cli.mjs run job.json controller.json
node conformance.mjs
```

The run command independently verifies all admitted choices before constructing
a controller; it can execute one different admitted run by providing a JSON
array of adversary choice indices (only nontrivial branches consume indices).
These are reference model executions, not claims about OS or wall-clock
timer behavior. A native device would need its actual issue/commit latency,
delivery and cancellation protocol, priority, and clock behavior checked
against this contract. Callback processing time is zero at the declared
serialized grant in this profile. No code generation into a specific device
OS or driver timing validation is claimed here.

A wrong controller may produce a native countertrace.
**no-policy-in-exact-profile** is a negative from exhaustive analysis
relative to this exact authored support and controller interface, not a
claim beyond it. It differs from malformed declarations, unsupported
profiles, analysis budget exhaustion and a candidate the original-law
checker did not certify. A controller after a source change must be checked
again. The tests also rebind the old controller to the revised source so
rejection is not merely a source-digest mismatch.

## Frontier reuse and limits

The operationally reused construction is the published finite observation
subset reduction and its ordinary sure-reachability attractor, not the
article's optimized antichain solver. The strongest simple comparator here
is exhaustive observation-history search using the independent original
race semantics. Both methods see exactly the same authored authority,
delivery and support. There is no planner-speed or priority claim.

[Cassez et al., ATVA 2007](https://homes.cs.aau.dk/~adavid/publications/28-potiga.pdf)
already derive a finite game for partial-information timed control using
unchanged-observation closure and a stuttering strategy class. Here a
physical cut is a *delivered occurrence*, not just the value of a state
observation; no extra wake is implied when a hidden guard changes a state,
and two identical actual deliveries are not erased. Their symbolic
clock-zone technique is a stronger next backend match if the authored
effect/clock interface is shown representable. No UPPAAL/TIGA installation
or exact export for this partial-observation target was established.
[Chatterjee, Henzinger and Prabhu](https://arxiv.org/abs/1011.0688) treat
receptiveness and robustness in timed parity games. The current gate has
positive dwell/latency or a well-founded immediate transition discipline,
an authored horizon, and a listed finite latency support. It does not
prove receptiveness or tolerance to all jitter in a real interval.

General affine differential equations, non-point initial regions, dense
delay uncertainty, continuous or decentralized actuation choices, and
many interacting physical open components are not decided by this
implementation. Guards do not query clocks or a solver at runtime; the
language and effective analysis are smaller than the semantic question.
