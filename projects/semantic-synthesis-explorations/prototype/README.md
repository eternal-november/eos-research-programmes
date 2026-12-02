# Finite source-to-controller prototype

This prototype uses one compiler and event runtime for two development fixtures and a separately selected published transfer. The fixtures supply a finite world, one specification, and target command bindings. They do not supply the controller.

```sh
cd projects/semantic-synthesis-explorations/prototype
sha256sum -c FROZEN.sha256
node check.mjs
node check-buridan.mjs
```

No package install is required. The checks were run with Node 24.

## What runs

[The core](core.mjs) builds a continuation expression from authored sequencing, required commands, finite choices and a bounded repetition fragment. The solver consumes those expressions, groups joint successors by delivered event, and holds each control decision common across states in the same observed branch. Finite support enclosures and exact integer-weight stochastic rows are interpreted separately; weighted primitives cannot silently lose mass. The generated command names determine which addresses must be bound on the target. An emitted instruction table receives only delivered event labels at execution.

Inspection and battery are development fixtures, not held-out capability tests. Their [joint check](check.mjs) exercises both through the same entry point. Their models and execution oracles are separated from the compiler: inspection independently drives the emitted instruction table from packets and probe outcomes, and the battery check runs numerical trajectories. Binding checks preserve a missing or ambiguous resolution rather than supplying it as a control choice. A no-plan result on a conservative enclosure is not an impossibility claim.

## Structural transfer

[The transfer check](check-buridan.mjs) uses Draper, Hanks and Weld's [C-BURIDAN model, Figures 1–3 and 6 and footnote 6](https://arxiv.org/pdf/1302.6801v1). It was selected after freezing the four files listed in the checksum manifest. Only the challenge adapter and test were added. The author prescribes inspection, painting and notification and delegates a single disposition choice; the original planner's freedom to synthesize more general orders is not claimed here.

The unchanged compiler emits reject on a bad reading and ship on an OK reading, reproducing 1,843 successes in 2,000 equiprobable cases (92.15%). Reversing the two authored operations removes the cue in the executions that can succeed; the best policy in that same envelope reaches 1,330/2,000. A separate source interpreter exhausts all four disposition tables per order. Removing the live bad-reading branch from the emitted program is rejected at execution. The reported outcome uses the published probabilities, not hardware data or privileged knowledge of flaws.

This is a finite integration result, not a new planning algorithm or discharge of the research contract. The program syntax is provisional; exactness of a physical interpretation is supplied, not discovered or certified by these checks. No general elaboration theorem, arbitrary world model, continuous target installation, or physical trial is claimed.
