# Checked theory transport

How can synthesis use a changed world presentation without silently changing what its controller is allowed to observe or promise?

[Checked Changes of Presentation and Synthesis Meaning](Checked_Theory_Transport.tex) distinguishes institutional model reducts, assertion translation, causal realization, and evidence transport. Its relational and stochastic transfer theorems justify the implemented constructions. The model-amalgamation section explains why agreement of reducts does not supply a usable joint world law.

The shared implementation derives and checks **state-forgetting transport chains** in two existing theories:

- Symbolic rational feedback: existential image of linear relations, universal image of assertions, checked enabledness, and exact affine controller synthesis. Rational state and action domains are not discretized.
- Finite adversarial probability: joint successor/report pushforwards, unions of whole lotteries over hidden fibres, checked enabledness, and exact worst-case score synthesis.

The same chain construction feeds both native synthesizers. The emitted image is then independently accepted and run against the original world, source and target. The executable causal interface map is currently identity: command addresses, delivered observations, delivery timing and source procedure are preserved. This is positive transport only; a failed abstract synthesis does not prove native impossibility.

## Interfaces and results

`transport.mjs` exports `deriveTheoryReduct`, `checkTheoryReduct`, `composeTheoryChain`, `synthesizeThroughTheory`, `checkTransportedController`, and `installTransportedController`. An edge carries the target presentation, a scoped manifest, and a fibre-specific witness. Constructor identifiers name actual checked implementations, not promises from arbitrary plugins.

`amalgamation.mjs` separately exports `proposeAmalgamation` and `checkAmalgamation` for finite rational marginal laws. A successful witness establishes existence of a compatible joint law, not that the world has that particular coupling. A contradiction witness establishes non-amalgamation of the supplied laws. No dynamics, learning or physical correspondence is inferred from either outcome.

Run from this directory:

```sh
node check-theory-transport.mjs
node check-amalgamation.mjs
```

The checks exercise parameterized structural families, multiple cuts, adaptive reports, nontrailing projections, native execution and corrupted witnesses. They are not domain demonstrations or benchmarks. The manuscript identifies trusted code and distinguishes written proofs from these executable checks.

## Limits

The current implementation is not an arbitrary theory-presentation language, a cross-regime conversion between probability and rational relations, or a general interface-changing controller compiler. The constructions are instantiated in distinct theories rather than flattened into a common world kernel. Arbitrary component gluing, live revisions, feedback existence, physical adequacy and negative reflection require further laws. Existing method limits and explicit comparison budgets remain in force; unresolved computation does not become semantic rejection.
