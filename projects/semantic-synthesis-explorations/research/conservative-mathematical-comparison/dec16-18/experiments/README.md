# Executable evidence for selected December 16–18 experiments

These are synthetic finite models with matched controls, not performance benchmarks, a deployed robotics system, or general synthesis or alignment results. The six ZIPs are unmodified frozen replay packages containing scripts, fixtures, hashes and expected outputs. Extract a package in a clean directory and follow its README. Python 3 and Node are sufficient. The two transport checks are included as ordinary inspectable files with recorded output.

## Authoring, environment description, and conditional authority

- [Minimal-specification package](minimal-spec-experiment.zip). With a frozen kernel, changing the requested effect can change both the native action sequence and the evidence owed. Missing evidence, missing authority, and a known uninformative observation are three different outcomes. Verified ten supplied cases, five positive certificates, and the independent oracle.
- [Moving the Press or Keeping It Put?](moving-the-press-or-keeping-it-put.tex) · [Geometry package](geometry-synthesis-experiment.zip). Uses the same interpreted solver but generates native rows from geometric primitives. A fixed first slide still gives tick 7 for plain delivery but makes marked delivery at tick 8 impossible in this finite instance. Rechecked 11 groundings, 38 bindings and seven positive plans, plus the independent physical replay. The restricted-search and forged-grounding controls delimit what the verifier actually checks.
- [Private-handoff package](private-handoff-experiment.zip). A protected transcript possible separately under each hidden condition need not be jointly realizable by a router with only its granted view. All nine case outputs reproduced, six positive certificates replayed, and three forged certificates were rejected. The package includes written independent expectations, not a second executable oracle.

## Training as an action

- [Training as actuation](training-as-actuation.tex) · [Training Actuation package](training-actuation-experiment.zip). The same training endpoint can have a different protected update trace, and the same current prediction map can have different legal successors under the same batch. The runner and separate checker matched the recorded outputs.
- [What should the training setup guarantee?](what-should-the-training-setup-guarantee.tex) · [Teaching Environment](teaching-environment-experiment.zip) · [Bounded Teacher](bounded-teacher-experiment.zip). Excluding every bad exact maximizer and steering a particular learner with limited feedback and cost are distinct guarantees; the matched finite controls separate both directions. The teaching result is conditional on its common-good-maximizer premise. The learner-search cost is interventions and examples, not wall time. Both package checks replayed.

## Witnesses across cuts

- [Fixed-law transport](witness-transport-test/README.md). Both recut methods recover the same controller and checked named events on 128 cases, rejecting 112 spurious joins without new scoring. This is relative to the supplied recut and audited cache, not a method for inventing the cut or validating adversarial data.
- [Action-dependent transport](action-dependent-transport-test/README.md). In a deterministic enumeration of 216 cases, 48 named continuations meet the declared deadline grade after an earlier action changes. Retaining code or optimum need not retain operative choices or receipts. The fixed-suffix independent control uses a different, worst-world grade. No speed advantage or general transport claim follows.

The [coordination note](../from-joint-classification-to-coordination-synthesis.tex) treats separate exact finite results on decision timing and procedure-selection queries. Its reported Bellman comparison is scoped separately; the packages above are not a replay bundle for that note.

## Frozen release checksums

```text
a414365845be98ff62770e82b3d3ce859e9184a9d4b1b4c45ec5dcb12b3b19ac  geometry-synthesis-experiment.zip
7f945ecd60a7605433c5f42b436e82edbb2709f245635f927c494bee3685a069  training-actuation-experiment.zip
78dfb7e51761e930a91d5ec1440e7f29d293cb8aa9fc485cd9c665aaa3bf78f5  teaching-environment-experiment.zip
5d1128002820a4286c450f8db34d5a0c120721509a15ebe3ecf36264c2560130  bounded-teacher-experiment.zip
fa942d3177e97de0db92f29126c42ff61ce4107ae6831b553b56901cd71d9367  private-handoff-experiment.zip
f31234c0768b630243a662af50f5d1cccafb684706e44bdeb1d40f61bbe2223a  minimal-spec-experiment.zip
```
