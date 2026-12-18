# Witness transport with action-dependent observations and dynamics

This is the stronger follow-up to the fixed-view [witness-transport comparison](../witness-transport-test/README.md), part of [Typed Decomposition in Semantic Synthesis](../../README.md). It tests whether one can reuse a selected native continuation after a lawful earlier action changes both later observations and the law of execution. A fresh optimal value, code that happens still to win, and recovery of the named original actions and receipts are separate checks.

## Main comparison

Run `node effectful-cuts.js` (stdlib only). A permitted prefix action changes the observation delivered to the fixed latch and the physical timed-exit law. The controller may choose a prefix in a fresh solve; reuse is assessed conditional on taking a particular alternative lawful prefix, without requiring the already-changed prefix action to be preserved. Evaluation uses exact integer joint masses and an expected success score for the supplied finite family. The independent control below instead uses a deterministic worst-hidden-world score; the two grades are not equated.

The two cut derivations expose different intermediate objects. Prefix-first builds the action-specific conditional continuation on the views available at the latch and intersects legal choices. Suffix-first pulls back the deadline as an open obligation over physical exit and time before collecting it on shared, authorized controller rows. Exhaustive native controller enumeration checks the result. For transport, the indexed and square-based presentations use the same native history, permission tables, bridge data and cache. Neither searches alternative policies during replay of a named witness.

The five named prefixes all attain the same optimum. The successful joint-change transport below starts from a designated safe source witness, not from the canonical source optimizer. Holding physical choices fixed, the retimed report makes the old specialized controller noncausal even where its offline score is perfect. Changing the physical law alone leaves its choice executable but causes deadline failure. The joint change causes both failures. A safe, constant downstream witness passes the joint change **after** checking the actual target law and the corresponding target receipts. This preserves the selected native mode, not the old timestamps or proof objects. Cross-context event alignment is supplied by persistent seed IDs, not inferred from marginals. Under coordinated recoding and a changed law, the old observable code can instead attain the same optimum while taking a different physical mode at both aligned histories. Wrong named receipts are separately rejected.

The enumerated finite family contained 216 tested source/target pairs and retained the original deadline objective. Both cut derivations agreed with the native oracle. At the requested unit-probability grade, both transport engines certified 48 selected witnesses and rejected 168: 126 failed causal descent and 144 scored below the floor on diagnostic replay, with 102 failing both. The 90 transported candidates that tied the target optimum included 42 at lower optima, which are not unit-floor passes. These are counts from a synthetic finite family, not failure-rate estimates for a wider population.

Each engine made 432 target atom checks and 372 fresh local primitive replays on cold entries. The mixed presentation also materialized 864 local squares. These are operation counts, not wall-clock measures; local replay of a changed law is not a whole policy search. The finite comparison supplies actual bridges and does not derive arbitrary cut refinements or test universal equipment restrictions. It found no additional reuse from the mixed presentation on this family.


## Independent control

Run `node independent-control.js`. It agrees with exhaustive native policy enumeration on all seven fixtures, including the identities of all optimal deterministic policy tables. Each row conditions on one already chosen setup operation. The score is the best **deterministic worst-case success probability** across two fixed hidden worlds. Each world has two equiprobable timed exits. Only the report actually received before commitment can index the controller; hidden world identity is for replay and is not a runtime read.

| Setup | Best score | Status of old controller and protected choices |
|---|---:|---|
| Default | 1 | Old report-based controller wins, choosing modes [0, 1] in the two worlds. |
| Delay only | 1/2 | Report is late; no single choice reproduces [0, 1]. |
| Make both physical laws the same | 1 | Old code is callable, but preserving its old choices scores 1/2. |
| Delay and make the laws the same | 1 | Constant mode 1 wins; [0, 1] cannot descend to the one available view. |
| Re-encode the report only | 1 | Translate the controller table to retain the old native choices. |
| Swap the laws only | 1 | Laws now favor the opposite choices; old code scores 1/2. |
| Re-encode the report and swap the laws | 1 | Unchanged raw code wins, but now chooses [1, 0]. Preserving [0, 1] scores 1/2. |

In the delay-only fixture randomization can raise the guaranteed probability to 3/4, but cannot make it 1. No claim about randomized optimality is made by the script. The normalization fixture is a case of losing information and also removing the need for that information. The last fixture shows that unchanged code plus unchanged value is weaker than preserving the original physical action choices.

The indexed calculation groups only actual commitment views. It takes the best worst-law score within each cell, then the minimum across cells. It filters all cell choices at the **overall** optimal threshold, not just each cell's maximum, to retain every globally optimal policy. Numerical templates for existing laws can be reused, but that does not identify receipts from different worlds or reconstruct the old policy.

Prior project results [Source-Qualified Continuation Synthesis](https://github.com/eternal-november/eos-research-programmes/blob/fbf1c3c135d7fafc0191c41be377c6a07c7286ce/projects/semantic-synthesis-explorations/research/Source_Qualified_Continuation_Synthesis.tex#L25-L47) and [Arrangement and Execution](https://github.com/eternal-november/eos-research-programmes/blob/fbf1c3c135d7fafc0191c41be377c6a07c7286ce/projects/semantic-synthesis-explorations/prototype/authorized-reconfiguration/Arrangement_And_Execution.tex#L139-L210) already separate proof-side information, actual runtime views, and native reconfiguration. This test is a bounded comparison of ways of transporting a witness, not a new general theorem on either point.
