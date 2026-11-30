# Comparison witnesses for consumer-preserving crossings

This record supports the comparative claims in [Constructing and learning consumer-preserving crossings](../../constructing_consumer_preserving_crossings.md). It fixes inputs, outputs, costs and remaining obligations for the named alternatives. The evidence concerns the specified finite and affine interfaces.

## Shared quotient versus synchronized product exploration

**Claim.** On the stated cycle family, constructing and independently checking shared-quotient crossings uses fewer source-transition inspections than constructing and independently checking a synchronized product relation and its crossings.

**Common inputs and required output.** Both methods receive the same two shuffled, explicit, complete deterministic transition/output tables. Every source state is an admissible initialization. Both must produce translations in both directions preserving present and all future consumer outputs under mixed input/switch sequences. Raw nuisance-state identity is outside the consumer contract. The parameters of the generator and the unshuffled state coordinates are not supplied to either constructor.

**Actual implementations.** In [experiment.py](experiment.py), `construct_context` produces quotient maps, a context transition/output table and target representatives; `check_certificate` checks the local homomorphism and section equations. `construct_by_product_exploration` explores matching state pairs and emits a target representative for every source state; `check_product_certificate` independently checks output agreement, transition closure, coverage and membership of emitted crossing pairs. The latter checked relation proves future-observation preservation by induction. Both checked constructions therefore deliver the required translation interface.

**Charged work.** [results.json](results.json), `fair_named_baseline`, separates construction and checking transition/output inspections, representative work, emitted maps and relation storage. The product certificate is independently rechecked, not justified by a free quotient. Additional diagnostic checks of its maps against quotient labels are explicitly labeled and separately counted. Counts refer to table-entry inspections; hash operations, allocation, bit-width effects and elapsed time are not asserted to equal these counts. The elementary linear-growth versus product-growth argument and the finite ratios are stated in the note.

**Disposition.** Established for the named constructors, the declared consumer and the inspection metric. This is not a lower bound against every ordinary construction method.

## Ordinary implementation of the shared quotient

**Claim.** Ordinary code obtains the same construction/checking costs and observation guarantees as the auxiliary-context implementation at this finite interface.

**Witness.** The ordinary implementation uses the same `construct_context` and `check_certificate`, then stores a context-state identifier and executes the produced transition/output table. `assert_switching_correct` evolves the ordinary state separately from the auxiliary-context variable and checks both against original execution and actual representation-switch execution. The mathematical embedding is literal: its update is `cert.transition[ordinary_state][action]`; its output is `cert.output[ordinary_state]`; the same representative arrays implement crossing requests. No new information, alignment solution or preservation invariant is supplied for free.

**Residual costs.** Both methods retain the same certificate/maps when arbitrary source-state injection is permitted. Both may drop unused source-to-context maps after initialization only under the same restricted interface. Full source co-execution, target-object materialization and fixed-word identifier assumptions must be charged if required by deployment.

**Disposition.** Established by construction and bounded executable checks at the stated interface. No inference about all native contextual structures follows from the ability to implement this particular table process.

## Ordinary affine-frame implementation

**Claim.** Ordinary code can learn and maintain the same exact affine-frame crossings from the same calibration access and affine-family promise.

**Witness.** In [coordinate_learning.py](coordinate_learning.py), `learn_affine` queries zero and basis vectors. `check_in_affine_class` repeats those observations for candidate checking. `invert_affine` checks and inverts the linear part; `compose` implements affine composition. `frame_process_case` maintains the same composed map in `ordinary_context` and the auxiliary context, checks equality, and compares against independent row-based replay of the source generators. The inverse updates in reversed composition order. Arbitrary-payload encode/decode is therefore the common output interface, with equality following for every event history by the note's induction.

**Residual work.** Calibration includes state preparation, source execution and observed bits. The affine-family assumption requires justified source structure or a separately charged proof; repeating basis queries does not establish it. Dense inversion, frame composition, crossing evaluation and forward/reverse storage are charged. [audit_affine.py](audit_affine.py) independently checks inverse existence, reconstruction and composition on exhaustive small cases; it does not certify arbitrary external sources.

**Disposition.** Established under the named family and information interface. Hidden-coordinate discovery and source-family recognition remain separate. `nonlinear_bijection_witness` is an executable obstruction to removing the family obligation.

## Direct computation and native categorical comparisons

**Direct computation.** Original table execution can avoid quotient setup when the required output is only the consumer stream. Retaining a fixed original payload can avoid maintaining a complete affine frame when that is the only query. These are conditional alternatives for weaker output interfaces; neither supplies the representation-switch or arbitrary-payload encode/decode interfaces used in the main comparisons.

**Native crossings.** No construction in these files takes arbitrary independent context/content data and returns the repository's required pseudodistributive law with its native maps and coherence. The state map $S_A\to S_B$ and the affine map $V\to V$ have different types from the strict factor interchange $N\times M\to M\times N$. Disposition: the wider ordinary-versus-native capability comparison is unresolved by these witnesses. Neither an intrinsic-superiority claim nor a programme-wide redundancy claim is licensed.

## Reproduction and revision triggers

Use the three commands in [the note's evidence section](../../constructing_consumer_preserving_crossings.md#7-reproduction-and-evidence-boundaries) in a disposable copy of this directory. All recorded JSON values reproduce; object-key order is not semantic. The written arguments establish the unbounded statements, while the scripts check finite models and implementations. No proof-assistant verification is asserted.

Recheck the witness when the observation map, source access, admissible initializations, required crossing interface, affine-family assumption, query costs or retained representation changes. A new ordinary comparator must construct and check the same output from the same supplied inputs; expressive capacity alone is insufficient.

## Reading-route check

A fresh reader was given the project README path and a plain-language question: whether an auxiliary context can make representation translations easier to construct or learn while preserving the consumer's requirements, with construction and checking charged and ordinary code given the same information. The reader was not given this note's path, an expected answer, or the preceding conversation.

The observed route was README's first link to `NAVIGATION.md`, the question **“Can an auxiliary context make representation translations cheaper to construct or learn after paying for checking?”**, then the main note, this comparison record, the six linked code/result files, and the preceding cost note and conceptual map. No repository-wide keyword guessing was needed. The navigation entry explicitly supplied the two positive constructions, the ordinary-control boundary and the relevant section links; the test therefore assessed recovery from that guide rather than independent discovery of the conclusions.

The reader recovered the shared-class coverage assumption, future-observation rather than raw-state round trips, separately charged product construction and checking, equality of the ordinary quotient implementation, conditional affine learning, and the nonlinear bijection that defeats basis-only family recognition. The report also distinguished state/frame translations from the native factor-interchange and coherence obligations. All inspected local file targets resolved.

This is one successful source-reading route. The reader inspected the implementations and recorded results but did not execute the diagnostics or run a proof assistant. The fresh executable replays are separately reported in the main note's evidence section. A changed navigation entry, consumer interface, source-access model or evidence location reopens the route check.
