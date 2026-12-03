# Interface-directed evidence queries for controller synthesis

> Status: Background design note. The set-theoretic statements below are elementary written derivations; the query compiler and proposed tests are research directions, not implemented capabilities or new certification results.

## Question and scope

How can a synthesizer determine what to ask an opaque component, rather than require a domain-specific adapter to anticipate every property a mission may need?

An interface should supply the vocabulary and interpretation of possible questions. The specification, the component's wiring, and the continuation of the interaction should determine which questions are required. The shared reasoning engine should derive those questions and consume their answers without requiring the component to solve the whole control problem. A predicate transformer is one useful consumer of the evidence, not a compulsory universal intermediate representation.

This note concerns **presented worlds**: a component's semantics, admissible analysis operations, and any needed validity premises are supplied. It does not propose autonomous discovery of unknown physical laws. The first constructive target is a bounded procedure over fixed candidate commands, with sure correctness, declared completion cuts, and explicit observation restrictions. Quantitative objectives, unbounded execution, distributed information and changing interfaces require further laws. See the [research contract, especially §§2–4](../contracts/Semantic_Synthesis_Research_Contract_v0_4.tex) and the [general categorical background](controller-synthesis-under-constrained-interaction.md).

## Distinguish interaction from evidence

A command signature such as move(target) returning an acknowledgement does not say whether the motion reaches a docking pose, stays outside an obstacle, consumes energy, or terminates. The same signature is compatible with implementations disagreeing on all these properties.

Separate three roles:

- **Operational interface:** commands, parameters, enabledness, delivered observations, timing and other restrictions on the executing controller.
- **Semantic interface:** typed quantities, relations, traces, effects and dependencies that give meaning to assertions at the component's boundary, including those used by other connected components.
- **Effective evidence interface:** available methods for answering questions in that semantic vocabulary, their scopes, approximation directions, assumptions and warrants.

The last two are not additional runtime sensors. Analysis can use hidden state or an energy bound without granting the deployed controller access to either. A component can expose more than one analysis of the same behavior. Merely declaring a quantity or a black-box evaluation function does not supply a sound method for bounding that quantity across a region.

A world can expose a shared position space, for instance, while the docking component supplies its contact/admission condition and the surrounding world supplies an obstacle region. The motion component need not know either mission. Composition brings the relevant meanings into a common context. A subsequent docking obligation can demand endpoint information even when the final source assertion says only that a usable sample is returned. Collision avoidance may separately demand the occupied region along the motion. A remaining-resource obligation may demand a cost bound. These questions should not require branches in the common compiler named "voltage", "temperature" or "geometry".

The assertion language must be inspectable, or be accompanied by rules for its reasoning. An arbitrary Boolean callback does not reveal its semantic dependencies. A query language may be extended with new interpreted observers and laws; it need not be a fixed list of property names.

## A local backward query and its adequacy

Fix a command \(a\), including its parameters, and an entry region \(B\subseteq X\). In a robust interpretation let \(R_a(B)\subseteq Y\) contain every possible semantic outcome. Here \(Y\) carries successor state, delivered reports, and the execution effects relevant to the continuation; it may also carry the entry as a spectator if an assertion depends on both endpoints. Enabledness and completion on \(B\) must be established separately (or represented by explicit failure outcomes). In this fragment no missing or nonterminating execution may be accepted vacuously.

A fixed continuation requires \(Q\subseteq Y\). Instead of obtaining a full transition model, the compiler may seek an advertised analysis map \(\phi:Y\to Z\) and a reduced assertion \(\bar Q\subseteq Z\) such that

$$
\phi^{-1}(\bar Q)\subseteq Q.
$$

The provider answers an image-enclosure query with \(E\subseteq Z\) and a warrant for \(\phi(R_a(B))\subseteq E\). The compiler checks \(E\subseteq\bar Q\). Consequently,

$$
R_a(B)\subseteq\phi^{-1}(E)
   \subseteq\phi^{-1}(\bar Q)\subseteq Q.
$$

With the enabledness and completion premises, this establishes \(B\subseteq\operatorname{wp}_a(Q)\) for the sure total-correctness reading. The provider evaluates a fixed interaction, not an unknown policy. It need not compute the entire weakest precondition.

There is an exact characterization of the best reduced assertion in the set predicate doctrine. Inverse image has a right adjoint:

$$
\phi^*(D)=\phi^{-1}(D),\qquad
\forall_\phi Q=\{z:\phi^{-1}(\{z\})\subseteq Q\},
$$

$$
\phi^*(D)\subseteq Q\iff D\subseteq\forall_\phi Q.
$$

This follows by expanding the universal quantification over the fibers. Thus \(\forall_\phi Q\) is the greatest sound assertion expressible through \(\phi\). Computing it may itself be difficult; the adjunction is a semantic characterization, not an effective oracle requirement. The codomain and fibers are relative to the declared semantic domain; empty fibers have no concrete inhabitants.

**Adequacy of the observation for a test.** Even with an exact image, the test \(\phi(A)\subseteq\forall_\phi Q\) is equivalent to \(A\subseteq Q\) for every \(A\subseteq Y\) iff \(Q\) is a union of fibers of \(\phi\). Sufficiency follows from \(Q=\phi^{-1}(\forall_\phi Q)\). If \(Q\) is not fiber-saturated, choose \(y\in Q\) sharing its image with some \(y'\notin Q\); the singleton \(A=\{y\}\) passes the original test but fails the reduced one. This is a necessity result for all outcome sets, not for a restricted family of physically attainable sets. An enclosure rather than an exact image introduces a further, independent loss of precision.

The categorical role of this construction is assertion transport along a declared analysis map, with a residual characterizing the strongest available test in the coarser vocabulary. The computation of the image enclosure remains a separate obligation. Other forms of reasoning can use forward image estimates, symbolic constraints, or direct certificates instead; no general synthesis adjunction is asserted.

A candidate query interface might carry a component and operation revision, fixed command arguments, an entry region, an interpreted observation or effect expression, the required joint dependencies and a precision request. A result can provide a qualified image enclosure, a concrete counterexample, an unsupported capability, or an inconclusive bound. A direct proof of the local implication is another permissible answer. Metadata identifies a claim; it does not establish its truth. A checked proof, an assumed provider law and empirical samples have different warrants.

## Open continuations require joint information

The preceding result concerns a fixed predicate, not the complete strategic problem. A future controller choice depends on the information delivered at its own cut, not on the set of semantic quantities inspected by the compiler.

For example, consider report \(o\) and successor bit \(x'\). The relations

$$
R_1=\{(0,0),(1,1)\},\qquad
R_2=\{(0,1),(1,0)\},\qquad
R_3=\{0,1\}\times\{0,1\}
$$

have identical report and successor marginals. A later command must choose \(a_i\) with \(i=x'\), and can use only the delivered report. The policy \(i=o\) wins on \(R_1\), its opposite wins on \(R_2\), and no policy wins on \(R_3\). Marginal answers therefore cannot even decide realizability across these three worlds, let alone supply a common witness. If reports arrive after the choice, neither of the first two adaptive policies is available. If the measurement changes the plant, the report must be paired with the actual post-measurement successor.

More generally, let \(B_o\) be the compatible successor population for delivered report \(o\). For finite robust procedures, an admissible first choice \(a\) must be common across \(B\); then each nonempty \(B_o\) must have a winning continuation, with all shared policy bindings and resource obligations respected. In the absence of further cross-branch constraints, the branch witnesses can be assembled into one policy tree. With shared choices, that product of continuation choices is not automatic. One must keep the constraints until compatible witnesses can be selected.

For sound positive synthesis using outer enclosures, retain a boundary interpretation that covers the concrete state, monitor state, persistent environmental parameters, pending reports, and shared choices relevant to future operations. At each tree node establish enabledness/completion and local effects throughout its abstract entry region, and include every possible concrete delivered report and corresponding successor in the branch enclosure. Require terminal acceptance throughout every admitted leaf. Induction on the remaining finite tree then proves the concrete execution meets the hard requirements, provided the same emitted command is executable at that node, concrete reports are dispatched to the indicated branches, and the initial concrete state lies in the initial enclosure. Abstract branches may overapproximate behavior, but they must not grant the controller an observation or intervention absent from its operational interface.

An interface summary for open continuations should preserve, or soundly approximate, the tests generated by the **admitted continuation family**, not just fields occurring syntactically in the terminal score. Exact equality of all those tests is one possible task-relative equivalence; it need not coincide with equality of trajectories or with equality for a single chosen continuation. The smallest such summary is not necessarily computable, compact, or worth computing. A conservative implementation can retain the full supported boundary and reduce it only when a sufficiency law warrants the reduction.

For stochastic reasoning, support inclusion does not preserve expected scores; the corresponding evidence must concern joint kernels or justified expectation bounds, including dependence across calls and shared policy bindings. The existing [shared-policy boundary note](../research/Shared_Policy_Boundaries.tex) gives a scoped example of this issue, and [report-qualified moments](../research/report-qualified-moments/Report_Qualified_Moments.tex) shows why a summary adequate for present scores can fail after a later report. [Effectful evidence](../research/effectful-evidence/Effectful_Evidence.tex) demonstrates the distinct failure of ignoring a probe's physical successor.

## Demand-driven acquisition, not mandatory full model extraction

The proposed workflow is to elaborate the world and the single source; derive obligations using the available semantic laws; translate local demands into supported queries; and integrate returned evidence into controller search and witness checking. Refinement may be interleaved with that process. It need not produce a complete predicate transformer or reconstruct a complete world model before beginning synthesis.

A provider may answer queries more cheaply by evaluating a local expression than by constructing a full reusable summary. A failed enclosure test is inconclusive unless a concrete violating outcome or another valid negative certificate is supplied. A missing trajectory-analysis capability is unsupported; increasing the precision of an endpoint bound cannot repair it. Negative answers about the whole synthesis problem require a separate completeness or reflection argument.

This is synthesis-time semantic interrogation, not runtime experimental design. Pointwise tests of an arbitrary unknown function cannot establish its value at unqueried points: two functions can agree on every point in any finite transcript and differ elsewhere. Regional warrants require assumptions, a proof, exhaustive coverage of a finite domain, or an appropriately qualified statistical argument. Acquiring evidence through physical interventions is a further control problem, with its own effects, timing and admissibility constraints.

The related established tools include [abstract interpretation](https://cs.nyu.edu/~pcousot/COUSOTpapers/POPL79.shtml), [Dijkstra Monads for All](https://mtzguido.github.io/pubs/dm4all.pdf) (effect-dependent specification interpretations), [feedback refinement relations](https://arxiv.org/abs/1503.03715) (sound controller transfer through a specified abstraction interface), and [counterexample-guided control](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2002/6190.html) (refinement of games). These are precedents to reuse, not claims that one established method already discharges this project's architecture. The elementary observation/residual argument above does not establish a novel general abstraction or synthesis theorem.

## Proposed discriminating implementation

The [finite prototype](../prototype/README.md) already links revisioned primitive providers to authored worlds, binds their local scopes through declared wiring, generates named effect obligations, and uses an event-indexed pullback in the solver. Providers return local outcomes and supplied evidence. That is a useful starting point, but is not yet a general compiler of property demands into evidence requests.

One possible next experiment is to freeze a shared query compiler and use a motion provider with independently defined endpoint, swept-region and resource analyses. Vary the source between docking alone, docking with collision avoidance, and docking with collision avoidance and a remaining-energy requirement. The continuation should derive the demanded boundary conditions through the docking and resource interfaces; the provider should not be given a mission-specific winning region or choose the movement. The same query machinery should generate different justified requests. This is an illustrative test, not a mandated domain or a performed experiment.

Use the following separating cases: two motions with identical endpoints and different paths; removal of the path analysis while retaining endpoint analysis; late delivery of a discriminating report; and replacement of joint report/successor evidence by separate marginals. A successful path must establish the original guarantees and execute the emitted policy using an independent interpretation. The incomplete interfaces should yield conservative failure or explicit residuals, not fabricated guarantees.

The matched simpler comparator is to request all advertised analyses eagerly at sufficient precision and solve the same control problem. Account for the cost of deriving demands, provider-side computation, refinement, and retained evidence; fewer requests alone establish neither an efficiency improvement nor semantic reuse. Direct constraint generation over a supplied symbolic model is another comparator when that model is available.

The open obligation is to give a usable language of queries, laws compiling continuation demands into it, and evidence of compositional reuse that does not hide synthesis inside providers. The desired generality lies in generating and composing **the right justified questions for the declared interaction**, not in claiming a universal collection of physical properties or a universal algorithm for answering them.
