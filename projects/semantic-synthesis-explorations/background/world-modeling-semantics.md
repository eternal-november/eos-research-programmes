# World modeling semantics for controller synthesis

> Status: background design note. The counterexamples and electrothermal solution correspondence below are elementary written arguments. The categorical interfaces and integration experiment are proposals, not a completed semantics, contract acceptance, or a report of new executable or proof-assistant verification.

## Question, scope, and reading route

What should a world description mean if one language is to support geometry, voltage, temperature, and other quantities while generating justified controller reasoning?

The proposed organizing principle is **typed open dynamical laws and interactions, with specified execution interpretations, Markov semantics for stochastic structure, and a compatible assertion doctrine**. A world may present equations, an explicitly interpreted stochastic primitive, or a composition of both. Their relationship must be justified; there is no mandatory pipeline that first converts every world into equations, or every description into one transition kernel.

The [research contract, especially §§1–4 and Integrated acceptance](../contracts/Semantic_Synthesis_Research_Contract_v0_4.tex), remains authoritative. This note concerns supplied classical models and evidence. It does not supply unknown physical laws or establish that a physical device obeys a model. World descriptions state possible interaction; the single specification supplies authored controller content, open control choices, and requirements. A desired property does not become a world assumption because both are expressible in one language.

For categorical synthesis judgments and strategy restrictions, start with [controller synthesis under constrained interaction](controller-synthesis-under-constrained-interaction.md). For the passage from interpreted quantities to requests for evidence, use [interface-directed evidence queries](interface-directed-evidence-queries.md). For replacement of components through a sufficient boundary, use [open-component boundaries and revalidation](open-component-boundaries-and-revalidation.md). The present note addresses the preceding question: what must be interpreted before those reasoning and reuse operations have a meaning?

## Proposed semantic responsibilities: a fuller interface

The design should not be collapsed into the slogan "world = open interaction + dynamics + structured laws + uncertainty." Those are coupled responsibilities, not four independent fields. Each needs an interpretation, a composition law, and a statement of what its consumers can conclude.

A candidate *dependent semantic package* for a supported theory \(d\) is

$
\mathfrak D_d=(\mathcal M_d,\mathsf{Open}_d,\mathsf{Law}_d,
\mathsf{Pred}_d,\mathsf{Analysis}_d).
$

| Part | What it should interpret | What the part alone does not supply |
| --- | --- | --- |
| \(\mathcal M_d\) | Joint stochastic processes, dependence, copying of classical information, probabilistic composition | Differential equations, adversarial authority, well-posed arbitrary feedback, effective probability evaluation |
| \(\mathsf{Open}_d\) | Physical/informational ports, connection, observation, feedback, timing and actuator authority | Execution existence or compatible local guarantees |
| \(\mathsf{Law}_d\) | Typed geometric/physical structures, constitutive equations, algebraic constraints and evolution laws | A unique flow, probability distribution, or analysis algorithm |
| \(\mathsf{Pred}_d\) | Predicates, expectations, trajectory assertions, relevant modalities and transport rules | A universal weakest-precondition solver or the same guarantee for all effects |
| \(\mathsf{Analysis}_d\) | Effective qualified enclosures, bounds, reachability, symbolic checks, proof and witness capabilities | Validity of supplied physical premises, completeness, or a controller policy |

This tuple is a proposal for *responsibilities and compatible maps*, not a selected standard categorical construction. They are dependent: an evidence operation is interpreted against particular laws, interfaces, and assertion meanings. Every Markov category has a Cartesian monoidal deterministic subcategory. That gives copying and deletion of information; it does not construct smooth derivatives, physical conservation, guarded feedback, or a well-posed differential equation. Open-system semantics must also accommodate stochastic components, not only deterministic morphisms.

The meaning of a complete authored world differs from the meaning of its executable process. Proposed checking judgments, **not an implemented API**, can keep the stages separate:

$
\begin{aligned}
\Gamma&\vdash_d W:\mathsf{OpenLaw}(I)\quad[\mathcal H_W],\\
\Gamma,\mathcal H_W&\vdash_d W\Downarrow P:\mathsf{Execution}(I)
 \quad[\mathcal H_{\mathrm{exec}}],\\
\Gamma,P&\vdash_d S:\mathsf{SourceSpecification}(I),\\
\Gamma,P,S&\vdash_d q:\mathsf{ReasoningObligation}
 \quad[\mathcal H_q],\\
\Gamma,P,S&\vdash_d (C,w):\mathsf{Realize}(P,I,S)
 \quad[\mathcal H_{\mathrm{target}}].
\end{aligned}
$

Here \(\Gamma\) records typed names, connections, assumptions, provider revisions, target interpretations and evidence identities. Each \(\mathcal H\) represents possible *residual obligations*, not an automatically true precondition. The symbol \(W\Downarrow P\) denotes a qualified interpretation from open laws to executions; for a law with no well-defined execution it may stay unresolved. The single specification \(S\) can itself be authored code, subcontrollers, goals and synthesis choices. Interpreting it must not silently erase prescribed procedures.

The language must distinguish (i) an omitted syntactic binding inferable from declared equalities, (ii) an unknown or unspecified world fact, (iii) an authored decision intentionally delegated to synthesis, and (iv) a proof or analysis capability still missing. A declared uncertainty family differs from an unfilled world field. No missing physical law may be completed as though it were a free controller choice.

One universal category versus an indexed family is an **unresolved representation choice**. An indexed family can be organized as a total category under suitable hypotheses; a common category can retain theory indices. Either requires genuine mixed-composition and transport laws. Merely grouping a collection of unrelated solvers under this tuple does not provide them.

## Quantities, laws, and physical connection

A quantity declaration should retain the structure that its consumers use. Position and displacement have different operations; a pose relates frames; a distance needs a metric or another declared distance function. Voltage is a potential difference with an orientation or reference convention. Absolute temperature and temperature difference have distinct roles. A spatial temperature field also has a domain. Dimensions are useful typing information, but do not exhaust these distinctions.

These quantities can share mathematical infrastructure. A new named quantity does not require a new foundational category. Smooth spaces, typed functions, bundles, algebraic operations, and equations can express much of this structure. The physical model supplies which functions and equations hold. Smoothness does not imply a constitutive law, a metric, an energy balance, or a numerical method for bounding a trajectory. Nor should finite-dimensional manifolds be assumed to cover every field, constrained state space, or hybrid transition.

### Geometric and physical quantities: retained distinctions

The following are distinct interfaces, although many have numerical coordinates. This is a **diagnostic family of examples**, not a mandatory built-in type list.

| Vocabulary | Structure that should survive interpretation | Representative assertion |
| --- | --- | --- |
| Position and displacement | Points in an affine space versus translation vectors; frame binding | Endpoint in a permitted region |
| Pose | Rigid frame transformation with composition, often modeled by \(SE(3)\) | Tool pose aligned with a docking station |
| Distance and occupied shape | Metric or distance function, shape/frame transform and intersection relation | No collision along the swept trajectory |
| Absolute temperature and temperature difference | Affine and dimensional operations; scale and spatial domain where applicable | Peak temperature below a ceiling |
| Electrical potential and voltage difference | Reference, orientation and terminal equality conditions | Voltage margin at a service port |
| Current, charge, power and energy | Directed flow, accumulation, rates and stored resources | Current conservation and cumulative energy budget |
| Pressure, concentration and chemical potential | Constitutive law, spatial or thermodynamic domain and units | Bound across a field over a time interval |

Dimensional types prevent some invalid expressions; they do not make the resulting equations true or soluble. Ordinary smooth spaces may interpret state variables and maps, while additional law libraries supply metrics, rigid transformations, conservation and differential operators. Infinite-dimensional fields, differential-algebraic constraints and nonsmooth events may require other structures.

Standard Borel spaces retain measurable structure, not intrinsic Euclidean dimension: \(\mathbb R\) and \(\mathbb R^2\) are Borel-isomorphic but not homeomorphic. Geometry is still representable with explicitly supplied geometric operations or in a stronger ambient theory. The Borel encoding alone does not preserve geometric facts used by an analysis.

### Illustrative source presentation (not a finalized surface syntax)

This pseudo-description distinguishes a world law from controller source and delivered information:

~~~text
world HeatedElement:
  state temperature : AbsoluteTemperature
  local i : ElectricCurrent
  local v : VoltageDifference
  electrical-port e : terminal potentials and oriented current
  thermal-port h : heat flow

  laws over declared parameter and temperature domains:
    v = R(temperature) * i
    C_th * d(temperature)/dt =
        v * i - kappa * (temperature - ambient)

  operation hold(requestedCurrent, duration):
    authority: assigned by the connected actuator and its driver
    behavior: whole coupled trajectory, with declared completion/failure
  observation thermometer:
    value: typed reading under a stated sensor law
    delivered: at completion of hold
~~~

A separate **single controller specification** may require a prescribed prepare/hold/inspect sequence, leave current and duration for synthesis, require sufficient treatment, and prohibit excessive temperature during the hold. That specification cannot be reduced to a terminal predicate without losing the authored procedure and intermediate safety requirement. The sensor cannot be read before its delivery. If the resistance function or error law is missing, the resulting world premise must remain unresolved rather than become a control choice.

An equation variable is not automatically under controller authority. A current at an electrical connector may be determined by connection to other components. The runtime actuator's commands and observations are determined only after the world and target interfaces have been interpreted.

Encoding geometric states in a measurable carrier can support probability without retaining the topology, differential structure, or metric as part of the interpretation. Those structures must remain available where laws or proofs use them, or be replaced by a summary with a stated preservation argument. Numerical encodability alone does not establish that preservation.

Physical connections carry laws. For example, an electrical connector can identify potentials while requiring the sum of oriented currents to vanish. This differs from passing a numeric signal. [Modelica's connection semantics, §9.2](https://specification.modelica.org/maint/3.6/connectors-and-connections.html#generation-of-connection-equations), states such connection equations; [Baez and Fong's passive linear network semantics](https://arxiv.org/abs/1504.05625) gives a categorical account of terminal current/potential relations. These are precedents for explicit coupling laws, not evidence that arbitrary coupled physics has already been handled.

**Port typing does not establish realizability.** Two ideal sources imposing $v=5\,\mathrm V$ and $v=12\,\mathrm V$ at the same oriented terminals have compatible electrical port types but no common solution. A language may reject the assembly, retain a consistency obligation, or interpret it by an empty solution set. It must not silently invent an execution or obtain a successful total-correctness certificate by quantifying over no executions.

Likewise, smoothness does not supply unrestricted instantaneous feedback. Closing $y=u+1$ by $u=y$ gives no solution; closing $y=u$ by the same equation gives many. These examples obstruct an operation that always returns a uniquely determined process. They do not obstruct a law semantics that keeps the resulting solution relation. Delayed or otherwise causal wiring and instantaneous constraint solving need their respective interpretations and hypotheses.

A law relation alone is not a strategic semantics. The interface must still identify which variables a controller can choose, what the environment can choose, which quantities are observed, and when choices and observations occur. Markov copying duplicates classical information; it does not authorize duplication of hardware, energy, or independently controllable plants.

## Model classes and how laws become executable

It is important not to conflate the meaning of an open physical law with the existence of a total stochastic next-state function. A law presentation may characterize solutions even when no execution can be derived, when several executions are possible, or when an existence/regularity proof is still open.

| Presented model | Candidate execution interpretation | Additional requirements for sound use |
| --- | --- | --- |
| Explicit finite stochastic table | Joint state/report transition kernel | Coverage, normalization, coupled outcome law, target report mapping |
| Algebraic or constitutive system | Relation of jointly compatible port valuations | Constraint consistency; a solution or selection theorem if execution is claimed |
| Controlled ordinary differential equation | Flow or set of trajectories | Existence over the required horizon, relevant uniqueness, guards, input regularity, domain exit |
| Differential-algebraic equations | Constraint-consistent evolution | Compatible initial conditions, regularity, singularities, supported solution notion |
| Spatial fields and PDEs | Evolution in a chosen function/weak-solution space | Spatial domain and boundary conditions, existence/regularity and interpretation of sensors |
| Hybrid systems | Mode-indexed flows with guards and resets | Event priority, possible Zeno behavior, duration/termination semantics |
| Stochastic differential or jump dynamics | Conditional path law or stochastic process | Filtration, existence and measurability, noise dependencies and observation law |
| Nondeterministic/game systems | Set-valued relation or owned-choice process | Environment/controller move order and information, not fabricated probabilities |

These classes may coexist in a rich theory; this table is **not a taxonomy of mandatory separate categories**. A uniform frontend can expose an unresolved execution condition rather than pretending an implicit numerical solver is a denotation. Conversely, a primitive may directly supply a qualified transition interpretation without the compiler reconstructing its inner equations.

**Three separate questions** are routinely collapsed by a next-state API: what behaviors satisfy the laws; what the wiring and execution interpretation permit; and which properties an analysis algorithm can effectively establish. Better analysis does not modify a given world law. Changing the world law is not merely improving numerical precision.

### A discrete Markov instance and its boundary

For an already resolved discrete-time stochastic component, a useful instance is

$
P=(X,U,Y,\kappa), \qquad
\kappa:X\otimes U\to X\otimes Y
$

in a chosen Markov category. \(X\) is sufficient semantic state; \(U\) is the imposed input (not necessarily owned by the controller); \(Y\) contains output at the chosen completion boundary. When guarantees inspect within-step behavior, \(Y\) or an associated process interpretation must retain the relevant trajectory or certified effect. Failure, interruption and noncompletion require stated semantics, not deletion of inconvenient paths.

For a fair random bit \(b\), one sample followed by copying gives two equal outputs with probability \(1\); taking two independent samples makes equality have probability \(1/2\). Both are built from ordinary Markov composition but denote different worlds. The same distinction governs shared hidden calibration, synchronized components and physically coupled sensor/state outcomes. Explicit state memory is necessary when a hidden parameter persists across calls; a historyless description is correct only when its declared state is sufficient.

A stochastic kernel also does not determine who selects \(U\), the environment's choice order, or which observations are delivered before a decision. A game with environment selection followed by chance has different synthesis quantifiers from an action chosen after observing the chance result. Probabilistic reachability and sure reachability differ even when they use the same transition support.

The categorical structure for wiring must consequently work with the selected stochastic and dynamical semantics, rather than existing only in the deterministic subcategory. Ordinary Cartesian copying is copying classical **information**; it cannot duplicate a device, conserved charge, or independently controllable equipment.

### One versus many semantic settings

A fixed ambient category can retain extra structure through objects, algebras and predicates. A family indexed by theories can retain different laws and computations. Neither organization alone provides the mixed interaction between a stochastic sensor, an ODE-controlled thermal plant, and a constrained circuit. An indexed family needs compatible reindexing and heterogeneous composition; a monolithic theory needs laws justifying its mixed constructors. Test whichever candidate is chosen by whether the same joint native semantics can be interpreted through the proposed component composition, not merely by whether its terms type-check.

The composition of physical models and the composition of correctness evidence are also different questions. A circuit connection may change heat generation. Two individually valid guarantees may lose their assumptions under that connection; one must check actual rely/guarantee compatibility or use an original-world joint proof. The existing [open controller assembly](../prototype/Open_Controller_Assembly.tex) and [gluing heterogeneous synthesis evidence](../prototype/Gluing_Native_Reasoning.tex) investigate latter obligations in scoped settings; they do not supply an arbitrary cross-physics law composer.

## Categorical organization and execution interpretation

A useful schematic organization is $\mathsf{Sys}_d(I)$: systems and their chosen comparisons in a theory $d$, at interface $I$. The theory specifies the relevant kinds of state, time, evolution, uncertainty, and comparison. The interface specifies the permitted interactions, including physical coupling, authority, and report delivery. This notation names data to construct; it is not itself a definition of a category.

For an exact compositional interpretation, a candidate preservation obligation for each admitted wiring operation $\omega$ is:

$$
\llbracket \omega(W_1,\ldots,W_n)\rrbracket_d
\cong
\omega_d\bigl(\llbracket W_1\rrbracket_d,\ldots,
              \llbracket W_n\rrbracket_d\bigr).
$$

The comparison must preserve the declared interface and the intended meaning of that construction. Its existence is an obligation, particularly where wiring changes the equations that must be solved. A deliberately conservative interpretation instead needs a declared directed comparison and its soundness law. Associativity of syntax does not establish existence of trajectories or composition of guarantees.

[Myers' dynamical-system doctrines](https://arxiv.org/html/2005.05956v2) organize contexts, state-dependent inputs and changes, and open-system interfaces. [Libkind and Myers' double operadic theory](https://arxiv.org/html/2505.18329v2) distinguishes systems, interactions, and maps between systems, with constructions for variable sharing, port plugging, and generalized Moore machines. These supply candidate organizing machinery. The project still has to instantiate the relevant structures and connect them to its reasoning and realization judgments.

“One category” and “a family of theories” are not a decisive mathematical dichotomy. With coherent indexing, an indexed family can be organized as a total category; a common category can also retain explicit theory and interface indices. Electrical and thermal laws may inhabit one dynamical theory. Where different theories are used, their combination needs declared translations into a common setting or a justified heterogeneous composition. A collection indexed only by theory names supplies no such operation.

For a resolved stochastic command $a$, one possible execution interpretation is a kernel

$$
K_a:X\rightsquigarrow Y.
$$

Here $Y$ retains the successor, delivered reports, relevant path or effect information, and explicit unsuccessful outcomes where these belong to the command semantics. This interpretation presupposes a probability law at every admitted input. An unresolved nondeterministic law or an unspecified noise model does not supply one. Failure outcomes can describe a declared failed operation; adding one does not make an inconsistent physical assembly executable. Unsupported or inconclusive analysis remains a result of the evidence interface, not an outcome of the modeled command.

Probability is distinct from authority and missing knowledge. A fixed unknown parameter remains fixed across calls; it is not fresh noise. Environmental choices require their stated information and timing. A fully specified nondeterministic model need not be an incomplete description. Conversely, an unknown fact is not automatically a family quantified over in whichever way makes synthesis succeed. Such quantification belongs to the presented problem.

The Markov interpretation must retain joint dependence: sampling once and sharing the result differs from sampling independently twice. “Markov” also does not authorize forgetting history or persistent state required by future behavior. A memoryless transition presentation is valid only for its declared sufficient state.

Smooth structure and stochastic composition can coexist: [Rischel's smooth stochastic construction](https://www.erischel.com/efr-9J8G/) provides a candidate Markov setting containing smooth manifolds in its deterministic part. That is a compatibility precedent, not a selection of a universal category for this language or a solution theory for arbitrary differential, hybrid, or field dynamics.

## Assertions, trajectories, and effective analysis

An assertion doctrine supplies a chosen logic over semantic contexts and its transport operations. It is not determined solely by naming a Markov category. In a standard measurable-kernel interpretation, for a fixed process $K:X\rightsquigarrow Y$ and bounded measurable postexpectation $q:Y\to[0,1]$,

$$
K^*q(x)=\int_Y q(y)\,K(x,dy).
$$

Kernel composition gives $(L\circ K)^*q=K^*(L^*q)$ by iterated integration. For a deterministic $f$, this becomes $f^*q=q\circ f$. These are mathematical operations before any effective implementation is supplied. [Dijkstra Monads for All](https://mtzguido.github.io/pubs/dm4all.pdf), especially its effect observations, gives a precedent for relating computation and specification interpretations by maps preserving composition; it does not provide the physical interpretation or its analysis algorithm.

**Smooth characteristic maps are too restrictive.** Every smooth map from connected $\mathbb R$ to discrete $\{0,1\}$ is constant, by continuity. Therefore those maps cannot represent the assertion $x\leq0$. This does not rule out useful assertion doctrines over smooth categories. It requires predicates, measurable expectations, guards, or other interpreted tests beyond smooth Boolean-valued maps. Threshold observations likewise cannot all be forced to be smooth maps between the original continuous state spaces.

**Endpoints can erase a material guarantee.** On $[0,\tau]$, for $A>0$ and $\tau>0$,

$$
T_1(t)=T_0,\qquad
T_2(t)=T_0+A\sin^2(\pi t/\tau)
$$

have identical endpoints but peaks $T_0$ and $T_0+A$. Both are smooth paths, realizable by appropriate clock-augmented smooth dynamics. An endpoint-only interpretation cannot decide a temperature-ceiling requirement distinguishing them. A path interpretation or a summary proved sufficient for the admitted requirement must remain.

For a bounded command $a$ of duration $\tau$, a sure-total-correctness interpretation can state

$$
\operatorname{wp}_a(\mathrm{Safe})(x)
=
\operatorname{EnabledComplete}(x,a)
\land
\forall\rho\in\operatorname{Exec}^{\mathrm{complete}}_\tau(x,a)\;
\forall t\in[0,\tau]:
T_\rho(t)\leq T_{\max}.
$$

The quantified family contains the admitted successfully completed duration-$\tau$ trajectories, on which $T_\rho$ is defined throughout $[0,\tau]$. The first conjunct is checked against all admitted executions, including the declared uncertainty and environment choices: it requires nonempty enabled behavior and successful completion under this protocol, so failure or noncompletion falsifies it. Empty or omitted unsuccessful executions cannot discharge it. The displayed trajectory property becomes a precondition through this dependence on initial state and fixed command. It is not yet a computed restriction on current or duration. Probability-one satisfaction, a probability threshold, and a guarantee over all admitted executions require their respective interpretations and need not agree.

Analysis capabilities implement or soundly approximate such operations. Different enclosure methods can analyze the same world denotation. Their precision and cost can differ without changing what the plant means. The [evidence-query note](interface-directed-evidence-queries.md#a-local-backward-query-and-its-adequacy) supplies a scoped local rule connecting an outcome projection, an enclosure, and a continuation requirement. A bound used by that rule is analysis evidence, not an additional runtime sensor. A primitive provider may answer a fixed-operation query without selecting the controller or being given its complete mission.

### Assertion modalities, open choices, and evidence requests

For a fixed resolved stochastic process, expected score transports along a kernel by integration. For a fixed nondeterministic command \(a\) with \(J_a(x)\subseteq O\times X\), a *sure, total* continuation requirement \(Q\) instead needs enabledness/completion and

$
\forall (o,x')\in J_a(x): Q(o,x').
$

Almost-sure reachability, chance constraints, path safety, and expected performance are different modalities. A terminal score does not automatically capture prohibited intermediate effects or completion. The relevant predicate and its translation must declare their intended meaning, not infer one from the Markov-category axioms.

For open controller choices, the semantic object is a family of fixed-policy transformers with their admissibility and shared-binding conditions, or an equivalent joint continuation semantics retaining realizable witnesses. Pointwise optimizing a continuation at each hidden physical state can produce a policy unavailable to a partially observing controller. Independently maximizing several scenario values can produce mutually inconsistent controllers. The reasoning judgment must retain one policy across states with the same delivered history, along with shared choices and resources across branches.

The requested evidence should arise from the *continuation's interface*, not from a hardcoded list of domain words. Docking induces an endpoint-pose condition. Collision avoidance induces a swept-volume condition. A thermal ceiling induces a peak-over-hold condition. A required reserve induces a cumulative energy condition. The provider's physical theory and advertised capabilities determine whether an endpoint enclosure, path enclosure or numerical bound can discharge those obligations. An arbitrary opaque Boolean callback does not automatically reveal its dependencies.

Keep distinct:
- **Operational interface:** which commands and observations the installed controller can actually use, and when.
- **Semantic interface:** how states, trajectories, effects, physical quantities and their relations are interpreted.
- **Effective evidence interface:** which questions can be answered by certified or assumed bounds, at what scope and precision.

The earlier [interface-directed query note](interface-directed-evidence-queries.md) derives a scoped image-enclosure rule: for an analysis projection \(\phi:Y\to Z\), a fixed condition \(Q\subseteq Y\), reduced condition \(\bar Q\subseteq Z\), and \(\phi^{-1}(\bar Q)\subseteq Q\), a warranted enclosure \(\phi(R_a(B))\subseteq E\subseteq\bar Q\) establishes the required local implication. This is a sound **sufficient test**, not an algorithm constructing \(E\), an automatic complete predicate transformer or a policy selector.

A provider may return a justified bound, a proof with additional premises, a concrete counterexample to a fixed proposed command, an inconclusive approximation, or an unsupported question. Failure of a coarse enclosure to entail safety is not a concrete violation and is not proof of unrealizability. Empirical samples without an accompanying regional law are not universal certificates. An analysis-only temperature bound is not a sensor available to the runtime controller.

## Compatibility, abstraction, and revision

There are distinct composition obligations. Interconnecting world laws must give the intended joint behavior. Composing controller guarantees must account for actual interference and rely premises. Combining different proofs requires compatible evidence for the same realization and law bindings. Transport between theories must preserve the relevant problem and justify the direction of guarantee transfer. One generic “composition” claim cannot stand in for all four.

For example, an exact interpretation $F$ between two system theories should respect the wiring it claims to preserve:

$$
F\bigl(\operatorname{wire}_d(w;W_1,W_2)\bigr)
\cong
\operatorname{wire}_e(Fw;FW_1,FW_2).
$$

For a fixed process $f:X\to Y$, let
$t_X:\operatorname{Pred}_e(FX)\to\operatorname{Pred}_d(X)$
translate assertions. Where both fixed-process weakest-precondition interpretations exist and exact logical compatibility is claimed, the obligation is

$$
t_X\bigl(\operatorname{wp}_{Ff}(Q)\bigr)
=
\operatorname{wp}_f\bigl(t_Y(Q)\bigr).
$$

These equations specify possible preservation claims, not laws satisfied by every translation. In particular, changing the guarantee modality can require a one-way implication rather than equality.

For a sound abstract sufficient-precondition calculation, with concretization maps $\gamma_X,\gamma_Y$ and an abstract process $\hat f$, the required direction is

$$
\gamma_X\bigl(\widehat{\operatorname{wp}}_{\hat f}(\hat Q)\bigr)
\subseteq
\operatorname{wp}_f\bigl(\gamma_Y(\hat Q)\bigr).
$$

Thus an established abstract precondition implies the concrete one. Failure of the abstract test does not establish concrete impossibility. Transferring controller existence additionally requires realizable policy transport respecting authority, observations, timing, shared choices, and target restrictions. Fixed-process equations alone do not supply that transport. The [finite serial substitution result](open-component-boundaries-and-revalidation.md#oc-sub-1-finite-serial-substitution-through-a-sufficient-boundary) illustrates how an admitted continuation family and sufficient boundary make a particular replacement claim precise.

A conservative language extension, a new sound analysis of the same denotation, and a correction to a world law are different revisions. Replacing constant resistance by temperature-dependent resistance can change previously admitted behavior. Earlier claims then require revalidation; preserving the vocabulary does not preserve their truth. Inferable omissions, delegated control choices, missing proof obligations, and unknown world facts must also retain their distinct elaboration meanings.

## Coupled electrothermal laws: a written correspondence and a proposed test

Consider a lumped component network with electrical laws

$$
v=R(T)i,\qquad u=v+R_s i,
$$

and thermal law

$$
C_{\mathrm{th}}\dot T=vi-h(T-T_a).
$$

Here $u$ is the imposed supply-voltage trajectory, $v$ the voltage across the resistive element, $i$ its oriented current, and $T$ its temperature. Heat from the series resistance $R_s$ is outside this lumped body's thermal balance. The model explicitly neglects any additional dynamics not represented by these laws. The following analytic statement uses numerical coordinates in a fixed coherent unit convention.

Fix $\tau>0$, a continuous input $u:[0,\tau]\to\mathbb R$, constants $C_{\mathrm{th}}>0$, $R_s\geq0$, $h\geq0$, and ambient temperature $T_a$. Let $R$ be a positive continuously differentiable resistance function on an open temperature domain $J$, and take $T_0\in J$. Consider $C^1$ temperature paths valued in $J$, with continuous current and voltage paths. If parameters are unknown, the following argument applies separately to each fixed admitted binding, carried unchanged through all equations.

**Elementary solution correspondence.** Projection onto $T$ is a bijection between solutions of the coupled equations with $T(0)=T_0$ and solutions, in the same domain and horizon, of

$$
C_{\mathrm{th}}\dot T
=
\frac{u^2R(T)}{(R_s+R(T))^2}-h(T-T_a),
\qquad T(0)=T_0.
$$

The inverse reconstructs

$$
i=\frac{u}{R_s+R(T)},\qquad
v=\frac{uR(T)}{R_s+R(T)}.
$$

To prove the claim, substitute $v=R(T)i$ into the supply equation. The positive denominator determines $i$, then $v$, and hence $vi$. Substitution gives the reduced thermal equation. Conversely, the reconstruction from any admitted reduced solution satisfies both electrical equations and the thermal equation. The two operations are inverse. This is an equivalence of solution descriptions, including the case that both solution sets are empty. It is not an existence theorem or permission to certify successful execution vacuously.

Unique execution over the chosen horizon still needs a suitable solution argument and treatment of domain exit. A stochastic interpretation additionally needs the declared joint law and relevant measurability. Matching observation functions, report timing, and action realization is necessary before extending the correspondence to an adaptive controller. The fixed-input algebra does not establish those claims.

**Proposed integration test.** Present the electrical, supply, and thermal components separately, then obtain the coupled law through the language's connection semantics. Compare it with an independently authored monolithic model under the same assumptions. Use a bounded authored procedure with material open command or duration choices, a required heating outcome, and a temperature ceiling throughout each hold; safety alone should not make doing nothing the intended solution. Deliver the declared sensor reports only at their actual observation cuts.

The common machinery should derive extensionally equivalent fixed-process conditions to the monolithic interpretation, or conditions with a stated sound approximation relation, and use them to produce and check one admissible executable. The comparison concerns the meaning of conditions, not identical proof traces. A provider can supply qualified trajectory bounds for candidate commands; choosing commands to meet the entire source remains synthesis. Preserve the same hidden parameter binding and joint report/successor meaning through the comparison.

A useful mutation replaces a constant-resistance law by $R(T)$ while preserving the rest of the authored interface. Choose a resistance function and admitted operating region for which freezing resistance at its initial value changes a relevant reachable bound or admissible decision. The generated reasoning or its checked justification should expose that difference; a revalidated controller or guarantee may nevertheless remain unchanged. Dropping the power/temperature coupling or granting intermediate sensor readings also changes the modeled problem. Separate correct electrical and thermal calculations do not justify an assembly when each is fed assumptions violated by that assembly.

The matched simpler baseline is the directly authored coupled model using an appropriate established analysis method and the same controller class. The test concerns reuse of interpretation, reasoning, and realization through composition; component count and a shared dispatcher do not establish that reuse. It need not demonstrate a performance advantage. The test is proposed, and its elementary algebra is not a substitute for the integrated result required by the contract.

## Competing interpretations and a discriminating research programme

The electrothermal correspondence above establishes a fixed-input equivalence of solution presentations; it is **not yet** a demonstration that a language composes source components or synthesizes controllers. The next test must match not only the equations but the actual observation, actuation, uncertainty and output obligations.

### What the first integrated test should establish

A source presents three separately authored components: electrical element, supply/connection, and thermal body. The assembled world should derive a coupled execution interpretation. A separate baseline presents the equivalent monolithic coupled model directly. Both must be checked against the same single authored controller specification, admitted initial states, fixed parameters or their common uncertainty law, command set, and target delivery/timing interface.

A meaningful source should require treatment progress and an intersample temperature ceiling, with an actual choice of current or hold duration. A do-nothing controller must not satisfy it. At each relevant command, the reasoning layer should derive the appropriate precondition or a stated conservative sufficient condition; the solver must use that reasoning, extract **one** legal policy, and install it through the same target. The provider may compute trajectories or interval enclosures for *fixed candidate commands*, but may not silently choose the full source-specific controller.

The required claim is stronger than two independently safe component analyses. The electrical current determines heat production, which changes resistance and hence the current. The whole joint process must be interpreted once, not as a product of unrelated marginal calculations.

### Separating mutations and matched alternatives

| Test | Conditions deliberately held fixed | Semantic failure it detects |
| --- | --- | --- |
| Separate-component assembly versus direct coupled equation | Laws, parameters, command authority, report delivery, source and target | Inaccurate power transfer or ignored electrical/thermal feedback |
| Replace constant resistance by temperature-dependent \(R(T)\) | The source and port types; change one physical law | Reused obsolete dynamics or a spurious proof based only on type compatibility |
| Two trajectories with equal endpoints and different peaks | Same state at both command boundaries | Endpoint-only guarantee erases a within-operation thermal violation |
| Same report and successor marginals but different joint relation | Marginal reports, transition support and command alphabet | Controller can exploit a fabricated coupling or knowledge of hidden state |
| Sample one hidden parameter and reuse, versus independently sample per call | Same individual-call marginal probabilities | Shared uncertainty or Markov state silently resampled |
| Report delivered before versus after an open choice | World law and authored procedural order | Synthesis grants early access to a report absent at the binding cut |
| Contradictory ideal source connection | Port types and wiring syntax | Inconsistent law accepted as a total, successful stochastic execution |
| Sharpen an enclosure while keeping world fixed | Actual law, specification and controller class | Confusing a reasoning refinement with a change in physical behavior |
| Change from sure to probabilistic guarantee | World kernel and installed policy | One modal interpretation silently substituted for another |
| Change the execution target's command timing | World/source and numeric controller expression | Presumed preservation of a controller function without preserving its closed-loop meaning |

The strongest ordinary comparator is the **direct monolithic model** analyzed using an established circuit/differential or hybrid method with the same policy class and actual target. An eager analysis that obtains every available bound before synthesis is another comparator to demand-directed evidence queries. The proposed language need not outperform either one numerically; its claimed contribution is reusable semantic interpretation and reasoning. Account for the cost of producing and validating connection laws, deriving query obligations, refining enclosures, and checking installation.

A different physical setting—for instance a geometry-based docking operation with endpoint and swept-region requirements—should then test reuse of the *same* obligation-generation and verification constructions without substituting a new mission-specific solver inside the component. A stochastic coupling test should likewise check the Markov laws with a persistent hidden parameter or joint report/state outcome. These are complementary tests, not demands to encode every physical domain in the first fragment.

### A preservation ledger for the implementation

At each transformation, record the producer, consumer and evidence for the claimed relationship:

| Transformation | Material promise | Failure or residual status |
| --- | --- | --- |
| Surface syntax to open law | Declared quantities, physical constraints, connections and authorship survive elaboration | Missing law, ill-sorted binding, inconsistent connection |
| Open law to execution | Every execution is lawful; completeness/uniqueness only when proved or stipulated in the declared interpretation | Nonexistence, nonuniqueness, no supported solution theory |
| Execution to assertion reasoning | A fixed-process guarantee is preserved under transport, or a sound approximation has an explicit direction | Unsupported modality, insufficient enclosure, open proof |
| Fixed-process reasoning to synthesized policy | One admissible choice is made per actual information class and is compatible across shared bindings | No witness in the checked class, incompatible local choices |
| Policy to native program | Commands, memory, numeric arguments, delivery and timing retain their semantics | Unavailable address, unimplementable strategy, failed target premise |
| Revision or theory translation | Exactly which laws and claims are unchanged or only conservatively related | Stale evidence, unsupported bridge, altered world or guarantee |

The residual types matter as much as the accepted artifacts. An inconsistent physical system need not be treated as an absence of a correct controller. A failed abstraction does not prove native impossibility. Correct syntax, correct equation algebra, a validated semantic kernel, and physical correspondence have different warrants.

### Still-open architectural decisions

The exact ambient Markov category, relation/solution semantics for underdetermined physical constraints, open-system wiring and trace or guarded-feedback operator, support for hybrid/PDE descriptions, policy ownership and observation structure, assertion modalities, analysis-query language, and controller realization discipline should remain explicit design variables. Their respective consumers are world assembly, existence of executions, fixed-process reasoning, strategic synthesis, and installed-program assurance. A category choice should be revised when it obstructs one of these consumers, not defended because it made the first encoding concise.

A useful **research ratchet** is: interpret one coupled world correctly; prove or check its composition against an independently stated monolithic model; derive obligations consumed by a controller synthesizer; establish positive transfer to the real declared execution interface; then change a material premise and show exactly which constructions and certificates survive. A common API over separate complete solvers would not meet this test. Nor would an overly restrictive universal category that rules out a required world without identifying the specific missing construction.

## Relation to existing results and remaining choices

The [sampled affine flow note](../prototype/Sampled_Affine_Flow.tex), especially “Directional proof operation” and “Positive transport for the declared target,” already gives a written whole-hold analysis and transport argument for a specific dynamical and target profile. Its disturbance law, timing, and observation assumptions are material. It is a precedent for the required connection to execution, not a claim that the nonlinear electrothermal law above is supported by that profile.

[Gluing heterogeneous synthesis evidence](../prototype/Gluing_Native_Reasoning.tex), especially “Compatible evidence under change of base” and “Sound support and score for the held fragment,” addresses a different compatibility question: different proof consumers must meet over the same native realization and law bindings. Its conjunction of compatible certificates does not construct a missing physical coupling or a joint quantitative law from marginals. [Open controller assembly](../prototype/Open_Controller_Assembly.tex) separately addresses guarantee composition under shared interference. These results should be reused at their stated scopes rather than replaced by an undifferentiated claim of compositionality. The associated checks are linked from the [prototype entry point](../prototype/README.md); they are not rerun or newly certified by this note.

A bounded system with smooth continuous dynamics, explicit discrete modes, measurable reports, and specified command completion is one possible reference fragment. It is an implementation choice to justify, not a definition of all worlds or a new restriction on the programme. Fields, constraints, richer uncertainty, and other interaction regimes may reuse existing structures or require extensions with new compatibility arguments.

The remaining design question is therefore concrete: which presentation and semantic constructions can express such coupled worlds, derive the reasoning actually consumed by synthesis, and preserve the installed controller's authority and information? A new named physical quantity can often be a library-level extension. A changed kind of dynamics or guarantee may require extending the theory. In either case, the preserved interpretation and the additional obligations must be stated and exercised.
