# Controller synthesis under constrained interaction

> Status: Technical background, not a contract, implementation report, or new certification. The small constructions below are written derivations and diagnostic examples. Published results are attributed at their use sites; their hypotheses do not automatically carry over to this project.

Two plants can have the same possible trajectories and require different controllers. The difference can be which events the controller chooses, what it can distinguish when a choice is due, or what happens when a command runs on the target. A categorical semantics for synthesis must preserve the distinctions on which a controller and its guarantee depend. A categorical presentation of trajectories alone does not suffice.

The recurring shape is a **construction of a controller and a correctness witness for constrained interaction**. Factorization, lifting, Kan extension, residuals, and fixed points can each solve a different part of that construction. The applicability of any one of them depends on the dynamics, the observation and actuation interface, the specification, and the admissible implementations. An important direction for generalization is to make these dependencies explicit and identify which reasoning can be shared when they change.

## The synthesis judgment and its solutions

Write a presented problem schematically as $(d,P,I,S,\mathcal C,\mathcal A)$. The semantic doctrine $d$ determines what a system and a correctness judgment mean; $P$ is the plant; $I$ specifies the controller's observations, interventions, and timing; $S$ is the requirement; $\mathcal C$ is the admissible implementation class; and $\mathcal A$ records environmental assumptions. These are roles in a judgment, not necessarily six independent inputs or fields of a file. For example, a plant and its given device interfaces can determine part of $I$.

The judgment is whether there is a $C\in\mathcal C$ for which
$$
\operatorname{Beh}_d(P\parallel_I C;\mathcal A)\models S.
$$
Connecting the controller need not close off external disturbances. Safety, liveness, behavioral equivalence, and quantitative performance assign different meanings to $\models$. A smooth, finite-memory, or decentralized controller class may change the answer even when the plant and requirement remain fixed.

When controller comparisons and specification morphisms have suitable meanings, fix $P,I,\mathcal A$ and write
$$
\Phi_P:\mathsf{Ctrl}^{\mathrm{adm}}_{I,P}\longrightarrow \mathsf{Spec}_J
$$
for interconnection followed by interpretation at the remaining external interface $J$. An arrow $\Phi_P(C)\to S$ might witness refinement. This use of the comma construction requires that the chosen arrows actually express the intended judgment and that interconnection transports controller comparisons functorially. Under those hypotheses, $(\Phi_P\downarrow S)$ has objects $(C,w:\Phi_P(C)\to S)$, and a comparison $h:(C,w)\to(C',w')$ satisfies $w=w'\circ\Phi_P(h)$. A solution judgment need not always have been given such a categorical presentation.

There are distinct questions about this category: whether it is inhabited, whether an object can be constructed effectively, and whether there is a universal solution. There is also a separate realization question. If programs denote admissible semantic controllers, a semantic solution need not lie in the image of that denotation. An arbitrary history-dependent strategy can, for example, require memory not provided by the program language. Even an effective construction in one representation may fail to give a program for the intended target.

### Outcomes must be indexed by strategy

For a universal trace requirement, fix the controller before taking its possible outcomes:
$$
\exists C\in\mathcal C\quad
\forall \tau\in\operatorname{Out}_P(C):\quad \tau\in S.
$$
The family of sets $\{\operatorname{Out}_P(C):C\in\mathcal C\}$ retains which collections of outcomes remain possible under an admissible strategy. Its union does not. For a minimal example, let the initial state have edges to a good and a bad state. If the controller chooses the edge, safety is realizable; if the environment chooses, it is not. The unowned transition graph is identical. Preserving that graph or its trace language does not preserve realizability. [Plummer and Cîrstea's coalgebraic approach to infinite games](https://link.springer.com/chapter/10.1007/978-3-032-22730-0_26) is a source for strategy-indexed outcomes and qualified permissive-strategy constructions.

## Interconnection, execution, and guarantees

A semantics for interconnection describes the dynamics of attaching a controller. An installation or execution theorem says when the resulting system has the required executions. A guarantee theorem concerns what those executions do. Neither diagrammatic commutation nor well-posed execution by itself proves the guarantee.

### Lenses for wiring, sections for feedback

A simple discrete-time plant has an observation $h:X\to Y$ and an update $f:X\times U\to X$. Its old input port receives an action from $U$. A lens from $(Y,U)$ to $(Y',U')$ is specified by
$$
\ell_{\mathrm{out}}:Y\to Y',\qquad \ell_{\mathrm{in}}:Y\times U'\to U.
$$
It sends old outputs forward and supplies old inputs using the old output and new input. The rewired system reads $\ell_{\mathrm{out}}(h(x))$ and updates by $f(x,\ell_{\mathrm{in}}(h(x),u'))$. The plant itself fits the same convention as a lens $(X,X)\to(Y,U)$. A static output-feedback controller $k:Y\to U$ is a closing lens to $(1,1)$, giving $f_k(x)=f(x,k(h(x)))$. A state-feedback law $X\to U$ is implementable through this output only if it factors through $h$. Allowing state feedback without that condition changes the problem.

For dynamic output feedback with memory $M$, an action map $k:M\times Y\to U$ and memory update $g:M\times Y\to M$ give
$$
(x,m)\longmapsto\left(f(x,k(m,h(x))),g(m,h(x))\right).
$$
This is under the convention that the current observation is available for both current choices. A controller whose output uses only earlier memory has a different timing interface. For a broader treatment of wiring, including Moore machines over lenses, see [Categorical systems theory](https://arxiv.org/html/2505.18329v2). [Myers's dynamical-system doctrines](https://arxiv.org/pdf/2005.05956) separately organize input substitution and maps comparing trajectories and systems.

For smooth state feedback, let $p:E\to X$ be the bundle of admissible controls over states and $F:E\to TX$ assign tangent vectors with $\pi_X F=p$. A section $k:X\to E$ gives the closed-loop field $F\circ k$. A Lyapunov or barrier condition can restrict the allowable pairs before section selection, but a nonempty fiber at each state is not enough for a smooth or continuous section. For example, $p:S^1\to S^1$, $p(z)=z^2$, is surjective. A continuous section would have $2\deg(k)=1$, which is impossible. In sets one may select from nonempty fibers given the appropriate choice principle; changing the category can turn the same pointwise feasibility statement into a global obstruction.

### Well-posedness and composing guarantees

Instantaneous Boolean feedback through negation asks for $u=\neg u$, with no solution; wiring identity to itself gives multiple solutions. The state-output convention above avoids this algebraic loop because the input affects the next state. Other feedback constructions need their own causality, delay, guardedness, or well-posedness conditions. In [Schultz, Spivak, and Vasilakopoulou's sheaf-based machine semantics](https://arxiv.org/pdf/1609.08086), inertia is among the hypotheses used to ensure preservation of totality and determinism under wiring, including feedback.

Conversely, a well-posed interconnection can lose a guarantee. The two systems
$$
\dot x=-x+2u,\qquad \dot z=-z+2v
$$
are individually asymptotically stable at zero input. Wiring $u=z$ and $v=x$ gives the closed-loop matrix
$$
\begin{pmatrix}-1&2\\2&-1\end{pmatrix}
$$
with eigenvalues $1,-3$, so the interconnected system is unstable. The separate zero-input guarantees made assumptions that the wiring does not supply. Suitable gain bounds, supply-rate inequalities, or an assume-guarantee rule can supply a distinct composition argument. Associativity of wiring, where available, is a different law.

## Strategic reasoning, invariance, and extraction

### An exact finite safety calculation

Let $X,U$ be finite and $T(x,u)\subseteq X$ an explicitly represented successor set. The controller observes $x$ and chooses $u$; the environment then chooses any successor in $T(x,u)$. An empty set means an unavailable action. The objective is sure safety for infinite execution, with no fairness assumption. Let
$$
A=\{(x,u):T(x,u)\ne\varnothing\},\qquad
D=\{(x,u,x'):x'\in T(x,u)\}.
$$
Write $\pi:A\to X$ for source state, $\rho:D\to A$ for the enabled pair, and $n:D\to X$ for successor state. For a set map $a$, the inverse-image map on predicates has adjoints $\exists_a\dashv a^*\dashv\forall_a$, computed by existential or universal quantification over fibers. Hence
$$
\operatorname{CPre}(Z)
 =(\exists_\pi\circ\forall_\rho\circ n^*)(Z)
 =\{x:\exists u,\ \varnothing\ne T(x,u)\subseteq Z\}.
$$
Pullback tests the proposed successor condition. The universal quantifier checks every successor after the selected action, and the existential quantifier asks for one such action. Restriction to $A$ prevents disabled actions from winning vacuously. The move order, and not the mere type of the transition relation, determines the quantifier order.

Equivalently, the dynamics are a coalgebra $\delta:X\to(\mathcal P X)^U$, with $\delta(x)(u)=T(x,u)$. The predicate lifting
$$
\lambda_X(Z)=\{q\in(\mathcal P X)^U:\exists u,\ \varnothing\ne q(u)\subseteq Z\}
$$
gives $\operatorname{CPre}(Z)=\delta^{-1}(\lambda_X(Z))$. The coalgebra provides the branching; the lifting interprets its agency. [Hasuo's generic weakest-precondition semantics](https://group-mmm.org/~ichiro/papers/precondCalculusJourn.pdf) is a related construction for ordered monadic effects and alternating branching. The finite predecessor formula here follows directly from the set adjunctions.

For safe set $Q$, the winning region is
$$
W=\nu Z.\bigl(Q\cap\operatorname{CPre}(Z)\bigr).
$$
Iterating from $W_0=Q$ descends, with at most $|X|$ strict removals. At each $x\in W$ choose an enabled $u$ with $T(x,u)\subseteq W$; induction gives safety from any initial state in $W$. Conversely, the states from which a strategy wins form a post-fixed point: its first action is enabled and every successor still has a winning continuation. Thus those states lie in $W$. The action relation that retains all such choices on $W$ is the maximally permissive memoryless envelope for this invariant. It need not be a universal object in a category of stateful implementations, and no extension outside $W$ is needed for the stated initial-state guarantee.

### Information changes the recursion as well as the final selector

If two physical states give the same observation and their only safe actions are respectively $a$ and $b$, pointwise feasibility holds but no common choice exists at that observation. For a current information set $B$, the distinction is between $\forall x\in B\,\exists u$ and $\exists u\,\forall x\in B$. With memory, $B$ must account for the available history of observations and actions; using all states with the same current output can be too conservative. In a distributed setting, each component's choice must respect its own history. A centralized synthesizer can analyze the joint system but cannot give a deployed component another component's undelivered observations.

Information also changes earlier winning decisions. Let an initial state's sole action lead, at the environment's choice, to $a$ or $b$ with identical observation. Only left is safe at $a$, only right at $b$. With full observation the successor states and initial state all win. Taking a common-action intersection after solving the full-information game makes the envelope empty at the shared observation, but does not by itself remove the initial state. A correct information-aware calculation propagates the failure back through the predecessor. No general law permits computing the full-state winning fixed point and applying the information restriction only at extraction. [Finkbeiner and Schewe](https://finkbeiner.groups.cispa.de/publications/2005-uniform-distributed-synthesis/) characterize a decidability boundary by information forks in their synchronous finite-state distributed synthesis setting. It is a result for those architectures and specification classes, not a boundary for all distributed control.

### What safety permits does not transfer unchanged to liveness or costs

Let $x\xrightarrow{a}\mathrm{goal}$, $x\xrightarrow{b}y$, $y\xrightarrow{a}x$, and $y\xrightarrow{b}\mathrm{goal}$. Always choosing $a$ reaches the goal from either state; always choosing $b$ does too. A permissive controller that allows choice between them on each visit can repeat $x\to y\to x$ forever. The union of the two correct policies' complete trace sets is still correct. Operationally mixing their enabled actions introduces traces outside that union.

Quantitative control changes the predicate and its operations. For finite discounted worst-case control, with bounded step cost $\ell$, at least one enabled action per state, and $0<\gamma<1$, the value transformer is
$$
(\mathcal BV)(x)=\min_{u\ \mathrm{enabled}}\max_{x'\in T(x,u)}
  \bigl[\ell(x,u,x')+\gamma V(x')\bigr].
$$
Probabilistic control uses expectation where branching is probabilistic. In mixed models the order of expectations and optimizations depends on the information and move rules. The cost order, aggregation, and measurability conditions must be established for the chosen doctrine; the Boolean safety calculation supplies none of them automatically.

Even when an envelope and a selector are effective, they can have different invariance. On a one-state safety problem with two indistinguishable safe action names, swapping those names fixes the problem and has no fixed action. No deterministic selector is invariant under that symmetry. The permissive controller retaining both is invariant; a deterministic implementation can use an additional tie-break, such as an action order. This separates functorial semantics and transport of solutions from a functorial choice of solution.

## Exact realization, lifting, and universal solutions

There are three levels to distinguish: representing the problem in a categorical doctrine; constructing a witness that satisfies some diagrams and inequalities; and characterizing a universal witness. Representing a problem categorically confers no existence result, and an ordinary factorization or lift need not be universal.

### Factorizations and lifts

An exact feedforward model-matching problem can have a plant $P:U\to Y$, a target $S:R\to Y$, and a controller $C:R\to U$ satisfying $P\circ C=S$. The category fixes what kinds of $C$ are admissible. This is apt for exact realization or some inverse-system problems. For a nondeterministic plant that need only refine the target, equality can be too strong. Plant-controller feedback also need not be sequential composition.

A diagonal lifting problem imposes a second compatibility condition: for $i:A\to B$, $a:A\to E$, $p:E\to X$, and $b:B\to X$ with $pa=bi$, find $C:B\to E$ such that $Ci=a$ and $pC=b$. These equations can represent extension of a partial controller, preservation of boundary conditions, or compatibility with a trajectory or abstraction map. Taking $b=\mathrm{id}_X$ and lifting through the projection of admissible state-control pairs gives the section problem above. Its continuous counterexample illustrates why the category of admissible maps matters to synthesis.

### A right Kan extension along an observation map

Let $H:X\to O$ and $S:X\to Z$. A right Kan extension $K=\operatorname{Ran}_H S:O\to Z$ has a 2-cell $KH\Rightarrow S$ universal in the sense that 2-cells $C\Rightarrow K$ correspond naturally to 2-cells $CH\Rightarrow S$. In a locally ordered 2-category this becomes $CH\le S$ iff $C\le K$. The approximation here is relative to the chosen comparison, not necessarily a metric error. For the other orientation, with the unknown in $PC\Rightarrow S$, the universal construction is a right Kan **lifting**. Observation factorization by precomposition and realization through an actuator by postcomposition need not have the same answer or the same existence hypotheses.

A direct example uses discrete categories $X,O$, an observation map $h:X\to O$, and the inclusion-ordered $\mathcal P(U)$. Suppose $A:X\to\mathcal P(U)$ already gives the acceptable actions at each physical state. For a candidate safety region, these can be the enabled actions whose every successor stays in the region. An observation-based envelope $C:O\to\mathcal P(U)$ is acceptable exactly when $C(h(x))\subseteq A(x)$ for all $x$. This is equivalent to $C(o)$ lying below the intersection over the fiber of $o$, so
$$
(\operatorname{Ran}_h A)(o)=\bigcap_{h(x)=o}A(x).
$$
At observations outside the image the empty intersection gives the top element, with no claim about unmodeled observations. At a realizable observation an empty envelope forbids a total selector meeting the stated one-step conditions. A deterministic implementation must still select an action on relevant nonempty fibers using its actual information and admissible regularity. Memory, different observations, or a changed invariant can alter which fibers matter.

This computation starts with $A$; it does not derive the dynamics or the candidate invariant and does not solve a recursive game alone. In the finite safety construction, quantifier adjoints supply the strategic predecessor, the fixed point supplies recursive invariance, and the selector supplies a controller. The adjoints themselves can be read as Kan extensions in the set predicate doctrine. Calling the whole composite a Kan extension would need a separate theorem.

### When there is a residual

Let $\Phi_P$ be monotone between refinement orders, oriented so that $C\le D$ means $C$ permits fewer behaviors than $D$. A right residual satisfies
$$
\Phi_P(C)\le S \quad\Longleftrightarrow\quad C\le R_P(S).
$$
In complete lattices such a residual exists exactly when $\Phi_P$ preserves arbitrary joins. In that case
$$
R_P(S)=\bigvee\{C:\Phi_P(C)\le S\}.
$$
Join preservation makes the proposed join sufficient; the order property of the join gives its maximality. Conversely a left adjoint preserves joins. For relations $P\subseteq U\times Y$, $C\subseteq V\times U$, $S\subseteq V\times Y$, relational composition preserves unions and the residual is
$$
R_P(S)=\{(v,u):\forall y,\ (u,y)\in P\Rightarrow(v,y)\in S\}.
$$
This follows by unpacking $P\circ C\subseteq S$. The relation of all permitted pairs does not guarantee a total, nonblocking, causal selection. [Incer's algebra of contracts](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/Archive/EECS-2022-99.pdf), Chapter 3, develops an actual composition-quotient adjunction for assume-guarantee specifications; a quotient is a specification for a missing component, not its executable realization.

With correctness witnesses, consider the presheaf $C\mapsto\operatorname{Hom}(\Phi_P(C),S)$. Ordinary synthesis can succeed when just one value is inhabited. Representability of this presheaf would give a $C^*$ such that these witness sets are naturally $\operatorname{Hom}(C,C^*)$, or equivalently a terminal object of $(\Phi_P\downarrow S)$. Terminality includes unique factorization of the witnesses, stronger than comparison of behavior sets alone. If such universal arrows exist for each $S$, they assemble into a right adjoint to $\Phi_P$ (with the usual choices of representatives). Existence of an admissible solution does not imply representability; representability does not imply an effective construction or a target implementation.

Three obstructions delimit this interpretation:

- **No greatest deterministic solution.** Two distinct total functions are incomparable under graph inclusion. Enlarging the space to admit their union changes the result from a deterministic function to a relation.
- **A stream can fit without an online strategy.** The equation $u_t=d_{t+1}$ has a control stream for every complete disturbance stream. No controller using only $d_0,\ldots,d_t$ can guarantee it, since the next disturbance can differ from the action already chosen.
- **Mixed quantification is generally not an adjoint.** At $s$, give one action successors $\{p,q\}$ and another $\{r\}$. The predecessor of $\{p,q\}$ contains $s$ while neither predecessor of the singletons $\{p\},\{q\}$ does, so joins are not preserved. The predecessors of both $\{p,q\}$ and $\{r\}$ contain $s$ while that of their intersection does not, so meets are not preserved either.

### A different correctness objective: bisimulation by open maps

In the [open-map framework of Joyal, Nielsen, and Winskel](https://www.brics.dk/RS/94/7/BRICS-RS-94-7.pdf), a choice of path category determines the extensions a morphism must match. A morphism $f:X\to Y$ is open when for each path extension $e:L\to L'$ and compatible $a:L\to X$, $b:L'\to Y$ with $fa=be$, there is an $r:L'\to X$ with $re=a$, $fr=b$. A span of open maps expresses bisimilarity relative to the selected paths. Under that framework one checks extensions from the chosen history, not just whether two systems have matching whole traces.

For interconnection over a mediator, take $p:P\to A$, $c:C\to A$, and $s:S\to A$. The controlled system is the pullback $P\times_A C$. [Tabuada's Theorem 6.3](https://arxiv.org/pdf/0706.0929v2) assumes binary pullbacks and that $p$ is path-faithful: a path-extension lifting problem for $p$ has at most one lift. In its setting a bisimulation controller exists exactly when there are $\gamma:Z\to S$ open and $\delta:Z\to P$ satisfying $s\gamma=p\delta$. When that condition holds, $C=S$ with map $s$ suffices. Deterministic labeled plants in the paper's transition-system instantiation give one case of faithfulness. Neither this construction nor the equivalence claims a controller in an arbitrary restricted implementation class.

The uniqueness premise cannot simply be discarded. A plant has two $a$-transitions from $q_0$ to $q_1$ and $q_2$; from $q_1$ there is a $b$-transition and $q_2$ is deadlocked. The specification is the sequence $a;b$. The specification is simulated via $q_1$, and the sets of finite traces, including prefixes, coincide. A controller enabling the shared label $a$ nevertheless allows the deadlocked branch; a controller disabling $a$ fails to offer the required first step. Label synchronization cannot resolve the hidden branching.

Authority can impose a separate open-map condition. In [Tabuada's treatment of controller and environment paths](https://www.seas.ucla.edu/~tabuada/Papers/Concur04.pdf), the projection $P\parallel C\to P$ of a bisimulation-controlled game must be open for environment paths, so that allowed environmental extensions are not suppressed by the controller. Openness for those paths discharges a different obligation from the bisimulation witness.

## Changing substrates without changing the problem silently

A **presented substrate** comes with a formal description of dynamics, observations, interventions, and implementation constraints. An **unfamiliar actual substrate** requires some of that description to be inferred or constructed from interaction. The former can be studied through a family of synthesis theories and translations; the latter adds evidence gathering and engineering. Even for presented substrates, changing the theory can be much more consequential than changing the plant data within it.

For example, the finite calculation above uses discrete synchronized time, finite nondeterministic branching, full observation, and arbitrary finite lookup tables. Continuous or hybrid evolution changes reachability and regularity. Partial or distributed observation changes what may be used at each decision. Stochastic dynamics change the meaning of a guarantee. An execution platform changes timing, precision, memory, and available operations. A common transition-call interface can describe many of these worlds but does not itself justify instantaneous controls, runtime access to physical state, or query access to the model. The semantic interface that supports analysis need not be the one the synthesized program receives.

### Adequacy is relative to a family of tasks

If two substrates have the same retained description and realization interface, but no controller is correct on both, a synthesizer using only that description cannot return a sound solution for both. This remains true even if every substrate can be encoded in a common language. The following examples identify distinct discarded information:

- **Probability:** independent fair trials reaching a goal on heads succeed almost surely, since $2^{-n}$ is the probability of no head in the first $n$ trials. Interpreting the same transition support as adversarial permits infinite tails, so sure eventual reachability fails.
- **Intersample behavior:** $x_1(t)=0$ and $x_2(t)=\sin(2\pi t/\Delta)$ agree at all $t=n\Delta$ but disagree on $|x(t)|\le 1/2$ for all $t$. A sampled representation needs a derivative bound, trajectory enclosure, or other valid intersample claim for that requirement.
- **Different consumers:** two models might admit the same safe policies while assigning different costs, recovery times, or latency bounds. With a fixed common controller interface, equality of winning-controller sets across a given family of specifications is one task-relative equivalence. Adding specifications can only refine that relation, sometimes strictly.

A conservative loss of information may still buy a useful guarantee in one direction. Its validity depends on what is preserved, including agency, observation, recursiveness of the obligation, timing and resource constraints, and the intended consumer of the approximation. No stronger solver recovers a distinction absent from all of its inputs.

### Bridges between problem presentations

Within a doctrine, a solution category is useful when its interpretation and morphisms have been established. Across doctrines, an indexed family can record which controllers and certificates belong to which problem, and which comparisons carry them elsewhere. Reindexing or transporting solutions must itself respect the problem's guarantees and implementation restrictions. The family does not guarantee nonempty solution spaces or effective methods for choosing objects. Myers's variation of state spaces and bundles of admissible inputs and changes is a precedent for organizing open dynamics across doctrines, not a theorem that synthesis algorithms transport with them.

For a concrete plant $P$ in doctrine $d$, let $\alpha P$ be an abstract plant in $e$, let $\rho$ realize an abstract controller concretely, and let $\gamma$ interpret abstract behaviors or requirements in the concrete semantics. One sufficient bridge in an ordered setting is
$$
\Phi^d_P(\rho C)\preceq \gamma\!\left(\Phi^e_{\alpha P}(C)\right)
$$
with $\gamma$ monotone and $\rho C$ admissible at the concrete interface. Then $\Phi^e_{\alpha P}(C)\preceq S_e$ and $\gamma(S_e)\preceq S_d$ imply $\Phi^d_P(\rho C)\preceq S_d$. This can be an exact commutation or a directed enclosure, with different consequences. Concrete controllers must not gain observations or authority from their abstract descriptions, and the translated requirement must actually imply the original. A parser, simulator, and code generator do not establish these facts.

For one concrete bridge, let $T$ and $\widehat T$ be discrete set-valued dynamics and $R$ relate each concrete state to at least one abstract state. The shared-control feedback refinement conditions require that every abstract enabled control remains enabled at each related concrete state and that
$$
R(T(x,u))\subseteq\widehat T(\widehat x,u)
$$
for $(x,\widehat x)\in R$ and each such $u$. This includes all related abstract successors of each concrete successor, not just one matching successor. [Reissig, Weber, and Rungger](https://arxiv.org/pdf/1503.03715v3), §V, give a transfer theorem for a specified static quantizer architecture; a general alternating simulation alone need not give that implementation or its information and memory requirements. Specification translations have their own law. [Goguen and Burstall's institutions](https://www.lfcs.inf.ed.ac.uk/reports/90/ECS-LFCS-90-106/) organize preservation of satisfaction under signature changes. Satisfaction preservation does not prove a controller transfer law.

Positive transfer and negative reflection are distinct. Even an effective and complete abstract solver may report no abstract solution where a concrete solution exists that the abstraction excluded. Inferring concrete unrealizability requires a converse theorem strong enough for the actual admissible controller class. Likewise, transport of a correct controller is weaker than a result that it remains optimal or maximally permissive. The latter would need to account for alternatives available on the target and the order or objective used there.

## What stops a general construction from being a general algorithm?

### The expensive operations must have suppliers

A uniform theorem can prove the correctness of a construction for any doctrine supplying a list of operations and laws. This can remove duplicated proof work. It does not necessarily remove duplicated computational work. Requests to compute the controllable predecessor, solve a fixed point, or select a smooth section may delegate nearly all the hard work. For the observation Kan extension, deriving $A$, representing the fibers and their intersections, deciding nonemptiness, and producing an admissible selector are separate problems. One should identify which of these tasks a reusable implementation actually performs, which are handled by a proved reduction, and which require an external provider. Accepting a plant encoding is a much weaker capability than constructing a controller against its semantics.

### Iteration through finite horizons can fail at the limit

The greatest fixed-point formula for safety can survive an extension while the finite algorithm ceases to compute it. At a safe initial state $s$, let control $n\ge 1$ enter a deterministic chain of $n$ safe states ending in a transition to bad. There is no further choice on the chain. For every finite horizon a large enough $n$ succeeds, but no controller is safe forever. The state $s$ survives every finite descending approximation, and each chain state disappears at some finite stage. The intersection of the finite approximations therefore still contains $s$; one more predecessor step removes it. Thus $\forall H\,\exists C_H$ safe through horizon $H$ does not give $\exists C\,\forall H$ safe through $H$. Finite height justified the finite algorithm earlier. Suitable continuity or compactness assumptions can justify other limits, but must be established in the new setting.

### Verification already rules out an unrestricted effective solver

Allow arbitrary computably presented discrete-time plants. Given a machine $M$ and input $w$, use its configuration as plant state, permit one control action, simulate one machine step per tick, and enter bad upon halting. Infinite safety is realizable exactly when $M(w)$ does not halt. The dynamics are deterministic and known; state is fully observed and control search is trivial.

A computable terminating procedure returning a correct controller or a correct impossibility proof on every instance would decide nonhalting. Even a sound procedure guaranteed eventually to return a checked positive answer on every realizable instance, but allowed to diverge otherwise, would recognize nonhalting, which is not semidecidable. In this argument a positive answer is a claim of correctness, not a bare candidate that may be wrong. A sound effective certificate system, with effectively enumerable certificates, likewise cannot certify every true safety claim in this class. This obstruction concerns verification as much as synthesis. There are narrower modeling boundaries even among standard models: [Henzinger, Kopke, Puri, and Varaiya](https://ecommons.cornell.edu/entities/publication/1d3a3aff-ca63-4895-a309-708a713aebc2) show undecidable reachability for timed automata augmented by a stopwatch in their hybrid-automata setting.

Soundness can still be uniform while completeness is conditional on a fragment and effective operations: finite explicit games, bounded horizons or controller grammars with effective checks, or appropriate structural classes. A finite abstraction may certify an infinite-horizon property of a concrete system through a transfer theorem. Bounded-horizon evidence alone does not do so.

## Model uncertainty and admissible experiments

An unfamiliar plant introduces an information obstruction independent of computability. Consider two possible plants with identical evidence before an irreversible decision. In $P_0$, left reaches the goal and right reaches bad; in $P_1$, the roles reverse. Each plant admits a correct controller, but none using only the shared evidence guarantees success on both:
$$
\forall P\,\exists C\ \operatorname{Win}(P,C)
\quad\not\Longrightarrow\quad
\exists C\,\forall P\ \operatorname{Win}(P,C).
$$
Choosing left with probability $p$ gives worst-case success $\min(p,1-p)\le 1/2$; randomization cannot give sure success. A safe timely test revealing the plant would change the set of possible policies. Computation alone cannot supply the missing observation.

For data $D$, let $\mathcal M_D$ be a family of compatible models. A robust objective requires one admissible controller whose outcomes lie in $S$ under every model in $\mathcal M_D$ and every admitted environmental evolution of that model. An adaptive controller can include experiments, provided those experiments are themselves available actions with stated costs, effects, and safety or resource limits. For example, [Bıyık and colleagues](https://liralab.usc.edu/pdfs/publications/biyik2019efficient.pdf) use finite deterministic dynamics, a known safe region to which recovery is possible, and Lipschitz assumptions to support exploration. [Kazemi and colleagues](https://arxiv.org/abs/2206.08069) derive data-driven guarantees under structural bounds and an explicit confidence condition. These are examples of evidential interfaces, not results for an arbitrary black box.

A complete learned forward model need not be the intermediate output. If all compatible models share a suitable policy, distinguishing them may do no work. If feasibility, realizable implementation, cost, or risk depends on the distinction, an experiment targeted at that distinction can matter. Direct policy learning or integrated inference can also suffice when there is a justified connection from evidence to the selected controller and its guarantee. Adding a sensor, reset, or actuator is different: it revises the interaction problem rather than solving the original one. Model formation, experiment choice, and engineering design can extend the architecture without being presumed capabilities of synthesis from a supplied presentation.

## The execution target participates in the dynamics

Preservation of the controller's mathematical function does not establish preservation of the closed loop. Consider $x_{t+1}=2x_t+u_t$. The controller $u_t=-2x_t$ drives the state to zero in one step. A one-step actuation delay realizes instead
$$
x_{t+1}=2x_t-2x_{t-1}.
$$
Its characteristic roots are $1\pm i$, of modulus $\sqrt 2>1$. The same numeric law is now part of an unstable system. Timing, memory, quantization, actuator limits, and delivery of observations can be semantic conditions on the choice of controller, not details left entirely to backend code generation. Computability eventually is not implementability before the next action is due.

For a universal trace requirement, one possible assurance chain is
$$
\operatorname{ObsBeh}\bigl(P_{\mathrm{actual}}\parallel\operatorname{compile}(C)\bigr)
\ \subseteq\
\operatorname{Beh}\bigl(P_{\mathrm{model}}\parallel C\bigr)
\ \subseteq\ S.
$$
The second inclusion can come from synthesis. The first needs both an adequacy argument for the supplied model and a realization argument for the actual controller and installation. The trace comparison must retain what the objective observes, such as timestamps and intermediate effects. A quantitative requirement needs a law relating probabilities, expectations, or the relevant error metric; inclusion of supports need not suffice.

Provenance and domain of assumptions matter here. A mathematical certificate and a bound established by calibration have different warrants. Statistical confidence in a bound is different from the probability of violating the requirement in a modeled run. Proof-carrying adapters and small checkers can make the trusted or proved assumptions visible and check a supplied proof; they do not decide arbitrary adapter-correctness claims.

## Architectural consequences and open choices

Several roles recur even when the reasoning algorithms differ:

- **Presentation and elaboration:** recover a model, specification, interaction interface, admissible controller class, and assumptions with their intended semantics. Inference from a declared interface, a missing world fact, and an intentionally open control choice give different residual obligations.
- **Semantic constructions for reasoning:** interpret dynamics and observations, compose interconnections, generate transformers in the relevant doctrine, and use the computations for strategic choice, recursive enforcement, and witness construction that the problem warrants. State what is implemented and what is supplied by the substrate or an external method.
- **Witness checking and realization:** bind the controller and its proof to the particular problem and installation interface; translate it into a target controller and establish the corresponding guarantee. When a problem changes, establish that retained evidence or reasoning still applies or resume from the outstanding obligation.
- **Optional empirical extension:** use admissible observations and interventions to revise an inadequate model, then determine which part of the synthesis problem changed. This is an architectural loop, not a convergence theorem or permission to make arbitrary experiments.

[Henzinger, Jhala, and Majumdar's Counterexample Guided Control](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2002/6190.html) is a reference for reuse of refinement over game models: failures can carry strategy information needed to expose a spurious counterexample, rather than a single bad trace. [Jha and Seshia's theory of oracle-guided inductive synthesis](https://arxiv.org/abs/1505.03953) is a reference for identifying how much power comes from the candidate class, queries, and learner resources rather than the generic search loop.

The interface should distinguish a checked controller under stated assumptions; a conditional controller with named unresolved adequacy or realization premises; a refuted candidate; a refuted abstraction; proven unrealizability in the actual stated class; lack of a supported interpretation or operation; and an unresolved search or adequacy question. An environment counterstrategy can witness impossibility for suitable games. It is not a default negative certificate for strategic settings lacking the needed representation or determinacy. An abstract impossibility cannot be reported as concrete without reflection, and a program that only verifies against the model cannot be reported as validated against the device.

The architectural choice remains open: a common category with substantiated interpretations, a family of theories with checked bridges, or a combination that shares only the constructions that transfer. The issue is how much work each saves without hiding strategic or target-specific work in its interfaces. For example, when adding a new observation regime, the bridge must preserve admissible choices under the information actually delivered and show where observation restriction enters the recursive calculation. When changing the meaning of correctness, even exact wiring commutation leaves the specification and guarantee transport to be checked. Tests involving changes of those premises give different evidence from additional instances of one fixed doctrine.

### Relation to general problem solving

With sufficiently broad substrate and objective support, constructive search embeds into controller synthesis. Given $q$ and a decidable candidate-checking relation $R(q,w)$, construct a plant that accepts a proposed $w$ and reaches the goal iff $R(q,w)$ holds. A controller guaranteeing the goal supplies such a witness. A substrate supporting program execution can likewise encode program-synthesis problems. This is a reduction, not a uniform effectiveness, efficiency, or completeness result.

A move toward scientific or engineering agency comes from giving the system responsibility for missing interpretations: choosing state variables, identifying interventions, designing tests, forming abstractions, and constructing realization mechanisms. It does not follow from identifying a universal property. Even that broader loop presupposes initial observation and action interfaces, available resources, and a basis for accepting evidence. The practical generalization target is extensibility with those obligations preserved. A solver of a fixed diagram is one part of the construction; another is showing that the diagram still represents the available interventions and the intended guarantee.
