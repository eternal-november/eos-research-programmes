# When does a fragment boundary justify replacement?

Status: background research note. OC-SUB-1 below is a written finite serial substitution argument, not a general congruence theorem for the prototype or contract acceptance. The associated check exercises finite witnesses. No runtime, solver, or provider interface is changed here.

## The problem exposed by checked reuse

A fragment can match a declared exit view and still fail in a surrounding context that observes omitted state, shares a decision with it, or depends on an intermediate effect. Conversely, retaining every internal detail can be unnecessarily expensive. The question is which contexts the exported boundary actually supports.

The [research contract](../contracts/Semantic_Synthesis_Research_Contract_v0_4.tex) already requires information, authority, realization and revision to remain explicit. The [evidence-query note](interface-directed-evidence-queries.md) separates operational, semantic and effective evidence interfaces. Its continuation-relative adequacy question is the right starting point; a new universal component tuple is not needed.

The [shared-policy result](../research/Shared_Policy_Boundaries.tex) already supplies a substantial restricted answer: joint kernel hulls at fixed exported bindings preserve its single expected-score tests, with a product condition on private fillings. Whole-kernel summaries, joint report/successor information and persistent parameters matter. Equality of separate marginals, equality of an optimal standalone score, and equality of a chosen policy's behavior are different claims.

An open-component account makes the consumer explicit: a boundary, admissible enclosing contexts, an interpretation of plugging, and the observations or guarantees replacement must preserve. This is a useful comparison with [the broader open-component problem](https://github.com/eternal-november/eos-garden/blob/main/theories-and-designs/open-component-semantics/problem-statement.md), not a reduction of all component semantics to controller synthesis.

## OC-SUB-1: finite serial substitution through a sufficient boundary

Fix finite entries X, concrete exits Y, exposed semantic boundaries B, and final outcomes Z. Two fragments C and D have total stochastic kernels K_C,K_D from X to Y. Noncompletion and relevant intermediate violations must either be ruled out or represented as outcomes/monitor state; a kernel obtained by dropping failed executions does not qualify.

Let b:Y -> B be a boundary map. It may retain proof-relevant hidden state; retaining it in the semantics does not make it a runtime observation. Assume

\[
\forall x\in X,\ \beta\in B:\quad
\sum_{y:b(y)=\beta}K_D(x,y)
=
\sum_{y:b(y)=\beta}K_C(x,y).
\tag{1}
\]

An admitted serial context has a prefix distribution lambda on X and a continuation kernel L from B to Z. This factorization is a substantive restriction: conditional on b(y), the continuation cannot depend on the discarded exit detail or an unrecorded shared variable. It also must be implementable through its actual observations, timing, authority and resource constraints. Require both fragments to meet the same entry and calling protocol; equality of probabilities does not establish those typing and availability conditions.

Then the closed output laws agree:

\[
\begin{aligned}
\Pr_D(z)
&=\sum_x\lambda(x)\sum_y K_D(x,y)L(b(y),z)\\
&=\sum_x\lambda(x)\sum_{\beta}
       (b_*K_D)(x,\beta)L(\beta,z)
 =\Pr_C(z).
\end{aligned}
\]

The middle equality groups a finite sum; (1) supplies the last equality. Every terminal test or expected score on Z therefore agrees. For a continuation consisting of a bounded adaptive policy, the same argument applies to its induced L if the boundary contains all the state on which that law depends and the policy is legal at each observation. This is not permission to choose actions using hidden B-coordinates.

A support version uses nonempty finite outcome relations. If b[R_D(x)] is included in b[R_C(x)] for every entry, and both use the same B-indexed continuation relation, every final D-outcome is a C-outcome: unpack the intermediate boundary witness. Universal terminal requirements satisfied by C transfer to D. Totality/completion remains a separate premise. Equality of expected scores does not follow from support inclusion.

These arguments are standard finite composition laws, not novelty claims. Their contribution here is to expose the exact assumption missing between a checked exit view and a replacement license. They do not cover concurrent interference, feedback through the cut, wall-clock observations or live state migration.

### Shared choices require witness transport

Index the kernels by exported bindings s and private policy fillings u. Equation (1) for a single pair of chosen fragments preserves that pair, not the entire synthesis problem. To transport existence of a controller, each source filling to be reused needs a target filling satisfying (1), respecting the same externally shared s and all target implementation constraints. A reverse transport is needed to claim equivalence of synthesis problems.

For several holes, separate transports must select a jointly compatible tuple. They cannot choose different values for a shared decision, invent a stored random seed, enlarge the target's instruction budget, or give a component another component's observations. This is why the shared-policy note's compatibility assumptions cannot be replaced by a product of locally successful choices. Its convex-hull result concerns optimized single linear scores; it is not an automatic witness-by-witness implementation transport.

## OC-RETURN-1: derive a cut at the first actual return

OC-SUB-1 assumes that the fragment's boundary is a sufficient, well-defined return. A target's command, completion report, and next authority to choose a command need not occur at the same event. The following written result gives a sufficient local check for deriving a serial return and a separate obstruction to implementing its routing. It does not add a source construct or a runtime verifier.

### Local qualification before a continuation is chosen

Fix a declared caller, an original entry issue, a body that is autonomous with respect to that caller (it may contain fixed lower code), and the original grant that resumes the authored continuation. Let \(J\) be an open entry condition: an invariant of the admitted calling prefixes or a checked local rely, not the winning region of a synthesized caller. For positive use the actual prefix population must imply \(J\); the converse need not hold. The construction is parameterized by the unchosen entry argument and an incoming specification residual \(q\).

The required supplier is the original linked primitive law on the open call frame under \(J\). It must validate each enabled span/event, its owner and dispatch, queued effects and actual observation updates, and all competing events including ties. It may be derived without a closed caller if a local footprint check proves that omitted components cannot change the relevant state, race, observations, grants, or monitored span, or if an independently checked **joint** rely accounts for those effects. Enabling a target issue is not evidence that the plant will accept it. The law must include original refusals and any unmodeled waiting must remain an open progress premise. In the positive bounded lane, a checked rank bounds the number of non-stopping interior events; a separate span/event premise excludes indefinite waiting before a promised event. This rank implies neither a wall-clock bound nor time divergence across repeated calls.

**Theorem.** Suppose this local law is exact on the declared open frame and progress domain, the authored specification has a qualified residual update on original spans/events, and continuation tests factor through the retained joint marks. Then the following fold derives the exact first-stop relation on that domain before the entry argument or continuation is chosen. It preserves original first-stop mass in the finite stochastic case with a specified conditional law, separately for each fixed admitted law. A caller using a sound outer support or a qualified one-sided bound gets only the corresponding positive guarantee.

1. Take each original permitted first issue or its original refusal. At each consumed primitive, progress \(q\) through the actual intervening span and then the actual ordered event. A true deadline or interior safety violation stays marked, even when the same event also gives a grant. A return is neither a reset nor a terminal check: inherited and newly opened duties are carried as \(q'\).
2. Stop at the first matching actual caller grant, before taking the caller's next command. An intervening required caller grant that does not match the declared resumption is an obstruction to sealing, not an autonomous interior step. Record other original classified stops, including refused or stuck behavior. An unresolved event or delivery interpretation is not an original counterexample.
3. At a continuing step, recurse below the interior rank, joining on the original intermediate state. Retain the joint marks needed by the continuation and verifier: pending duties and authority, actual deliveries and memory updates, and elapsed time or service where used. These semantic coordinates do not become runtime observations.

**Proof.** At the first classified stop the primitive step and residual update give exactly its marked outcome. At a continuing step, the complete local law supplies every original successor after the same issued action, and the induction hypothesis supplies exactly the paths from each such successor to its first stop. Concatenation uses that very successor, not separate witnesses for span, reset, and delivery. The rank and progress premises make this an exhaustive stopped-path decomposition. For finite conditional stochastic rows the path weights multiply and disjoint paths with the same retained marks sum, all under the same original law; deleting and renormalizing losing paths would change that law. Unweighted environment choices remain choices. This proves the factorization on the stated readouts, not on arbitrary facts about the omitted state.

At a reached resume slot, one installed next decision must work for **all** outcomes with the same actual view and retained target memory, including across separate invocations when the executable binds them to the same row. The fold supplies these obligations, not permission to choose separately on hidden states or on the verifier's \(q'\). Decode a chosen continuation at the original grant and check the original primitive assembly. A failed obligation on \(J\) alone can refute the proposed qualification but need not be reachable from the original root. A genuine original counter-witness also needs an admitted prefix. Failure to verify the fold or select a policy is not a native impossibility result.

### Witnessed obstruction to routing at the cut

Fix the host or actor required to choose an exclusive route at an actual decision opportunity. Two originally admitted prefixes aligned at such opportunities, with the same actual input to that router and different mandatory routes, rule out every deterministic router using only that input. “Continue” is a competing route only if an immediate choice is actually required; if both paths may legally wait, a hidden phase difference alone is not an obstruction. An authoritative host token may settle routing for the host without becoming an observation of the resumed actor.

The converse for an unrestricted function of that input is immediate: if the mandatory route is constant on each input class, choose that route there. A particular finite-memory or encodable target still needs a realization of this function. A finite exact check can use the synchronized pair graph with independent silent transitions and equal observed transitions, retaining both original predecessor paths. Compare only genuine aligned opportunities under admitted assignments. The project's [terminal observability check](../prototype/open-assembly.mjs#L250-L301) is the existing terminal/nonterminal instance for the joint driver trace; it is not a general actor-local or temporal-lifecycle checker. This pair construction is standard; the specific obligation here is to bind the route and residual transfer to independently checked original source events. The obstruction concerns this lifecycle on this target, not all authored policies or all cuts.

### Effective scope and current gap

Bounded rational-affine steps with a finite case/rank presentation can compute the support fold by relation composition and elimination, provided the relevant original timing, monitor and report conditions remain rational-linear. When both duration and velocity depend affinely on the same issued argument, their product can yield a strictly quadratic endpoint on a nondegenerate argument interval with the entering coordinate fixed. Every convex polyhedron contained in that sliced graph has at most one point, so an exact description of the graph by a finite rational-polyhedral union is impossible. Intersecting a purported general affine return relation with that slice would preserve finite polyhedral representability, so the obstruction applies to the general relation as well. The existing [rational held solver](../prototype/rational-held-argument/synthesis.mjs) can answer particular nonlinear threshold questions without exporting that general return law.

The [derived timed interface](../prototype/derived-timed-interfaces/residual.mjs#L60-L107) already qualifies actual addressed grants and retains intervening client choices. It must not be silently sealed. The [recurrent first-callback fold](../prototype/stochastic-recurring-maintenance/synthesis.mjs#L10-L35) and [source monitor update](../prototype/temporal-recurrent-maintenance/relative.mjs#L10-L36) already carry applicable marks inside a specific implementation. They do not supply a shared source operation accepting a declared call and incoming residual before a continuation is chosen. The result above specifies the missing check, not an implemented adapter. Compare direct original primitive replay and [standard first-termination temporal abstraction](https://people.cs.umass.edu/~barto/courses/cs687/Sutton-Precup-Singh-AIJ99.pdf) once the stop law has been supplied. No native execution, formal proof-assistant check, or measured reuse is claimed.

## A separating example: an omitted correlation

Let a hidden persistent bit h be fair. One fragment emits r=h; another emits r=1-h. Each emits a fair bit, so the marginal report laws agree. A continuation sees r and chooses a=r, while the enclosing score tests a=h. The first succeeds with probability one and the second with probability zero.

This does not contradict OC-SUB-1. The return view containing only r is insufficient: the context's score still depends on h. Carrying the joint boundary (h,r), with h hidden from the policy, exposes the difference. The same issue arises when a later supplier report reveals a persistent parameter. The [report-qualified moments note](../research/report-qualified-moments/Report_Qualified_Moments.tex) studies that problem more deeply; no independent copy of its theory is proposed here.

The [checker](check-open-component-boundary.mjs) verifies this witness, exact serial substitution over small rational kernels and continuations, support substitution, and a shared-binding incompatibility. Run:

    node projects/semantic-synthesis-explorations/background/check-open-component-boundary.mjs

This is an isolated algebraic diagnostic, not a run of the prototype's integration suite or evidence of physical adequacy.

## What the existing implementation establishes

Source inspection uses project revision 4d876a532053d95aca2dcf05d4bf5298f83e4d00, including merged [PR #1504](https://github.com/eternal-november/eos-research-programmes/pull/1504). These are scoped implementation readings, not a claim that the current system stops at this revision.

- [Fragment transport](../prototype/fragment-transport.mjs) compares projected per-entry support or exact weighted laws and chooses one native image across the entry correspondence. Its projected fields and report histories supply a candidate b. OC-SUB-1 additionally requires a caller whose semantics factors through that boundary, compatible initial dependence, and a total/completed invocation. The checker alone does not quantify over every surrounding context.
- [Retained prefixes](../prototype/retained-prefix.mjs) are cuts in delivered histories. A row used before and after the cut prevents that allocation split. The constraint compiler jointly synthesizes continuations and the original-model checker checks the new whole image. This is fresh compilation, not a live-update theorem or proof that the old world behavior survives.
- [Command-law slices](../prototype/command-law-slices.mjs) reuse raw outcomes at matching complete inputs under matching closed-data command scopes. Revised delivery and authored requirements are still checked. This is conservative equality-based reuse, not an established maximal semantic dependency slice.
- The newer [sampled-flow and stochastic-authority profiles](../prototype/README.md) make timing and choice ownership additional consumers. The serial untimed lemma cannot erase those obligations merely because it shares a kernel notation.

Retaining the prefix fixes native instructions and restricts the admitted pre-cut report histories; it need not preserve all old possible histories. A changed world can reduce support. Conversely, a new pre-cut report can defeat the retained-prefix claim while unrestricted synthesis succeeds. Such a failure concerns this reuse constraint, not global unrealizability.

Three identities must remain distinct: the authored instruction, its world interpretation, and the evidence supporting a guarantee. A fixed instruction can acquire a different meaning after revision. A changed representation can sometimes preserve meaning. Recomputing a certificate can preserve an old guarantee without preserving the old derivation.

## Environmental revision as a proof obligation

A component's operation, the environment interpreting it and the warrant for using that interpretation are distinct. An environment can expose decomposable premises about isolation, authority, observations and interference from which properties are derived. It need not assert opaque labels such as “safe” or “reversible.”

This does not force non-monotonic logic. Replacing an open-transaction premise by a committed-transaction premise changes the context; a monotone proof remains valid under its original assumptions. Defeasible inference is a separate choice when conclusions use defaults or absence of defeating evidence. Multiple alternative supports must survive the loss of one proof. A proof-dependency graph tracks what needs rechecking; it does not prove that the environment satisfies its premises.

A revalidation interface may return preserved evidence, an adapted realization with new evidence, a counterexample, unsupported premises, or an unresolved search. These outcomes should not be conflated. A general fibration of valid components would need actual transport along its base arrows; an arbitrary revoking edit should not be silently declared such an arrow.

CORDIS illustrates recovery and lifecycle management under specific inverse/independence obligations. It neither supplies this general revision interface nor establishes safe replacement of the synthesis project's controllers. Its [paper, §5.1.1](https://arxiv.org/pdf/2608.25512v1) explicitly leaves inverse and coeffect-independence witnesses to implementers rather than checking them at runtime. The relevant lesson is to expose the environmental law and its evidence, not to make undo a universal requirement.

## A discriminating next step

Use the existing fragment-transport path and one existing finite fixture. Declare the actual continuation family and derive the smallest *justified* boundary available from the supplied semantics; do not presume a computable canonical minimum. Compare:

1. A caller restricted to the declared return view, where OC-SUB-1 should apply.
2. A caller retaining a shared hidden parameter or policy binding, where a marginal view should be rejected.
3. A representation change preserving the relevant joint law, where semantic reuse may exceed literal cache equality.
4. A change in report timing, authority, pending effects or target memory, where the old transport must be re-established or refused.

Keep full original-job rechecking as the baseline and safety backstop. Measure the cost of proving the boundary law and retaining witnesses as well as any saved analysis. If boundary proofs cost more or cover less than direct rechecking, retain that result. No efficiency benefit, general contract discharge, or automatic live migration follows from the proposed interface.

The remaining research obligation is a reusable contextual theorem tied to the implemented boundary language and legal caller class. Categorical packaging is useful if it makes that transport compositional; merely naming a category of components would not discharge it.
