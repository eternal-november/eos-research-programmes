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
