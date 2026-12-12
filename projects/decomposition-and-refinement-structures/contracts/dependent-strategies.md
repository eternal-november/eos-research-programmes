# RS · Dependent refinement and composition of strategies

**Proposed v0.1 · All clauses open.** [Acceptance rules](README.md#proposed-acceptance-rules) · [Inventory P11–P12](../INVENTORY.md#p11-dependent-refinements-with-checked-assembly)

## Question

An initial refinement produces evidence and changes what remains to be solved. A second strategy can use only the information available at that point. What must be retained at the boundary so that replacing one initial strategy problem by another preserves the existence of a successful continuation in every allowed context?

The key distinction is between a solution for each hidden record and a single policy that works on every record compatible with what was observed. The target is a representation of the latter that composes under dependent substitution.

## Proposed domain

Use finite instances of unbounded size and depth. Separate three structures.

| Structure | Data and equality |
| --- | --- |
| Checked partial constructions | A fixed goal, an ordered dependent telescope of holes, and an evidence expression checked under those holes. Identify terms by a declared conversion relation stable under substitution. Retain occurrence names up to consistent renaming. |
| Admissible extensions | A move replaces a hole by a checked construction and propagates the resulting substitution to later types, assignments and evidence. Environmental responses can change which residual is reached. |
| Strategies | Deterministic choices based on the visible history, including the strategy’s own past commands, with perfect recall. Success requires valid completion for **all** permitted initial records and environmental responses. |

Begin with finite, well-founded command and response trees with nonempty response sets for each enabled command. A dead end before completion loses. Each successful prefix crosses a public cut exactly once. Whole records at a cut retain the actual substitution, residual obligations, evidence and any shared parameters needed downstream. A boundary declares its observations separately. Commands must be legal uniformly over compatible records. A hidden variable cannot be leaked through an observable goal type, enabled-command display or error message. Specify opaque names or expose the corresponding information.

A segment ends either at its declared exit or in failure. Compose by plugging the second segment into each exit with the actual substitution. The cut signal conveys no extra secret. The next strategy retains prior visible history. Past information influencing future legality or outcomes must be represented at the boundary. Compare segments over the same declared interface. Suffix legality, response laws, available tests and success may depend on the prefix only through the exit record. The policy may remember more. A client that directly inspects a past signal needs that signal in the interface. Establish this sufficiency for the proposed typed model.

## Obligations

### RS1 · Evidence and execution (M)

Give a typed calculus including dependent pairs, finite alternatives, at least two occurrences sharing a parameter, and a nontrivial change of context. Specify the judgments, conversion, maps of contexts and substitution. Prove identities, associativity up to the declared equality, scope preservation and the agreement between accumulated move witnesses and the final evidence. A function between sets of completed solutions does not check a partial term when its source is empty.

Compare the substitution of rules with the decisions of strategies. Identify which changes of context preserve a checked extension, which preserve a policy’s information, and which preserve its guarantee. No claim about automatic generation of tactics follows.

### RS2 · A compositional boundary invariant (M)

At each nonempty input information set $B$ compatible with one initial observation, consider a prefix policy $p$ that reaches the cut on every branch. For each attainable visible history $h$ let $E_h$ be the set of compatible joint exit records. Compare the full history tree with the candidate summary

$$
D_p=\mathord{\downarrow}\{E_h:h\text{ attainable under }p\},
\qquad
S(B)=\min_{\subseteq}\{D_p:p\text{ reaches the cut uniformly}\}.
$$

Here downward closure uses nonempty subsets, and the outer minimum means **all inclusion-minimal families**. Empty $S(B)$ records that no policy guarantees reaching the cut. Work in a common typed record space, using disjoint tags for different residual interfaces. State which tags are observable.

Test the proposed composition rule. Choose one prefix family. For each of its maximal exit sets choose a downstream family valid on the whole set. Take the union of the chosen downstream families, then minimise over the legal choices. Determine whether the result represents the composite, including when two distinguishable histories have the same set of exits. Prove the correct composition and identity laws, with recovery of an executable policy from retained witnesses or a specified reconstruction algorithm. Distinguish the semantics of an open segment from its closed success predicate. The same prefix choice must serve all subsequent outcomes.

A failure of this particular formula permits a corrected representation within the stated domain. A construction retaining the entire history tree, or merely rerunning backward induction on the expanded composite, does not satisfy the representation requirement.

### RS3 · What can an observer distinguish? (M)

First allow terminal clients with a finite menu of commands testing arbitrary subsets of the joint record space. The client chooses before learning whether the test passes. Characterise contextual equivalence and one-sided replacement by the behaviour of a segment for all compatible $B$ and all such clients. Prove both preservation and separation. Construct a distinguishing client from inequivalent summaries. Then prove stability under prefix, suffix and typed substitution, or exhibit the extra boundary data that make the revised invariant stable.

Compare with [dependent proof refinement](https://arxiv.org/abs/1703.05215), [interaction structures](https://arxiv.org/abs/0905.4063), [observation-based games](https://lmcs.episciences.org/1094) and [qualitative shadow semantics](https://cgi.cse.unsw.edu.au/~carrollm/probs/Papers/Morgan-07.pdf). The unrestricted subset test and a winning-set algorithm are baselines. The next clause is essential.

### RS4 · Restricted observations and evidence (B)

Fix a fragment whose hidden joint record is a vector over $\mathbb F_2$. The initial readout is linear. Updates are total affine maps sending each public fibre into a single next public fibre. The menu of commands depends only on visible history. For each chosen command the enabled responses and their visibility labels are also fixed by that history. Responses are universally quantified. Terminal commands test finite systems of affine equations. State how these operations are realised as checked refinements, and exactly which contexts can be expressed.

Determine the coarsest equivalence preserving success in these contexts. Test replacing each information set by its affine hull within its public fibre, then forming the antichains of RS2. Give a constructive separation procedure in the allowed language. Extend the test to clients allowed **one** additional adaptive observation of a linear functional at a time of their choosing. Account explicitly for whether the observation has already been spent at a cut.

If the proposed quotient fails, classify the failure and obtain an exact compositional invariant for the fixed-readout fragment. For the additional observation, either give a corrected invariant or prove a lower bound on the information any adequate compositional representation must retain, with a matching family of separating clients. A definition by quantification over all contexts alone cannot pass.

### RS5 · Evidence and controls (G)

Compare the invariant with exhaustive policy enumeration on all explicitly enumerated small games in a published finite test domain. Include two hidden bits, at least two dependent choices and both bracketings of three successive segments. Exchange the order of cuts only under an explicit independence hypothesis. Verify the following distinctions independently.

- A hidden bit must be guessed. Revealing it and hiding it permit the same set of physical exits but different uniform strategies.
- Two bits are constrained to be equal or unequal. Their separate marginals coincide. A joint equality test separates the two cases.
- The two sets $\{00,01,10\}$ and $\mathbb F_2^2$ have the same affine hull. Observe the first coordinate and choose between the tests “first coordinate zero” and “second coordinate zero”. Check which set permits guaranteed success.
- In the [dependent pair example](../INVENTORY.md#dependent-continuation), distinguish a well-typed choice from a completable one. Report the difference between pruning alternatives and improving guaranteed success.

**Dependencies.** RS1 fixes the operational meaning of RS2. RS3 tests the representation against all clients before RS4 restricts the language. RS5 must include an example where an earlier evidence choice changes the actual future obligation. Infinite play, probabilistic policies, rollback implementations and the cost of discovering a strategy are separate extensions.
