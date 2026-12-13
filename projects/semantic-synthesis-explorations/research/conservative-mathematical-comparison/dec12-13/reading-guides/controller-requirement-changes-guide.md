# What to reopen when a controller requirement changes

**The old controller can still pass when the old linear method can no longer represent all passing controllers.** A new requirement can also force a choice to reopen while the method remains valid. Track the controller choices, their numerical representation and the proofs separately. These two tests of that design use different world models.

# Same controller and a different method

On finite histories, give indistinguishable decisions the same row of action probabilities. Assume independent private draws and no repeated row on a history. Each possible violation of a sure clause forbids one combination of acts. The maximal sets of acts meeting every row and avoiding those combinations give the alternative safe menus.

On each menu, an answer computed intact without outside inputs needs every choice that can change it. For an additive answer, link pairs whose joint effect survives subtraction of their separate effects. The connected groups give the finest additive split. A bound on their sum can still require a joint decision.

**Worked amendment.** Two independent bits must agree surely. This leaves two alternatives, both zero or both one. A separate early act changes how often a later decision is reached, without being revealed there. One alternative counts every late success. The other retains each success with probability one half after the act that doubles arrivals, cancelling the early act’s effect on the total.

First require a mark on at least a third of arrivals. Sequence form weights each act by the probability of the decision maker’s own preceding choices. It covers both alternatives. Now also require a mark on at least a sixth of *all trials*. Keep sequence form where successes are discounted. Switch to occupancy, which weights by actual arrival probability, where all count.

An equal chance of either act at the early and late decisions still passes. Yet neither method alone now covers every passing controller, even with countably many linear programs. Assigning one method to each alternative now covers every later pair of disclosed thresholds.

# Same method and a choice that must reopen

On a fully observed finite event tree, deterministic plans and proof tags for polyhedral hard clauses give separate polyhedra of real actions. Retain every possible child and enforce shared choices. This uses affine dynamics, convex quadratic costs with positive action pivots and hidden mixtures of finitely many strictly positive probability rows that may vary independently by history.

**To find the winners**, a nominal law per feasible plan gives a lower bound by quadratic programming. Check the minimizing actions of the provisional ties against the worst law at those actions. One pass certifies the smallest lower bound as the true minimum. All passes then give exactly the winners and their actions. With no pass, reopen the lower proofs. Discarding those plans can lose true winners.

**To fix choices before new bounds arrive**, compare the original and restricted optima for mixtures of priorities, taking the worst law for each priority before averaging. On one compact convex branch with a nonempty restriction the largest rise gives the exact common relaxation needed to meet all bounds in the worst bundle. Even with two losses, freezing one scalar can preserve every feasible bundle of *r* bounds yet fail on *r* + 1, where *r* is the remaining dimension. Open choices can change once per disclosed bundle, not separately for each bound. Convex quadratic constraints still suffice.

# What to retain

In the private table model, when the answer must include every controller, restore even the unvisited entries. Those can supply alternative proofs that a forbidden history is blocked. A canonical blocker per history proves safety but can lose those options. A verifier’s view adds no observation to the controller.

An old proof still proves its old claim under unchanged premises. Tightening constraints preserves a lower bound on the same minimization objective. An old optimizer that passes restores equality. Its failure leaves other ties open. A proof under changed dynamics or information rights needs revalidation.

**Open in these studies.** On whole safe menus with one conditioning event and a fixed finite catalogue of admissible records, suppose each weighted comparison at every threshold admits a countable cover by linear programs. Then one record per menu suffices for every finite bundle, using finitely many cases per bundle. Does that implication survive for weighted sums of two conditional scores with distinct positive denominators depending on overlapping choices? Clearing both denominators can use the same row twice.

# Reading order and corrections

[1. Interpreted clauses](../named-synthesis-methods/which-parts-of-a-specification-can-a-controller-method-discharge-together.tex) and [review](../named-synthesis-methods/independent-review-of-specification-clauses-and-method-portfolios.tex). Lemma 1, Theorems 4–5 and Proposition 7 derive the menus, event vocabularies, groups and proof alternatives.

[2. Sequence form and occupancy](../named-synthesis-methods/sequence-form-and-occupancy-measures-on-the-same-controller-sketch.tex) and [review](../named-synthesis-methods/independent-review-of-sequence-form-and-occupancy-on-the-same-sketch.tex). Theorems 2, 5 and 8. Across worlds, a grouping alone need not determine the preceding acts.

[3. Thresholds](../named-synthesis-methods/what-a-threshold-lets-the-synthesis-method-forget.tex) and [review](../named-synthesis-methods/independent-review-of-the-threshold-study-and-the-finite-mixed-record-criterion.tex). Theorems 2 and 8. Changing a conditional threshold need not shift the margin by a constant.

[4. Finite plans and continuous comparisons](../named-synthesis-methods/when-proving-a-finite-controller-choice-needs-infinitely-many-continuous-comparisons.tex) and [review](../named-synthesis-methods/independent-review-fixed-laws-for-continuous-controller-comparisons.tex). Lemmas 1–2, Theorem 3 and Proposition 8. Use the corrected tie test above.

[5. Stronger demands](../retention-and-proof/which-controller-choices-can-stay-fixed-before-the-requirements-are-known.tex) and [review](../retention-and-proof/independent-review-of-controller-choices-before-disclosure.tex). Theorems 1, 4, 5, 8–9 and Corollary 6. For the standalone score test with all later choices, establish the balance equations first.

# Mathematical checks

The worked amendment and the corrected rule for provisional ties were independently reconstructed from the linked texts. This checks those applications, not every additional result in the reviews.
