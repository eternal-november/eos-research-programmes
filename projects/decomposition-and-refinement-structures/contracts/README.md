# Proposed research contracts

[Project](../README.md) · [Inventory](../INVENTORY.md) · [Discrete starting point](../active-refinements.md)

**Discussion drafts v0.1. No contract has been adopted.** Each proposal can stand alone. The five are alternatives for setting the scope of a first investigation. They do not constitute a single conjunctive programme. All obligations are open. The examples specify tests and starting observations, not acceptance decisions.

| Draft | Question to settle | Minimum mathematical return |
| --- | --- | --- |
| [DC · Directed refinements of decomposition categories](directed-refinements.md) | When do changes to individual pieces extend to a whole? | An all-arity comparison and a structural classification of existence, universal extension and recovery of all extensions in a typed model. |
| [DF · Double fibrations of decompositions](double-fibrations.md) | What must the base remember about an internal interface? | A recognition theorem for lifts over paths, a classification of allowable regroupings and an exact account of what flattening loses. |
| [IC · Decomposition intercategories](intercategories.md) | Which pastings preserve every witness when two compositions exchange order? | An intrinsic criterion for interchange, a maximality or obstruction theorem for a class closed under pasting, and an actual three-direction model. |
| [MV · Marked decompositions and changes of vocabulary](marked-vocabularies.md) | Which decompositions advertised by a translated vocabulary really lift? | An all-degree decision procedure, a sharp complexity analysis and a base-change theorem for generated marks. |
| [RS · Dependent refinements and strategies](dependent-strategies.md) | What information at a cut permits one successful continuation for all compatible histories? | A compositional representation with policy recovery and a contextual equivalence theorem for a specified observation language. |

**Programme-level question.** [When does a comparison between decomposition theories support further work?](transport-between-theories.md) asks which assemblies, witnesses and subsequent changes can be recovered from different partial descriptions. This separate proposal draws tests from the five alternatives without combining their obligations.

## Selecting a first contract

**DC** is the most direct continuation of the [working note](../active-refinements.md). It treats a category of refinements as a construction to be justified. Its first decision is whether the desired comparison concerns *one universal extension* or *all extensions*. A universal extension can coexist with other, observationally distinct outcomes.

**DF** is the alternative if the main concern is the boundary between an indexed family and a double fibration. **IC** has a different input. It starts with two operations that already compose separately and studies how their pastings interact. Neither contract takes success on the other as evidence of its own axioms.

**MV** offers a finite algorithmic question whose answer must hold at unbounded arity. **RS** gives refinement an independent research target even where no exact cut structure is available. A combined study would need an explicit translation of witnesses and admissible maps. For example, DC followed by RS would have to say what information about a chosen extension a continuation may observe.

## Proposed acceptance rules

These rules apply separately to any draft selected. The [witnessed decomposition contract, §§2–3](../../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/research/CompletionContract.md) is a precedent for distinguishing the mathematical question, acceptance threshold and evidence.

| Class | What discharges an obligation |
| --- | --- |
| **M · Required** | Deliver the specified construction, proof or classification over the stated domain. Where the question is to decide a property, prove the decision correct on both answers. If a required positive conclusion fails, report the obstruction and reopen that clause. |
| **B · Theorem or obstruction** | Prove the requested positive result or meet the specific negative branch in the draft. A failing example alone cannot close a classification problem. |
| **G · Evidence and integration** | Supply the listed tests, a comparison with prior work and an independent review of the assembled result. This cannot discharge a missing theorem. |

A draft would be complete only when every M, B and G clause has a recorded disposition meeting its rule. Record positive and obstruction outcomes separately. Clause order indicates mathematical dependencies where stated. Work on controls can start independently.

**Evidence.** Each theorem needs a written argument with quantifiers, comparison maps and all boundary cases. A negative witness must satisfy the source axioms and fail the named target law. For each finite check retain inputs, bounds, checker, invocation, actual output and an independent oracle or hand calculation. State the difference between a bounded search and a proof for every finite instance. If formal proofs are supplied, identify the exact statements, environment and replay status. No proof assistant or estimated effort is prescribed at this stage.

**Review.** For each clause link the statement, proof, examples and checks from one result index. Have a reviewer who did not write the argument reconstruct the main comparison, challenge a missing hypothesis and check the closest prior theorem. Distinguish a known specialisation, a new proof, a new conclusion and an unresolved comparison. If the proposed contribution reduces entirely to a cited result, record that outcome and reconsider the research target. Do not count a change of notation as a contribution.

**Changes of scope.** Keep a proposed amendment alongside the original clause if the input class, map direction, equality of evidence, requested conclusion or allowed negative outcome changes. A successful narrower result retains its actual scope. No adoption, execution schedule or certification follows from these drafts.
