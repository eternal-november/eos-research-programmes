# Decomposition and refinement structures

Which structures describe a whole in terms of its parts? Which ones also explain how a presentation can be refined, transported or compared with another? The project studies the structures themselves, their morphisms, and the hypotheses under which one presentation can be recovered from another.

**Start with the [inventory of decomposition and refinement structures](INVENTORY.md).** It sets out twelve [project candidates](INVENTORY.md#project-candidates), a wider inventory of mathematical structures grouped by question, [comparison tests](INVENTORY.md#comparison-tests) and [first investigations](INVENTORY.md#first-investigations). Each candidate specifies data to retain, a comparison to construct and a way to test its limits.

Two starting problems illustrate the scope. Can a category of refinement arrows be recovered from a [decomposition category](INVENTORY.md#p3-decomposition-categories-and-indexed-decomposition-categories)? When does interface transport support a [double fibration](INVENTORY.md#p7-decomposition-double-fibrations), and what additional compositions and cubes would a [decomposition intercategory](INVENTORY.md#p8-decomposition-intercategories) require?

**Status.** [Transport between decomposition theories](contracts/transport-between-theories.md) is the sole adopted research contract. The first investigation is under way; all obligations remain open. The five [alternative drafts](contracts/README.md) remain independent and unadopted. The [working note](active-refinements.md) supplies elementary set-level arguments.

## What can a refinement remember?

Take a witness $d:(p_1,\ldots,p_m)\Rightarrow w$ for a whole $w$ with ordered, compatible parts. In a calculus with identities and substitution, choose a decomposition $b_i$ of each occurrence $p_i$, using the identity at untouched occurrences. This gives a refinement

$$
d \xrightarrow{(b_1,\ldots,b_m)} d[b_1,\ldots,b_m].
$$

The tuple records the replacement at each occurrence. The evaluated target may forget which occurrence changed. Even the tuple can forget the order in which independent changes were made. In this convention every decomposition of $w$ is accessible from the trivial presentation $1_w$. Other comparisons, such as narrowing a parameter interval without changing any part, need their own interpretation.

[Decomposition equipment](../decomposition-equipment/) supplies one family of examples. Its [planar and evaluated refinements](../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/Results_Workstream_B.txt) show why the choice of presentation matters. In the raw planar trees the two endpoints determine the grafting forest. After imposing associativity, expanding the first or the second copy of a repeated input can give distinct arrows with the same endpoints. The [marked virtual equipment](../decomposition-equipment/equipment/double-category-core/source/theorem.md) also distinguishes admissible witnesses from all available multicells.

## Which structures support the same decompositions?

[Organizing theories of decomposition](organizing-decomposition-theories.md) asks when a question can be transferred between theories. Active refinements retain a lifting test even when they forget which pieces meet.

**Substitution and cuts.** Substitution flattens nested witnesses. For a prescribed cut, can the intermediate part and both witnesses be recovered from the flat one? In the discrete case, test whether the map

$$
\coprod_u W(a,b;u)\times W(u,c;w) \longrightarrow W(a,b,c;w)
$$

is bijective, where $W$ denotes witness sets and $u$ ranges over all compatible intermediate parts. In the free one-colour nonsymmetric multicategory on one ternary operation, the generator admits no such cut. Conversely, if two binary composites through different intermediate types are equated while the types remain distinct, the cut map loses injectivity. Any proposed simplicial model still has to handle the other cuts, degeneracies and coherence.

A [decomposition space](https://arxiv.org/abs/1512.07573) is a simplicial space taking active–inert pushouts to homotopy pullbacks. This is the [2-Segal condition](https://arxiv.org/abs/1905.09580). [Walde, §4.4](https://arxiv.org/abs/1709.09935) relates 2-Segal spaces to **invertible** nonsymmetric ∞-operads. For 2-Segal sets, compare the presentations by [unary operadic categories satisfying the blow-up axiom](https://arxiv.org/abs/2312.00756) (Theorem 7.1) and [augmented stable double categories](https://arxiv.org/abs/1609.02853) (Theorem 6.1). Which marks on witnesses and which changes of interface survive these comparisons?

**Decomposition categories and categories of refinements.** In [Gálvez-Carrillo, Kock and Tonks, §9.8](https://arxiv.org/abs/1708.02570), a decomposition category is a simplicial object in categories, allowing pseudofunctoriality, with the analogous homotopy pullback condition. Morphisms inside a degree keep the number of slots fixed. Refining an occurrence can change that number. How should such refinements interact with the morphisms inside each degree? Passing to the core in each degree forgets the noninvertible morphisms that this question concerns.

**Indexing and transport.** Decomposition spaces can already encode types. In the nerve of a category, the two faces of an arrow give its source and target in degree zero. The further question is how a change of interface acts on a witness. A candidate indexed decomposition space assigns a decomposition space $X_b$ to each context $b$ and a simplicial map $X_b\to X_{b'}$ to each $b'\to b$, coherently. For both indexed decomposition spaces and indexed decomposition categories, how should an internal interface shared by two pieces vary? In spaces, requiring transition maps to be cartesian on active maps (CULF) adds a lifting condition up to contractible choice. Which applications need it, and which would it exclude?

The [transport and interchange inventory](INVENTORY.md#transport-and-interchange) compares these requirements with those of fibred multicategories, virtual and ordinary equipments, double fibrations, duoidal categories and intercategories. The [middle-interface test](INVENTORY.md#middle-interface) shows why the existence of endpoint restrictions leaves two further preservation laws to check.

## Which refinements can be chosen and composed?

**Dependent refinement.** For a dependent pair goal $\Sigma_{a:A} B(a)$, a choice of $a$ determines the next obligation $B(a)$. Following [Sterling and Harper](https://arxiv.org/abs/1703.05215), start with dependent subgoals and an evidence term that checks under those assumptions. Ask when changing context commutes with refining a hole, including the effect on all later obligations. A function on completed solutions alone can exist vacuously when the subgoals are unsolvable.

**Strategies and search.** Distinguish a policy for choosing extensions from a procedure that searches for such a policy. A policy that chooses a response after seeing an input may have no counterpart that can commit before seeing it. What observations may the policy use? How does its continuation depend on the actual refinement? Under which hypotheses does composing successful local policies preserve completion?

For operational search, test a failed choice of $a$ followed by a new one. The second attempt must solve the new dependent goal without inheriting assignments from the failed branch. Then compare a search that waits forever on its first branch with one that interleaves terminating steps from both branches. Sound extensions alone give no guarantee of progress.

**Observation and identification.** In a noiseless real scalar cascade $z=au$, $y=bz$ with hidden $z$, replacing gains $(a,b)$ by $(ca,b/c)$ for $c\ne 0$ preserves every external input–output pair. Which refinements expose structure, which restrict possible behavior, and which become justified by a new measurement? A calibrated intermediate reading at nonzero input distinguishes different first gains. This gives a separate test for any proposed order of refinement.

## Where to start

The working note gives three written arguments for simplicial sets. [Block assembly](active-refinements.md#when-do-local-decompositions-assemble) recovers occurrence tuples from the decomposition-space axiom. [Lifting refinement arrows](active-refinements.md#when-do-refinements-lift-uniquely) interprets CULF as a discrete opfibration. [Choosing a split](active-refinements.md#can-the-chooser-see-enough-to-succeed) shows why unique lifting can coexist with insufficient information for a successful choice.

**First categorical test.** For a strict simplicial object $X$ in categories, try an active map $\alpha:[m]\to[n]$ together with an arrow $x\to X(\alpha)y$ in $X_m$, where $y$ is in $X_n$. Compare allowing all such arrows with requiring isomorphisms. Can each comparison be recovered from its restrictions to the individual occurrences? Test both choices on a noninvertible change of interface before proposing a general notion of refinement.

The [witnessed decomposition contract](../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/research/CompletionContract.md) (§§2, 5, 9) illustrates how to scope such a question once the models, preservation claims and counterexamples are settled.

## Exact cuts and nested recovery

The [December 13–14 written archive](research/dec13-14/README.md) contains the full-chart single-cut criteria and the direct-versus-staged results, with scoped written reviews and their assumptions.
