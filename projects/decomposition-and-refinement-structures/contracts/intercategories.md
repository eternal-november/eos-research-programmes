# IC · Decomposition intercategories and exact interchange

**Proposed v0.1 · All clauses open.** [Acceptance rules](README.md#proposed-acceptance-rules) · [Inventory P8–P9](../INVENTORY.md#p8-decomposition-intercategories)

## Question

A diagram can be assembled by matching shared values first and gluing boundaries second, or in the reverse order. When are the resulting witnesses in bijection? Which restrictions on the allowed boundaries make that bijection stable under both ways of composing diagrams?

The intended contribution is a classification of **families closed under pasting**. A single exact square, a counterexample to invertibility, or the construction of the ambient intercategory is insufficient.

## Fixed structure and conventions

Work in the finite-set instance of [Grandis and Paré, §6.4](https://arxiv.org/abs/1412.0212). Objects are finite sets. Transversal arrows are functions, horizontal arrows are spans and vertical arrows are cospans. The two weak compositions use pullbacks and pushouts respectively. A basic cell is a span of cospans $L\leftarrow M\to R$, with legs maps of cospans. Keep the actual diagram maps as cubes, including noninvertible ones. Use the direction of [Intercategories, §1](https://arxiv.org/abs/1412.0144),

$$
\chi:(a\circ b)\bullet(c\circ d)
\longrightarrow (a\bullet c)\circ(b\bullet d).
$$

Take an admissible class $\mathcal V$ of vertical cospans closed under isomorphism, vertical composition and finite disjoint union. It contains all identities and the cospan $\varnothing\to1\leftarrow\varnothing$. Take all horizontal spans. A candidate class of basic cells uses only cospans in $\mathcal V$, contains both sorts of identities and all cells $L\leftarrow R\xrightarrow{1}R$ for maps between admitted cospans, and is closed under diagram isomorphisms and both pastings. Call the last displayed cells **probes**. Keep all compatible transversal faces and cubes between admitted diagrams. These hypotheses fix the maximality problem. Changing the probes changes that problem.

## Obligations

### IC1 · A complete witness test for a grid (M)

For each vertical pushout diagram $A\leftarrow N\to B$ form the bipartite multigraph with vertex sets $A,B$ and edges $N$ incident according to the two maps. Keep isolated vertices and parallel edges. For a two-by-two grid derive the induced graph maps $G\to K\leftarrow H$ along the common boundary. Compare the central component of $\chi$ with

$$
\pi_0(G\times_K H)\longrightarrow
\pi_0G\times_{\pi_0K}\pi_0H,
$$

where the pullback matches vertices by side and edges by their actual images. Check all the other components of the cube before concluding invertibility. Characterise missing witnesses and distinct witnesses with the same image separately. Give local tests using images of components and connectedness of their synchronised products, with a bound on checking a given finite grid.

Then fix one map $G\to K$ and vary its partner. Characterise exactness for every finite partner, and determine which graph probes can actually be realised by the admitted basic cells. The unrestricted graph test alone cannot decide the latter.

### IC2 · Positive classes and largest cell families (M)

First take all cospans whose left foot map into the apex is injective. Then take the right-foot version. For each, construct a nontrivial class of basic cells with invertible interchange throughout. The proposed test on $L\leftarrow M\to R$ is that both squares of the map $M\to R$ at its two feet are pullbacks. Determine whether this test is necessary and sufficient for membership in the largest exact class containing the probes. Prove the actual classification, correcting the candidate if needed, or prove nonexistence of a largest class and classify the competing maximal classes in this one-sided setting.

Show closure of the centre cospans as well as of their leg conditions. Verify the inherited associators, units, the three mixed unit comparisons, naturality under transversal maps, and compatibility of the interchanger with further pasting. Where a law follows from the ambient intercategory, exhibit the relevant cells inside the class and cite the law. Include genuine nonidentity maps in all three directions. Do not take isomorphism classes before checking the cube equations.

### IC3 · Which boundaries can coexist? (B)

Order admitted boundary classes by inclusion, subject to the existence of an exact cell family as specified above. Test the conjecture that the two maximal choices are precisely consistent injectivity of the left foot or consistent injectivity of the right foot. Decide whether a collapsed pair on each of two opposite feet can be brought to one shared boundary using padding by identities and relabelling.

A proposed obstruction uses two vertices joined by two parallel edges. A two-sheeted cover can match the sheets straight over one edge and exchange them over the other. Its pullback along a single vertex then separates two lifts that were connected in the cover. Trace the construction back to **forced** identities, probes, isomorphisms and pastings. Producing a bad grid that an admissible class could omit does not prove maximality.

If the conjecture fails, give a counterclass satisfying every closure condition and a corrected classification for classes generated under the stated operations by identities, the isolated-point cospan and finitely many additional cospans. State what remains open for unrestricted classes. Determine which obstruction uses the probe or disjoint-union hypothesis by dropping one and analysing the resulting change.

### IC4 · Meaning for decomposition and refinement (M)

Exhibit a family of typed presentations in which a pullback retains joint choices and a pushout identifies exposed boundaries. Specify how a substitution of a component acts on the actual diagram. For an arbitrary finite rectangular array compare the two orders of assembly on witnesses and on compatible maps. State exactly which changes can be composed transversally.

Compare this result to [cut and substitution on retained diagrams](../../decomposition-equipment/equipment/cut-substitution/source/theorem.md). Give a translation on a stated common fragment or isolate a specific mismatch of source, target or retained map. The span-of-cospans calculation alone does not turn arbitrary multi-input substitution into a third composition.

### IC5 · Evidence and prior comparisons (G)

Check both maps on components by an independent quotient-of-tuples calculation. Include isolated vertices, the two parallel edges with both ways of lifting them, empty diagrams, identity pastings, and a grid whose support agrees but whose witness multiplicity changes. Enumerate the central graph comparison on all graphs with at most two vertices per side and at most two edges per graph, up to isomorphism if justified. Larger cover examples remain mandatory.

Compare the result with [Cicala’s monic span legs](https://arxiv.org/abs/1611.07886) and [König and Wolter’s path criterion for van Kampen colimits](https://arxiv.org/pdf/1710.09784). Distinguish conditions on a span leg from conditions on a cospan foot, and exactness for one colimit from closure of a class of cells. Identify exactly what is inherited.

**Dependencies.** IC1 precedes the classifications IC2–IC3. IC4 must use an exact family from IC2 and a failure outside it. IC5 audits all four. No double-fibration assumption is built into this draft.
