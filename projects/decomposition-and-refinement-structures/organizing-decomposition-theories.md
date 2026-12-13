# Organizing theories of decomposition

[Project overview](README.md) · [Inventory](INVENTORY.md)

When can a question about decomposition be answered in a different theory? A translation can turn one question into a familiar lifting problem and erase the information needed for the next. Which part of a theory makes that difference?

## A translation that forgets how the pieces meet

The [active refinement calculation](active-refinements.md#when-do-refinements-lift-uniquely) takes a simplicial set $X$ to a category $R(X)$ of refinements over active ordinal maps. An active ordinal map preserves the first and last positions. An arrow records a fine presentation, its grouping into consecutive, possibly empty blocks and the resulting coarse presentation.

For a simplicial map $F:X\to Y$, unique lifting of every active refinement from a given start (CULF) is equivalent to $R(F)$ being a discrete opfibration. Both tests ask for exactly one fine presentation above the proposed refinement with the specified coarse source. This translation works even without the decomposition-space axiom. That axiom enters the [separate argument](active-refinements.md#when-do-local-decompositions-assemble) that compatible replacements at individual occurrences assemble uniquely.

Can the refinement category recover which pieces meet? Compare the nerves of the two categories

$$
b\leftarrow a\rightarrow c
\qquad\text{and}\qquad
b\rightarrow a\leftarrow c.
$$

Only the first has an initial object. Yet their active refinement categories are isomorphic over the active maps. Each simplex is constant at an object or has exactly one nonidentity arrow at a specified position. In the second case active regrouping keeps that arrow and moves it to the block containing its position. Match the three objects bijectively and, independently, the two nonidentity arrows bijectively. Keeping positions gives bijections in every degree commuting with all active maps. The restrictions picking out the source and target of an arrow would expose the difference.

## Comparing theories and using them together

One way to organize the [inventory](INVENTORY.md) would be to record interpretations between theories together with their consequences for models. An interpretation of theory $A$ in $B$ should explain how a model of $B$ supplies a model of $A$ and how maps between models act on the result. A construction on models still needs an argument that it respects the operations and laws being translated. If two routes interpret $A$ in $B$, can their results be compared naturally, including on the witnesses used in subsequent refinements? Comparing routes as well as theories would give a reason to investigate a 2-category of interpretations.

Sometimes the construction needs an extra choice. An [unordered pair](INVENTORY.md#symmetry-and-exposure) of distinct elements admits two choices of first element and neither respects the swap. One can retain the models equipped with the choice and study both what they determine and what forgetting the choice identifies.

Using two theories together raises another question. Suppose products assemble lists of factors, and an order compares possible replacements. Both structures can live on the same two-element set. If replacing a factor by a larger one must never decrease the product, addition modulo two fails for *either* linear order: adding one reverses it. Maximum on the same chain works. What interaction law does the intended use require, and which models admit it?

## A test from synthesis methods

In [sequence form and occupancy measures, §4](../semantic-synthesis-explorations/research/conservative-mathematical-comparison/dec12-13/named-synthesis-methods/sequence-form-and-occupancy-measures-on-the-same-controller-sketch.tex#L699-L712), an early action taken with probability $x$ enables a later binary choice with a table entry $y$ giving the probability of one action if reached. The objective is to minimize $x$. The singleton sequence-form grouping records $(x,y)$; the occupancy formulation records $(x,xy)$. Both recover the same optimal controllers: at $x=0$ the occupancy record leaves $y$ free. Yet the joint graph of all tables $(x,y,xy)$ is not convex: the midpoint of $(0,0,0)$ and $(1,1,1)$ violates the product equation. Preserving optimal controllers and exposing both records as exact affine readouts of one convex formulation are different demands. The example concerns these two presentations, not every way of grouping the decisions.

## How much must a translation retain?

Restoring the source and target maps on arrows distinguishes the fork from the cospan. Does it restore composition? Consider the nerve of a group as a one-object category. A string of $n$ arrows can be encoded by its prefix products

$$
(1,g_1,g_1g_2,\ldots,g_1\cdots g_n).
$$

Consecutive entries recover each factor by division in the group. Active maps select or repeat entries of this list, retaining the first and last. Any identity-preserving bijection between the cyclic group of order four and the Klein four-group therefore induces an isomorphism of active diagrams. Both categories have just one object, so the source and target maps on arrows agree automatically. The groups are not isomorphic: only one has an element of order four.

Retaining both individual factors of every two-simplex alongside its composite would recover the multiplication table. Can the operations needed for a particular comparison be recovered with less? When two theories translate through an intermediate one, which forgotten distinctions have to be restored before the second translation works?
