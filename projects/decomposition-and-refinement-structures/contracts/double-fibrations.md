# DF · Double fibrations of decompositions over paths

**Proposed v0.1 · All clauses open.** [Acceptance rules](README.md#proposed-acceptance-rules) · [Inventory P5–P7](../INVENTORY.md#p7-decomposition-double-fibrations)

## Question

A change at the middle interface of two composable spans may be invisible at their external endpoints. What base of types and subdivisions retains enough information for universal lifts to survive composition? Can the base subsequently forget the subdivision without destroying the universal property?

The target is a recognition and maximality theorem for double fibrations in the sense of [Cruttwell, Lambert, Pronk and Szyld, Definitions 2.10 and 2.23](https://arxiv.org/abs/2205.15240). The [endpoint test](../INVENTORY.md#middle-interface) and [finite-span comparison, §4](../../decomposition-equipment/equipment/exact-assemblies/source/theorem.md) already locate defects in exterior transport. The new question quantifies over the base squares themselves, their vertical composites and their allowable horizontal pastings.

## Candidate model

Fix a skeleton of finite sets with explicit choices of pullbacks. Allow arbitrary finite path length. The following data are part of the proposal to be checked.

| Level | Base | Total structure |
| --- | --- | --- |
| Objects and vertical arrows | Finite sets and functions | The same, with identity projection $P_0$ |
| Horizontal arrows | Paths $A=(A_0,\ldots,A_m)$, composed by concatenation at a common endpoint | A finite span $A_{i-1}\leftarrow S_i\to A_i$ per step, composed by concatenating lists |
| Squares | From $A$ to $B$ of length $n$, an active $\alpha:[m]\to[n]$ and maps $a_i:A_i\to B_{\alpha(i)}$ | For every source step, a function from $S_i$ to the apex of the target block from $\alpha(i-1)$ to $\alpha(i)$, over the specified endpoint functions |

A block apex consists of tuples of witnesses agreeing at every intermediate interface. A zero-length block is the identity span at its vertex. A horizontal identity is a **path of length zero**. Allow repeated vertices and empty carriers. A square with a collapsed step must respect both endpoints even though its target block has no steps.

## Obligations

### DF1 · Structure and forced lifts (M)

Construct both double categories, the projection and the functorial square pastings. Give the block substitution formula, including the unit cases. Fix a normal form for lists of tuples or provide the associativity and unit comparisons with their coherence. Verify which level of strictness is required of the projection.

For a base square $f=(\alpha,a):A\to B$ and target string $T$, form $R_fT$ by taking each target block composite and pulling its endpoints back along $a_{i-1},a_i$. Determine exactly what this represents against maps *in the source fibre*. Prove whether any genuinely cartesian lift for the arrow projection $P_1$ must be isomorphic to this candidate over the source identity. An argument confined to vertical maps inside one fibre does not establish cartesianness.

### DF2 · Composition of changes of base (M)

Fix any collection of base squares containing the required identities and closed under both pastings, with all strings and maps in the fibres retained. For composable $A\xrightarrow{f}B\xrightarrow{g}C$ and a string $T$ over $C$, analyse

$$
R_f(R_gT)\longrightarrow R_{gf}T.
$$

Give an exact necessary and sufficient criterion on the elementary functions, the two active maps and the accessible endpoint values for $P_1$ to be a fibration on that base. Derive both directions from the universal lifting property. Explain which intermediate choices are lost when a vertex of $B$ is skipped, and which equality can be lost when a step collapses. Test repeated values of the second active map, inaccessible tuples and empty fibres. The criterion must be usable without quantifying over arbitrary total squares.

Check preservation of chosen lifts by source and target, and preservation of cartesian arrows by horizontal composition and horizontal units. Record separately strict preservation of a cleavage and preservation up to canonical comparison. Prove compatibility for arbitrary finite pastings, including a change of parenthesisation.

### DF3 · Maximal classes of changes (M)

For a structural classification use a finite palette of vertex types. Each type has a wide, isomorphism-closed subcategory of finite sets as its allowed vertex maps. At every retained vertex types agree. For each type independently permit or prohibit omission and repetition of a target vertex by an active map. A square is admitted exactly by these pointwise tests. Use the same vertex-map permissions for vertical arrows, and include all typed paths.

Determine which policies define sub-double-categories and which give double fibrations. Classify the maximal passing policies under inclusion of actual allowed maps and squares. Account for any vacuity at endpoints. Establish the boundary by witnesses inside the candidate class when a single permission is enlarged.

One proposed positive test allows omission and repetition at types with only bijective maps and allows arbitrary maps at types whose vertices must be used exactly once. Require a single example combining a noninvertible change, a proper regrouping and an empty block. Restricting every map to an isomorphism, or retaining length-preserving squares alone, cannot pass.

### DF4 · Evaluation and loss of internal data (B)

Compare concatenation with evaluating a path to a single composite span and a base path to its exterior pair. Construct the comparison of double structures, including its coherence. Characterise exactly when a cartesian lift upstairs evaluates to a cartesian endpoint square. Compare that condition with DF2 and the earlier finite-span criterion. The two use different bases.

Seek a coarsening of the path base that forgets at least one genuine internal choice while retaining noninvertible maps and universal lifts. Specify its quotient on paths, squares and total data. Exhibit two nonisomorphic internal presentations identified by the quotient. Require the old evaluation of exterior spans and actual witness maps to factor through it up to coherent isomorphism. The new projection cannot simply erase the entire fibre. If a proposed coarsening fails, a negative result must identify a class of internal deletions for which the failure is forced independently of cleavage, and a contrasting family for which evaluation is safe. The external pair alone is an existing negative control.

### DF5 · Evidence and controls (G)

Independently compare the proposed lifts with the factorisation problems they are meant to solve. Enumerate monotone active maps for lengths zero through three and endpoint maps on sets of sizes zero through two. Use representatives for apex values only with a proved reduction or report the actual apex bound. Include maps on which the only defect is a missing lift, a duplicated lift, or a failure of a collapsed block to lift.

Check the exterior singleton spans with middle maps $\varnothing\to1$ and $2\to1$. Also test an endpoint change that is nonbijective away from the realised support. Record why a failed test for a particular $T$ and failure of a policy quantified over all $T$ are different statements.

**Dependencies.** DF1 supplies the input to DF2. DF3 applies DF2, and DF4 must include a passing class from DF3. DF5 compares the whole result with framed endpoint fibrancy and the existing equipment calculations.
