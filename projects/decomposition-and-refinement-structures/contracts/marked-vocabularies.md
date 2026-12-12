# MV · Marked decompositions and changes of vocabulary

**Proposed v0.1 · All clauses open.** [Acceptance rules](README.md#proposed-acceptance-rules) · [Inventory P1–P2](../INVENTORY.md#p1-marked-decomposition-spaces-over-a-category-of-types) · [P10](../INVENTORY.md#p10-refinement-of-presentations-under-changes-of-vocabulary)

## Question

Two legal fragments may translate to pieces that fit together after a distinction has been erased, even though they never fitted together before translation. Can a finite description tell whether **every** decomposition generated from the translated pieces has an actual source witness? How does that answer change when the context is restricted?

The output should decide a question in arbitrarily high degree and produce an explicit missing lift on failure. Existence of an unnamed lift, existence of a lift with a prescribed starting witness and coherent translation of named operations are three separate claims.

## Fixed input and comparison

Use a simplicial map $F:X\to Y$ of discrete decomposition spaces, finite in each degree. The algorithm receives finite tables through degree three, including faces, degeneracies and $F$, with the promise that they come from such objects. Proving recognition of valid truncated inputs is outside the promise. For a typed instance, take maps over the nerve of a finite category. For an indexed instance use a finite category of contexts, strict contravariant diagrams and natural $F$. Require the source transition maps to send marked triangles to marked triangles.

Work with **wide** markings. Keep every vertex and edge and select a set $S$ of triangles containing the degeneracies. In each tetrahedron require

$$
(012\in S\ \land\ 023\in S)
\quad\Longleftrightarrow\quad
(013\in S\ \land\ 123\in S),
$$

where the symbols denote its restricted faces, with occurrences counted even if the faces coincide. Write $\mathrm{cl}(S)$ for the least set containing the seed, the degeneracies and all consequences of this rule. Define higher admission by membership of all triangles of a chosen triangulation. Write $X[S]$ for the resulting candidate subsystem when $S$ is closed.

Take closed $S$ in $X$ and assume $F$ surjective on vertices and edges in the main decision problem. For every $n$, compare

$$
I_n=F_n(X[S]_n),\qquad
J_n=Y[\mathrm{cl}(F_2 S)]_n.
$$

The first retains literal images. The second permits all assemblies licensed by the generated marking. Neither subset records which named preimage was used.

## Obligations

### MV1 · From local marks to coherent admission (M)

Prove or precisely correct the triangulation criterion. Establish independence of triangulation, closure under every simplicial operator including degeneracies and extreme faces, and the decomposition property for the subsystem. Characterise the wide subsystems recovered this way. Derive a terminating saturation procedure with a derivation trace for each added mark.

Prove $I_n\subseteq J_n$ and determine whether failures can first occur arbitrarily late. Control this with the nerve of the chain $[d]$ mapping to the one-object monoid $\{1,e\}$ with $e^2=e\ne1$, taking each strict arrow to $e$. Use full source markings and $d\geq2$. Test a word with $d+1$ copies of $e$, and prove the exact lower-degree behaviour including units.

### MV2 · All-degree recognition (M)

Decide whether $I_n=J_n$ for every $n$. On failure return a shortest missing target simplex in a specified encoding, with a certificate of admission and a replayable proof that no source simplex maps to it. On success supply a finite certificate accounting for all lengths. Give bounds in the bit size of the explicitly enumerated tables. Separate deciding existence of a failure from writing a long certificate.

One candidate algorithm reads a fan of target triangles successively, retaining the set of possible **source diagonal edges**. Show whether this suffices to continue with any next triangle. Prove soundness and completeness using gluing and simplicial identities, including nonunique source lifts. Serialising an arbitrary list of faces without checking that they form a fan would decide a different language.

Force a genuinely non-Segal test. Use ordered graph cuts with empty blocks allowed and at most $N$ vertices. Grade an empty block by $1$ and any nonempty block by $e$. Pull this simplicial object back along the chain map above and project to the graph cuts. Prove validity of the construction, compute the lift condition and locate the first failure for $N>d$. Compare two singleton pieces with and without a crossing edge. This first test only detects the profile of nonempty blocks.

Require an edge-sensitive version as well. Decorate the graph by a vertex cover $C$, restricting it by intersection on induced subgraphs. Grade a block by $e$ exactly when it meets $C$, and by $1$ otherwise. Pull back the chain map and then forget both the cover and the chain. Test whether liftability means that some cover meets at most $d$ blocks. Establish all simplicial and cut hypotheses. Compare $d+1$ disjoint edges in $d+1$ two-vertex blocks with deletion of one edge at fixed blocks, for $N\geq 2(d+1)$.

### MV3 · Computational boundary (B)

Seek matching upper and lower complexity bounds for the explicit-table problem, with the promise preserved by any reduction. Compare with [universality of automata with all states initial and final](https://arxiv.org/pdf/0808.2417). A proposed encoding gives a labelled graph identities and separate zero arrows for each endpoint pair, and declares every composable pair of nonidentity arrows to compose to zero. Account for identity, zero and letter words, the size of the nerve tables, edge surjectivity and all legal mixtures of symbols.

The alternative requires matching complexity bounds for nerves of finite categories under explicitly tabulated functors, together with a polynomial-size reduction of the general promise problem to language inclusion for finite automata, with a precise account of the resulting upper bound and its gap from the lower bound. An exponential upper bound from subset enumeration alone leaves this clause open.

### MV4 · Transport and named comparisons (M)

For a change of target context $g:Y'\to Y$ compare $g_2^{-1}\mathrm{cl}(T)$ with $\mathrm{cl}(g_2^{-1}T)$ for triangle seeds $T$. Fix conservative $g$, meaning cartesian on degeneracies. Give a necessary and sufficient structural criterion for agreement after pulling $g$ back along **any** simplicial map $Z\to Y$ of the stated discrete decomposition spaces, for every seed on $Z$. The change $Z\to Y$ need not itself be conservative. Test the candidate of lifting each tetrahedron with any one of its four faces prescribed. Determine stability under composition. Compare with pullback of the literal degreewise image, where the source is pulled back as well.

Use $Y=N([3])$. Map the disjoint union of the faces $012,023$ and the edge $13$ into $Y$. First generate marks and then restrict to the interval $123$. Compare with generating after restriction. Verify whether the interval inclusion is CULF and whether that property alone suffices. The [definition of CULF](https://arxiv.org/abs/1512.07573) concerns active maps.

Finally, for nerves of finite categories, test whether covering every string implies that source names can be chosen coherently. Require a functorial section in this stronger test. Examine the one-object quotient of cyclic groups of orders four and two. Compare the map on objects, its effect on parallel arrows and the equation imposed by squaring a lift. Do not infer a section from a decision about $I_n$.

### MV5 · Evidence and integration (G)

Check saturation against exhaustive closed subsets for the tetrahedron control. For the chain and first graph example compare the finite procedure with direct lifting for $2\le d\le4$, $d<N\le5$ and degrees through $d+1$. For the edge-sensitive version check the disjoint-edge family through $d=4$ by enumerating covers independently. Include a positive instance with several lifts and a negative instance with full triangle image. Give independent short-certificate checks and compare the method with [parsing as lifting](https://arxiv.org/abs/2212.09060) and [the graph-cut presentation](../../decomposition-equipment/equipment/f1-f3-reviewed-closure-sources/f1_f3_recognition_20261031/recognition_theorem.md).

**Dependencies.** MV1 underlies MV2 and MV4. MV3 concerns the problem as encoded in MV2. MV5 requires the indexed and single-context accounts to agree on constant diagrams. This draft addresses expressibility and lifting for the stated presentations. Changes of semantic model category remain outside its scope.
