# DC · Directed refinements of decomposition categories

**Proposed v0.1 · All clauses open.** [Acceptance rules](README.md#proposed-acceptance-rules) · [Inventory P3–P4](../INVENTORY.md#p3-decomposition-categories-and-indexed-decomposition-categories)

## Question

Suppose a whole admits a decomposition into two parts. Each part is changed by a map of witnesses, then subdivided. Can these local decisions be realised jointly? Is there a universal way to do so? Does the local record determine every possible global change?

The intended result is a comparison between two mathematical structures, a simplicial object in categories of witnesses and a category of refinements built from them. The [set-level block calculation](../active-refinements.md#when-do-local-decompositions-assemble) and the [planar refinement calculus](../../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/Results_Workstream_B.txt) are starting points. Neither allows arbitrary directed changes inside a simplicial degree.

## Fixed comparison

Start with a strict functor $X:\Delta^{op}\to\mathbf{Cat}$, with discrete $X_0$ and **ordinary** active–inert pullback squares. This is a strict test class. The comparison with the homotopy pullbacks of [Gálvez-Carrillo, Kock and Tonks, §9.8](https://arxiv.org/abs/1708.02570) is a separate obligation. Use small categories throughout.

A refinement from $(m,x)$ to $(n,y)$ consists of an endpoint-preserving monotone map $\alpha:[m]\to[n]$ and $u:x\to X(\alpha)y$. Composition uses $X(\alpha)(v)\circ u$. For fixed $x,\alpha$ let $D_\alpha(x)=(x\downarrow X(\alpha))$. Maps between extensions are maps of fine witnesses commuting with $u$. Write $k_i=\alpha(i)-\alpha(i-1)$, $x_i$ for the principal edges and $\ell_k:X_k\to X_1$ for the long-edge functor, with $\ell_0=s_0$. Restriction defines

$$
K_{\alpha,x}:D_\alpha(x)\longrightarrow
\prod_{i=1}^{m}(x_i\downarrow\ell_{k_i}).
$$

The variable $i$ indexes occurrences, even when two principal edges agree. The map $u$ can change the long edge. Report separately the subproblem where its long edge is an identity. The two versions serve different notions of preservation.

## Obligations

### DC1 · The comparison functor (M)

Construct the category over active maps and prove the unit, composition and block restriction laws. For the spine $\rho_m:X_m\to X_1^m$, express $K_{\alpha,x}$ via the comparison of arrows out of $x$ under $\rho_m$. Identify its exact relation to changing the coarse witness first and then assembling the requested blocks. Derive the effect of taking $\alpha$ to be the identity. Include empty blocks, degree zero and the vertex with its degenerate long edge.

Separate three requirements throughout.

| Requirement | What to prove |
| --- | --- |
| Existence | Each specified local tuple has a global lift, with the boundary equalities fixed as above. |
| Universal extension | For a specified local change $\rho_m x\to b$, construct an opcartesian lift out of $x$. Test factorisation against arrows over **every** further $b\to c$, including nonidentities. |
| Recovery of all extensions | Characterise when $K_{\alpha,x}$ is an isomorphism for all $x,\alpha$. Analyse equivalence of categories separately in DC4. |

Determine exactly which implications hold. An initial object in one strict fibre need not give factorisation over further changes. A contractible nerve of a lift category cannot substitute for any required arrow factorisation.

### DC2 · Recognition from primitive constraints (M)

Use the following model uniformly over finite ordered carriers of arbitrary size. Vertices have colours in a finite palette. A witness is a simple graph with those vertex colours, with an ordered list of possibly empty blocks covering the carrier disjointly. At fixed carrier, colours and blocks the arrows are edge inclusions. Take finite subsets of a fixed infinite ordered set of names, with the inherited order. Keep the actual vertex names on restriction. All faces restrict to the selected interval and group consecutive blocks. Degeneracies insert empty blocks.

Specify admissibility by a finite list of forbidden **induced** coloured patterns, up to colour-preserving bijection. Require all edgeless graphs to be admitted. Prove the simplicial laws and required pullbacks. For a local update, the new induced graphs on the blocks must equal the requested ones. Old crossing edges must remain. Adding crossing edges is permitted when admissibility requires or allows it.

Give necessary and sufficient conditions for the three requirements in DC1 in terms of the graph class. Establish which binary tests propagate to all block counts and which require additional hypotheses. Resolve the one-colour case and a typed class allowing distinct permissions within and between colours. Include a positive family with genuine noninvertible maps where a string of principal edges fails to determine the whole. Determine when the long-edge-identity restriction removes the effect being studied.

A solution must yield a structural reduction, for example to forced edges, closure under intersection, or forbidden local configurations with a proved bound. Renaming the quantification over all $K_{\alpha,x}$ as a property of partitions does not suffice.

### DC3 · Finite recognition and iteration (B)

For the finite pattern input of DC2, seek a computable cutoff on the smallest violation, or a terminating recognition algorithm producing a witness on failure. Establish the dependence on the palette and pattern size. If no algorithm exists, supply a reduction proving the obstruction and a uniform decision procedure for an explicitly defined infinite subclass with interacting colours. A fixed carrier enumeration cannot discharge this clause.

For classes passing universal extension, prove the exact compatibility of chosen extensions under nested subdivision. Compare the extension for a flattened update with the composite for the corresponding staged updates, identifying any required intermediate data. If they disagree, characterise when they agree on a nontrivial class and exhibit the first obstruction outside it. Separate this issue from the usual composition of opcartesian lifts along a *single* functor.

### DC4 · Changing the equality of witnesses (B)

Replace strict matching by isomorphism on the shared edges, retaining maps between comparison data. Formulate the analogue of DC1 for strict simplicial diagrams with homotopy pullbacks in the sense of equivalence to the iso-comma comparison. Determine a criterion for equivalence of the block comparison, invariant under levelwise equivalence. Test a model with a nontrivial stabiliser and a noninvertible arrow. A negative outcome must identify the missing lifting or coherence datum, construct a failure without it and prove a repaired comparison for a class retaining both phenomena. Taking cores discards the arrows being tested.

### DC5 · Evidence and controls (G)

For the graph controls check all ordered partitions into at most five blocks and all admissible updates on carriers through four vertices, up to renaming. Include the empty carrier and degree zero. Compare direct enumeration of extensions with the proposed criterion. Prove how insertion of further empty blocks affects the test. Retain parallel-arrow examples outside the posetal model.

- In unrestricted graphs, change one cross edge invisible to the separate pieces. Test the least extension and the full set of extensions separately.
- In triangle-free graphs on $1,2,3$, start with edges $13,23$ and request $12$ inside the first block of $\{1,2\},\{3\}$.
- Forbid precisely the three-vertex induced pattern with one edge. On three initially isolated vertices request $12$ in that same partition. Inspect the two minimal choices and their common upper bound.
- In the [addition example](../INVENTORY.md#directed-comparisons) the spine is already the identity on a product. The failed cartesian lift concerns the long-edge functor. A criterion that reports a failure of spine assembly here has tested the wrong map.

**Dependencies.** DC1 fixes the statement for DC2 and DC4. DC3 uses DC2. DC5 reviews all four together. Recovery for discrete witnesses alone leaves the central target open.
