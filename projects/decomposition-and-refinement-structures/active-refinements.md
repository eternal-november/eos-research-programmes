# When does a choice of refinements lift?

[Project overview](README.md)

Three questions can be asked about the same cut. Can local decompositions be assembled into a single refinement? Does an abstract refinement determine a concrete one once the starting point is fixed? Is enough visible to choose a successful refinement? The first two are pullback questions. The third needs a success condition and an account of what the chooser sees.

This note gives elementary arguments for simplicial **sets**. It uses [Gálvez-Carrillo, Kock and Tonks, §§3–4](https://arxiv.org/abs/1512.07573) for the decomposition-space and CULF conditions. All uniqueness below is ordinary set-level uniqueness.

## What does an arrow remember?

Write $[m]=\{0,\ldots,m\}$. A monotone map $\alpha:[m]\to[n]$ is **active** when $\alpha(0)=0$ and $\alpha(m)=n$. An **inert** map includes a consecutive interval, preserving distances.

For a simplicial set $X$, take as presentations the pairs $(m,x)$ with $x\in X_m$. Define an arrow of $R(X)$ by

$$
(m,x)\xrightarrow{\alpha}(n,y)
\quad\text{if}\quad
\alpha\text{ is active and }X(\alpha)y=x.
$$

Composition is composition of ordinal maps. If $X(\beta)z=y$, then $X(\beta\circ\alpha)z=X(\alpha)X(\beta)z=x$. Identities follow in the same way. Activity preserves the long edge, obtained by restricting to the two endpoints. In degree zero this means the degenerate edge at the vertex. The block lengths $k_i=\alpha(i)-\alpha(i-1)$ can be zero, so the direction of an arrow need not indicate an increase in arity.

**Two arrows with the same endpoints.** Take the nerve of the one-object category with monoid $\{1,e\}$, where $e^2=e$ and $e\ne 1$. From $(e,e)$ to $(e,e,e)$ the block lengths $(2,1)$ and $(1,2)$ both work, since each pair multiplies to $e$. These are distinct active maps. A zero-length block would give $1$ and cannot occur here. Thus exactly two arrows remain, even though the fine presentation is fixed.

## When do local decompositions assemble?

Suppose $X$ sends active–inert pushouts to pullbacks. Fix $x\in X_m$ and an active $\alpha:[m]\to[n]$. Write $x_i$ for the edge of $x$ from $i-1$ to $i$ and $\ell$ for the long-edge map. Restriction to the consecutive blocks of $\alpha$ gives a bijection

$$
\{y\in X_n:X(\alpha)y=x\}
\;\cong\;
\prod_{i=1}^m \{b_i\in X_{k_i}:\ell(b_i)=x_i\}.
$$

**Argument.** Replace one edge of $[m]$ by $k$ edges. The resulting ordinal $[m+k-1]$ is the pushout of the inert inclusion of that edge $[1]\to[m]$ along the endpoint map $[1]\to[k]$. Indeed, maps out of the replacement specify monotone maps on the old ordinal and the inserted interval agreeing at their endpoints. For $k=0$ the images of the two endpoints must coincide. The pullback axiom now gives a unique resulting simplex for the old simplex and the compatible inserted one.

Repeat on the remaining original edges, whose restrictions are unchanged. The composite ordinal map has the prescribed block lengths, hence equals $\alpha$. The inserted simplices are recovered by the displayed block restrictions, so the construction inverts that map. If $m=0$, activity forces $n=0$ and the empty tuple gives the identity.

Under successive refinements $\alpha,\beta$, the $i$th composite block concatenates the $\beta$-blocks numbered $\alpha(i-1)+1$ through $\alpha(i)$. Restricting the final simplex to that interval recovers the corresponding refinement of $b_i$ by the same bijection. Thus composition acts by substitution on tuples. A chronology of insertions and transport along external interface maps are separate data.

## When do refinements lift uniquely?

For a simplicial map $F:X\to Y$, a refinement from $F_m(x)$ in $R(Y)$ specifies $\alpha$ and $y\in Y_n$ with $Y(\alpha)y=F_m(x)$. A lift from $x$ is a choice of $z\in X_n$ with

$$
X(\alpha)z=x,\qquad F_n(z)=y.
$$

Every such problem has exactly one solution if and only if each comparison

$$
X_n\longrightarrow X_m\times_{Y_m}Y_n,\qquad
z\longmapsto (X(\alpha)z,F_n(z))
$$

is bijective for active $\alpha$. This is precisely the **CULF** condition (conservative with unique lifting of factorisations). Equivalently, the functor $R(F):R(X)\to R(Y)$ sending $(m,x)$ to $(m,F_m(x))$ and keeping $\alpha$ fixed is a **discrete opfibration**. Indeed, the fibre over $(x,y)$ parametrizes exactly the lifts of that outgoing arrow from the fixed source. This calculation uses no decomposition-space axiom.

For a contrasting map, the [clique occupancy quotient, §5](../decomposition-equipment/equipment/f1-f3-reviewed-closure-sources/f1_f3_recognition_20261031/recognition_theorem.md) retains counts in each block. The split of a two-vertex clique into two singleton blocks has two labelled lifts, one for each possible first vertex. The target has coherent cuts even though this projection fails CULF.

Under CULF any finite path of abstract refinements lifts uniquely from a specified concrete start, by successive lifting. If a policy uses only the projected history and success is the inverse image of a condition on that history, every successful finite run lifts to a successful run. This gives no guarantee that the policy terminates or that a concrete success condition can be read from the projection.

## Can the chooser see enough to succeed?

Use the [edge-forgetting map, §§1–4](../decomposition-equipment/equipment/f4-edge-forgetting-sources/F4_Edge_Forgetting_Sources/proof/F4_Edge_Forgetting_Theorem.md) with trivial interface data. A simplex records a finite ordered simple graph and an ordered partition of its vertices, allowing empty blocks. Forget adjacency but retain each vertex placement. An active map groups blocks and keeps the whole vertex set. Hence the concrete coarse graph and the abstract fine partition determine the lift uniquely, by putting that partition on that graph.

Now restrict the **initial uncertainty** to two possible graphs on vertices $1,2,3$. Each has one edge. The chooser sees the vertices and one coarse block, then must split it into a pair followed by a singleton. Success requires the pair to span the edge.

| Hidden edge | Successful ordered split |
| --- | --- |
| $\{1,2\}$ | $(\{1,2\},\{3\})$ |
| $\{2,3\}$ | $(\{2,3\},\{1\})$ |

Every proposed split lifts from either graph. Yet the sets of successful choices are disjoint, so no deterministic policy on that observation wins in both cases. The success predicate depends on forgotten adjacency. Under this two-graph promise a single truthful answer to “Are 1 and 2 adjacent?” suffices before the split. The query changes the information available to the policy while leaving the cut operation intact.

**Open comparison.** When a first refinement changes what can be observed next, which hypotheses allow a policy on visible histories to choose continuations that succeed for every compatible concrete history? In a dependent proof problem, the corresponding test is whether the continuation can solve the obligation instantiated by the actual first choice.
