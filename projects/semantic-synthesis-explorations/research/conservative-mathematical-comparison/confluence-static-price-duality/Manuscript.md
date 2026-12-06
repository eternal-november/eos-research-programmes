A price proof adds terms that cancel on admissible originals and proves a lower bound separately in each local theory. There are three different failure tests. Fictitious mixtures can beat every original. A sharp supremum of lower bounds may have no maximizing price. A sharp lower bound may have no attaining original. The following characterization distinguishes all three without a tree, convex local domains or a common native objective type.

# Original rows and the price language

Take finitely many nonempty row sets Xᵢ of arbitrary cardinality. A row can contain an original choice, context, grade, connector or native proof. Give each arbitrary joint predicate a factor whose rows are the allowed tuples in its scope, including its proof data. For every copied datum require equality to its source. For a relation between different types use a factor with both types and the actual relation. For each copy equality, compare real tests separating distinct port values, for example all singleton indicators. Subtract the value on the copy from the value at the source. Index each test by its incidence as well as its function. This yields local residuals dᵢ with coordinates in a set T. Hard equations already separable into real terms may be used directly.

For any specified real scalar readout of heterogeneous grades and context, put its graph in another factor with copies of **all** arguments and charge its output there. A sum of readouts can use separate factors. Charge each term once, even when a choice is used repeatedly. This graph construction can cost as much as the full product. It requires the readout to be given and supplies no translation between unspecified evaluation bases.

```math
X=\prod_{i=1}^m X_i,\qquad d(x)=\sum_i d_i(x_i)\in\mathbb R^T,\qquad F(x)=\sum_i f_i(x_i)\in\mathbb R.
```

An admissible original with the proof fields intrinsic to feasibility fills every copy and gives zero residual. Conversely, zero residual identifies each copy with its source. Predicate rows supply their original proofs and readout rows evaluate those same arguments. Forgetting the redundant copies recovers an admissible original with unchanged cost. If the row sets export only summaries, the two implications need a coverage proof and a compatible decoder. Independent existence of hidden preimages does not prove that shared proof identities agree. Keep optional output proofs separate. The lower bound must cover all admissible originals, including cheaper ones without output proofs. Empty factors certify infeasibility if the source coverage proof applies.

Let J be the zero set of d in X. Assume for the next result that J is nonempty and v = inf F(J) is finite. Prices are arbitrary real linear combinations of **finitely many** declared tests. A richer dictionary can change the theorem's operational conclusion even if J is unchanged. A real price need not be computably representable.

# Theorem on exact and approximate price proofs

Use the product topology on the residual coordinates and the ordinary topology on the real cost coordinate. Write cl conv for closed convex hull.

```math
\begin{aligned}
B(\lambda)&=\sum_i\inf_{a\in X_i}\bigl(f_i(a)+\langle\lambda,d_i(a)\rangle\bigr),\\
H&=\overline{\operatorname{conv}}\{(d(x),s)\mid x\in X,\ s\ge F(x)\},\\
\sup_{\lambda\in\mathbb R^{(T)}}B(\lambda)&=\inf\{s\mid(0,s)\in H\}\le v.
\end{aligned}
```

**Obstruction to arbitrarily tight bounds.** A strict gap exists exactly when some fixed r < v passes every following challenge. For each finite test list U and ε > 0, exhibit at most |U| + 2 independently valid tuples in X with nonnegative weights summing to one. Their weighted residual in each listed coordinate has absolute value less than ε and their weighted cost is at most r + ε. Individual tuples may violate matches. The population can depend on the challenge.

**Obstruction to a single sharp proof.** A price with B(λ) = v exists exactly when H has a supporting lower hyperplane at (0,v) with strictly positive cost coefficient and continuous normal. An attaining original and a sharp price simultaneously exist exactly when some price admits a zero-residual tuple of local minimizers for the adjusted functions. For any fixed sharp price, the join of all its local minimizer sets gives exactly the original optima, up to the copy decoder.

**Proof.** Independence on X makes the infimum of the adjusted sum the sum of the infima. For finite infima, choose each row within ε/m of its infimum. If one infimum is −∞, fix all other rows and send that term to −∞. Prices cancel on J. Every finite B(λ) bounds the adjusted cost on H by linearity and continuity. Conversely let r lie strictly below the vertical infimum. Some product neighborhood of (0,r) misses the unclosed convex hull. It restricts only finitely many residual coordinates U and the cost. In this finite projection (0,r) lies outside the closure of the projected convex hull. Strictly separate the point from that closed convex set by a linear functional larger on the set. Its cost coefficient is nonnegative by upward closure and strictly positive because the set contains a point with zero residual. Normalize it to one and extend the remaining coefficients by zero. This yields B(λ) > r. If the vertical infimum is −∞ the first inequality already forces all B to be −∞.

Membership of (0,r) in H is exactly the challenge property. Slack can raise a mean cost below r to r, and ε may be halved for strict neighborhoods. Carathéodory's theorem in |U| + 1 dimensions bounds the number of projected tuples needed. The vertical fibre contains (0,v) by approximation on J. A normalized supporting inequality there is precisely the sharp price inequality. A continuous linear functional on a product depends on finitely many coordinates since an origin neighborhood on which it is bounded leaves the other coordinates unrestricted. Finally, on any matched tuple the difference between cost and a finite price bound is the sum of the nonnegative local slacks. Vanishing is equivalent to attaining every local bound. This proves both recovery claims.

For a checkable proof, supply a price, local lower bounds with proofs valid on **all** respective rows, and an original passing the native verifier whose cost equals their sum. More generally a gap of at most ε between this cost and this sum certifies ε-optimality. Semantic existence of sharp bounds supplies neither the local proof objects nor their translation into a prescribed proof language.

**Sharp supremum without a sharp price.** Take X = [0,1], d(x) = x² and F(x) = −x. The only original is zero. For λ ≥ 1/2 the adjusted minimum is −1/(4λ), by completing the square. For every finite λ sufficiently small positive x gives negative adjusted cost. Adding the residual x changes no original and gives a sharp price of one on the new coordinate. Conversely, X = (0,1], d = 0 and F(x) = x give a sharp zero lower bound and no minimizing original.

**Arbitrarily many factors.** The same price, challenge and common-minimizer results hold with any index set if the total cost uses only finitely many charged factors and each residual coordinate uses only finitely many factors. Inactive terms are zero. For each price only finitely many factors matter. Fill all others from a baseline tuple, available since J is nonempty, and apply the same infimum and slack argument. Separation is unchanged. Even an infinite-argument real reader can form a single graph factor with one copy equality per incidence. This explains general semantic scope without promising a finite representation. Infinite sums of local charges require convergence and interchange assumptions or an externally justified graph of their value.

# Finite tests for the price language and its repairs

With finitely many factors, finite explicit rows and a finite dictionary, use one probability vector μᵢ per factor. The exact relaxation of the price language is

```math
\min\sum_{i,a}\mu_i(a)f_i(a),\qquad
\mu_i\ge0,\quad\sum_a\mu_i(a)=1,\quad\sum_{i,a}\mu_i(a)d_i(a)=0.
```

Every population gives such marginals when balanced, and multiplying any such marginals realizes the same means on X. Its LP dual maximizes the sum of numbers bᵢ subject to bᵢ ≤ fᵢ(a) + ⟨λ,dᵢ(a)⟩ at every row. A feasible LP has compact primal domain and an attained dual by finite LP duality. Rational entries admit rational optimum certificates. At any optimal dual, join only tight rows using the **original** matching constraints. If this join is nonempty it yields all true optima. If empty, the LP is strictly below the true minimum or J is empty. A fractional solution alone decides neither. Infeasibility of the LP certifies J empty by Farkas' lemma. A particular balanced μ is a mixture of originals exactly when it is a convex combination of the columns of row indicators indexed by J. Even this condition only permits deterministic replay of a component, unless the query expressly accepts a mixture. If μ is optimal every positive component of that combination attains the LP bound.

Add a joint factor over any cluster of rows with all internal checks, link each selected row identity to the old system by full marginal tests, and give the factor zero cost. Projection can only shrink the LP feasible domain and every original still extends. A factor covering every row and check makes its feasible marginal projection exactly the convex hull of original columns, by reading its distribution. A satisfying row from its support recovers a witness, and at an optimum every such row is optimal. This complete finite repair can enumerate the full product. Alternatively branch on a row, prove bounds for **all** branches, and combine by minimum, recording coverage, infeasible branches and a winning lift. Exhaustive branching is effective for finite explicit rows with effective matching, compatibility and cost comparisons. Output proofs additionally need effective replay. These are proof constructions with potentially exponential checking or production cost.

# A cycle of actual comparison maps

Use the donor’s pure specialization on finite sets with terminal context and content fibres and e and d returning the endpoint. Coefficient components are identities. The changing-endpoint square is precisely commutation with the two pure maps. Let σ swap a two-element set. In the arrow category of finite sets take three comparison squares from the identity arrow to σ raised to eᵢ, with bijective endpoint maps αᵢ and βᵢ. Square commutation is βᵢ = σ raised to eᵢ composed with αᵢ. Wire βᵢ = αᵢ₊₁ cyclically. This is a static simultaneous constraint on maps. Set e₁ = e₂ = 1 and allow e₃ = 0 or 1. Charge k > 0 for e₃ = 0 and zero otherwise. The grade reader can equivalently read a Boolean on the third square and convert it to this penalty.

The first two squares force α₃ = α₁, so e₃ = 0. Either choice of α₁ gives an original of price k with α₂ = σ composed with α₁ and all βᵢ determined. Yet each square separately with eᵢ = 1 and uniform αᵢ on the two bijections has uniform βᵢ. Even the complete singleton indicator tests on each shared endpoint balance, at cost zero. Thus the best price using all those tests is zero. Forcing e₃ = 1 leaves that LP feasible and destroys every original.

Regroup squares one and two, retaining their exact internal match and both external endpoints together. Compare the ordered pair (α₁, β₂) from this group with (β₃, α₃) from the third square. Add the price k times the indicator of the diagonal to the group and subtract it from the third square. The first bound is k and the third-square bound is zero for either exponent. The prices cancel on the matched pairs and the displayed original attains their sum. The repair is a test of a correlation between proof maps. Separate tests of either map, at any price, cannot prove this bound. The example uses ordinary commuting squares and makes no claim of a trace or indefinite feedback in the donor calculus.

# Which changes of objective preserve the bound

Keep the same finite rows, checks and matches, with J nonempty. Let p be a vector of h real outputs from the declared grade readers, each charged once, so the total vector on X is a sum of row vectors. Let S be the set of vectors on J. Let R be the set of mean vectors from the feasible marginal LP. It is a compact convex polytope containing conv S. For a specified list of weights W the values are exact on W precisely when R lies in the intersection over w in W of the halfspaces w·r ≥ min over s in S of w·s. The test for a single w may instead use the tight-row join. Exactness on a list need not imply exactness on its conic hull. For S = {(0,2),(2,0)} and R = conv(S ∪ {(0,0)}), the coordinate minima are exact while their sum has gap two. One factor realizes this example with two genuine rows of residual zero and two further rows of residual +1 and −1, both with zero vector.

For a closed convex cone C of allowed weights the sharp worst loss under Euclidean unit normalization is

```math
\begin{aligned}
C^*&=\{u\mid w\cdot u\ge0\text{ for all }w\in C\},\qquad K=\operatorname{conv}S+C^*,\\
\sup_{w\in C,\ \|w\|_2\le1}\left(\min_{s\in S} w\cdot s-\min_{r\in R}w\cdot r\right)
&=\max_{r\in R}\operatorname{dist}_2(r,K).
\end{aligned}
```

Thus simultaneous exactness is equivalent to R ⊆ K. All linear objectives require R = conv S. For nonnegative weights it suffices that every relaxed point dominate a convex mixture of genuine profiles. A repair that shrinks R can only reduce the displayed loss. The chosen normalization presupposes fixed grade units. For rational polyhedral C and rational data, enumeration of vertices of R and membership tests in K decide exactness, although computing S or enumerating vertices may be expensive.

**Proof.** K is closed as the sum of a compact and a closed set. Interchange the two suprema over w and r. For fixed r and w, the minimum over S equals the infimum over K. Evaluation at the nearest point u in K bounds the difference above by the distance. If r lies in K, weight zero attains the bound. Otherwise the unit vector w pointing from r to u satisfies w·(z−u) ≥ 0 on K by the projection inequality. Taking z = u + t with t in C* puts w in C by the bipolar theorem. This w attains the distance. Continuity of distance gives the maximum on R.

**Nonlinear and Pareto boundary.** On any preordered raw profile space, take an outer set R′ containing the genuine set S′. Infima agree for every real isotone readout exactly when every r in R′ lies above some element of S′. Sufficiency follows by monotonicity. For necessity, price the downset of a violating r at zero and its complement at one. This readout is isotone and separates the infima. Equality of upper closures does not guarantee recovery of named profiles or all tied originals. Even R = conv S for S = {(0,2),(2,0)} admits (1,1), which beats both originals on the maximum-coordinate readout. For deterministic nonlinear queries, evaluate the nonlinear reader on genuine argument tuples before taking expectations, or establish the raw order condition for the queried relaxation. A new reader can add scopes and invalidate earlier prices.

# Provenance and scope of the result

The dual derivation uses classical perturbation duality. For residual u, take the infimum of F on d = u. Each finite price bound is the intercept of an affine minorant of this perturbed value function. See [Rockafellar, Duality in Nonlinear Programming, §3](https://sites.math.washington.edu/~rtr/papers/rtr022-DualityNonlinProg.pdf) and [De Lara, Duality Between Lagrangians and Rockafellians, Proposition 1](https://arxiv.org/pdf/2211.13083) for perturbation and conjugacy. The projection formula uses ordinary convex separation. The application here identifies which native matches define the perturbations, what defeats a chosen certificate dictionary, and which joint proof-map test repairs a gap.

[Wainwright, Jaakkola and Willsky, Proposition 1 and Theorem 1](https://arxiv.org/pdf/cs/0508070) already give common-maximizer tightness and the optimized tree bound's local marginal LP for MAP. [Thapper and Živný, Theorem 3.3](https://arxiv.org/pdf/1606.02577) give a stronger uniform classification for finite collections of general-valued cost functions on a finite domain. Bounded valued relational width is equivalent to width (2,3) and to the bounded width condition on the support clone. [Abramsky, Barbosa and Mansfield, Theorem 1 and LPs (3)–(4)](https://arxiv.org/pdf/1705.07918) quantify contextuality by deterministic global columns and witnessing inequalities. These baselines explain the agreement, marginal and separation mechanisms. The measurement-scenario notion of contextuality is distinct from the contextual-composition donor. None of these citations confers a native certificate verifier, a small universal cluster, or a heterogeneous basis conversion on an independent source.

[Kolmogorov, Thapper and Živný, Theorem 1 and Proposition 8](https://arxiv.org/pdf/1311.4219) give a sharper tractability test for the basic LP of a general-valued constraint language on a fixed finite domain. Exactness uniformly over instances is equivalent to symmetric fractional polymorphisms of each arity at least two. Under the stated language and input assumptions, their self-reduction returns an optimal assignment in polynomial time. An instancewise sharp price here can still leave a hard tight-row join. The uniform algebraic hypothesis is substantive.

# Separate review of price proofs and literature comparisons

**Finding.** A separate model-assisted review found no unresolved proof defect at the stated scope. The review traced the finite-coordinate separation, the bound of |U| + 2 tuples per challenge, the common local minimizer criterion and the objective-cone distance formula. The zero-residual baseline prevents a vertical strict separator, and local slacks cannot cancel. A sharp price and an **attaining** original are both needed for the common-minimizer conclusion.

The revised proof separates feasibility evidence from output proofs, requires effective matching and cost comparisons for finite branching, and identifies the cycle maps as pure endpoint maps. The extension to arbitrary factor sets works because each challenged coordinate and each priced sum depend on finitely many factors. Independent rerunning of the exact cycle checker passed all 21 cases. It tests the marginal gap and the repaired inequalities only.

Primary-source spot checks covered the co-design, join, recovery, provenance, proof-logging and duality comparisons. The basic LP classification and its polynomial assignment recovery are stronger than instancewise agreement under their uniform language hypothesis. The price theorem supplies no effective verifier for arbitrary local theories, no guarantee of a small joint factor and no solution of recurrent feedback. This review is written mathematical evidence, without external peer review or formal verification of the analytic results.
