# Exact excerpt: joint mathematical optimization

This is a discrete written mathematical excerpt from original Sections 2–4 (static part only). Here Xi are original coordinate carriers, Si their independently specified menus, Ti denotes a test on the joint tuple, C is the conjunction of the declared mathematical constraints, and J a fixed real cost. No surrounding private-response or interface-design sections are included. The source uses actual original row identities, not projected surrogate witnesses.

# 2 Which answers may be optimized locally

Initially use finitely many modules with arbitrary carriers, fixed tests, and independently variable menus. Correlations among choices are unrestricted inside T. A policy Bᵢ(S) retains a subset of that module's menu. For each test and every fixed exterior y, including any connector values, form the section

```math
A_{i,e,y}=\{a\in X_i:T_e(y[i\leftarrow a])\}.
```

The expression plugs a into the unique coordinate i. All uses of that coordinate change together. Let 𝒜ᵢ be the family of sections. This is the input a local method actually needs to distinguish. It can be computed by fixing arguments of source predicates and readers. Quantification over a large or infinite exterior need not be cheap or decidable.

## Theorem 1 on simultaneous retention

For all menu vectors and all tests, existence of a passing tuple is unchanged by retaining the Bᵢ simultaneously **if and only if** Bᵢ(S) hits each section hit by S, for every i and S. Equivalently, write Rᵢ(a) for the set of pairs (e,y) with a ∈ Aᵢ,ₑ,ᵧ. The required identity is

```math
\bigcup_{a\in S}R_i(a)=\bigcup_{b\in B_i(S)}R_i(b).
```

**Proof.** Pin all other menus to the singleton coordinates of y. Any passing retained tuple must use those coordinates and gives the required hit. Conversely start with any passing tuple. Replace one coordinate by a retained hit of its section at the **current** exterior. The test still passes, including all correlations. Replacement of another coordinate leaves already retained coordinates in their menus. Finite iteration completes the proof. Deletion cannot create a new positive test. The argument needs only the allowed menus and all indicated singleton pins together with them for necessity. If a solver owns overlapping views, give each view a coordinate with its source matching equations, or use Section 5.

**Consequences.** Preserving the strict rational cuts is equivalent to preserving the extended scalar infimum, by density, with real costs. Preserving weak hits for every t gives original attainment whenever the original infimum is attained. Add existence of a valid proof of the selected identity to candidate tests where required. For a preordered grade, preserving hits of all principal downsets is equivalent to equality of upward closures of achieved grades. Indeed each original grade must then have a retained grade below it. Minimal equivalence classes survive, and an originally dominated retained grade remains dominated. This works even without minima. It need not preserve all names in a class.

A minimum retained menu is precisely a minimum cover of its union of residuals. Every finite set system occurs by taking a second coordinate for the element and membership as the test. A union of several replacements may cover a row for which no single replacement works. Any independent local minimizer of a total preorder, with arbitrary ties, is safe on every nonempty attaining menu precisely when a weakly preferred row covers every residual of the worse row. Use two-row menus for necessity and the chosen minimizer for sufficiency. For a local Pareto filter, strict dominance must imply residual inclusion if all two-row menus are allowed. It suffices when each row is minimal or dominated by a retained minimal row. Infinite descending chains can defeat this last condition.

## Theorem 2 on the exact expressive power of local questions

Suppose module i reports only which of its allowed regions P ∈ 𝒫ᵢ meet Sᵢ. Empty menus are allowed, and there is no implicit nonempty bit. On all menus, these reports determine every joint existence test exactly **if and only if** every section is a union of allowed regions contained in it. This also classifies arbitrary independent deterministic messages fᵢ(Sᵢ). The least required distinction is the bit vector of hits of all sections, up to identical vectors.

**Proof.** For a ∈ A with no allowed region containing a inside A, compare the menus Xᵢ∖A and (Xᵢ∖A) ∪ {a}. Every allowed region containing a already meets the first menu. Pinning the other menus separates the two inputs. More generally, two menus differing on any section hit need distinct messages by the same pin. Conversely equal hit vectors permit replacing menus one at a time in the existential test. Given an original passing tuple, keep its exterior fixed and choose a matching hit in the new menu. Symmetry gives both implications. Allowed hits determine the hit of any union by disjunction. The coarsest independent codes thus work simultaneously. An extra nonempty bit amounts to including Xᵢ in 𝒫ᵢ.

If YES includes one arbitrary original in the region, storing these replies suffices under the union condition by Theorem 1. The counterexample still allows identical replies for both menus. Boolean determination alone may yield no shared original. A single whole-carrier YES cannot distinguish two different singleton menus. Theorems 1–2 distinguish a fixed original reply from permission to rerun a local solver.

## Theorem 3 on heterogeneous banks of objectives

On finite Xᵢ, a module exports a bank of local optimization calls. Each uses a total preorder, may have a different grade type, and returns its minimum equivalence class and one arbitrary attaining original, or EMPTY. The calls range over the same supplied menu. For **each module with a nonempty bank**, the following is the exact condition for universal determination of the joint tests, even from the minimum classes alone, and also for universal retention by the returned originals.

```math
\forall A\in\mathcal A_i\quad \forall a\in A\quad
\exists k\quad \forall b\notin A\quad a\prec_{ik} b.
```

Here ≺ means strictly preferred in call k. A zero-call module reports nothing and retains nothing. It suffices only if it has no nonempty section. The displayed condition then still applies.

**Proof.** The principal lower segment through a of a separating call lies inside A. Any minimum on a menu containing a therefore belongs to A. The reported minimum class detects whether the menu hits that segment. Union over such segments gives A. Conversely, if the condition fails at (A,a), every call can do as well or better outside A. On Xᵢ∖A and its enlargement by a, identical minima and identical original replies are possible in every call. Pinning witnesses failure even for arbitrary postprocessing. With no calls the two menus are also indistinguishable. This proof permits different objective orders at different modules. For infinite carriers the sufficient direction uses attainment on the tested menus. The two-menu necessity requires those menus admitted and the minima there attained, or witnessable finite decoys, one per call when the bank is finite.

**Designing the bank.** For a supplied finite library, cover the incidences (A,a) by the calls satisfying the strict inequalities. A minimum-weight set cover gives the cheapest sufficient sublibrary for additive call costs. If arbitrary orders can be designed, the least number equals the minimum chain graph cover number of the bipartite incidence graph between rows and sections. For one order the certifiable part of each section is its largest initial segment. These neighborhoods are nested, the defining property of a chain graph. Conversely, order the rows by successive differences of any nested neighborhoods, followed by unused rows. Each assigned incidence is certified. Equivalently color the incidences so that within each color the forced arrows a → b for b outside A have no directed cycle. Topological sorting realizes each color. Ties cannot improve the optimum because refining ties preserves strict inequalities. This identifies the exact budget for this optimizer interface. It imposes no lower bound on unrestricted symbolic solvers. [Klemz and Rote](https://doi.org/10.1007/s00453-021-00904-w) study minimum chain covers, including a stronger efficient result on convex bipartite graphs.

**An optimality proof from this bank.** Let Lᵢ contain the returned originals. Let Uᵢ exclude every row strictly preferred to the reported minimum in any call, or be empty on EMPTY. Under validated local lower bounds and attaining identities, Lᵢ ⊆ Sᵢ ⊆ Uᵢ. Every reply still minimizes on Uᵢ. Include the strict cheaper test or its equivalent rational cuts in the family. Thus a structural proof of the criterion lets the checker refute a cheaper tuple throughout U by refuting it just on the product of the Lᵢ. The same argument preserves existence of a checked witness if those positive tests were in the family. A solver that supplies only objective numbers owes the lifts and the local lower proofs. A claimed bound on the pruned menu alone cannot discharge this obligation.

# 3 Original optimality from a local transcript

## Theorem 4 on two extremal completions

Allow any number of modules. In this paragraph the tests, reader and assembly are fixed. Each positive probe returns a particular named original hitting the probe, and each negative probe excludes its whole region. Replies are valid for the original menus. Assume no further promise, including no specified tie-breaking or additional information implicit in the witnesses. Let Lᵢ be all witnessed rows and Uᵢ the complement in Xᵢ of the union of negative regions. A consistent transcript permits **exactly** all vectors of menus between L and U componentwise. For any such menus S define v(S) as the scalar infimum on their feasible tuples.

```math
v(U)\ \le\ v(S)\ \le\ v(L).
```

These bounds are sharp independently of costs or correlations within C. Universal numerical equality holds exactly when the ends coincide. For real t, a common attained minimum t is forced exactly when there exists a C-tuple h in the product of L of cost t and every C-tuple strictly cheaper than t is hit by at least one negative probe on one of its coordinates. In this setting a common attained value always admits a common original. The positive conclusion applies to tuples. For an assembled original with multiple names, the same lower-menu argument gives a common name.

```math
\{z:C(z),\ J(z)<t\}
\ \subseteq\ \bigcup_{(i,P)\text{ answered NO}}\{z:z_i\in P\}.
```

**Proof and countermodel.** Consistency guarantees L ⊆ U. Both endpoints satisfy all replies, and membership is the only varying condition. Monotonicity gives the interval bounds. At L a promised optimum must have a witness. At U there can be no cheaper tuple. Conversely that witness works throughout the interval and the cover bars every improvement. For a missing cover, adjoining the coordinates of the uncovered tuple to L leaves every reply legal and defeats the proposed answer. If a proposed tuple uses an unwitnessed row, the world L rejects it. With arbitrary defeat replace the strict cheaper test by D(z,h) for a fixed h. Require separately an accepted native proof, uniform across permitted worlds for a fixed proof string. A proof checked only on L does not generally certify optimality on S.

**Certificate size.** For a fixed attaining tuple and a finite pool of sound NO proofs with additive nonnegative weights, the cheapest lower certificate of this form is the minimum-weight cylinder cover of the improving set. If no cover exists the certificate is unavailable. With an infinite pool use the infimum over available finite covers and test attainment separately. Membership and native proof costs are separate. Empty improving set requires no NO. A checkable proof needs a derivation of the inclusion, alongside actual proofs of the local negatives and original positives. Finite decidable charts allow exhaustive checking. This measures recorded proof facts, not adaptive search time or encoded proof length. A different language, such as the price bounds in the companion proof, can be much shorter.

## Proposition 4a on finite refutations

Take finite arity and arbitrary carriers. Fix a bad relation T, for example the strict improvements over a given price. Order menu vectors componentwise. Call a vector avoiding if its product misses T. Every avoiding vector has a finite NO certificate in a fixed probe dictionary **if and only if**, for every maximal avoiding vector M, each complement Xᵢ∖Mᵢ is a finite union of allowed probe regions. Sound local NOs and a valid cover are meant semantically.

**Proof.** Every avoiding vector extends to a maximal one. The componentwise union of a nonempty chain still avoids, since the finitely many coordinates of a hypothetical passing tuple already occur together at one stage. Apply Zorn's lemma above the starting vector. A finite refutation at a maximal M leaves the allowed upper menus U avoiding and containing M, hence U = M. Conversely the finite lists for a maximal extension are valid negatives at the starting vector and cover T. Keep vectors distinct even if their Cartesian products are empty.

For existence of finite refutations **with arbitrary many modules**, the direct finite-cover criterion in Theorem 4 still works. The maximal-extension proof needs a chain condition, and the total number of probes used must be finite. For arbitrary arity and any dictionary, all valid negative cylinders covering a particular bad relation admit a finite subcover for every such cover if that relation is compact in the topology generated by those cylinders as open sets. For all covers drawn from a subbasis, the converse is Alexander's subbase theorem, including the whole space as a harmless extra subbasic open. Only cylinders available as sound NOs may be used in a particular refutation. This last quantifier matters. [Prism](private-source-reference-omitted) already treats compactness for evidence over typed bridges.

**Two boundaries.** On the nonnegative integers use singleton probes and ask whether there is a positive integer in the menu. All answers together determine the test. At menu {0} no finite NO transcript suffices. On the compact interval [0,1] require x ≥ 1 − 1/n for every positive integer n, and minimize x. Every claimed lower bound below 1 follows from finitely many constraints. The sharp lower bound needs the whole family if proofs may cite only individual constraints. A symbolic universal rule changes that proof language. Closed constraints on a compact space do guarantee a finite infeasibility obstruction by the finite intersection property. The strict improvement set need not be closed.

# 4 Correlated hidden inputs and observations

## Theorem 5 on arbitrary transcripts

Let W be all admissible worlds producing the same visible transcript at this query. It must be nonempty. World predicates, menu promises, costs and evidence can all vary. Use stable names h, one per demanded original identity, covering every possible original. Multiple chart lifts may represent the same identity. If a decoder instead interprets a common name differently in two worlds, the following quantifiers guarantee a common code only. For instance, “first row” in two disjoint singleton menus names different originals. Include private decoding in the replay test below. Let E(h,t) consist of those worlds in W where some original lift of h passes the source checks at cost at most t. Define E⁼ and E⁼ᵖ using equality to t, with the latter additionally requiring proof p about the same lift. Use E⁼ with existentially valid p when a private replayer is allowed full world access to produce it. Write E⁼ without that extra condition for bare originals. Let E⁻(h,t) use strict improvement over t **without** an output proof. Use names covering every competitor, or quantify competitors separately over all original tuples.

For a common attained value t the union of all E⁻ must be empty and the union of all E⁼ must be W. A fixed original requires the same exclusion and one E⁼ equal to W. A fixed original and proof require the same exclusion and one E⁼ᵖ equal to W. These follow by moving the existential quantifiers for the demanded outputs outside the universal quantifier on worlds. If a literal tuple is required, use injective original names. For an infimum alone, the union of all E⁻(h,r) must be empty or W for each rational r. This is necessary and sufficient since a real strict cut is met precisely above the extended infimum. Test any demanded flags separately. For a fixed h replace strict improvement by defeat of that original. Where hidden lifts affect defeat, bind the chosen lift before testing competitors.
