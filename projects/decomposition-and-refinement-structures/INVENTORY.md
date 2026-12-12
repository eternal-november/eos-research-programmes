# Inventory of decomposition and refinement structures

[Project overview](README.md) · [Worked comparison for simplicial sets](active-refinements.md)

What is the mathematical object that carries a decomposition? What are its maps? Which changes of presentation does it admit, and which equations make those changes compose? The inventory includes structures that give **different answers on the same example**. Some entries are equivalent presentations at a specified level. They remain separate when the translation of extra data is itself a research problem.

| Question | Where to look |
| --- | --- |
| Which structures should be developed and compared directly? | [Project candidates](#project-candidates) |
| Can two decompositions of a whole be refined together? | [Parts, covers and common refinements](#parts-covers-and-common-refinements) |
| What can be substituted into a part? | [Operations and arities](#operations-and-arities) |
| Can parts share a boundary, branch, run in parallel or form a loop? | [Wiring and gluing](#wiring-and-gluing) |
| Which ways of cutting and regrouping are exact? | [Cuts and factorisations](#cuts-and-factorisations) |
| How do witnesses move when their interfaces change? | [Transport and interchange](#transport-and-interchange) |
| What does a refinement arrow retain? | [Presentations, histories and evidence](#presentations-histories-and-evidence) |
| What does a refinement preserve for a client or observer? | [Behaviour, information and cost](#behaviour-information-and-cost) |
| Who chooses a refinement, with what knowledge and what continuation? | [Strategies and search](#strategies-and-search) |
| Which small examples distinguish the proposals? | [Comparison tests](#comparison-tests) |

**Reading the entries.** The P entries are proposed subjects of study. Their names describe the intended construction and carry no novelty claim. The later tables give comparison objects. A literature link identifies the mathematical background, a repository link identifies a particular model or argument, and the last column poses a task for this project. A law stated for sets may require a coherent equivalence in spaces, or a choice between invertible and directed comparison in categories.

For a comparison $F$, keep four questions separate. Does $F$ send legal witnesses to legal witnesses? Which distinct witnesses or maps become equal? Given a source presentation and an outgoing target refinement, what is the fibre of possible lifts? Does lifting commute with further substitution, changes of boundary and the observations used to select a continuation?

## Project candidates

| Problem | Structures to compare |
| --- | --- |
| Recovering a refinement from cuts | [P1. Marked spaces](#p1-marked-decomposition-spaces-over-a-category-of-types) · [P2. Indexed spaces](#p2-indexed-decomposition-spaces) · [P3. Decomposition categories](#p3-decomposition-categories-and-indexed-decomposition-categories) · [P4. Refinement categories](#p4-categories-of-refinements-extracted-from-simplicial-objects) |
| Transporting witnesses and pasting comparisons | [P5. Indexed virtual equipments](#p5-indexed-multicategories-and-indexed-virtual-equipments) · [P6. Refinement equipments](#p6-double-categories-of-refinements-and-refinement-equipments) · [P7. Double fibrations](#p7-decomposition-double-fibrations) · [P8. Intercategories](#p8-decomposition-intercategories) |
| Assembling and changing evidence | [P9. Partial assembly](#p9-decomposition-with-partial-assembly-and-shared-evidence) · [P10. Vocabulary change](#p10-refinement-of-presentations-under-changes-of-vocabulary) · [P11. Dependent refinement](#p11-dependent-refinements-with-checked-assembly) · [P12. Strategies](#p12-strategies-over-refinement-categories) |

The [first investigations](#first-investigations) pair these candidates with specific comparison problems.

### P1. Marked decomposition spaces over a category of types

Start with a decomposition space $X$ and a simplicial map $p:X\to N(C)$. Regard the nerve as a discrete simplicial space. An $n$-simplex then carries a composable path in $C$, including the internal objects. Mark the admissible simplices and specify which degeneracies, restrictions and gluing operations preserve the marks. Compare arbitrary maps over $N(C)$ with maps that preserve or reflect the marks. The path records the types of the individual pieces and their composite. Transport along a change of grade needs a lifting law.

**First comparison.** For a fixed marked coarse simplex and compatible marked pieces, test closure of assembly. Reverse the question by starting with a marked assembled simplex and testing its cuts. These implications can fail separately. Start with the [typed graph cuts](../decomposition-equipment/equipment/f1-f3-reviewed-closure-sources/f1_f3_recognition_20261031/recognition_theorem.md) and the [block assembly calculation](active-refinements.md#when-do-local-decompositions-assemble).

### P2. Indexed decomposition spaces

Let $B$ be a category of contexts. Study families $X:B^{op}\to\mathrm{Fun}(\Delta^{op},\mathcal S)$ with decomposition-space fibres. Compare three classes of transitions, namely arbitrary simplicial maps, maps cartesian on a specified class of cuts, and CULF maps, which are cartesian on every active map. Check that the selected transition class contains identities and is closed under composition. Morphisms of families should state whether they also change $B$.

**First comparison.** P1 grades a simplex internally. P2 moves a whole system of simplices externally. Given types $C_b$ varying with $b$, ask for compatible maps $X_b\to N(C_b)$. Determine which changes of a single middle object can be realised by such a global transition while fixing the two outside objects.

### P3. Decomposition categories and indexed decomposition categories

In the sense of [Gálvez-Carrillo, Kock and Tonks, §9.8](https://arxiv.org/abs/1708.02570), use a simplicial object in categories, allowing pseudofunctoriality, with the active–inert homotopy pullback condition. Index these objects as in P2. Distinguish arrows inside $X_n$, simplicial operators changing $n$, and functors changing the context. Compare strict pullbacks, pullbacks up to isomorphism and comma objects allowing a directed comparison. The last gives a candidate weakening with its own coherence problem.

**First comparison.** Test a single noninvertible map between two binary witnesses, and then a pair of compatible maps on adjacent cuts. Does the comparison recover the map between assembled witnesses, or only its source and target? Taking the core in each degree gives a control that forgets noninvertible maps.

### P4. Categories of refinements extracted from simplicial objects

For a strict category-valued $X$, try arrows $(m,x)\to(n,y)$ given by an active $\alpha:[m]\to[n]$ and a map $u:x\to X(\alpha)y$. Compose with $(\beta,v)$ by $(\beta\alpha,X(\alpha)(v)\circ u)$. Compare equality, isomorphism and unrestricted $u$. Reversing $u$ is another choice. State which comparison means an increase in resolution. The [set-level construction](active-refinements.md) is the discrete case. The [addition example](#directed-comparisons) tests a noninvertible comparison.

**First comparison.** At fixed coarse $x$, ask whether the outgoing arrows are recovered by independent replacements at each occurrence. For directed $u$, its edge maps may fail to lift to maps of whole blocks. Determine the additional lifting hypotheses. Compare with [leaf forests and evaluated tuples](../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/Results_Workstream_B.txt), including empty blocks.

### P5. Indexed multicategories and indexed virtual equipments

Give each context a calculus of typed operations. Start with strict reindexing of operations respecting identities and substitution, then allow coherent changes of the context maps. In the virtual equipment version, include the vertical category, restrictions, horizontal units and a designated class of admissible multicells. Test preservation of these markings separately from preservation of universal cells. A family indexed by endpoint pairs still needs an operation joining inputs across their common middle interface.

**First comparison.** Compare indexing the entire calculus with [Pisani’s fibrewise reindexing of families](https://arxiv.org/abs/2201.01967). Can the same change of index retype one occurrence without duplicating another? Record which permutations, weakenings and contractions are actually available. Compare with the [marked equipment](../decomposition-equipment/equipment/double-category-core/source/theorem.md).

### P6. Double categories of refinements and refinement equipments

Try presentations as objects, refinement witnesses as horizontal arrows, and allowed changes of presentation index as vertical arrows. A square compares two refinements over its vertical sides. Begin with literal commuting squares between occurrence maps. Then allow witnesses of compatibility and specify when parallel squares are equal. Prove both pasting laws and interchange before asking for an equipment.

**First comparison.** Given a refinement and maps into its two endpoints, does a cartesian restriction exist within the admitted refinements? Try the thin double category on positive arities with both sorts of arrows given by $\leq$ and commuting squares. Restricting the expansion $2\to3$ along $2\to2$ and $1\to3$ would require a horizontal $2\to1$, which is absent. This also distinguishes retyping **components** in P5 from retyping **presentations** here.

### P7. Decomposition double fibrations

Choose a base double category $\mathbb B$. Compare a base remembering only the two endpoints of an assembly with a base also remembering its internal path. In the [Cruttwell–Lambert–Pronk–Szyld formulation](https://arxiv.org/abs/2205.15240), a strict double functor $P:\mathbb E\to\mathbb B$ needs fibrations $P_0$ on objects and $P_1$ on horizontal arrows. Source and target preserve the chosen lifts. Horizontal identities and composition must preserve cartesian arrows. Decide separately whether they preserve the **chosen** lifts.

**First comparison.** Use the [two span tests](#middle-interface). Try changing the base or restricting the allowable changes of interface. For a path base, define what happens to intermediate vertices under composition, and check associativity and the empty path. Recovering the old exterior span after forgetting the path is a further comparison. A repair that removes every noninvertible test map has limited scope.

### P8. Decomposition intercategories

Study two possible weak compositions of basic cells, with an independently specified strict transversal direction. One candidate takes composition along a shared boundary and substitution of presentations as the weak directions, with retypings transversal. Another takes two gluing operations and asks how refinement squares act on them. For each candidate give the three sorts of arrows, the three types of faces and the cubes. If substitution starts with a list of inputs, exhibit the passage to a binary composition and test what it forgets about occurrences.

In the [Grandis–Paré convention, §1](https://arxiv.org/abs/1412.0144), the mixed comparison has direction

$$
(a\circ b)\bullet(c\circ d)
\ \longrightarrow\
(a\bullet c)\circ(b\bullet d).
$$

Specify this cube, the three mixed unit comparisons, transversal naturality and the compatibility diagrams for associativity and units. Compare morphisms that preserve the structure strictly, invertibly or by directed cells with consistent variance.

**First comparison.** Test [correlated alternatives](#mixed-interchange) and the [cut and substitution comparison on retained diagrams](../decomposition-equipment/equipment/cut-substitution/source/theorem.md). Which comparisons have the right boundary to be an interchanger? Does the third operation merely act by functors on the other two? The latter case suggests P5 before introducing cubes.

### P9. Decomposition with partial assembly and shared evidence

Associate to a shape a family of local records, a domain of compatible tuples, and an assembly map or relation to whole records. Specify the joint domain by matching constraints or a limit diagram. Substitution compares the domain obtained in stages with the domain for the flattened shape. Compare inclusion, equality, a surjection of witness sets, and equivalence of groupoids of witnesses.

**First comparison.** Two subassemblies may use the same hidden choice. Forgetting it separately can admit an incompatible pair. Order boundary summaries by recoverability. Does a least informative summary exist that makes staged assembly exact for a specified collection of contexts? Test whether the same boundary suffices after substitution of a third component. Compare [exact assemblies](../decomposition-equipment/equipment/exact-assemblies/) with cover descent and constraint projection.

### P10. Refinement of presentations under changes of vocabulary

Compare three carriers at a fixed interpretation. A repertoire records which objects can be expressed. A presentation retains primitive names, equations and substitutions. A category of interpretations also retains the comparison maps on evidence. Ask which inclusions of repertoires lift to interpretations on generators respecting all relations. For a change of semantic signature, specify the forward translation and reverse action on models separately.

**First comparison.** Test finite generation under direct and inverse image, then faithfulness and fullness on actual comparison maps. Test exposure of a boundary that was visible only up to symmetry separately from adjoining a fresh parameter. See [finite repertoires](#finite-repertoires) and [symmetry and exposure](#symmetry-and-exposure). The relevant general questions concern closure of a chosen mathematical class and the comparison functors between its members.

### P11. Dependent refinements with checked assembly

A partial presentation of a goal consists of a context, a telescope of remaining obligations and evidence for the goal under those obligations. An extension replaces an occurrence with a checked partial construction and substitutes its evidence through all later obligations that depend on it. Determine when the resulting category supports reindexing, and which exchanges of independent extensions hold literally, up to conversion, or by a specified comparison.

**First comparison.** For $\Sigma_{a:A}B(a)$, compare solving the first hole with merely restricting the admissible choices of $a$. Require a derivation under the holes. A function out of the empty set of completed solutions tests no term. Compare the [dependent proof-state construction](https://arxiv.org/abs/1703.05215) with the [structure of declared problems](../language-workbench-explorations/research/dec08-09/the-structural-mathematics-of-declared-problems/Manuscript.tex).

### P12. Strategies over refinement categories

Choose admissible elementary extensions, observable histories, a completion predicate and any environmental moves. Index each continuation by the resulting presentation. Distinguish refining a policy by pruning alternatives, improving its guarantee under a fixed observation regime, and improving the procedure used to discover it. Each gives different maps between strategies.

**First comparison.** Try composing strategies by substitution into dependent residual goals. Does the first strategy supply every observation the second uses? Does it preserve a successful continuation for each possible outcome? Compare existence of a successful extension, uniform choice, and eventual discovery by a scheduler. Use the [hidden edge](active-refinements.md#can-the-chooser-see-enough-to-succeed) and [dependent continuation](#dependent-continuation) tests.

## Parts, covers and common refinements

The common question is whether two presentations of one whole admit a third that refines both. Existence, a preferred common refinement and a universal one are different demands.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| A1. Partition lattices | Equivalence relations on a fixed carrier. Order partitions from coarse to fine by block containment. | Nonempty block intersections give the least common refinement in this convention. Impose a permitted block family and test closure under intersections. |
| A2. Indexed covers and refinement maps | A fine family chooses, for each member, a coarse member containing it. The choice is arrow data. | A fine set lying in an overlap has two possible destinations. Compare the category of choices with the preorder of existence. |
| A3. [Sites and sheaves](https://stacks.math.columbia.edu/tag/00VL) | Covering families or sieves specify locality. The sheaf condition identifies whole sections with matching families. | Separate existence of local witnesses, agreement on overlaps and unique global assembly. Replace equality on overlaps by specified isomorphisms and test descent. |
| A4. Subobject lattices and quotient diagrams | Subobjects combine by joins when these exist. Quotient maps instead expose observations of the whole. | For a group with normal subgroups $M,N$, test injectivity and surjectivity of $G\to G/M\times G/N$ separately using $M\cap N$ and $MN$. |
| A5. Products, coproducts and extensive categories | Universal projections, injections and, for finite extensivity, equivalences between products of slices and slices over coproducts. | When does a map into a sum canonically split its source? Compare a tagged alternative with an independently accessible pair. |
| A6. [Refinement monoids](https://arxiv.org/abs/1606.03862) | In a commutative monoid, an equality $a+b=c+d$ admits a matrix with row sums $a,b$ and column sums $c,d$. | With all margins equal to one in the naturals, both permutation matrices work. Which extra structure could select one compatibly with symmetry? |
| A7. Factorisation categories of a fixed arrow | Objects are $f=hg$. A map of middles $u$ satisfies $ug=g'$ and $h'u=h$. | Compare changing the middle object with inserting an extra factor. Determine which maps of middles arise by regrouping longer strings. |
| A8. Orthogonal, weak and [algebraic weak factorisation systems](https://arxiv.org/abs/math/0702290) | Distinguished left and right classes, with unique or merely existent diagonal fillers. Algebraic versions supply structured factorizations and lifting operations. | Test whether a chosen two-stage factorisation is functorial under squares. What information about other admissible cuts would the choice suppress? |
| A9. [Structured decompositions](https://arxiv.org/abs/2207.06091) and tree decompositions | A shape indexes bags and their overlaps. Assembly uses the diagram, often a colimit. Tree width constrains the sizes of bags. | Replace one bag by two and check incidence, the connectedness of each vertex’s occurrences and the width bound. Equal colimits need not have equal width. |

## Operations and arities

Arity describes the slots of one operation. A composition direction describes which cells can be pasted. Increasing one does not add the other.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| B1. Planar coloured operads and nonsymmetric multicategories | Ordered profiles, operations, unary identities and substitution by occurrence. Specify whether empty profiles are allowed. | Compare two equal colours in different slots. Does evaluation identify a left expansion with a right one? |
| B2. Symmetric and cartesian multicategories | Permutations reindex inputs. Cartesian structure additionally allows weakening and contraction with compatibility laws. | Distinguish permuting two resources, using one twice and discarding one. Which acts on witnesses and which only preserves outputs? |
| B3. Representable multicategories and monoidal categories | Universal operations represent input strings, compatibly with substitution in surrounding contexts. | Compare representing an isolated multihom with replacing the same list inside every larger operation. Check the empty list independently. |
| B4. [Generalised $T$-multicategories](https://arxiv.org/abs/math/9901139) | A cartesian monad fixes the shape of inputs and its multiplication flattens shapes. | Change finite lists to paths in a graph. Which interface matching conditions can now be expressed before an operation is chosen? |
| B5. [Polynomial functors and polynomial monads](https://arxiv.org/abs/0906.4931) | A diagram $I\leftarrow E\to B\to J$ gives input colours, positions, operations and output colours. Dependent products require the relevant exponentiable maps. | Test retention of positions under substitution. Does a shared variable impose a constraint beyond an independent product of positions? |
| B6. [Polynomial trees](https://arxiv.org/abs/0807.2874) and free operations | Decorated nodes with specified input slots, grafts, and a tree with one edge and no vertices. | Separate an identity tree, a unary generator and a nullary generator. Check the [unit-sensitive repair](../decomposition-equipment/unital-repair/full-unital-repair-source-and-evidence-20261101/) before using a vertex count as an invariant. |
| B7. [Dendroidal sets](https://arxiv.org/abs/math/0701293) and dendroidal Segal objects | Trees index diagrams of operations. Segal conditions compare data on the tree with compatible data at its vertices. | Compare inner edge contraction with an active cut of a linear list. Which tree symmetries survive a passage to lists? |
| B8. [Operadic categories](https://arxiv.org/abs/1812.01750) | Morphisms carry abstract fibres representing the pieces of a contraction, with laws for iterated fibres. | Identify the fibre of a composite and compare to a substitution tree. Test a map with several fibres before restricting to the unary case in D7. |
| B9. [Feynman categories](https://arxiv.org/abs/1312.1269) | Elementary objects, tensor decompositions and a hereditary condition on morphisms, with isomorphisms retained. | Can every map into a tensor of elementary outputs be recovered by tensoring maps into those outputs in the required groupoid sense? Try a shared input. |
| B10. [Polycategories](https://arxiv.org/abs/2106.15042) | Multiple inputs and outputs with cut along a matching output and input. | Compare single-wire cut with simultaneous gluing along two wires. Which composites require a different class of allowed graphs? |

## Wiring and gluing

These models differ over whether two components share an object, share only a value, or have two independent copies. Specify which equality of diagrams the semantic interpretation respects.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| C1. Spans and relations | A span retains an apex of certificates. In sets its image relation remembers which boundary pairs have support. | Give a pair two certificates and compose with a second span. Compare pullback multiplicities with existential relational composition. |
| C2. Cospans, [decorated cospans and corelations](https://arxiv.org/abs/1703.09888) | Pushout gluing identifies specified feet. Decorations can retain internal structure. Corelations use a chosen factorisation to discard excess apex information. | Test two finite-set cospans differing by one isolated apex element. Which observers can detect it after composition? |
| C3. [Adhesive categories](https://arxiv.org/abs/1103.0600) | Pullbacks and van Kampen pushouts along monomorphisms constrain the relation between gluing and restriction. | Check a pushout along an inclusion, then replace the inclusion by a quotient. Which step of the stability or reconstruction argument loses its hypothesis? |
| C4. [Wiring-diagram operads](https://arxiv.org/abs/1408.1598) and their algebras | A wiring operation specifies how boxes are plugged together. An algebra interprets the wiring. | Hold the wiring fixed and vary the interpretation. Can a port be copied, hidden or fed back in both interpretations? |
| C5. [PROPs](https://arxiv.org/abs/1505.00048) | Tensor and sequential composition of operations on lists of ports, with permutations. | Can a parallel split followed by a joint merge be expressed independently of its serial ordering? Test whether a proposed quotient respects tensor as well as composition. |
| C6. [Dioperads, properads and wheeled properads](https://arxiv.org/abs/2109.06231) | Directed trees, connected directed acyclic graphs and directed graphs admitting wheels give different substitution shapes. | Progress from one connecting edge to two parallel connecting edges, then to a directed loop. Identify the first admissible shape in each formalism. |
| C7. [Cyclic and modular operads](https://arxiv.org/abs/2109.06231) | Cyclic operations remove a preferred output. Modular operations also support contraction of two legs of one operation, with the relevant genus data. | Compare re-rooting a labelled tree with gluing two free legs of that tree. Which step needs a new operation? |
| C8. Traced and [guarded traced categories](https://arxiv.org/abs/1802.08756) | A trace closes a matching input and output. Guarded versions restrict the permitted feedback. | Compare immediate self-reference with feedback through a delay. Which semantics ensures existence or uniqueness of an actual run? |
| C9. [Double-pushout rewriting](https://arxiv.org/abs/1807.00785) | A rule records a replacement and the interface it preserves. A match must admit the relevant complement and gluing. | Try deleting a vertex with an unmatched incident edge. Then compare two individually legal rewrites that compete for the same preserved part. |

## Cuts and factorisations

Here the decisive comparison is between a flat witness and a compatible family on a specified subdivision. The shape of the subdivision, treatment of units and meaning of uniqueness are part of the structure.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| D1. Category nerves and Segal spaces | A simplex is determined strictly, or up to the relevant equivalence, by a composable string of principal edges. | Take two graphs with the same induced singleton pieces and different cross edges. What prevents reconstruction from principal edges alone? |
| D2. [Decomposition spaces and 2-Segal sets](https://arxiv.org/abs/1512.07573) | Active–inert pushouts become homotopy pullbacks, or pullbacks of sets. Compatible cuts retain intermediate edges and witness data. | Check both diagonals of a quadrilateral and then compatibility in higher degrees. A unique assembly from matching cuts does not pick a preferred cut of a whole. |
| D3. [Complete, locally finite and Möbius decomposition spaces](https://arxiv.org/abs/1512.07577) | Completeness controls degeneracy via a monomorphism. Finiteness and length hypotheses govern counting and inversion. | Test a nonidentity idempotent in a finite monoid. Each fixed degree is finite but the same long edge has arbitrarily long nondegenerate factorisations. |
| D4. [Decomposition categories](https://arxiv.org/abs/1708.02570) (§9.8) | Categories of witnesses in each degree admit noninvertible arrows. The cut comparison operates on arrows too. | Compare the core of a category containing $0\to1$ with two isolated objects. What would reconstruct the lost direction? See P3–P4. |
| D5. [Restriction species and directed restriction species](https://arxiv.org/abs/1708.02570) | Structures restrict to subsets, or to suitable convex subposets in the directed version. Layerings give cuts. | Compare deleting the middle point of a chain with restricting to an interval. What data about order and cross-layer structure are still available? |
| D6. [Sesquicartesian fibrations](https://arxiv.org/abs/1708.02570) (§9) | Over finite ordinals including the empty one, combine cocartesian lifts, cartesian lifts over convex maps and Beck–Chevalley compatibility. The identity-extension condition enters the decomposition construction. | Exhibit the square for subdividing an interval inside a larger ordinal. Check the extra pullback condition independently of lifting. Compare this base of shapes with the base of types in P1. |
| D7. [Unary operadic categories with the blow-up axiom](https://arxiv.org/abs/2312.00756) (Theorem 7.1) | Upper décalage gives a presentation of 2-Segal sets. Unary means one abstract fibre per map. | Translate a marked binary cut and a three-piece refinement in both directions. Is a chosen class of admissible maps recoverable on the operadic side? |
| D8. [Augmented stable double categories](https://arxiv.org/abs/1609.02853) (Theorem 6.1) | Stability recovers squares from specified adjacent boundaries. Augmentation and the generalised Waldhausen construction give a presentation of unital 2-Segal sets. | Compare a stable square filler with a cartesian restriction of a horizontal arrow. The boundary data quantified over in the two problems differ. |
| D9. [Stable augmented double Segal objects](https://arxiv.org/abs/1809.10924) | A homotopical version with Segal conditions in two directions, stability and augmentation. | In the specified model structures, follow an automorphism of a cut through the comparison. Which parts of the set-level inverse must be derived? |
| D10. [Invertible nonsymmetric ∞-operads](https://arxiv.org/abs/1709.09935) (§4.4) | Walde’s comparison relates 2-Segal spaces to operads with invertible composition comparisons. | Apply the test to a free ternary generator with no binary operations. Can it be cut as requested? Distinguish invertibility of the comparison from an inverse for each individual operation. |
| D11. [Algebra objects in spans](https://arxiv.org/abs/1905.06671) | A multiplication span $X_1\times X_1\leftarrow X_2\to X_1$ carries the intermediate witness. Higher data express coherence. | Replace the span first by its support, then by cardinalities where defined. Which equalities of aggregate counts conceal different witness spaces? |
| D12. [Relative 2-Segal spaces](https://arxiv.org/abs/1611.09234) | Additional simplicial data over a 2-Segal base with relative cut conditions can encode an action on another class of objects. | Keep a distinguished residual obligation at one end of a sequence of cuts. Test the action law against refining the base twice. |
| D13. [Factorisation intervals](https://arxiv.org/abs/1512.07580) | Localise the decomposition problem at a given long edge together with its subdivisions. | Compare what can be recovered from the interval of one whole with what requires compatible identifications between intervals of different wholes. |
| D14. [ULF functors](https://arxiv.org/abs/2212.09060) and [CULF maps](https://arxiv.org/abs/1512.07573) | Compare unique lifting of factorisations with the simplicial condition of cartesianness on active maps, including degeneracies. | Fix the concrete starting whole before lifting. Compare [forgetting graph edges](active-refinements.md#can-the-chooser-see-enough-to-succeed) with forgetting which vertices occupied a block. |

## Transport and interchange

Each row specifies a different place for the base or for the second composition. A translation needs to identify the source, target and chosen universal maps on both sides.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| E1. Grothendieck fibrations, opfibrations and bifibrations | Universal lifts into a fixed target, out of a fixed source, or both. A cleavage makes choices. A splitting makes them strictly functorial. | Try both lift directions after restricting each fibre to finitely generated objects. See [finite repertoires](#finite-repertoires). |
| E2. [Fibered multicategories](https://arxiv.org/abs/2201.01967) | Pisani’s indexed families, operations over base maps and special squares implement pullback reindexing of arities. | Mark two equal occurrences separately and reindex a family along a noninjective map. Check which additional triangles would implement contraction. |
| E3. [Symmetric multicategories over pullback squares of finite sets](https://arxiv.org/abs/2409.10150) | A sum-preserving discrete double fibration organises operations by fibres of finite functions. | Recover an operation on a singleton output family, then permute its inputs. Compare to the one-object virtual presentation, whose native inputs are ordered. |
| E4. [Virtual double categories](https://arxiv.org/abs/0907.2460) | Tight arrows act on boundaries. Multicells have a path of loose inputs and one loose output. Substitution pastes the cells. | Retain a primitive three-input witness while withholding binary aggregates. What survives if only the category of unary squares is recorded? |
| E5. [Fibrational virtual double categories](https://arxiv.org/abs/2410.06792) | Restrictions give universal factorisation for cells of all arities. The unary part projects to pairs of endpoints. | Derive the transport of a witness by restricting each input and factoring into the restricted output. Check the nullary case. |
| E6. [Virtual equipments](https://arxiv.org/abs/0907.2460) (§7) and [marked decomposition equipment](../decomposition-equipment/equipment/double-category-core/source/theorem.md) | Universal horizontal units and restrictions, with designated admissibility and exactness in the repository model. | Test the identity operation on one slot, an arbitrary nullary witness and the universal cell for an empty string separately. Which markings are preserved? |
| E7. [Framed bicategories or ordinary equipments](https://arxiv.org/abs/0706.1286) | Horizontal composition together with endpoint lifting, equivalently the appropriate companion and conjoint structure. | Compare representing every string with adjoining formal composites. Does completion create new refinements between old marked objects? See [ordinary completion](../decomposition-equipment/equipment/ordinary-completion/). |
| E8. [Augmented virtual double categories](https://arxiv.org/abs/1910.11189) | Also allow cells with empty horizontal target. The comparison with virtual double categories changes when all horizontal units exist. | Which output-free compatibility tests can be expressed before adding units? Verify what changes on passing to the unital case. |
| E9. [Discrete double fibrations](https://arxiv.org/abs/2101.06734) | Discrete lift data over a double base admit a description by span-valued data. | Introduce a nonidentity vertical comparison over a base identity. Does the discrete lift hypothesis still hold? Compare E3 and E10. |
| E10. [Double fibrations](https://arxiv.org/abs/2205.15240) | Fibrations at the object and arrow levels are coupled by the double structure. Horizontal base arrows may have nontrivial data over them. | Compare an ordinary index with only horizontal identities to a base with genuine horizontal arrows. Test horizontal composition and units independently in P7. |
| E11. Duoidal categories | Two monoidal structures with directed interchange and mixed unit maps. This supplies a small case of [intercategory structure](https://arxiv.org/abs/1412.0144). | Compare a common branch choice with two independent choices. Test nullary cases before trying to reverse interchange. |
| E12. [Intercategories](https://arxiv.org/abs/1412.0144) | Two weak compositions and a strict transversal one, connected by comparison cubes. | Compare [spans of cospans and iterated spans](https://arxiv.org/abs/1412.0212) (§§6.4 and 6.2 respectively). Which pastings force an orientation on morphisms? See P8. |
| E13. Strict double and higher fold categories | Iterating internal category structure introduces independent directions with strict interchange. | In a square of operations compare the two composites literally. If only a noninvertible comparison exists, identify precisely what strict interchange would equate. |
| E14. [Cartesian bicategories and elementary existential doctrines](https://arxiv.org/abs/2106.08142) | In the relational setting a doctrine records predicates and substitution with logical operations subject to specific laws. | Start with one endpoint fixed in a virtual equipment. Which hypotheses supply finite meets, existential adjoints, Frobenius and base change? Which parallel witnesses disappear on passage to a poset? |

## Presentations, histories and evidence

When refinements compose, the resulting arrow may remember all, some or none of the intervening choices. Specify the equality on arrows before asking whether the structure is thin or ordered.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| F1. Refinement preorders and poset reflections | Existence of an extension, then identification of mutually reachable objects. | Identify what is lost first by suppressing parallel arrows and then by identifying objects. Can a policy still name the occurrence to expand? |
| F2. [Forest and tuple refinement categories](../decomposition-equipment/foundations/witnessed-calculus/witnessed_decompositions/Results_Workstream_B.txt) | A forest records a replacement per original leaf. Evaluation can identify targets while distinguishing the replacement tuples. | Compare forming refinement arrows after quotienting witnesses with quotienting the original arrows. Test fullness on fixed source and target objects. |
| F3. Categories of elements over active maps | Ordinal maps retain the partition into blocks even if the fine simplex alone does not. | Compare the [two refinements of an idempotent](active-refinements.md#what-does-an-arrow-remember) with F2. Which identifications appear if block maps are erased? |
| F4. Path categories, trace monoids and event structures | Paths remember schedules. Traces identify swaps of independent moves. Event structures record enablings or causes and conflict. | Compare two independent grafts with two writes to one shared hole. Is independence fixed by labels or does it depend on the current presentation? |
| F5. Rewrite categories and higher rewriting | Generators change presentations. Relations between paths or higher cells compare derivations. | Two reductions have the same normal form. Is an actual joining derivation retained, and do different joins agree under insertion into a context? |
| F6. [Type refinement systems](https://arxiv.org/pdf/1310.0263) | A functor sends refined types and their derivations to underlying types and terms. A derivation over a given term remains a chosen arrow. | For a composite term, compare existence of a derivation with factorability through a prescribed intermediate refinement. Test fibration hypotheses separately. |
| F7. [Categories with families](https://arxiv.org/abs/1112.3456) and comprehension | Context extension represents a context together with a dependent term. Reindexing acts on types and terms. | Compare substitution into a later goal with weakening the entire list of goals. Which equalities are strict, and which require chosen isomorphisms? |
| F8. [Dependent proof refinement](https://arxiv.org/abs/1703.05215) | Proof states carry telescopes and evidence. Multiplication substitutes subproof states. Rules and tactical computations have distinct substitution requirements. | A blocked rule becomes applicable after instantiation. Separate preservation of valid evidence from replication of the earlier tactical decision. |
| F9. [Institutions](https://courses.grainger.illinois.edu/cs522/sp2016/InstitutionsAbstractModelTheory.pdf) | Signature change translates sentences and reduces models in opposite directions while respecting satisfaction. | Give a true sentence one proof in one interpretation and two in another. What comparison beyond satisfaction would preserve named evidence? |
| F10. [Partial declarations across interpretations](../language-workbench-explorations/research/dec08-09/refinement-of-partial-mathematical-declarations-across-interpretations/Manuscript.tex) | A change can resolve an unknown interpretation, restrict an authorised alternative or supply evidence. | Hold the resulting set of alternatives fixed. Does an old choice still have to extend? Compare a restriction of permission with a resolution of uncertainty. |
| F11. [Semantic completion by models, theories or presentations](../semantic-synthesis-explorations/research/conservative-mathematical-comparison/dec08-09/native-structure-and-composition/semantic-formulations-of-artifact-completion/Manuscript.tex) | Constraining models, extending a vocabulary, and factoring through a better description change different objects. | Add a definition that was already implied. Compare with acquiring evidence that actually excludes a model. Which refinement order registers each change? |

## Behaviour, information and cost

Fix the observers, permitted contexts, quantifiers over interaction and time horizon. The same replacement may refine one order and fail another.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| G1. Trace inclusion and contextual preorders | Possible observations of complete or partial runs, possibly tested in every admitted surrounding context. | Compare choosing between two continuations before or after a shared action. Can a client observe refusal or deadlock even if the completed traces agree? |
| G2. [Simulation, bisimulation and modal refinement](https://arxiv.org/pdf/2402.00966) | Stepwise matching, two-sided matching, or separate obligations for permitted and required transitions. | Remove one permitted transition, then remove a required one. Compare the local relation with inclusion of sets of implementations. |
| G3. [Open maps and path lifting](https://www.brics.dk/RS/94/7/index.html) | A specified path category determines which extensions admit a lift. A span of open maps can compare systems. | Require a lift to exist, then require uniqueness. Does the same nondeterministic implementation pass both tests? Compare D14. |
| G4. [Alternating simulation](https://arxiv.org/pdf/1210.2450) and [assume–guarantee refinement](https://arxiv.org/abs/2103.13743) | Inputs controlled by the environment and outputs controlled by the implementation have different obligations. Contracts separate assumptions from guarantees. | Let a replacement satisfy its guarantee by refusing a previously allowed input. Check substitutability against the old environments. |
| G5. Predicate transformers and refinement calculus | A postcondition is sent to a precondition. In a total-correctness reading, a larger sufficient starting region for every postcondition gives a stronger guarantee. | Compare a diverging branch under partial and total correctness. Fix whether nondeterministic choice is existential or universal before ordering the transformers. |
| G6. Galois connections and abstract interpretation | An abstraction and concretisation compare description orders. Soundness of an abstract step is weaker than exact commutation with a concrete step. | Abstract after each of two refinements, then only after both. Check whether a correlation erased at the halfway point creates a spurious solution. |
| G7. Observation kernels and identifiable quotients | Two candidates agree when every admitted experiment induces the same observation law. More experiments can split a class. | In the [hidden scalar cascade](README.md#which-refinements-can-be-chosen-and-composed), compare a new sensor with more repetitions of the same measurement. Which target parameter becomes identifiable? |
| G8. [Blackwell comparison of experiments](https://arxiv.org/abs/1701.07602) | For finite channels on the same states, a state-independent stochastic postprocessing can simulate the less informative signal. | Two distinct noise levels can separate the same states yet give different decision risks. Compare garbling with equality of the partition in G7. |
| G9. [Markov categories](https://arxiv.org/abs/1908.07021) and conditional independence | Stochastic processes compose with explicit copying and discarding. Conditioning and independence have separate hypotheses. | Compare copying one random draw into both parts with sampling twice. Which joint measurements distinguish identical marginals? |
| G10. [Quantitative predicate transformers](../contextual-composition/applications/quantitative-doctrine/Quantitative_Doctrine_Descent_and_Capability_Refinement.tex) | In the finite model, lower expectations retain distinctions between sets of possible probability distributions beyond Boolean guarantees. | Compare equality of enabled actions, equality of supports and equality of convex hulls of projected transition laws. Which one controls all lower expectations? |
| G11. Costed and resource-sensitive refinement | A comparison carries an ordered cost or resource bound together with the evidence it buys. Sequential and parallel aggregation can differ. | Compose latency bounds under serial execution, then permit overlap or a shared bottleneck. Can either bound be reused without changing its resource hypothesis? |

## Strategies and search

A strategy may be part of the constructed solution, a policy for extending a partial construction, or a procedure for discovering such a policy. For each candidate identify whose move is represented and which observations the continuation receives.

| Structure | What it records | Comparison to make |
| --- | --- | --- |
| H1. [Interaction structures](https://arxiv.org/abs/0905.4063) | At each state one party chooses a command, another supplies a legal response, and the pair determines a successor. | Compare a command with a protocol of several commands. Can the simulation respond uniformly to every legal reply? |
| H2. [Polynomial coalgebras](https://arxiv.org/abs/2312.00990) | For $P(X)=\sum_i X^{E_i}$, a coalgebra selects a position and a successor for each direction at that position. | Compare the tree of legal continuations with a coalgebra resolving a choice. Identify which moves belong to the observer and which to the constructor. |
| H3. [Selection functions](https://martinescardo.github.io/papers/royalsociety-selection.pdf) | A selector $(X\to R)\to X$ chooses against an evaluation of continuations. Products support sequential choice under specified preferences. | Compare selecting an actual witness with returning its optimal value. Do ties hide different residual obligations? |
| H4. [Concurrent games and strategies as event structures](https://arxiv.org/abs/1604.04390) | Polarities, causality and conflict constrain strategies. Interaction followed by hiding is a candidate composition for partial constructions. | Test whether two branches may depend on one another’s hidden choices. Does composition preserve receptivity to environmental moves? |
| H5. [Open games](https://arxiv.org/abs/1603.04641) | Strategy profiles, forward play, backward information and context-dependent best response. | Compare lowering cost with preserving incentives for each participant. The [finite strategic example](../contextual-composition/applications/strategic-refinement/Strategic_Refinement.tex) makes these separable. |
| H6. [Interaction trees](https://arxiv.org/abs/1906.00046) and resumptions | Return, silent steps and visible requests with response-dependent continuations. | Give two searches the same possible answers but different divergence or suspension behaviour. Which equivalence observes the difference? |
| H7. Backtracking search with local state | A choice point retains the assignments, constraints and outstanding goals necessary to resume another branch. | Compare copying only the visible goal list with restoring the shared substitution and delayed constraints. See [dependent continuation](#dependent-continuation). |
| H8. Observation-based policies and belief states | Histories that a policy cannot distinguish must induce compatible choices. A proposed state summary must also support future updates. | Compare the existence of a winning action in every hidden state with a common winning action on the entire information set. Test the summary after one more observation. |
| H9. [Contextads, contentads and interactads](../contextual-composition/publications/interactads/Interactads.tex) | Separate required context and produced content. A mixed law controls how a result changes the next stage’s requirements. | Let the first step produce a variable number of requests instead of one. Which resource assignments transport through the next step, and do both associations agree on maps? |
| H10. [Causal frontier strategies](../contextual-composition/foundations/causal-joint-polynomial-feedback/Causal_Frontier_Strategies.tex) | The repository model combines variable arity, joint choices at a scope, and terminating recursive feedback. | Break a joint move into independent local moves. Which branch correlations, dependency restrictions or termination arguments disappear? |

## Comparison tests

These small calculations separate conditions used in the inventory. Their scope is the stated model. Links in the candidate sections give the surrounding theories.

### Directed comparisons

**P3–P4.** Take the strict monoidal poset $(\mathbb N,\leq,+,0)$. Its simplicial bar construction has $X_n=\mathbb N^n$ ordered componentwise. The middle face in degree two adds the two entries. The coarse object $1$ has a directed comparison $1\leq 1+1$ with the composite of the fine pair $(1,1)$. The corresponding equality or isomorphism comparison does not exist.

Can the comparison be made exact by restricting the pair along $1\leq 2$? The pairs below $(1,1)$ summing to $1$ are $(1,0)$ and $(0,1)$. Neither dominates the other. A cartesian lift for the addition functor would have to dominate both while still summing to $1$. Thus even this Segal example distinguishes a directed comparison, a choice among exact replacements and a universal restriction.

### Middle interface

**P5–P7.** Project spans of sets to the double category with functions as vertical arrows, one horizontal arrow per ordered pair of sets and one square per compatible pair of vertical boundaries. With pullback composition of spans, consider two singleton spans between singleton sets. Change only the common middle set along $q:S\to 1$.

Each cartesian restriction has apex $S$. Their composite has apex $S\times_S S\cong S$. Over the unchanged outside pair the original composite has apex $1$. For a two-element $S$ the comparison $S\to1$ is not invertible, so the pasted square over an identity cannot be cartesian.

Test the unit separately. Restricting the identity span along $(q,q)$ gives apex $S\times S$, whereas the new identity has apex $S$. The diagonal has two elements in its image out of four. Taking $S$ empty separates the tests further. The diagonal is then invertible while the composition comparison still fails. Compare the [finite-span boundary calculations, §4](../decomposition-equipment/equipment/exact-assemblies/source/theorem.md).

### Mixed interchange

**P8–P9.** On sets take horizontal product and vertical disjoint union. The comparison

$$
(A\times B)+(C\times D)\longrightarrow (A+C)\times(B+D)
$$

keeps the tags of the two outputs equal. With four singletons the image has two of the four target elements. With $A,D$ singletons and $B,C$ empty, the source is empty and the target a singleton, precluding even a function in reverse. Thus the direction matters independently of the coherence checks. This is a test for the two operations alone. A third composition and its faces would have to be exhibited separately.

### Finite repertoires

**P10, E1.** Index finite subsets by their ambient sets. Over $f:I\to J$, allow an arrow from $S$ to $T$ exactly when $f(S)\subseteq T$. The image $f(S)$ gives a forward universal lift since $gf(S)\subseteq U$ exactly when $g(f(S))\subseteq U$. A backward universal lift at $T$ must have underlying subset $f^{-1}(T)$, since it must contain every qualifying singleton and can contain nothing else. For $\mathbb N\to 1$ and $T=1$ it falls outside the finite class.

This test uses only finite sets of names inside arbitrary sets. For generators closed under operations the corresponding question is finite **generation** of an inverse image. It requires a separate argument for each algebra of expressions.

### Symmetry and exposure

**P9–P10.** For a set $U$ of two elements, an unordered pair of distinct elements is fixed by the transposition. Neither possible first element is fixed. Thus there is no relabelling-equivariant choice of first element from the unordered pair. A marked pair has two possible lifts of that input. Adding an unrelated parameter would not enforce that the parameter belongs to the pair on larger sets.

For maps of evidence, compare the identity and swap on the functor $X\mapsto X^2$. They act on the same object assignment, are distinct on unequal coordinates and agree after projection to unordered pairs. An inventory of expressible objects alone cannot decide equality of comparison maps.

### Dependent continuation

**P11–P12.** Let $A=\{0,1\}$, $B(0)=\varnothing$ and $B(1)=\{*\}$. Either first choice yields a well-formed residual obligation for $\Sigma_{a:A}B(a)$. Only the second can finish. A search committing to zero loses the solution. A search retrying one must replace the residual obligation as well as the value of the first hole.

Now let the search for $B(0)$ diverge in individually terminating steps. A fallback that waits for reported failure will never try one. Fair interleaving reaches a finite successful second branch if both branches remain enabled and independently resumable. Neither observation follows from soundness of substitution.

## First investigations

The [draft contracts](contracts/README.md) give each of the following investigations its own scope, mathematical obligations and tests. All five remain proposals.

| Starting point | Mathematical output to seek | What would change the direction |
| --- | --- | --- |
| P3–P4 with F2 and D4 | A comparison between occurrence substitutions and the category over active maps, first for sets, then for directed witness maps. | If directed comparisons require choices of lifts, identify the needed class of maps or retain the full category of choices. |
| P5–P7 with E5–E10 | A criterion for reindexing to preserve horizontal composition and units over an explicitly chosen base. | If endpoint pairs lose necessary middle data, compare a base retaining paths with a weaker law allowing a directed comparison. |
| P8–P9 with E11–E13 | A worked system of faces, interchangers and unit maps on a single family of shared-boundary diagrams. | If one direction acts only by reindexing, identify the indexed structure it actually supplies. |
| P1–P2 and P10 with F9–F11 | A comparison of marking, changes of signature, and replacement of named generators at both object and map level. | If a proposed inverse image leaves the admitted class, distinguish changing the class from restricting the allowed maps. |
| P11–P12 with G3 and H1–H10 | Conditions for a successful continuation to descend through a change of observation and compose with the next refinement. | If paths lift but a policy cannot choose uniformly, identify the missing observation or change the success guarantee. |

Start with P3–P4 if the goal is to extend the discrete comparison already in this project. Start with P7–P8 if the question is whether interface change supplies enough structure for a second or third composition. Neither investigation depends on a general theory of strategies.
