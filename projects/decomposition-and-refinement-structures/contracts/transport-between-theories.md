# When does a comparison between decomposition theories support further work?

**Adopted programme v0.1 · 13 December 2026 · All obligations open.** [Project](../README.md) · [Organizing theories of decomposition](../organizing-decomposition-theories.md) · [Acceptance rules](README.md#proposed-acceptance-rules)

A calculation in one theory gives a refinement of a whole. Another theory is supposed to say which part can now be replaced, and to return a witness for the revised assembly. Does the first calculation supply enough information for the second? Could the answer change if the next operation were to regroup the same parts, change an interface or use the same witness twice?

The principal return is a way to **derive what further work survives translation**. It must apply when the missing structure is unknown, not just compare two fully supplied solutions. Recover the relevant operations where possible. Where they are underdetermined, identify how the ambiguity affects a subsequent use and which additional observations would resolve it. Recovering the entire original theory is a stronger, different demand.

This contract leaves the five [alternative drafts](README.md) independent and unadopted. It does not prescribe a framework. The two passages below discard different data from a possible common model. No such model is promised.

**Build on and credit prior work (G).**

This responsibility applies to every obligation and partial result, whether or not it names a source. Before choosing what to prove, identify and check the closest relevant results in this project, neighbouring work, and the literature. Test the strongest applicable result against the actual inputs, witnesses, and permitted uses. Reuse what it supplies. If it already answers the question, credit that answer; otherwise state what remains and why the earlier result does not settle it.

In each manuscript, cite the relevant statement or construction where it is used or compared. Distinguish inherited results and methods, independent recoveries, and new contributions. State any material comparison that could not be checked. A search that found no precedent is not itself evidence sufficient to claim novelty.

**Opening investigation.** Regroup a decomposition with a marked occurrence, replace one part, then reuse the same named witness in two further assemblies. On one family with interacting types and multiple witnesses, compare what can be recovered from active refinements alone, binary counts alone and both together. Seek a criterion for when the staged use works or which extra observation repairs it. If the two passages do not inform each other, reopen the contract rather than count two unrelated results as success. This first test does not discharge the programme.

## What has to be recovered

Fix a presentation, the data retained from it and a family of permitted uses. A completion supplies the missing structure and identifies its retained data with the given records. Keep those identifications fixed when testing a named occurrence. Study changes of names separately. First distinguish inconsistent data from data admitting several completions. A law holding vacuously over no completions is not a recovery.

Use finite diagrams of cuts, replacements and changes of grouping, with no fixed bound on size or depth. Allow a later operation to refer to an earlier part or proof by name, and two branches to use the *same* earlier choice. Include units. Preserve the distinction between:

- an observable answer, such as whether a replacement is legal or how many assemblies result;
- the compatible witnesses, with the actual maps that restrict or assemble them;
- a translation acting on witnesses, including its effect on further refinements and changes of interface.

Declare the equality and the permitted observations for each claim. For hidden witnesses, compare their families over the observations by specified bijections respecting the uses in question. A bijection chosen separately after each test does not identify the shared witness. Specify when such comparisons can be chosen compatibly with relabelling. A policy that has to choose without seeing the hidden data needs its own information law; witness recovery alone does not establish such a policy.

## First investigation: the inverse of active refinement

Take sets finite in each degree, with no common size bound. The input is a contravariant diagram $P$ on finite nonempty ordinals and endpoint-preserving maps. Equivalently retain its category of elements *over* the active maps, as in the [working note](../active-refinements.md#what-does-an-arrow-remember). It remembers each grouping, not merely which presentations are comparable. A completion is a unital 2-Segal set with this active diagram: each triangulation must recover the same simplices by matching the actual triangle witnesses along their shared edges. The missing maps include restrictions to consecutive pieces. A proposed translation $p:P\to Q$ is natural on the retained maps.

**A. Recognition and ambiguity (M).** Give structural conditions on the retained data for existence of a completion, and describe the choices up to the comparisons above. Derive what forces the identities of parts across different wholes. A possible route starts from all subdivisions of each fixed long edge. How can a subinterval of one such family be identified with the family belonging to its part, compatibly with further restrictions? An account in terms of other data must still explain when these identifications are forced, ambiguous or impossible.

**B. Lifting a comparison (M).** For which completions on the source can a target completion make $p$ a genuine map? Establish that at least one compatible pair exists before asking which uses are preserved or reflected for *every* such pair. Between two fixed completions $p$ already specifies every component, so there is at most one lift. The problem includes finding compatible completions and determining which choices must stay open. Characterize when a single assignment works for a diagram of translations, including parallel routes with a prescribed equality. Do not select a fresh middle completion for each adjacent pair.

Both clauses must cover nerves of arbitrary finite categories and genuinely multivalued 2-Segal examples. Use the [fork and group tests](../organizing-decomposition-theories.md) to distinguish recovery of incidence from recovery of composition. Require a general criterion and a structural evaluation on both families. In the second family include the [ordered graph cuts](../../decomposition-equipment/equipment/f4-edge-forgetting-sources/F4_Edge_Forgetting_Sources/proof/F4_Edge_Forgetting_Theorem.md) with trivial interface category and arbitrary finite vertex bound. Induced pieces are renumbered in increasing order. Even two isolated vertices admit two placements over the same two singleton inputs and the same whole. Track placements through overlapping restrictions, nonconstant adjacency and arbitrarily many nonempty blocks. Ordinary compatible block replacements already assemble in a completed model. Test which record they produce and whether the retained data determine *its* next restriction.

An all-degree diagram is a mathematical input, not a finite file. Separate a theorem about it from any decision procedure. State the presentation, promises and resource bounds of an effective claim. A low-degree construction needs a proof that it recovers the supplied active diagram and proposed transformation at **all** degrees.

## A second passage: from witnesses to multiplicities

Here the inputs and output of each binary operation are known but the identities of its witnesses have disappeared. Start independently with a finite set of types, a subset of units and nonnegative integer counts $N_{ab}^c$. Require the sum of the units to act as identity on either side and the counts to satisfy

$$
\sum_x N_{ab}^x N_{xc}^d = \sum_y N_{bc}^y N_{ay}^d .
$$

Use arbitrary finite sizes and multiplicities. A realization supplies sets $W_{ab}^c$ of those sizes, unit identifications and bijections

$$
\coprod_x W_{ab}^x\times W_{xc}^d
\;\longrightarrow\;
\coprod_y W_{bc}^y\times W_{ay}^d
$$

coherent around the pentagon and with the units. Recover the incidence of types with the units rather than assuming it. This is the multiplication-span presentation. A proposed map of types sends units to units and positive entries to positive entries. Ask for maps of the corresponding witness sets commuting with the unit and regrouping maps. Separate arbitrary maps from bijections on witness sets. No numerical pushforward law is implicit.

**C. What can be used after counting? (M).** Derive the ambiguity relevant to reusing a witness after regrouping and to lifting a proposed map. Compare independent tree evaluation with two evaluations required to agree on a named intermediate witness. Establish structural criteria for when the latter use is forced, depends on a choice of realization, or is impossible. Give a criterion over the stated inputs and work out its consequences on a family with several interacting intermediate types and unbounded witness multiplicities. Adding disjoint copies or passive types to a one-type example does not qualify. Distinguish failure to realize a table at all. Permuting all candidate bijections and checking the pentagon is a finite baseline, not the requested explanation.

**Controls, not conjectures.** With one unit $1$ and one other type $a$, test whether $a^2=1+a$ admits coherent *set* bijections. For $a^2=|H|a$ with a nontrivial finite group $H$ labelling the witnesses, write $((aa)_x a)_y\mapsto(a(aa)_u)_v$. Test $(u,v)=(y,x)$ and $(u,v)=(x^{-1}y,x)$, including units. If both work, can active regrouping distinguish them at any degree? Can an actual restriction? State whether a single relabelling works across occurrences.

**D. One consequence across both passages (M).** Test joint realizability, not just separate consistency. Given the active data and the counts separately, with their edge types and units identified, determine when proposed recoveries can refer to the same operations and maps. Require this test on the interacting family in C, for a named further cut or shared witness, over arbitrarily large instances. Test whether information unnecessary in one passage becomes necessary after the other. Derive a common construction or obstruction that settles a family of further uses in *both*, or classify the incompatibility that prevents such transfer and give the corresponding separate criteria. The comparison must eliminate a substantive repeated derivation or predict a different permissible operation. Converting two completed objects into equivalent notation cannot do this work.

## Composition, repair and limits

**E. Stability under further work (M).** Give the rule for combining two successive recoveries and compare with direct recovery, with identity and three-stage coherence tests. Determine which conditions sufficient for a single operation remain sufficient under arbitrary admitted continuations. A criterion that merely takes all completed models and all continuations as an oracle does not suffice. In particular compare existence of a lift for each request with one earlier choice that supports them all. On failure, extract a distinguishing extension when finite separation is claimed. A difference invisible to every admitted use is not evidence of loss for that family.

**F. How much extra structure? (B).** Before choosing a repair, fix the allowed observations and order them by what can be recovered from them uniformly over the admitted models. Test restrictions revealing selected factors of a subdivision and observations following selected binary witnesses across reassociation. Determine when such additions suffice and prove a sharp lower bound or classify incomparable sufficient additions on unbounded families. If no allowed repair works, characterize that regime, show why every allowed repair fails and recover the corresponding positive boundary when the missing distinction is supplied. Retaining all original data is a control. No least repair is presumed.

## What would count as an advance?

**G. Challenge the target and check the result.** Before relying on a gap, try the strongest reductions to existing work. In particular:

- [Bergner et al., Proposition 1.6 and Corollary 1.7](https://arxiv.org/pdf/1609.02853#page=9) concern full low-dimensional simplicial data. Test exactly what is missing when only active maps are supplied. Compare [Forero, §§3.11–3.14](https://arxiv.org/pdf/2103.11508#page=18) on factorisation intervals and [Hackney–Kock, Theorem 7.1](https://arxiv.org/pdf/2210.11191#page=33) on CULF maps over a given simplicial space.
- [Marx–Mehta, Theorem 5.1](https://arxiv.org/pdf/2505.22832#page=26) compares 2-Segal sets and pseudomonoids in spans up to isomorphism. For the map-level comparison use [Dyckerhoff–Kapranov, Definition 3.3.5 and Theorem 3.3.6](https://arxiv.org/pdf/1212.3563#page=46) on unital 2-Segal sets and $\mu$-categories. Check what the equivalence requires before recovering anything from counts. Try reducing the counting problem to [finite bijective pentagon solutions, Theorem 1.1](https://arxiv.org/abs/2405.20406); account for varying intermediate types and all prescribed maps.
- Use the [graph quotient classification](../../decomposition-equipment/equipment/f1-f3-reviewed-closure-sources/f1_f3_recognition_20261031/recognition_theorem.md) and edge forgetting as known controls. Check which restrictions are supplied in [Gálvez-Carrillo, Kock and Tonks, §§10–11](https://arxiv.org/pdf/1708.02570#page=40) before appealing to full faithfulness over a base. [DC](directed-refinements.md) starts with a simplicial object; [MV](marked-vocabularies.md) assumes genuine structures and a map. Ask what the inverse comparison would actually supply to one of those questions. [DF](double-fibrations.md), [IC](intercategories.md) and [RS](dependent-strategies.md) test different demands on transport, interchange and choice. No result passes to them without matching those demands.

Treat these as starting comparisons, not a novelty finding. If an import settles a proposed step, credit it and reassess the remaining consequence. If it settles the whole target, stop for reconsideration rather than adding an arbitrary parameter. Compare recovering full structure with deriving only the operations needed by an independently specified use. Require a case where the distinction changes what can be concluded or what must be provided, or a theorem explaining why it collapses on the stated class.

Follow the [evidence and review rules](README.md#proposed-acceptance-rules). Independently reconstruct one passing and one failing comparison from the primitive data, including a staged use. Challenge the strongest claimed scope and the closest import. Keep finite diagnostics separate from proofs.

**Completion.** A–E are required together, F needs one of its stated outcomes and G applies throughout. A negative instance is not a classification. A solution for nerves, a finite sweep, a count of final answers or a single successful translation is partial. Reopen the affected claims if the observed data, witness equality, allowed continuations or input promises change. Record a narrower successor as an amendment, not a discharge of the original question.
