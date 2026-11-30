# Constructing and learning consumer-preserving crossings

A translation can be short once the right context is available, while finding that context contains most of the original problem. A useful comparison must construct the context, build the translations, check their composition, and give an ordinary implementation the same information and preservation obligation.

This note supplies two constructive answers at explicit interfaces. A shared residual quotient of finite processes gives translations that preserve every future consumer observation. Learned affine frame generators give invertible translations after arbitrary event histories. A finite comparison includes construction and independent checking; an ordinary implementation of the same algorithms obtains the same benefits. Exact table-reading and off-family counterexamples identify where the conclusions stop applying.

**Scope and evidence.** The results are elementary written constructions using automata minimization and affine algebra, accompanied by reproducible finite checks. The measured quantity is source-table inspections, not elapsed-time speedup or human specification effort. There is no new proof-assistant verification or theorem about arbitrary Contextads or Interactads.

This continues [The cost of contextual presentation](contextual_presentation_costs.md), especially its distinction between semantic reconstruction and the cost of obtaining a presentation. The word *crossing* has a different type in the constructions below:

| Interface | Crossing and required preservation |
|---|---|
| Earlier [marked strict factorization](conceptual_map.md#contextual-composition-as-a-change-of-presentation) | $\tau:N\times M\to M\times N$, satisfying unit and multiplication equations and reconstructing the marked composition law |
| Finite processes here | $\gamma_{ij}:S_i\to S_j$, preserving a declared consumer's present and future observations |
| Changing affine frames here | $T_t:V\to V$ and $T_t^{-1}$, preserving arbitrary payloads in the current frame |

The state translations are costed probes of the construction question; they are not identified with the earlier factor interchange. In particular, the finite quotient can discard nuisance state, whereas the marked reconstruction retains the factors and every operation. An interpretation into the repository's native context/content data, maps and coherence remains a separate obligation.

## 1. Fix the preservation and acquisition interfaces

For the finite construction, an input is a pair of finite, deterministic, complete Moore machines with the same alphabet. The observation map records exactly what the consumer may inspect. All future words are admissible. If refusal, provenance, timing or object identity matters, it must be represented before taking the quotient. The executable examples allow every source state as an initialization; the construction therefore checks all source states.

For the affine construction, the consumer may encode or decode any payload in a frame that changes through a shared stream of events. Both methods have the same justified affine-family assumption and the same calibration interface. Learning the family assumption or discovering hidden coordinates is not silently included in identifying coefficients within that family.

The ordinary comparator has the same required output and semantic freedom. If translations are only a means of producing consumer outputs, direct computation may bypass them. If representation switching or arbitrary-payload encoding/decoding is itself required, a comparator that omits those operations does not meet the interface.

Costs remain separated into specification, evidence acquisition, construction, checking, execution, storage and revision. The measurements below count selected machine operations. They do not combine those quantities with human effort through an undeclared valuation.

## 2. Common-context crossing construction

Let $M_i=(S_i,\Sigma,\delta_i,o_i)$ for $i\in\{A,B\}$ be finite complete deterministic machines with nonempty state sets, a common nonempty input alphabet, and observation maps $o_i:S_i\to O$ into the same observation set. Thus $k=|\Sigma|\ge1$. Write $\delta^*$ for extension to input words. On the disjoint union $S_A\sqcup S_B$, define

$$
s\sim t
\quad\Longleftrightarrow\quad
\forall w\in\Sigma^*,\qquad
o(\delta^*(s,w))=o(\delta^*(t,w)).
$$

The empty word includes the current observation. Quantification over future words prevents a current-output summary from erasing a distinction needed by a later operation.

### Proposition: common-context crossing construction

Assume every equivalence class meets both presentations. Let $C=(S_A\sqcup S_B)/{\sim}$ and let $q_i:S_i\to C$ be the quotient maps. There are a well-defined update $U:C\times\Sigma\to C$ and observation $v:C\to O$ with

$$
q_i(\delta_i(s,a))=U(q_i(s),a),
\qquad o_i(s)=v(q_i(s)).
$$

Choose a representative $\sigma_i(c)\in S_i$ for each class, so that $q_i\sigma_i=\mathrm{id}_C$. Then

$$
\gamma_{AB}=\sigma_Bq_A,
\qquad
\gamma_{BA}=\sigma_Aq_B
$$

preserve every required observation under arbitrary alternations of inputs and crossings.

**Proof.** If $s\sim t$, then $o(s)=o(t)$ and $\delta(s,a)\sim\delta(t,a)$, since every continuation after $a$ is a word covered by the definition. Hence $U$ and $v$ are well-defined. The section equation gives $q_B\gamma_{AB}=q_A$, and similarly in the other direction. Inputs update the common context by $U$; crossings leave it unchanged. Induction on the mixed sequence proves the observation claim, with crossings treated as stuttering in the reference run. $\square$

The shared-class assumption is automatic when both machines are reachable from specified initial states and their initial consumer behaviors agree: a word reaching a state in one machine reaches a state with the same residual behavior in the other. For arbitrary supplied states, shared-class coverage must be checked. The executable checker rejects missing representatives.

Round trips satisfy $\gamma_{BA}\gamma_{AB}(s)\sim s$, but may change the raw state. This is exact consumer preservation, not literal reconstruction. A nonminimal sufficient context can also satisfy the displayed equations; exact preservation and minimality are distinct requirements.

### Constructing and checking the context

Start with the partition by current output, then repeatedly split states according to the classes reached by each input. The stable partition is exactly $\sim$: each split has a finite distinguishing suffix; the stable partition preserves outputs and transitions, so induction proves agreement on every word.

Let $N=|S_A|+|S_B|$, $k=|\Sigma|$ and $m=|C|$. Suitable partition-refinement algorithms have $O(kN\log N)$ bounds for explicit deterministic automata [G72, V12]. The supplied [implementation](checks/contextual-crossings/experiment.py), `construct_context`, uses simpler repeated-signature refinement: $kN$ source-transition inspections per pass, followed by $km$ to materialize the context table. Its elementary worst-case bound is $O(kN^2)$; the measured results are not attributed to the faster algorithm.

The independent `check_certificate` checks the output and transition equations at every source state and verifies all representative equations. This costs $O(kN)$ table operations and proves preservation and mixed-sequence composition. It does not independently certify minimality. The refinement proof establishes minimality; an independently supplied context would require an additional minimality check if that were part of the contract.

### Storage and deployment boundaries

For exactly two presentations, materialized bidirectional crossing tables use $N$ entries. Keeping both $q$ maps and both representative arrays uses $N+2m$ entries. Factoring alone therefore does not reduce crossing-table storage in this interface.

A continuously maintained context permits a crossing by one representative lookup. The $q$ maps can be dropped after initialization only when later arbitrary source-state injections are excluded. The state-index model also omits any extra work needed to construct a physical target object from its representative identifier.

A context-only consumer simulator uses one context-transition lookup per input; direct original-table execution also uses one lookup. If full source state and context must both evolve, both updates must be charged. No per-step asymptotic speedup over direct execution is claimed.

## 3. Charged comparison with product exploration

The benchmark family has a phase and a nuisance counter:

$$
S_p=\mathbb Z_m\times\mathbb Z_p,
\qquad o(r,u)=\mathbf 1[r=0].
$$

The two inputs are

$$
a(r,u)=(r+1,u+3),
\qquad b(r,u)=(r,u+1),
$$

with modular arithmetic in each coordinate. Compare periods $p$ and $q$. All phase values are consumer-distinguishable: repeated $a$ exposes whether a selected phase reaches zero. The exact context is the $m$-state phase cycle. Both source presentations receive independently shuffled state labels; the constructor receives only their explicit transition and output tables.

For coprime $p,q$, synchronized product exploration visits $mpq$ pairs. After choosing a common phase, repeated $b$ reaches every pair of counter residues by coprimality. The source union contains only $m(p+q)$ states. For fixed $m$, repeated-signature refinement has boundedly many passes, so construction and checking grow with the sum rather than the product of the counter periods.

The comparator is a complete crossing construction, not just an equivalence test. `construct_by_product_exploration` explores synchronized pairs and emits an opposite representative for every source state. Its independent `check_product_certificate` checks equal outputs, closure of the supplied relation under every input, coverage, and membership of the emitted crossing pairs. It receives no uncharged quotient certificate. The exact code-function names and comparative obligations are recorded in [Comparison witnesses](checks/contextual-crossings/COMPARISON_WITNESSES.md).

For $m=4$, [the recorded results](checks/contextual-crossings/results.json), `fair_named_baseline`, are:

| Counter periods $p,q$ | Total source states | Product pairs | Quotient construction + check | Product construction + check | Inspection ratio |
|---|---:|---:|---:|---:|---:|
| 7, 11 | 72 | 308 | 584 | 2,464 | 4.22 |
| 31, 37 | 272 | 4,588 | 2,184 | 36,704 | 16.81 |
| 61, 67 | 512 | 16,348 | 4,104 | 130,784 | 31.87 |

The cost columns count source-transition inspections in construction plus independent checking. They are not elapsed-time speedups or a sum of every resource. Output inspections, representative selection, relation storage and emitted crossing entries are recorded separately. Both constructors inspect the same shuffled tables and deliver executable translations with checked preservation certificates.

An ordinary implementation using the same quotient construction has identical costs. This is an established comparison at the finite interface: the shared structure avoids irrelevant product combinations. It supplies no lower bound against every ordinary algorithm and no redundancy claim about arbitrary native contextual composition.

Other cases isolate the boundary. A product family with 640 total states has four contexts and uses 3,848 construction plus 1,280 checking transition inspections. A depth-32 delayed trigger has 66 states across two presentations and 33 contexts, using 4,290 plus 132 inspections. Every state within either delayed presentation remains distinguishable; two states with identical current output require 31 further inputs to separate. The current-output-only partition fails the preservation checker.

## 4. Explicit-table checking obstruction

### Proposition: exact checking requires linear source access in the worst case

For arbitrary transition-table access, a deterministic sound exact verifier may need $\Omega(nk)$ transition inspections even when the proposed context has two states.

**Proof.** Let $n$ be even, let source states be $0,\ldots,n-1$, and let $o(s)=s\bmod2$. One input $a$ cycles through all states. Each of $k-1$ other inputs $b_j$ is a self-loop. The proposed context is parity, toggled by $a$ and unchanged by every $b_j$.

Suppose a verifier accepts this valid table without inspecting $\delta(s,b_j)$ for some $s,j$. Change just that entry from $s$ to $s+1\bmod n$. Its transcript on the same supplied certificate is unchanged, but the word $a^s b_j$ now gives a different consumer output from the context prediction. Soundness therefore requires inspecting all $n(k-1)=\Omega(nk)$ such entries for $k\ge2$. $\square$

This is a lower bound in the declared input-access model. A previous trusted scan can move the work to another stage, but cannot remove it from a complete construction-and-checking account. A source given by justified symbolic update rules permits a different argument; that stronger input must be available to both methods. Polynomial work in an explicit $N$-state graph can still be exponential in the size of a succinct program describing that graph.

## 5. Learned affine frame crossings

Quotient compression is not the only useful mechanism. A large space of distinguishable states can have short recursive update laws. Here the context is a changing representation frame, and no payload distinctions are discarded.

Let $V=\mathbb F_2^n$. There are $k$ unknown invertible affine generators

$$
g_a(y)=A_ay+b_a.
$$

The current frame begins at identity and changes by $T_{t+1}=g_a\circ T_t$ on event $a$. The required interface is

$$
\operatorname{encode}_t(x)=T_t(x),
\qquad
\operatorname{decode}_t(y)=T_t^{-1}(y)
$$

for arbitrary payloads in the current frame. Both methods have a common event stream, a justified affine-family promise, and the same calibration access: choose a generator and input vector, apply it, and observe all output bits. The aligned responses are acquired work, not a free already-learned crossing.

### Proposition: affine-frame learning and composition

Each generator can be learned from $n+1$ calibration queries. The resulting finite parameter set gives exact encode/decode crossings after every event history.

**Proof.** Query zero and the basis vectors $e_i$. Then

$$
b_a=g_a(0),
\qquad (A_a)_{\cdot i}=g_a(e_i)\oplus g_a(0).
$$

Affinity implies, for every $x$, that $g_a(x)$ is $b_a$ XOR the columns selected by the nonzero coordinates of $x$. Thus the map is identified exactly within the promised family. Check full rank and compute its inverse.

Store $T_t(x)=A_tx+b_t$. Update

$$
A_{t+1}=A_aA_t,
\qquad b_{t+1}=A_ab_t+b_a.
$$

Induction identifies the stored map with the exact event-history composite. For a retained inverse, use the reversed order

$$
T_{t+1}^{-1}=T_t^{-1}\circ g_a^{-1}.
$$

The two inverse identities give literal payload recovery. $\square$

For unrestricted affine maps, $n+1$ queries are worst-case optimal: there are $2^{n(n+1)}$ maps, each query returns $n$ bits, and an adaptive decision tree with fewer queries cannot distinguish all maps. This counting statement concerns identification within the specified family; it does not establish that an arbitrary observed function is affine.

### Full cost account

For $k$ generators, calibration uses $k(n+1)$ queries and returns $kn(n+1)$ bits. Input preparation and the source work needed for each response must also be charged. Parameter construction takes $O(kn^2)$ bit work. Classical dense algorithms take $O(kn^3)$ for generator inversion, $O(n^3)$ per frame composition and $O(n^2)$ per encode/decode. Forward context storage is $n^2+n$ bits. The implementation also retains inverse generators and context, doubling the corresponding parameter storage.

The independent candidate checker repeats the calibration probes, adding another $k(n+1)$ queries. It checks agreement with the source within the promised family; it adds no guarantee of affine membership. If $T_{\rm pair}$ bounds the cost of one calibration response, $E$ counts frame events and $Q$ counts crossings, a conservative account is

$$
C_{\rm family}
+2k(n+1)T_{\rm pair}
+O\bigl(kn^3+En^3+Qn^2\bigr),
$$

where $C_{\rm family}$ is the cost of justifying the structural promise when it is not already trusted input. Affine primitives and their closure under composition can supply that justification. A generic opaque source does not.

The [implementation](checks/contextual-crossings/coordinate_learning.py), `frame_process_case`, learns actual generators and maintains forward and reverse frame contexts. At $n=16$, $k=3$, learning uses 51 queries returning 816 bits; the independent candidate check uses 51 more returning 816 more bits. Sixty-four event prefixes are checked per case. All payloads are enumerated at each tested prefix for dimensions at most six; larger cases use basis replay and exact coefficient identities. The unbounded-history guarantee is the written induction, not those finite runs.

An ordinary program supplied the same calibration access and affine promise runs the same learner and retains the same matrices, update order and inverses. That is an executable comparison witness at this interface. If the consumer requires only one fixed original payload, direct retention is a simpler admissible task; it does not provide arbitrary-payload encode/decode.

### Counterexample: a bijection can pass every basis query and violate the crossing

On three-bit vectors, swap the vectors encoded by 3 and 5 and fix every other vector. This is a bijection agreeing with identity at zero and all basis vectors, encoded by $0,1,2,4$. Basis calibration learns identity, and repeating those probes accepts identity, yet payload 3 actually maps to 5.

`nonlinear_bijection_witness` executes this example. It disproves the sufficiency of invertibility plus calibration agreement for establishing the affine-family assumption. No noise or measurement error is needed. Exactness requires the family promise or a separately charged proof of it.

## 6. Two kinds of structure and the learning boundary

The finite quotient removes distinctions no permitted continuation can expose. The frame construction instead gives a finite recursive specification for many different exact translations. Small quotient cardinality is therefore sufficient for one kind of simplification, but is not necessary for compact update laws.

A further executable witness is a $d$-bit cyclic register with rotation $R$, a flip of the first bit, and observation of that bit. The predictive coordinates $c_i(s)=o(R^is)$ are all $d$ bits. Rotation permutes them and the flip toggles one coordinate. Every one of the $2^d$ states is consumer-distinguishable by a future rotation, yet the coordinate update schema is short. `register_case` checks the crossings and update laws. An ordinary bit-vector or ring-buffer implementation obtains the same structure; a small state quotient is not being credited with the saving.

There are established exact-learning results with acquisition costs included. Rivest and Schapire's visible simple-assignment automata have $n$ observable Boolean coordinates and updates $x'_i=x_{\delta(i,a)}$. Assume that each pair of distinct coordinates differs at some reachable global state, and that the reachable global state space is strongly connected. Under these conditions, their algorithm learns the unknown wiring without a reset or equivalence teacher. Theorem 17 bounds executed basic actions by $|A|n^2$ and gives polynomial computation; Theorem 18 gives a matching worst-case action lower bound. Setup sequences are included. The structural family and coordinate visibility are assumptions, not learned conclusions [RS94, Section 5].

Other information interfaces require different accounts. Angluin's exact regular-language learner has membership and equivalence/counterexample access; the paper separately discusses implementing the teacher from an explicit automaton [A87, Sections 1.1–1.2, Theorem 6]. Query count does not itself pay the teacher's cost. For stochastic systems, the polynomial conversion of an explicitly supplied finite POMDP to a predictive-state representation preserves the model's observation laws, but is not exact learning from finite samples [LSS01, Theorem 1 and its construction]. None of these facts supplies the missing native categorical interpretation.

## 7. Reproduction and evidence boundaries

The six executable/result files are in [checks/contextual-crossings](checks/contextual-crossings/). Python 3.10 or later and the standard library suffice. Run in a disposable copy of that directory, because the commands write their result files:

```sh
python experiment.py --output results.json
python coordinate_learning.py --output coordinate_results.json
python audit_affine.py --output audit_results.json
```

The files use fixed seeds. Compare JSON values rather than object-key ordering. The [comparison witness record](checks/contextual-crossings/COMPARISON_WITNESSES.md) identifies the exact ordinary alternatives and the obligations discharged by each.

| Evidence | Coverage and meaning |
|---|---|
| [Finite construction and checks](checks/contextual-crossings/experiment.py), [results](checks/contextual-crossings/results.json) | All 5,898 complete binary-input, binary-output machines with at most three states; 17,560 independent pair-distinguishability comparisons; 38,255 bounded input/switch sequences; six rejected certificate-defect classes; consistent context renaming accepted |
| [Coordinate/frame checks](checks/contextual-crossings/coordinate_learning.py), [results](checks/contextual-crossings/coordinate_results.json) | 828 exhaustive affine state/action checks; 8,748 register state/action checks; the bounded frame-prefix checks; explicit off-family counterexamples |
| [Independent affine audit](checks/contextual-crossings/audit_affine.py), [results](checks/contextual-crossings/audit_results.json) | All 4,164 affine maps in dimensions one through three classified; 10,852 inverse-payload checks over 1,370 invertible maps; 16,384 composition-payload checks |

The three commands were replayed successfully for this note, reproducing the stored JSON values. These are fresh finite executable checks. They do not turn the universal written arguments into proof-assistant verification or measure general solver performance. Reported frame coefficient-bit coverage describes exact coefficient identities, not instrumented counts of Python bit operations. No existing historical formal-check receipt is revised by this note.

## 8. Sources and reconstruction route

The repository comparison is pinned to [0c36f09f7714c08d9929b1eeec1df0434e809e26](https://github.com/eternal-november/eos-research-programmes/tree/0c36f09f7714c08d9929b1eeec1df0434e809e26). Relative links follow the current checkout.

To reuse a cost comparison, first read [the preceding note's consumer and workload account](contextual_presentation_costs.md#1-fix-the-object-observation-and-workload) and [its general missing obligation](contextual_presentation_costs.md#8-what-a-general-cost-claim-would-have-to-prove). Recover whether the required output is a composition law, a translation interface, or only downstream observations. Then read the [marked-factor construction](conceptual_map.md#contextual-composition-as-a-change-of-presentation) to keep its interchange map distinct from the state maps here. Read Section 2 before interpreting the finite inspection table, or Section 5 before interpreting calibration counts. Finally recover the exact constructor, independent checker, and result fields through Section 7 and the comparison witness record.

This route supports extending or auditing the quantitative comparison: it recovers the input representation, the consumer law and the evidence for each charged stage. Reopen it when the consumer gains access to nuisance state or provenance; when source semantics becomes succinct, partial, stochastic or opaque; when arbitrary source-state injection is admitted; when frame generators leave the affine family; or when the cost or availability of calibration changes. Unknown relevance of a distinction is not permission to discard it.

A [fresh reading-route check](checks/contextual-crossings/COMPARISON_WITNESSES.md#reading-route-check) records what was recoverable from the project README and a plain-language question, including the orientation supplied by the navigation entry. It is a findability check, not independent proof certification.

For a native categorical extension, return to the relative-construction manuscript ([PDF](../relative-construction/delivery/One_relative_construction_for_context_content_and_effects.pdf), [TeX](../relative-construction/delivery/One_relative_construction_for_context_content_and_effects.tex)), `def:law`, and Interactads ([PDF](../../publications/interactads/Interactads.pdf), [TeX](../../publications/interactads/Interactads.tex)), `thm:glue`. The former specifies a full pseudodistributive law; the latter derives one from its occurrence and content-corner hypotheses. Constructing those inputs, retaining the actual maps and checking their coherence are additional obligations. The state and frame results here neither discharge those obligations nor refute the existing categorical constructions.

### Primary sources

- **[G72]** David Gries, *Describing an Algorithm by Hopcroft*, Cornell technical report TR72-151 (1972). [Report and metadata](https://ecommons.cornell.edu/entities/publication/e629c858-c3af-4044-a89c-6deebf8795d0), [PDF](https://www.cs.cornell.edu/info/people/gries/TechReports/72-151.pdf). Algorithm, correctness argument and alphabet-sensitive $O(kN\log N)$ bound.
- **[V12]** Antti Valmari, *Fast brief practical DFA minimization*, Information Processing Letters 112 (2012), 213–217. [DOI](https://doi.org/10.1016/j.ipl.2011.12.004), [PDF](https://www.cs.cmu.edu/~cdm/resources/Valmari2012.pdf). Explicit-state refinement, data structures and complexity accounting.
- **[RS94]** Ronald L. Rivest and Robert E. Schapire, *Diversity-Based Inference of Finite Automata*, Journal of the ACM 41(3) (1994), 555–589. [Author-hosted PDF](https://people.csail.mit.edu/rivest/pubs/RS94a.pdf). Section 5, especially Theorems 17–18: exact visible simple-assignment inference and charged experiment bounds. The different randomized hidden-test result is not substituted for this guarantee.
- **[A87]** Dana Angluin, *Learning Regular Sets from Queries and Counterexamples*, Information and Computation 75 (1987), 87–106. [PDF](https://people.eecs.berkeley.edu/~dawnsong/teaching/s10/papers/angluin87.pdf). Sections 1.1–1.2 distinguish learner access from the teacher's implementation cost; Theorem 6 states the exact learning result.
- **[LSS01]** Michael L. Littman, Richard S. Sutton and Satinder Singh, *Predictive Representations of State*, NeurIPS 2001. [Proceedings](https://proceedings.neurips.cc/paper_files/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html), [PDF](https://papers.neurips.cc/paper_files/paper/2001/file/1e4d36177d71bbb3558e43af9577d70e-Paper.pdf). Theorem 1 and Section 2 construct exact predictive coordinates from a supplied finite POMDP; finite-data learning is a different interface.

The constructive conclusion is scoped: accessible distinctions and justified compositional laws can make exact translations affordable to obtain and check. The matched ordinary witnesses obtain the same gains. A general algorithm for discovering arbitrary native crossings, or a general superiority claim for contextual presentation, remains unestablished.
