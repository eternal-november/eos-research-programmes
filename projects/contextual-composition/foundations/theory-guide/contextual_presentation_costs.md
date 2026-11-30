# The cost of contextual presentation

Splitting a complicated law into pieces is useful only if specifying, connecting and using the pieces costs less for the task at hand. A contextual presentation can expose repeated operations and a compact rule for updating what the next operation needs. It can also move the original difficulty into that update rule, or make a small description expensive to execute. The cost of compatibility belongs in the comparison.

This note develops two exact finite calculations: an accounting of component and crossing tables, and a forward/reverse presentation of a Markov trajectory law with an additive error identity. Generative diffusion illustrates how a chosen auxiliary process can make compatible local training targets accessible. The comparison concerns representations, algorithms and learning interfaces; no interpretation of a continuous diffusion model as a retained-cell Interactad is asserted.

**Scope and evidence.** The categorical constructions cited below are existing repository results. The finite propositions are elementary written derivations of standard factorization and probability machinery, with their computational assumptions stated explicitly. The diffusion discussion uses the named primary papers in [Sources and reconstruction route](#sources-and-reconstruction-route). There is no new formal verification, training experiment, performance benchmark, or general efficiency theorem for Contextads or Interactads.

The structural starting point is [Contextual composition as a change of presentation](conceptual_map.md#contextual-composition-as-a-change-of-presentation). An equivalence of presentations preserves the specified mathematics; it does not by itself bound the cost of finding the presentation, converting between presentations, or evaluating the preserved operation.

## 1. Fix the object, observation and workload

Three comparisons use different global objects.

| Comparison | Global object | Contextual data | Required preservation |
|---|---|---|---|
| Marked factorization of composition | A monoid or category's composition operation | Component operations, crossing and normal-form conversion | The composition operation and its marked factors |
| Reversal of a fixed Markov process | A joint law on an entire trajectory | Terminal marginal and reverse transition kernels | The same trajectory joint; conditional rows recovered only on supported contexts |
| Learned generation | A desired output distribution or specified family of conditional outputs | A learned sampler, schedule and starting distribution | The declared output observations at a stated accuracy |

In the first row, ordinary composition includes composition of maps in the permutation example. In the probability rows, ordinary composition means composition of stochastic kernels. Forgetting a trajectory while retaining its endpoint distribution is a further, generally many-to-one operation. A cheaper endpoint sampler need not preserve the original trajectory joint.

A cost claim must also distinguish description length, construction, verification, learning, execution and readout. These have different units. Description length can be counted in bits, while execution can be counted in arithmetic operations, bit operations, memory or latency. A short proof is not automatically a fast decision procedure for whether its hypotheses hold.

For a fixed computational cost model, workload size $N$ and accuracy requirement $\varepsilon$, one useful accounting is

$$
C_{\mathrm{ctx}}(N,\varepsilon)
=
A_{\mathrm{ctx}}(\varepsilon)
+
N E_{\mathrm{ctx}}(\varepsilon).
$$

Here $A$ includes the computational costs of obtaining the pieces, constructing and checking their compatibility, compiling conversions and learning any parameters. $E$ is the cost of the requested query, including updates and readout. The comparator requires the same accounting. Human proof effort and description length remain separate unless a declared objective combines them with computational costs.

The condition for an amortized computational advantage is

$$
A_{\mathrm{ctx}}-A_{\mathrm{glob}}
<
N(E_{\mathrm{glob}}-E_{\mathrm{ctx}}).
$$

This inequality supplies a workload test, not an efficiency theorem: its terms still have to be measured or bounded. A comparison must give both presentations equivalent inputs, observations, admissible errors and access to reusable results. It must distinguish a global law supplied as a table, as an executable algorithm, or only through observations.

## 2. Finite table comparison

Let $M$ and $N$ be finite monoids with cardinalities $r$ and $s$. A crossing

$$
\tau:N\times M\longrightarrow M\times N
$$

defines a candidate product on $M\times N$ by

**Equation (1).**

$$
(m,n)\star(p,q)=(ma,bq),
\qquad \tau(n,p)=(a,b).
$$

The unit conditions are

$$
\tau(1,m)=(m,1),
\qquad
\tau(n,1)=(1,n).
$$

The multiplication conditions explicitly use updated coordinates:

- If $\tau(n,m)=(a,b)$ and $\tau(b,m')=(a',b')$, then $\tau(n,mm')=(aa',b')$.
- If $\tau(n',m)=(a',b')$ and $\tau(n,a')=(a,b)$, then $\tau(nn',m)=(a,bb')$.

These are the strict crossing equations in the linked [change-of-presentation calculation](conceptual_map.md#contextual-composition-as-a-change-of-presentation). They make (1) associative and unital. For example, if $\tau(n,p)=(a,b)$, $\tau(q,u)=(c,d)$, and $\tau(b,c)=(e,f)$, both bracketings of $(m,n)$, $(p,q)$, $(u,v)$ give $(mae,fdv)$. The first multiplication condition is where the next crossing sees $b$ instead of the original $n$.

### Proposition: table storage and exhaustive law checking

Assume explicit tables, constant-time access to element identifiers, and a machine word large enough to hold an identifier or pair of identifiers. Then the following sufficient storage and verification costs apply.

| Resource | Full product table on $rs$ elements | Component tables and crossing |
|---|---:|---:|
| Stored output entries | $r^2s^2$ | $r^2+s^2+rs$ |
| One multiplication in the native representation | One lookup | One crossing lookup and two component lookups |
| Exhaustive verification of the respective laws | $O(r^3s^3)$ associativity instances | $O(r^3+s^3+sr^2+s^2r)$ component and crossing instances |

**Proof.** A multiplication table has one output for every ordered pair. Thus the global table has $(rs)^2$ outputs, the component tables have $r^2$ and $s^2$, and the crossing has $rs$. Exhaustive associativity checks range over triples: $(rs)^3$ globally, or $r^3$ and $s^3$ in the components. The two crossing multiplication conditions range over $N\times M\times M$ and $N\times N\times M$. Each instance uses constant-many lookups and equality comparisons. Unit checks add lower-order terms. The crossing equations imply global associativity by the preceding calculation, so an additional enumeration of all global triples is unnecessary for the law constructed from these inputs.

For bit storage, excluding metadata, the counts become

$$
r^2s^2\lceil\log_2(rs)\rceil
$$

for the global table, and

$$
r^2\lceil\log_2r\rceil
+
s^2\lceil\log_2s\rceil
+
rs\bigl(\lceil\log_2r\rceil+\lceil\log_2s\rceil\bigr)
$$

for the component and crossing tables. A pair entry in the storage table contains two coordinates.

For balanced factors $r=s=k$, storage falls from $k^4$ entries to $O(k^2)$, and these exhaustive checking procedures use $O(k^6)$ versus $O(k^3)$ instances. Individual multiplication remains constant-many lookups in both representations. The calculation establishes an encoding-specific storage and verification advantage, not a lower bound against every global algorithm.

### What the count does not supply

The count assumes the component representation is supplied. For a pre-existing monoid $W$, the marked-factorization hypothesis is a bijection

$$
\theta:M\times N\longrightarrow W,
\qquad \theta(m,n)=mn.
$$

Obtaining the submonoids, proving unique factorization, computing $\theta^{-1}$, and establishing correspondence with the prescribed law are additional obligations. Arbitrary labels for $W$ may require an encoding and decoding dictionary of order $rs$ entries. An explicitly supplied global table also has a large input-reading cost. If its associativity has not been established, agreement on a few selected entries cannot certify the rest of that table.

A global program may already use the same factorized algorithm internally. The relevant gain then lies in discovering, exposing or reusing that structure. There is no intrinsic computational opposition between an ordinary composition operation and an implementation using contextual coordinates.

A uniform rule can improve on either tabulation. For translations $i\in\mathbb Z/r$ and orientations $e\in\mathbb Z/2$,

**Equation (2).**

$$
(i,e)\star(j,d)
=
\bigl(i+(-1)^e j,\ e+d\bigr).
$$

The crossing is a sign action. Its coherence follows uniformly from the action of signs on addition and the multiplication of signs. At $r=3$ this is the earlier $S_3$ example. The same short description and proof work for the whole family. For $r>2$, replacing the sign action by the identity action gives a different law, despite leaving both component monoids unchanged.

## 3. Compatibility supplied by reusable structure

Here the categorical symbols have a different type from the finite monoids of Section 2. Over a pure category $C$, let $(K,e)$ and $(L,d)$ be context and content presentations. Their grade categories $K_A,L_B$ have extension functors $e_A:K_A\to C$ and $d_B:L_B\to C$. The comma modules are $M(A,B)=(e_A\downarrow B)$ and $N(A,B)=(A\downarrow d_B)$.

The relative-construction manuscript distinguishes semantic reconstruction from supplying an interaction. Its **Concrete realization (prop:realization)** preserves hom categories and composition up to the specified coherence. **Pseudocoend normalization (thm:coend)** gives an explicit equivalence between balanced factorizations and the mixed comma presentation. Neither statement bounds the cost of evaluating the underlying maps.

Its **def:law** requires a full pseudodistributive law. The immediately following paragraph states that no generic algorithm there produces such a law from arbitrary $K,L$. Given that input, **Mixed algebra (thm:mixed)** constructs

**Equation (3).**

$$
MNMN
\xrightarrow{M\tau N}
MMNN
\xrightarrow{\mu_M\mu_N}
MN.
$$

For mixed arrows $h=(P,Q,f):A\rightsquigarrow B$ and $k=(R,S,g):B\rightsquigarrow D$, the bodies have types $f:e_AP\to d_BQ$ and $g:e_BR\to d_DS$. The generic crossing of $Q$ with $R$ supplies $\widehat R\in K_{d_BQ}$ and $\widehat Q\in L_{e_BR}$. The concrete **eq:mixedgrades** and **eq:mixedbody** include reindexing, forward transport and accumulation:

$$
P\otimes f^*\widehat R,
\qquad
S\diamond g_!\widehat Q,
$$

with body assembled through $\delta$, the extension map along $f$, the crossing $\chi$, the extension map along $g$ and $\mu$. A cost model must include these operations. Treating $\tau$ or a transport as one primitive without accounting for its implementation would hide the central expense. See [the relative-construction source](../relative-construction/delivery/One_relative_construction_for_context_content_and_effects.tex).

There is a positive route to reusable compatibility. In [Interactads](../../publications/interactads/Interactads.tex), **Composition from independent inputs (thm:glue)** constructs the crossing from the occurrence structure in **def:lift** and relative content corners in **def:corners**, together with their cartesian, pasting and pure-interface conditions. This derives an interaction from specified independent structure. Across instances, the general assembly proof can be reused while the input contracts are checked locally. A favorable complexity bound still depends on how those contracts and the resulting maps are represented.

### Product witnesses: specification, sampling and enumeration

The same manuscript's **A conservative nonthin mixed instance (thm:problaw)**, with **eq:prob-cross-main** and **eq:prob-comp-main**, uses

$$
\widehat R_{[b_1,\ldots,b_k]}
=
\prod_{i=1}^{k}R_{b_i},
$$

and, for $u=(P,f)$ and $v=(R,g)$ with $f(a,x)=[b_1,\ldots,b_k]$ (where $k$ may depend on $a,x$),

**Equation (4).**

$$
\begin{aligned}
\Omega_{v\circ u}(a)
&=\coprod_{x\in P_a}\prod_{i=1}^{k}R_{b_i},\\
w(x,(r_i))&=p_a(x)\prod_i\rho_{b_i}(r_i).
\end{aligned}
$$

Here $\rho_b$ is the probability mass on the finite continuation fibre $R_b$. Each occurrence has its own coordinate, even when labels repeat. Independence is part of this particular crossing; arbitrary couplings with the same marginals cannot be silently substituted.

The coherence proof labels coordinates by their sequences of occurrence positions and context stages. Structural comparisons preserve addresses, values and weight factors, so every route in a law-coherence diagram is the same function. One organizing invariant supplies all the required equalities.

A direct cost consequence is that $k$ binary continuation occurrences in one branch have $2^k$ retained witnesses. A symbolic product description has $k$ factors. One witness can be sampled in $O(k)$ coordinate-sampling operations if each coordinate sampler and interface calculation has bounded cost, with sampler preparation charged separately. Explicit enumeration still has a $2^k$ output-size lower bound. Exact weight evaluation also has arithmetic and bit-precision costs.

This example isolates two possible benefits: a reusable proof of agreement, and execution that avoids materializing the whole composite carrier. Neither benefit makes every query cheap.

The execution-cost comparisons in Interactads' **sec:observations**, especially **Replacement needs a relation at every actual continuation**, concern whole-run observations and implementation replacement under supplied continuation relations. They do not, by themselves, compare the cost of discovering or verifying global and contextual presentations.

## 4. Finite Markov reversal: which pieces agree?

Let $X_0,\ldots,X_T$ be finite nonempty state spaces. Choose an initial law $q_0$ and normalized kernels $F_t:X_{t-1}\rightsquigarrow X_t$. They define a Markov trajectory law

**Equation (5).**

$$
\begin{aligned}
Q(x_{0:T})
&=q_0(x_0)\prod_{t=1}^{T}F_t(x_t\mid x_{t-1}),\\
q_t(y)&=\sum_xq_{t-1}(x)F_t(y\mid x).
\end{aligned}
$$

Markov structure is an assumption about this chosen trajectory law. Adjacent conditional distributions of an arbitrary non-Markov joint do not generally reconstruct that joint.

### Proposition: exact reverse presentation

For $q_t(y)>0$, define

$$
R_t(x\mid y)
=
\frac{q_{t-1}(x)F_t(y\mid x)}{q_t(y)}.
$$

Choose any normalized row when $q_t(y)=0$. Then

**Equation (6).**

$$
q_t(y)R_t(x\mid y)
=
q_{t-1}(x)F_t(y\mid x),
$$

and

**Equation (7).**

$$
Q(x_{0:T})
=
q_T(x_T)\prod_{t=1}^{T}R_t(x_{t-1}\mid x_t).
$$

Conversely, normalized reverse kernels and a terminal law define a reverse Markov trajectory law, from which the forward rows are recovered by the corresponding Bayes formula on positive-mass source states. The two directional presentations recover the same joint and the conditional rows on their supported contexts. Rows on null contexts are not recovered.

**Proof.** Summing the numerator defining $R_t$ over $x$ yields $q_t(y)$, so supported rows normalize. If $q_t(y)=0$, every nonnegative term $q_{t-1}(x)F_t(y\mid x)$ is zero, proving (6) there as well. The reverse process starts with $q_T$. If its time-$t$ marginal is $q_t$, equation (6) gives its next marginal $q_{t-1}$ and the prescribed adjacent joint. On trajectories with positive marginal factors, substitution telescopes all factors $q_t$ and gives (7). A trajectory containing a state with zero $q_t$ has zero probability under both processes by their matching marginals. The converse repeats the calculation in the opposite direction.

The starting marginal $q_T$ is indispensable. With identity reverse kernels, two different terminal laws produce two different endpoint laws. The $q_T$ factor is actual reconstruction data, rather than an optional convenient prior.

A bare endpoint distribution $q_0$ does not choose the kernels $F_t$. A diffusion presentation adds a corruption process, thereby selecting an augmented trajectory law before applying this equivalence. The original diffusion construction explicitly makes such a choice and learns a reverse process [SD15, Sections 2.1–2.4].

### Structural assembly versus matching a prescribed joint

Any normalized terminal law $\pi_T$ and normalized reverse kernels $\widehat R_t$ assemble into

**Equation (8).**

$$
P(x_{0:T})
=
\pi_T(x_T)\prod_{t=1}^{T}\widehat R_t(x_{t-1}\mid x_t).
$$

Successively summing over $x_0,x_1,\ldots$ proves normalization. This establishes some global Markov law without an additional cyclic consistency problem. Recovering the prescribed $Q$ requires $\pi_T=q_T$ and (6), on the contexts that $Q$ reaches.

Matching only one-time marginals is weaker. For uniform binary $q_0=q_1$, the identity forward kernel gives the joint

$$
\begin{pmatrix}1/2&0\\0&1/2\end{pmatrix},
$$

where rows index $x_0$ and columns index $x_1$. A reverse bit-flip kernel with the same terminal marginal gives

$$
\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}.
$$

Both have the stated marginals. Equation (6) fails, and the two joint laws disagree about whether the bits are equal.

The changing context in reverse generation is $(t,x_t)$. After sampling $x_{t-1}$, the next kernel receives $(t-1,x_{t-1})$. Ordinary composition is

**Equation (9).**

$$
(R_{t-1}\circ R_t)(z\mid x)
=
\sum_yR_t(y\mid x)R_{t-1}(z\mid y).
$$

If longer jumps are supplied independently, preserving this process requires them to equal the corresponding composites. Normalization alone does not establish that agreement.

### Obstruction: a simple noise marginal can retain the whole hard problem

Take a one-step erasure kernel $F(y\mid x)=\nu(y)$, independent of $x$. Then $q_1=\nu$ and the exact reverse row is

$$
R(x\mid y)=q_0(x)
$$

for every supported y. Even a very simple terminal law leaves the entire original generation problem inside each reverse conditional. Factorization alone supplies no saving.

For an $n$-state $q_0$ already given as a probability table, constructing the marginals and reverse tables for $T$ supplied dense forward kernels takes $O(Tn^2)$ arithmetic operations. Storing $q_0$ itself needs only $n$ probabilities. Rational bit growth and sampling preparation are extra costs. The explicit finite-table interface therefore does not establish a diffusion advantage.

The learning interface is different: a finite dataset or costly sampling access represents an unknown population, and the goal includes a declared generalization, conditioning, compression or deployment requirement. Unlimited free access to an exact population sampler already solves endpoint sampling. If the target is only the empirical distribution, resampling the dataset is a legitimate cheap baseline. Those alternatives must be matched to the actual task before a learned sampler is credited with a gain.

## 5. Local disagreement and the variational objective

### Proposition: trajectory error decomposes into boundary and transition errors

Let $Q$ have the exact reverse presentation (7), and let $P$ be (8). Suppose $Q$ is absolutely continuous with respect to $P$. Then

**Equation (10).**

$$
\begin{aligned}
D_{\mathrm{KL}}(Q\Vert P)
&=D_{\mathrm{KL}}(q_T\Vert\pi_T)\\
&\quad+\sum_{t=1}^{T}\mathbb E_{X_t\sim q_t}
D_{\mathrm{KL}}\left(
R_t(\cdot\mid X_t)\Vert
\widehat R_t(\cdot\mid X_t)
\right).
\end{aligned}
$$

Writing $p_0$ for $P$'s endpoint marginal,

**Equation (11).**

$$
D_{\mathrm{KL}}(q_0\Vert p_0)
\leq
D_{\mathrm{KL}}(Q\Vert P).
$$

**Proof.** On $Q$'s support, expand the logarithm of the ratio of the products (7) and (8). Taking expectation under $Q$ gives the boundary term and the conditional terms in (10). Applying the log-sum inequality when summing out $x_1,\ldots,x_T$ gives (11).

Null-context rows receive zero weight in (10). If absolute continuity fails, the appropriate KL divergence may be infinite. The local terms are averaged under the target marginals $q_t$, not arbitrary substitute marginals.

A bound $\varepsilon$ on each expected transition KL contributes at most $T\varepsilon$, in addition to boundary mismatch. This is one sufficient bound; it is not an assertion that endpoint errors always attain the sum. A local training surrogate must be related to these terms before its numerical value certifies an endpoint guarantee.

### The standard variational objective already counts path mismatch

The connection to diffusion training is stronger than an analogy about local losses. In the finite setting, put

$$
F(x_{1:T}\mid x_0)=\prod_tF_t(x_t\mid x_{t-1})
$$

and define the expected negative evidence lower bound

$$
\mathcal L(P;F)
=
\mathbb E_Q
\left[
\log\frac{F(X_{1:T}\mid X_0)}{P(X_{0:T})}
\right].
$$

Since $Q=q_0F$,

**Equation (12).**

$$
\mathcal L(P;F)
=
H(q_0)+D_{\mathrm{KL}}(Q\Vert P),
$$

where $H$ is Shannon entropy. Consequently

$$
\mathbb E_{q_0}[-\log p_0(X_0)]
=
H(q_0)+D_{\mathrm{KL}}(q_0\Vert p_0)
\leq
\mathcal L(P;F).
$$

Thus, with the forward law fixed, the standard variational objective charges exactly for trajectory disagreement up to a constant independent of the learned model. This follows by direct algebra; the corresponding diffusion objective appears in [HJA20, Eq. (3)]. Its tractable decomposition uses posteriors conditioned additionally on the observed datum.

That extra conditioning can be accounted for exactly. In the finite model, write $Q_{t-1\mid t,0}$ for the conditional law of $X_{t-1}$ given $(X_t,X_0)$. Then

**Equation (12a).**

$$
\begin{aligned}
&\mathbb E_{X_0,X_t}
D_{\mathrm{KL}}\left(
Q_{t-1\mid t,0}
\Vert \widehat R_t(\cdot\mid X_t)
\right)\\
&\quad=
\mathbb E_{X_t}
D_{\mathrm{KL}}\left(
R_t(\cdot\mid X_t)
\Vert \widehat R_t(\cdot\mid X_t)
\right)
+I_Q(X_{t-1};X_0\mid X_t).
\end{aligned}
$$

Here $I_Q$ is conditional mutual information. Insert $R_t$ into the logarithmic ratio and take expectations to obtain the identity. The final term is independent of the learned reverse model. Clean-data supervision can therefore optimize the desired reverse conditional without identifying the two conditional distributions. Restrictions on the learned family still limit the attainable optimum.

The simplified, reweighted noise-prediction objective used in DDPM is a different objective. It should not be identified with (10) or (12) without accounting for its weights and model parameterization [HJA20, Eqs. (12), (14)]. For continuous densities, analogous entropy expressions require the corresponding integrability assumptions; the finite proposition does not silently supply them.

## 6. Why Gaussian corruption makes local training accessible

DDPM uses forward steps $F_t(\cdot\mid x)=\mathcal N(\sqrt{\alpha_t}x,\beta_tI)$, where $0<\beta_t<1$, $\alpha_t=1-\beta_t$ and $\bar\alpha_t=\prod_{s=1}^t\alpha_s$. This common Gaussian corruption process has a directly sampleable conditional at any selected time:

**Equation (13).**

$$
\begin{aligned}
X_t&=a_tX_0+\sigma_t\epsilon,\\
\epsilon&\sim\mathcal N(0,I),\\
a_t&=\sqrt{\bar\alpha_t},\\
\sigma_t&=\sqrt{1-\bar\alpha_t}.
\end{aligned}
$$

A training update samples a datum, a time and noise, and evaluates a time-indexed predictor. It need not simulate the preceding corruption trajectory or differentiate through the entire generation trajectory. This is the specific computational simplification in [HJA20, Eq. (4), Eq. (14), Algorithm 1].

A finite schedule with $\bar\alpha_T>0$ does not generally make $q_T$ exactly $\mathcal N(0,I)$. Replacing it by that prior contributes the boundary mismatch in (10).

For the Gaussian observation model (13) with $\sigma_t>0$, squared-error regression has population minimizer

$$
\epsilon^*(x,t)=\mathbb E[\epsilon\mid X_t=x].
$$

Writing $\phi_\sigma$ for the Gaussian density, the noisy density is

$$
q_t(x)=\int\phi_{\sigma_t}(x-a_tu)\,q_0(du).
$$

Differentiation under this integral gives

**Equation (14).**

$$
\begin{aligned}
\nabla_x\log q_t(x)
&=
\mathbb E\left[
-\frac{x-a_tX_0}{\sigma_t^2}
\ \middle|\ X_t=x
\right]\\
&=
-\frac{1}{\sigma_t}\mathbb E[\epsilon\mid X_t=x].
\end{aligned}
$$

For fixed positive $\sigma_t$, the Gaussian derivative is bounded as a function of its displacement, which justifies differentiation against the probability measure locally. The regression uses the square-integrable Gaussian noise target. This calculation is the denoising-score mechanism; [V11, Section 4.2, Eqs. (4.3)–(4.5) and appendix] establishes the denoising/score objective comparison under its hypotheses.

Known injected noise therefore supplies a supervised target even when the noisy density is not explicitly evaluated. At the population optimum, all times target marginals of the same $q_0$ and the same corruption process. Compatibility of those ideal targets is generated by the common construction.

Empirical training replaces population expectations by finite data and optimization. A shared predictor can reuse parameters across times, but parameter sharing alone proves neither exact score estimation nor temporal compatibility with the prescribed forward law. The relevant costs include data, capacity, optimization, approximation and generalization.

At intermediate steps $t>1$, the Gaussian posterior used in DDPM's tractable training calculation is $q(x_{t-1}\mid x_t,x_0)$; the actual reverse conditional $q(x_{t-1}\mid x_t)$ averages over possible clean data and need not be Gaussian [HJA20, Eqs. (5)–(7)]. The final decoder has its own treatment. Perfect prediction of a conditional mean therefore does not by itself make a finite-step Gaussian reverse family exact.

This identifies the useful design choice. The corruption process supplies training pairs that are cheap to generate and whose ideal targets agree by construction. The erasure obstruction shows why a simple terminal prior alone would not do that work. Whether the resulting learning problem is cheaper than a specified alternative remains a task-dependent quantitative claim.

## 7. Execution and the observable preserved by acceleration

A fixed $T$-step ancestral sampler performs $T$ sequential transition evaluations. With per-step network cost $c_\theta$, its main evaluation cost is approximately $Tc_\theta$, plus random-number generation and state updates. The original diffusion construction states the dependence on function-evaluation cost and step count [SD15, Section 2.2]. Sharing a network across times saves parameter replication; it does not remove the successive evaluations.

Different queries consume the factorization differently.

| Query | Available computation | Remaining cost |
|---|---|---|
| One trajectory | Successive conditional sampling | Each required transition and its changing context |
| Probability of a supplied trajectory | Product of local probabilities | Evaluating the kernels and handling numerical precision |
| Endpoint probability or density | Sum or integral over latent trajectories | Marginalization, with cost depending on state representation |
| Entire trajectory table | Expand the product representation | Up to $n^{T+1}$ outputs for $n$ states per time |

For finite dense $n$-state kernels, propagation of a marginal costs $O(Tn^2)$ arithmetic operations. A generic continuous latent-path representation does not automatically supply an equally cheap exact endpoint-density evaluator. Compact specification, sampling and density evaluation are separate claims.

A task requiring only an endpoint law admits more freedom than one requiring the full trajectory joint. This freedom can be used in sampler design, provided the retained observation and approximation error are declared.

For an SDE with suitable regularity and exact time-dependent scores, the associated probability-flow ODE has the same one-time marginal densities for the prescribed initial law. Their full trajectory laws generally differ: an ODE is deterministic conditional on its initial state, while a nondegenerate SDE adds noise. This is not equality of transition kernels for arbitrary starting laws. The shared-marginal claim is [SSK+21, Section 4.3, Eq. (13), Appendix D.1]. Numerical discretization and score approximation introduce further errors.

DDIM constructs different latent processes with the same perturbation conditionals $q(x_t\mid x_0)$ [SME21, Section 3, Appendix B, Lemma 1]. Its **Theorem 1** relates the variational objectives, for positive variance parameters, to weighted denoising objectives up to a constant. The subsequent claim about identical optimizers across weights is qualified by parameters not being shared across times. Deterministic sampling is a limiting case, and shorter sampling sequences are treated in Section 4. These results permit changes of trajectory coupling; they do not identify every resulting finite learned sampler with the same exact trajectory law.

This is a controlled weakening of the preserved observable. It should be kept distinct from the exact marked reconstruction in Section 2 and the fixed-joint reversal in Section 4.

## 8. What a general cost claim would have to prove

A contextual presentation is promising when a small family of local rules recurs, context updates have a tractable representation, and compatibility follows from structure that can be established once and reused. Its workload must also benefit from evaluating that representation without expanding all possibilities. These are mechanisms to investigate, not a universal efficiency guarantee.

The first missing obligation for a stronger claim about the repo is an effective comparison of encodings and evaluation algorithms. A suitable theorem would specify a family of laws and, for each size parameter:

1. The supplied global representation, available input access and required queries.
2. The contextual representation, including marks, crossing, transports and conversion algorithms.
3. A semantic reconstruction theorem at the required information level, or an error bound for the declared observations.
4. Bounds for obtaining, checking, storing, executing and decoding the presentation.
5. A matched global algorithm and workload against which those bounds imply a saving.

For example, the finite table proposition supplies such a comparison for storage and exhaustive law checking in two specified encodings. It supplies no universal runtime lower bound. The product-witness example supplies a distinction between symbolic representation, single-witness sampling and enumeration. The Markov calculations supply exact reconstruction and error accounting once a trajectory law is chosen. The diffusion papers supply specific local learning and sampling constructions.

The remaining general claim is not another associativity theorem. It is that a stated representation and its complete compatibility procedure outperform a stated alternative on the same obligation. A result about the equality of outputs, a result about retained maps and cells, and a result about the cost of producing either must each be established at its own interface.

[Constructing and learning consumer-preserving crossings](constructing_consumer_preserving_crossings.md) pursues this test through finite-state translations and changing affine frames. It supplies constructive preservation arguments, a charged comparison with product exploration, matched ordinary implementations, and executable checks. Those translation interfaces differ from the marked-factor and categorical interchanges above; the general native construction and cost question remains open.

## Sources and reconstruction route

The repository source check for this note is pinned to [da0ec5922c534dccae0f5a0be570fe58851ee5a2](https://github.com/eternal-november/eos-research-programmes/tree/da0ec5922c534dccae0f5a0be570fe58851ee5a2). Relative links follow the checkout being read. The pin permits the original source statements to be recovered if later edits change their scope.

### Repository statements

| Source path | Named statements used | Role in this note |
|---|---|---|
| [projects/contextual-composition/foundations/theory-guide/conceptual_map.md](conceptual_map.md#contextual-composition-as-a-change-of-presentation) | Contextual composition as a change of presentation | Marked strict factorization, crossing equations and the S3 example |
| [projects/contextual-composition/foundations/relative-construction/delivery/One_relative_construction_for_context_content_and_effects.tex](../relative-construction/delivery/One_relative_construction_for_context_content_and_effects.tex) | prop:realization; thm:coend; def:law; thm:mixed; eq:mixedgrades; eq:mixedbody | Exact semantic comparisons and supplied interaction; actual transport operations that must be charged |
| [projects/contextual-composition/publications/interactads/Interactads.tex](../../publications/interactads/Interactads.tex) | def:interactad; def:lift; def:corners; thm:glue; thm:problaw; eq:prob-cross-main; eq:prob-comp-main | Independent input contracts, derived crossing, addressed coherence and finite product witnesses |

To assess a proposed speedup, first recover the preserved object from the conceptual map. Next read def:law and the concrete mixed formulas to identify the operations the proposed implementation treats as primitives. Then use the appropriate Interactads construction to determine whether compatibility is supplied, derived from checked input contracts, or still missing. Only after that comparison is fixed can a complexity bound be interpreted.

Reopen the comparison if the representation, source hypotheses, crossing implementation, retained observations, accuracy requirement or access to data changes. The table-law calculation does not require a Lean package; its evidence is the written counting proof. No fresh Lean replay is asserted for the cited categorical results.

### Primary diffusion sources

- **[SD15]** Jascha Sohl-Dickstein, Eric A. Weiss, Niru Maheswaranathan and Surya Ganguli, *Deep Unsupervised Learning using Nonequilibrium Thermodynamics*, ICML 2015. [Proceedings and metadata](https://proceedings.mlr.press/v37/sohl-dickstein15.html), [paper](https://proceedings.mlr.press/v37/sohl-dickstein15.pdf). Sections 2.1–2.4: chosen forward process, reverse model, evaluation cost and variational training.
- **[HJA20]** Jonathan Ho, Ajay Jain and Pieter Abbeel, *Denoising Diffusion Probabilistic Models*, NeurIPS 2020. [Version 2](https://arxiv.org/abs/2006.11239v2), [HTML](https://arxiv.org/html/2006.11239v2). Equations (1)–(7), (12), (14), Algorithms 1–2: reverse model, tractable corruption, posterior distinctions, weighted and simplified losses.
- **[V11]** Pascal Vincent, *A Connection Between Score Matching and Denoising Autoencoders*, Neural Computation 23 (2011), 1661–1674. [DOI](https://doi.org/10.1162/NECO_a_00142), [paper mirror](https://gwern.net/doc/ai/nn/diffusion/2011-vincent.pdf). Section 4.2 and appendix: denoising-score objective equivalence.
- **[SSK+21]** Yang Song, Jascha Sohl-Dickstein, Diederik P. Kingma, Abhishek Kumar, Stefano Ermon and Ben Poole, *Score-Based Generative Modeling through Stochastic Differential Equations*, ICLR 2021. [Version 2](https://arxiv.org/abs/2011.13456v2), [HTML](https://arxiv.org/html/2011.13456v2). Equations (6)–(7) and Section 4.3/Appendix D.1: reverse dynamics, score estimation and preservation of marginal densities by probability flow.
- **[SME21]** Jiaming Song, Chenlin Meng and Stefano Ermon, *Denoising Diffusion Implicit Models*, ICLR 2021. [Version 4](https://arxiv.org/abs/2010.02502v4), [HTML](https://arxiv.org/html/2010.02502v4). Section 3, Theorem 1, Appendix B Lemma 1 and Section 4: alternative latent joints, objective comparison and sampling choices.

These references substantiate the named constructions. They are not a benchmark of current diffusion systems or evidence that every contextual presentation is economical.

