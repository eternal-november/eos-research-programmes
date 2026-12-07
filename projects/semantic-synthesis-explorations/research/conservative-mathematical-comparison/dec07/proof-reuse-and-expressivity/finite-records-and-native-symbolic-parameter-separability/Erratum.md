## Append-only reviewed erratum and corrected attribution — 2026-12-07

**Status: independently reviewed; two literal corrections required and now supplied below.** The [independent audit](Review.md) accepted all 45 exact Lean declarations (fresh strict AXLE receipt (receipt retained privately); no errors/warnings) and the written proofs subject to these statement corrections. The original source and skeleton above remain frozen to preserve exact reviewed provenance. These corrections supersede the indicated TeX clauses.

### 1. Nonzero local denominators

The rational-function theorem (label `t:rational`), item (3), must require **nonzero** polynomials on both sides. Replace the item by:

\[
 \exists a\in k[\mathbf x_S]\setminus\{0\},\quad
 \exists b\in k[\mathbf x_{S^c}]\setminus\{0\},\quad D\mid ab.
\]

Without the nonzero condition every \(D\) divides the zero product, incorrectly trivializing this criterion. The existing forward proof actually produces nowhere-zero \(a,b\) on the respective actual domains. The converse uses nonzero-factor unique factorization; item (4) then produces a product equal to \(D\) up to a unit, guaranteeing nowhere-zero local denominators. All implications, the irreducible support partition, rank formula and examples now hold exactly as proved. There is no change in the formal core.

### 2. Empty original index set

The canonical finest separated partition theorem (label `t:finest`), formula (10), allows finite index set \(I=\varnothing\). Include the explicit outer scalar coefficient:

\[
 F(z)=\sum_{\ell=1}^{L}\lambda_\ell
               \prod_{B\in\Pi_F}g_{\ell B}(z_B),
 \qquad\lambda_\ell\in k .
\]

For nonempty partitions the coefficient can be absorbed into any one block factor, so the prior expressions, local-vector-space membership, rank and summand bounds are unchanged. For \(I=\varnothing\), the product carrier is a singleton; its unique partition is empty and one scalar coefficient represents every nonzero constant, with the zero family the empty sum. This removes the erroneous restriction to sums of copies of the empty product \(1\). No other proof or Lean statement changes.

### 3. Exact antecedents and revised contribution claim

The review identified stronger direct precedents than the original references. The following primary sources have now been checked:

- S. Cosmadakis, G. Kuper and L. Libkin, *On the Orthographic Dimension of Definable Sets*, IPL 79 (2001), 141–145, [author manuscript](https://homepages.inf.ed.ac.uk/libkin/papers/ipl00.pdf), Theorem 1 and Corollary 1, prove closure of conforming Boolean-definable partitions under meet and the unique least partition. With a relation symbol for an arbitrary Boolean family and the relevant actual parameters admitted, this is precisely the Boolean specialization of the present finest-partition theorem. The latter must not be claimed new at Boolean grade.

- L. Libkin, *Variable Independence for First-Order Definable Constraints*, TOCL 4 (2003), 431–451, [author manuscript](https://homepages.inf.ed.ac.uk/libkin/papers/tocl-icalp00.pdf), Lemma 4 and Corollary 5, give the finite-index characterization by actual row-equivalence classes and its blockwise extension. Proposition 9 uses invariant representative selection and finite-index recognition in o-minimal real structures. The earlier manuscript's definable quotient and Boolean finite index are thus also classical, not new theorems of definable choice. The numeric output comparison, arbitrary field-valued sampled rank expressions and one-sided crossing-count laws are the connecting claims here.

- J. Cadney, M. Huber, N. Linden and A. Winter, [*Inequalities for the Ranks of Quantum States*](https://arxiv.org/abs/1308.0539), Theorem 1, proves the four-factor complex tensor flattening inequality \(r_A\leq r_{AB}r_{AC}\). This is exactly the manuscript's crossing-intersection inequality over complex finite grids, and finite actual subgrids already imply its arbitrary-carrier complex version. The present direct algebraic proof gives it over any field with actual-slice factor reconstruction. Z. Song, L. Chen, Y. Sun and M. Hu, [arXiv:2105.07679](https://arxiv.org/abs/2105.07679), Theorem 9 and displayed inequality (81), establish also the stronger symmetric-difference cut inequality \(r_{BC}\leq r_{AB}r_{AC}\) in the complex case. Finite subgrids carry this to arbitrary complex carriers. No assertion of arbitrary-field validity of the latter follows from this source.

- K. Conrad, [*Tensor Products II*](https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod2.pdf), §7 Example 7.10, pp. 35–36, gives the rational-field tensor embedding with product-of-nonzero-one-sided-denominators image, including the mixed denominator obstruction. This separated-denominator algebra is classical. The manuscript connects it to arbitrary set-function finite rank on genuine Zariski-dense product carriers through actual sampled rational slices, and hence to the canonical many-axis support partition and coefficient-rank formula.

- Kemper's Theorem 2.1 and Example 2.3 already explicitly supply finite separating sets in finitely generated function algebras (over a Noetherian commutative base, stronger than the field specialization here), and finite separating coordinates without finite algebra generation. For real topology the stronger proper definable quotient is explicitly Fujita–Kawakami [arXiv:2212.06401v1](https://arxiv.org/abs/2212.06401), Theorem 3.9; compact closed equivalence meets its properness premise. Neither extensional coordinate choice nor the topological quotient existence itself is a novelty claim.

The manuscript should therefore be read as an integrated relative mathematical classification of different representability grades, not discovery of the Boolean orthographic partition, finite complex flattening inequality, separating-invariant theorem, or rational tensor localization. In particular, the actual-function rank connection over arbitrary fields and carriers, one-sided finite record lattice and quantitative crossing bounds for infinite outcome alphabets, and the systematic separation of finite record, native coordinate, algebraic and uniform symbolic comparison grades are the relevant joint claims. No literature-based novelty assertion beyond these exact mathematical connections is made.

The audit also independently checked 896,000 ordered finite cut comparisons (1,792,000 record bounds and 5,376,000 rank bounds), with no discrepancy. Pure static mathematical scope remains unchanged.
