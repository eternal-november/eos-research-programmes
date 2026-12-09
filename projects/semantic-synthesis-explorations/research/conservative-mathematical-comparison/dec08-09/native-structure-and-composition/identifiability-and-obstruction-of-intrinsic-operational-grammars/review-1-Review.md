# Independent grammar audit

63 source declarations and 18 reciprocal-audit declarations independently replayed. Exact recognition-width theorem for every Boolean extension of the implication grammar, with 10 additional strict-checked sample/arity-compression results.

## TeX audit and spectrum theorem

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{theorem}{Theorem}
\newcommand{\Gen}{\operatorname{Gen}}
\title{Independent audit of intrinsic grammar obstructions\\and the exact zero-cover recognition spectrum}
\date{7 December 2026}
\begin{document}\maketitle
\section*{Disposition}
The source manuscript
\emph{Internal manuscript reference}
passes independent written review and fresh strict replay of all 63 supplied Lean declarations. Replay request \texttt{[historical check receipt omitted]}, Lean 4.28.0, was uncached with no errors, warnings or failed declarations. The two source fragments and two statement fragments were each concatenated in order, with one common inert trailing comment added to force a fresh independent replay. No admitted sorries, extra statement axioms, import relaxation, definitional-equality replacement or bit-vector decision axioms were enabled.

The companion audit
\emph{Internal manuscript reference}
has also been independently reviewed. All 18 supplemental declarations pass fresh strict replay, request \texttt{[historical check receipt omitted]}, uncached and without errors, warnings or failed declarations. The partial-label interval theorem, joint-output circuit example and nonretract native-sort examples are mathematically sound at the stated grades.

The new theorem below classifies the exact minimum observation width for \emph{every} single Boolean operation added to the implication grammar. It simultaneously covers the first differing term arity, the first separating partial operational table, and the first separating invariant relation. Ten supplemental Lean results verify its actual sample-interpolation and arity-compression mechanisms. The minimum-cardinality assembly is written, not claimed fully formalized.

\section{Written review of the source}
The full-row invariant reconstruction theorem is correct. For a candidate operation absent from a clone, the invariant relation of actual term evaluations on its full input domain contains the original projection columns but not that operation's output column. The finite-row version is exactly pointwise finite interpolation, not full equality on an infinite carrier. The many-sorted adaptation requires the stated whole family of output relations under all typed substitutions; it is not obtained by forgetting source profiles.

The centralizer closure correctly measures a different observation interface. Every actual power homomorphism is componentwise an operation commuting with all original operations. Symmetric commutation gives the triple-centralizer law and the largest doctrine with the same centralizer. This proves comparison indistinguishability without confusing it with operational term equality.

The mixed witness-menu classification correctly handles positive and negative operation, invariant-relation and comparison reports. A bad selected-witness family yields a finite actual term reaching a forbidden map. Finite witness menus make these violation cylinders a compactness obstruction theory. General joint multi-operation evidence is explicitly not reduced to independent existential menus.

The implication clone consists precisely of globally zero-separating functions. The guard construction in the source genuinely expresses every such function using implication alone: after substituting $x_j$ for bottom and $x_j\vee x_i$ for each variable, the $x_j=0$ slice is unchanged while the $x_j=1$ slice becomes one. No bottom primitive is silently granted. The relation $R_k=\{0,1\}^k\setminus\{0^k\}$ exactly tests common zero coordinates in $k$ zero-output rows. The added operation with unit-vector zero rows gives the claimed strict next-width behavior.

The exceptionally strong power-comparison claim also passes. For an implication homomorphism from an arbitrary power into the Boolean carrier, either zero maps to one and the map is constant one, or zero maps to zero and implication defines complementation and joins, making it a Boolean homomorphism. Either map preserves the added top-preserving operation. Taking arbitrary many target components therefore gives literal equality of hom sets between every pair of powers, not merely finite cardinalities.

For the infinite example, the shift/transposition group contains all finitely supported permutations. Every finite injective table extends to one by completing a bijection on the union of its domain and image. The local closure is exactly the essentially unary injections: failure to factor injectively through each possible input coordinate has a two-row witness; finitely many possible coordinates give one finite simultaneous obstruction. A finite-input equivariant map must select an input entry, since a swap outside the finite tuple would otherwise move its output. Its selected equality class depends only on the equality partition. This proves commutation with every injection and hence all claimed finite-power comparison equalities. The infinite relation of permutation-enumerations and the range-exhaustiveness comparison each distinguish doubling exactly as stated.

Finally the linear-resource implication/OR example uses only one binary node when exactly two input occurrences are available. Thus the only binary operations are implication and its swap, neither OR. Cartesian term closure erases this distinction by permitting an input occurrence to be repeated. This is a genuine difference of assembly grade even though the entire extensional Cartesian clone is identical.

\section{Exact zero-cover recognition spectrum}

Let $D$ be the positive-arity Boolean clone generated by implication. Fix an arbitrary Boolean operation
$f:\{0,1\}^n\to\{0,1\}$ with $n\ge1$, and put $E=\Gen(D\cup\{f\})$.

For a zero-output row $x$, write
\[
 Z(f)=\{x:f(x)=0\},\qquad S_x=\{j:x_j=1\}.
\]
Define its \emph{zero-cover number}
\[
 \tau(f)=\min\{|F|:F\subseteq Z(f),\ \bigcup_{x\in F}S_x=\{1,\ldots,n\}\},
 \tag{1}
\]
taking $\tau(f)=\infty$ when no cover exists. A finite cover has a subcover with at most $n$ rows, one chosen for each coordinate, so a finite $\tau$ lies in $[1,n]$.

\begin{theorem}[Exact simultaneous recognition spectrum]
\begin{enumerate}
\item $\tau(f)=\infty$ iff $f\in D$, in which case $E=D$.
\item If $\tau(f)=t<\infty$, the following three minimum positive integers all equal $t$:
\begin{enumerate}
\item the arity of a term operation in $E$ absent from $D$;
\item the number of rows in a partial operational table realized by $E$ but not by $D$;
\item the arity of a relation invariant under $D$ but not under $E$.
\end{enumerate}
An explicit separating relation is $R_t=\{0,1\}^t\setminus\{0^t\}$.
\item If $t\ge2$, $D$ and $E$ nevertheless have exactly the same actual homomorphisms between \emph{all} Cartesian powers, including infinite powers, with identical compositions and any protected functions among those hom sets.
\item If $t=1$, $E$ is the full positive-arity Boolean clone. The constant-one comparison ceases to be a homomorphism.
\end{enumerate}
\end{theorem}

\begin{proof}
A cover fails to exist precisely when some coordinate is zero on every zero-output row, which is global zero-separation and hence membership in $D$.

First isolate the exact partial-table criterion. Given any row family $(x_r)$ and its outputs under $f$, a globally zero-separating operation agrees with that table iff some coordinate is zero on every designated zero-output row. Necessity follows from global separation. For sufficiency, define $g(x)$ to agree with $f(x)$ on the designated rows and equal one everywhere else; the chosen coordinate then witnesses global separation. Thus positive-output sample rows never contribute to the obstruction. A table is impossible in $D$ exactly when the supports of its zero-output rows cover every coordinate. This proves the row minimum $t$ for the specific operation $f$.

For the stronger statement about every operation generated in $E$, if $t>1$ then $f$ preserves $R_{t-1}$: fewer than $t$ zero rows cannot cover all coordinates. Every operation of $D$ preserves it as well, and preservation is closed under substitution. Hence every operation of $E$ is $(t-1)$-locally interpolable by $D$. Therefore no table of fewer than $t$ rows and no $D$-invariant relation of smaller arity separates the doctrines. Also an operation of arity at most $t-1$ preserving $R_{t-1}$ is globally zero-separating, by choosing at most one counter-row per coordinate if it were not. This gives the corresponding lower bound for new operation arity. For $t=1$ the positive-arity lower bounds are automatic.

Take a minimum covering family $x^1,\ldots,x^t$ of zero rows. Applied to the $n$ input columns of the resulting $t$-row matrix, $f$ produces the all-zero column. Each input column is nonzero by the covering property. This is a violation of $R_t$, proving its exact relation width and the upper bound for partial rows.

There is also an explicit $t$-ary operation in $E\setminus D$, even when the supplied $f$ had larger arity. For each original input coordinate $j$ set
\[
 g_j(y_1,\ldots,y_t)=\bigvee_{\{r:x^r_j=1\}}y_r.
 \tag{2}
\]
The index set is nonempty by coverage, so $g_j$ dominates a projection and belongs to $D$. At the $r$th unit vector, $(g_1,\ldots,g_n)$ equals $x^r$. Consequently
\[
 h=f(g_1,\ldots,g_n)
\]
vanishes on all $t$ unit vectors. Their supports cover the $t$ input coordinates, so $h$ is not globally zero-separating. This proves the upper bound and hence exact equality of all three minima.

A one-row zero cover exists iff $f(1,\ldots,1)=0$. Thus $t\ge2$ implies top preservation. Every implication homomorphism from any power is either constant one or a Boolean homomorphism, as proved in the source; both preserve every top-preserving Boolean operation. They therefore preserve $f$ and all of $E$, yielding equality of all actual power comparisons.

If $t=1$, compose $f$ with the already available constant-one operations to produce bottom. Implication with bottom generates all Boolean operations, so $E$ is the full Boolean clone. The constant-one comparison does not preserve bottom, proving the final distinction.
\end{proof}

This is a query-width classification, not a uniform algorithmic tractability claim. It transforms the observation question into an explicit finite covering problem on the zero-output incidence table. The source's special operation has singleton supports on its zero rows, so its cover number is exactly $k+1$. More generally, any top-preserving operation absent from $D$ yields a strict grammar extension invisible to every actual power comparison, with its first operational and relational separating width given by (1).

\section{Review of the 18-theorem companion supplement}
The incomplete-language interval is exact. For a candidate actual PRO, rowwise reachability is reflexive and transitive, and contextual padding is supplied by tensor with identities. Its forward closure of accepted words is the least invariant completion; the words unable to reach a known rejection form the greatest. Their interval contains all and only compatible invariant completions. The individually safe-map envelope need not be a PRO, as the concrete $0\mapsto1\mapsto2$ example proves. Unknown labels are never identified with rejection.

The affine multioutput example is also sound. Its original grammar produces every affine scalar map by independent unary coefficient maps, an XOR merge tree and optional negation. But wire count cannot increase, so a width-preserving two-wire circuit cannot contain a merging XOR. Without that merge, its outputs are unary functions of separate original coordinates, up to permutation. The extra controlled addition has a genuinely two-coordinate dependent output and is absent. Full scalar operation tables do not recover joint-output capabilities.

The free-abelian native-sort examples correctly locate missing target coverage. Finite-rank free groups are closed under splitting idempotents, so their split completion does not add torsion. The same raw parallel maps $2,0:\mathbb Z\to\mathbb Z$ have zero as coequalizer relative to free targets, but $\mathbb Z/2$ in finitely generated abelian groups. Thus a universal property tested only on old targets need not be the intended larger one. The cyclic and Klein-four intermediate sorts also have equal old factorization counts and old composites, while counting incoming witnesses killed by doubling distinguishes them by two versus four. The supplement does not claim equality of their full incoming witness functors with all precomposition actions.

\section{Formal scope}
Ten supplementary Lean results prove actual sample-extension agreement, global separation of that extension under exactly the coordinate condition, the iff for partial-table realizability, the exact support-cover obstruction, the unit-vector evaluation of the disjunction columns, their global separation from nonempty support, and the actual nonseparating compressed operation. The derived minima and their application to entire generated clones use the source's independently checked separation and implication results plus the written proof above.

Ordinary check request: \texttt{[historical check receipt omitted]}. Strict request: \texttt{[historical check receipt omitted]}. Both uncached, zero warnings, errors or failed declarations, without allowed sorries or added statement axioms. The classical Boolean clone facts are not claimed new. The exact three-way minimum and explicit arity compression are a derived strengthening of this project's observation boundary; no unsupported historical priority claim is made.

\section*{Overall scope}
The constructive and obstruction sides now distinguish contextual resource grammar, Cartesian term grammar, all-power comparison category, joint-output capability, native retract materialization and richer quotient-sort coverage. Their equivalences are not interchangeable. The results are substantive conditional reconstruction and sharp failure theorems, not discovery of an arbitrary unknown semantic universe from unlabelled scores.
\end{document}

```

## Supplemental Lean source

```lean
import Mathlib
namespace ZeroCoverAudit
variable {J K : Type*}
def GlobalSep (f : (J → Bool) → Bool) : Prop :=
  ∃ j, ∀ x, f x = false → x j = false
noncomputable def SampleExtend (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (x : J → Bool) : Bool := by
  classical
  exact if ∃ r, rows r = x then f x else true

theorem sample_extend_agrees (f : (J → Bool) → Bool) (rows : K → J → Bool) (r : K) :
    SampleExtend f rows (rows r) = f (rows r) := by
  classical
  simp [SampleExtend, show ∃ s, rows s = rows r from ⟨r,rfl⟩]

theorem sample_extend_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (j : J)
    (hj : ∀ r, f (rows r) = false → rows r j = false) :
    GlobalSep (SampleExtend f rows) := by
  classical
  refine ⟨j, ?_⟩
  intro x hx
  by_cases hr : ∃ r, rows r = x
  · obtain ⟨r,rfl⟩ := hr
    exact hj r ((sample_extend_agrees f rows r) ▸ hx)
  · simp [SampleExtend,hr] at hx

theorem sample_interpolation_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∃ j, ∀ r, f (rows r) = false → rows r j = false := by
  constructor
  · rintro ⟨g,⟨j,hj⟩,heq⟩
    refine ⟨j, ?_⟩
    intro r hr
    exact hj (rows r) ((heq r).trans hr)
  · rintro ⟨j,hj⟩
    exact ⟨SampleExtend f rows, sample_extend_separated f rows j hj,
      sample_extend_agrees f rows⟩

theorem sample_obstruction_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (¬ ∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∀ j, ∃ r, f (rows r) = false ∧ rows r j = true := by
  classical
  rw [sample_interpolation_iff]
  push_neg
  simp only [Bool.not_eq_false]

noncomputable def Basis (r : K) : K → Bool := by
  classical
  exact fun s => decide (s=r)
noncomputable def ColumnOr (rows : K → J → Bool) (j : J) (y : K → Bool) : Bool := by
  classical
  exact decide (∃ r, rows r j = true ∧ y r = true)

theorem basis_self (r : K) : Basis r r = true := by
  classical
  simp [Basis]

theorem column_or_basis (rows : K → J → Bool) (j : J) (r : K) :
    ColumnOr rows j (Basis r) = rows r j := by
  classical
  simp [ColumnOr,Basis]

theorem column_or_separated (rows : K → J → Bool) (j : J)
    (hc : ∃ r, rows r j = true) : GlobalSep (ColumnOr rows j) := by
  classical
  obtain ⟨r,hr⟩ := hc
  refine ⟨r, ?_⟩
  intro y hy
  have hn : ¬ ∃ s, rows s j = true ∧ y s = true := by
    simpa [ColumnOr] using hy
  have : y r ≠ true := fun h => hn ⟨r,hr,h⟩
  exact Bool.eq_false_iff.mpr this

noncomputable def Compressed (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (y : K → Bool) : Bool :=
  f (fun j => ColumnOr rows j y)

theorem compressed_at_basis (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (r : K) :
    Compressed f rows (Basis r) = f (rows r) := by
  unfold Compressed
  congr 1
  funext j
  exact column_or_basis rows j r

theorem compressed_not_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (hz : ∀ r, f (rows r) = false) :
    ¬ GlobalSep (Compressed f rows) := by
  rintro ⟨r,hr⟩
  have h := hr (Basis r) ((compressed_at_basis f rows r).trans (hz r))
  rw [basis_self] at h
  contradiction

theorem zero_cover_compression (f : (J → Bool) → Bool)
    (rows : K → J → Bool)
    (hz : ∀ r, f (rows r) = false)
    (hc : ∀ j, ∃ r, rows r j = true) :
    (∀ j, GlobalSep (ColumnOr rows j)) ∧
      ¬ GlobalSep (Compressed f rows) :=
  ⟨fun j => column_or_separated rows j (hc j), compressed_not_separated f rows hz⟩
end ZeroCoverAudit

```

## Exact supplementary skeleton

```lean
import Mathlib
namespace ZeroCoverAudit
variable {J K : Type*}
def GlobalSep (f : (J → Bool) → Bool) : Prop :=
  ∃ j, ∀ x, f x = false → x j = false
noncomputable def SampleExtend (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (x : J → Bool) : Bool := by
  classical
  exact if ∃ r, rows r = x then f x else true

theorem sample_extend_agrees (f : (J → Bool) → Bool) (rows : K → J → Bool) (r : K) :
    SampleExtend f rows (rows r) = f (rows r) := by
  sorry

theorem sample_extend_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (j : J)
    (hj : ∀ r, f (rows r) = false → rows r j = false) :
    GlobalSep (SampleExtend f rows) := by
  sorry

theorem sample_interpolation_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∃ j, ∀ r, f (rows r) = false → rows r j = false := by
  sorry

theorem sample_obstruction_iff (f : (J → Bool) → Bool)
    (rows : K → J → Bool) :
    (¬ ∃ g, GlobalSep g ∧ ∀ r, g (rows r) = f (rows r)) ↔
      ∀ j, ∃ r, f (rows r) = false ∧ rows r j = true := by
  sorry

noncomputable def Basis (r : K) : K → Bool := by
  classical
  exact fun s => decide (s=r)
noncomputable def ColumnOr (rows : K → J → Bool) (j : J) (y : K → Bool) : Bool := by
  classical
  exact decide (∃ r, rows r j = true ∧ y r = true)

theorem basis_self (r : K) : Basis r r = true := by
  sorry

theorem column_or_basis (rows : K → J → Bool) (j : J) (r : K) :
    ColumnOr rows j (Basis r) = rows r j := by
  sorry

theorem column_or_separated (rows : K → J → Bool) (j : J)
    (hc : ∃ r, rows r j = true) : GlobalSep (ColumnOr rows j) := by
  sorry

noncomputable def Compressed (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (y : K → Bool) : Bool :=
  f (fun j => ColumnOr rows j y)

theorem compressed_at_basis (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (r : K) :
    Compressed f rows (Basis r) = f (rows r) := by
  sorry

theorem compressed_not_separated (f : (J → Bool) → Bool)
    (rows : K → J → Bool) (hz : ∀ r, f (rows r) = false) :
    ¬ GlobalSep (Compressed f rows) := by
  sorry

theorem zero_cover_compression (f : (J → Bool) → Bool)
    (rows : K → J → Bool)
    (hz : ∀ r, f (rows r) = false)
    (hc : ∀ j, ∃ r, rows r j = true) :
    (∀ j, GlobalSep (ColumnOr rows j)) ∧
      ¬ GlobalSep (Compressed f rows) := by
  sorry

end ZeroCoverAudit

```
