**Independent audit passed.** All 46 source declarations replayed fresh; written exact-category, group-action, native-domain and heterogeneous-witness arguments reviewed. Adds complete classification of coherent lifts over a full free-action orbit quotient, with 10 strict declarations.

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{theorem}{Theorem}
\title{Independent audit: actual quotient materialization\\and classification of coherent torsor-frame lifts}
\date{7 December 2026}\author{}
\begin{document}\maketitle
\section{Verdict and independent formal replay}
The source \textit{Actual quotient materialization and heterogeneous witness obstructions beyond split types}, sequence 1, passes independent written review within its stated scope. All 46 supplied Lean theorem declarations pass a fresh strict Lean 4.28.0 replay with the exact source and skeleton, each carrying the same inert unique audit comment to avoid caching. Request:
\[
\texttt{[historical check receipt omitted]}.
\]
The run was uncached with no errors, warnings, failed declarations, permitted sorries, statement axioms or bv\_decide. Category-level and general group-action conclusions remain written proofs exactly as the source declares.

The regular/exact closure proof keeps ambient fullness, finite product closure and actual subobjects explicit. The saturated relation calculus correctly distinguishes semantic quotient maps from admitted functions on representatives. The necessary full-subobject-coverage addition is supported by \href{https://tac.mta.ca/tac/volumes/1999/n3/n3.pdf}{Lack, Lemma 3.1}: a regular category is subobject-closed in its own regular exact completion. This does not identify its external ambient subobjects.

The Boolean countermodel is substantive. In the common old category, morphisms choose coordinates or constant one. Equalizers and images are equality/pinned-one patterns. An internal equivalence containing the full diagonal can impose only matching of corresponding coordinates, so its quotient is a raw coordinate projection. Thus the old category is genuinely exact. The actual subset $R_{k+1}$ is nevertheless an intended subalgebra in one ambient variety and not the other. Exact old hom knowledge therefore does not determine actual new-domain coverage.

The orbit criteria correctly count whole orbits, not points. Retractions require both equal-type embedding capacities and a compatible target for every remaining source orbit. Subquotients require an injective compatible assignment from target orbits to source orbits. Finite Hall is not silently extended to arbitrary infinite menus. The finite carrier generation proof uses a tuple enumerating the entire carrier followed by appendages: equal group translates would have to fix the enumeration and hence every appendage entry. This gives the stated number of distinct kernel-stabilizer orbits.

The actual lift criterion is an exact product of stabilizer-fixed fibres. The normalizer extension correctly distinguishes surjectivity (every arrow lifts) from a homomorphic section (one coherent family). The $C_4\to C_2$ example remains an obstruction inside the full equivariant raw grammar, not an artifact of restricting lift choices.

The heterogeneous graph problem also passes. Complete variable-center squared residuals and the discrete matching mark determine exactly $(z,du)$, while a single score would not. Weighted orthogonal projection solves the continuous value subproblem. The four-cycle calculations recover the competing values $1$ and $\lambda$, the tie, and both complete affine witness families. The scalar baseline is honestly ordinary Hodge/least squares elimination; the additional obstruction concerns actual gauge-respecting native types and witness policies, not a claimed numerical speedup.

\section{A sharper positive boundary: every coherent lift on a free orbit quotient}
The source proves that free raw actions allow each quotient map to be lifted, and gives a coherent gauge-carrying construction with a chosen anchor. The following classifies all coherent choices when the quotient is the \emph{full orbit quotient} and all set maps of its orbit set are allowed.

Let $G$ be any group, $Q$ a nonempty set, and identify a free $G$-set with $X=G\times Q$ after choosing one point in each orbit; $G$ acts by left multiplication on the first coordinate. Every equivariant lift of a function $f:Q\to Q$ has a unique expression
\[
                  F_f(g,x)=(g\,a_f(x),f(x)).
\]
Strict preservation of composition is exactly
\[
                 a_{h\circ f}(x)=a_f(x)a_h(f(x)).              \tag{1}
\]
This equation also forces the identity coefficients to be one.

\begin{theorem}[Complete coherent-lift classification]
Fix $x_0\in Q$. Every coherent choice of actual lifts $F_f$ for all functions $f:Q\to Q$ is uniquely represented by a normalized frame $b:Q\to G$, $b(x_0)=1$, through
\[
                 a_f(x)=b(x)^{-1}b(f(x)).                    \tag{2}
\]
Conversely every normalized frame gives such a coherent lift family. Without normalization, two frames give the same family exactly when they differ by common left multiplication. Thus if $G,Q$ are finite, the number of coherent families in these fixed coordinates is $|G|^{|Q|-1}$.
\end{theorem}
\begin{proof}
Let $c_x$ be the constant map with value $x$ and set $b(x)=a_{c_x}(x_0)$. The relation $f c_x=c_{f(x)}$ gives
\[
                   b(x)a_f(x)=b(f(x)),
\]
proving (2). Idempotence of $c_{x_0}$ gives $b(x_0)=b(x_0)^2$, hence normalization. Conversely (2) telescopes to (1) and gives $a_{\mathrm{id}}=1$. Equal coefficient families, evaluated at $f=c_x$ and argument $x_0$, identify normalized frames. For arbitrary frames the same calculation gives
$b'(x)=k b(x)$ with $k=b'(x_0)b(x_0)^{-1}$; this common left factor cancels in (2). Counting normalized functions proves the finite formula.
\end{proof}

This theorem is elementary cocycle/coboundary algebra, not a claim of new abstract group theory. Its role is to pin the extra witness policy exactly. Full free-orbit quotient transport admits a coherent family, but observations invariant under independent changes of orbit frames do not select a unique family when both $|G|$ and $|Q|$ exceed one. The choice set is explicit rather than hidden behind an existential section.

There is no contradiction with the source's $C_4$ obstruction. There the native quotient $G/K$ retains a nontrivial $G$-action and is not the full orbit quotient $X/G$; the native map family is equivariant, and its normalizer extension need not split. Nor does (2) prove an arbitrary stricter grammar admits these trackers: every selected actual map must still pass its extra contextual observations.

This exact positive boundary complements the \textit{recognition-to-materialization theorem}. It supplies a coherent family when full orbit-quotient coverage and all equivariant representative maps are genuinely present. For partial quotients, enlarged overlap scopes still need the representative-preserving back test. For literal quotient sections, fixed-point obstruction remains: coherent representative transport carries the incoming gauge instead of selecting an invariant raw point from a quotient value.

\section{Additional formal verification}
Ten additional declarations check the frame identity and cocycle, actual tracker descent, equivariance, identity and composition, forced coboundary formula from all constant-map compositions, base normalization, uniqueness and common-left-frame invariance. Strict request
\[
\texttt{[historical check receipt omitted]}
\]
passed uncached with no errors or warnings and no permitted sorries or added axioms. These formulas are the central algebraic content of the classification; the general free-action coordinate identification and finite count are written consequences.
\end{document}
```

# Lean supplement

```lean
import Mathlib
namespace QuotientFrames
variable {G Q : Type*} [Group G]

def coeff (b : Q → G) (f : Q → Q) (x : Q) : G := (b x)⁻¹ * b (f x)
def tracker (b : Q → G) (f : Q → Q) (p : G × Q) : G × Q :=
  (p.1 * coeff b f p.2, f p.2)

theorem frame_identity (b : Q → G) (x : Q) : coeff b id x = 1 := by
  simp [coeff]

theorem frame_cocycle (b : Q → G) (f g : Q → Q) (x : Q) :
    coeff b (g ∘ f) x = coeff b f x * coeff b g (f x) := by
  simp [coeff,Function.comp_apply,mul_assoc]

theorem tracker_descends (b : Q → G) (f : Q → Q) (p : G × Q) :
    (tracker b f p).2 = f p.2 := rfl

theorem tracker_equivariant (b : Q → G) (f : Q → Q) (k : G) (p : G × Q) :
    tracker b f (k*p.1,p.2) =
      (k*(tracker b f p).1,(tracker b f p).2) := by
  simp [tracker,mul_assoc]

theorem tracker_identity (b : Q → G) : tracker b id = id := by
  funext p
  simp [tracker,frame_identity]

theorem tracker_composition (b : Q → G) (f g : Q → Q) :
    tracker b (g ∘ f) = tracker b g ∘ tracker b f := by
  funext p
  simp [tracker,frame_cocycle,Function.comp_apply,mul_assoc]

theorem cocycle_coboundary (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) (f : Q → Q) (x : Q) :
    a f x = (a (fun _ => x) q0)⁻¹ * a (fun _ => f x) q0 := by
  have h := ha (fun _ => x) f q0
  change a (fun _ => f x) q0 = a (fun _ => x) q0 * a f x at h
  rw [h,←mul_assoc,inv_mul_cancel,one_mul]

theorem constant_base_normalized (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) : a (fun _ => q0) q0 = 1 := by
  have h := ha (fun _ => q0) (fun _ => q0) q0
  change a (fun _ => q0) q0 = a (fun _ => q0) q0 * a (fun _ => q0) q0 at h
  apply mul_left_cancel (a := a (fun _ => q0) q0)
  simpa using h.symm

theorem normalized_frame_unique (b c : Q → G) (q0 : Q)
    (hb : b q0 = 1) (hc : c q0 = 1)
    (he : ∀ f x, coeff b f x = coeff c f x) : b = c := by
  funext x
  have h := he (fun _ => x) q0
  simpa [coeff,hb,hc] using h

theorem common_left_frame_change (b : Q → G) (k : G) (f : Q → Q) (x : Q) :
    coeff (fun x => k * b x) f x = coeff b f x := by
  simp [coeff,mul_assoc]
end QuotientFrames
```

# Exact statement skeleton

```lean
import Mathlib
namespace QuotientFrames
variable {G Q : Type*} [Group G]

def coeff (b : Q → G) (f : Q → Q) (x : Q) : G := (b x)⁻¹ * b (f x)
def tracker (b : Q → G) (f : Q → Q) (p : G × Q) : G × Q :=
  (p.1 * coeff b f p.2, f p.2)

theorem frame_identity (b : Q → G) (x : Q) : coeff b id x = 1 := by
  sorry

theorem frame_cocycle (b : Q → G) (f g : Q → Q) (x : Q) :
    coeff b (g ∘ f) x = coeff b f x * coeff b g (f x) := by
  sorry

theorem tracker_descends (b : Q → G) (f : Q → Q) (p : G × Q) :
    (tracker b f p).2 = f p.2 := by
  sorry

theorem tracker_equivariant (b : Q → G) (f : Q → Q) (k : G) (p : G × Q) :
    tracker b f (k*p.1,p.2) =
      (k*(tracker b f p).1,(tracker b f p).2) := by
  sorry

theorem tracker_identity (b : Q → G) : tracker b id = id := by
  sorry

theorem tracker_composition (b : Q → G) (f g : Q → Q) :
    tracker b (g ∘ f) = tracker b g ∘ tracker b f := by
  sorry

theorem cocycle_coboundary (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) (f : Q → Q) (x : Q) :
    a f x = (a (fun _ => x) q0)⁻¹ * a (fun _ => f x) q0 := by
  sorry

theorem constant_base_normalized (a : (Q → Q) → Q → G)
    (ha : ∀ f g x, a (g ∘ f) x = a f x * a g (f x))
    (q0 : Q) : a (fun _ => q0) q0 = 1 := by
  sorry

theorem normalized_frame_unique (b c : Q → G) (q0 : Q)
    (hb : b q0 = 1) (hc : c q0 = 1)
    (he : ∀ f x, coeff b f x = coeff c f x) : b = c := by
  sorry

theorem common_left_frame_change (b : Q → G) (k : G) (f : Q → Q) (x : Q) :
    coeff (fun x => k * b x) f x = coeff b f x := by
  sorry

end QuotientFrames
```
