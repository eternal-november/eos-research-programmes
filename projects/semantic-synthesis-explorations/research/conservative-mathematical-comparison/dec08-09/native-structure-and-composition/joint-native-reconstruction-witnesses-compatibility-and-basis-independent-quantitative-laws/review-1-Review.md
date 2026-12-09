**Independent mathematical audit: pass.** All 40 supplied Lean theorems pass fresh strict verification. The written coend, compatibility-domain and ordinary Karoubi grade results stand under the stated assumptions. The audit also derives a broader restriction/extension theorem for all nuclei under any full retract-dense quantaloid inclusion, with five supplementary checked Lean theorems. Scope qualification and the remaining raw-law identification gap are explicit.

Audited manuscript: [internal manuscript reference]
Companion obstruction: [internal manuscript reference]

# Audit TeX manuscript

Concatenate the following three blocks in order.

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{theorem}{Theorem}
\title{Independent audit of joint native reconstruction from raw mathematical laws}
\date{7 December 2026}\author{}
\begin{document}\maketitle
\paragraph{Disposition.} Pass the central written theorems at their stated grades. Fresh uncached strict AXLE replay of all 40 supplied theorem statements and proofs passes on Lean 4.28.0, request \texttt{[historical check receipt omitted]}. An identical inert trailing comment was added to both inputs solely to force that replay. Zero errors, warnings, or failed declarations; no permitted sorries, statement axioms, bit-vector decision axioms, import mismatch or definitional-equality substitution.

\section*{Witness reconstruction and compatibility}
The density theorem supplies an actual sifted or filtered arity slice with colimit $X$. Preservation by $W$ thus identifies its value at $X$ with the coend quotient evaluation. Conversely a coend of the indicated representables times fixed sets preserves the selected colimits: multiplication by a fixed set and colimits commute with colimits in Set. Fullness supplies the terminal object $(P,1_P)$ at an old arity, proving the restriction unit invertible. Natural transformations respect the elementary moves. This establishes the claimed equivalence of continuous record functors with functors on the arities. It uses classical free completion and left Kan extension, not a new density theorem.

The identity-support criterion is sharp: hitting $1_P$ is precisely retract coverage by some arity $Q$, and the proposed recovery code $[Q,fr,s]$ is independent of every other code because fullness provides the comparison $br:Q\to R$. The counterexample of involutions in groups is sound, including the common section of the reflexive pair and loss of its newly emergent involution. A finite-limit domain requires continuity in its own right whenever the chosen colimits do not commute with its domain limits. Exactness of every protected object and arrow record therefore need not imply exactness of composable pairs of proof records at the sifted grade. Filtered colimits repair precisely the finite-domain commutation problem, not every unknown source transport law. The theorem preserves supplied witness composition rather than pretending to infer it from aggregate values.

\section*{Quantitative grades}
The ordinary Karoubi envelope has actual split maps between each new and old object. Shuttling stable subsets into the original hom and old-closure elements back establishes the unique extension (9), rather than mere existence of one lift. For $S\subseteq D$, the inclusions $S\subseteq k(S)\cap D\subseteq k(S)$ give $k(k(S)\cap D)=k(S)$, yielding exact order reflection for grades of stable subsets. If $\widehat k(T)=T$ then $p(k(p^{-1}T))\subseteq k(T)\cap D=T$, proving that the inverse-image cut is closed; the converse follows since $p$ fixes stable arrows. Every quotient grade $r$ in the old corner comes from an actual subset $dSe$ of stable maps because $r=q(d)q(S)q(e)=q(dSe)$. These comparisons preserve quotient composition and marked identities.

A precision qualification: a predicate sending arbitrary unions to conjunctions defines a raw cut, realizable as upper cut for \emph{some} strict join-generated law (e.g.\ identity nucleus). For a \emph{specified} nucleus its raw cut must additionally be closed. The subsequent inverse constraints (13) correctly enforce that condition. Setwise tupling assumes actual products and split maps compatible with the stipulated tupling operation; no general categorical product of quantitative grades follows. No arbitrary lex presentation is equated merely by Karoubi splitting.

The lower and upper closures in (13) rely on the audited vocabulary theorem. Horn cuts closed under the positive contextual implications are intersection-stable; inverse images along the actual composition contexts again satisfy the implications. They yield the least nucleus. Inverse images of the observed cuts give the greatest permitted contextual closure. Signed inequalities are transported using the exact reflection (12). Negative tests may eliminate candidates, and failure at the least nucleus is decisive. Only translated protected evidence defines the same feasibility question across different bases.


```

```tex
\section*{A strictly more general retract-density theorem}
The following independently derived generalization does not require powerset input or singleton-map grades. For the general nucleus setting, compare \href{https://doi.org/10.1016/0022-4049(91)90130-T}{Rosenthal}; ordinary split-idempotent corners of quantaloids are standard. No priority claim for the abstract quantified theorem is made.
\begin{theorem}
Let $\mathcal Q$ be any quantaloid and $\mathcal C$ a full subquantaloid such that every object $X$ is a retract of some $B_X$ in $\mathcal C$. Write $i_X:X\to B_X$, $r_X:B_X\to X$ with $r_Xi_X=1_X$. Restriction is an order isomorphism from nuclei on $\mathcal Q$ to nuclei on $\mathcal C$. Its inverse is
\[
 J(f)=r_Y\,j(i_Y f r_X)\,i_X,\qquad f:X\to Y.
\]
It is independent of the chosen retractions. The $J$-closed hom-lattice is isomorphic via $f\mapsto j(i_Y f r_X)$ to the ordered corner of $j$-closed arrows $a:B_X\to B_Y$ satisfying $j(p_Ya p_X)=a$, where $p_X=i_Xr_X$. The corner has its own induced complete lattice operations (not necessarily the ambient ones). Composition is the corresponding closed composition.
\end{theorem}
\begin{proof}
Let $a=i_Y f r_X$ so $p_Y a p_X=a$. Monotone composition proves extensivity of $J$ and monotonicity. Nucleus multiplicativity gives the shuttle inequality $b j(c)d\le j(bcd)$ for all old composable arrows, since $b\le j(b)$, $d\le j(d)$. Thus $p_Y j(a)p_X\le j(a)$ and $j(p_Y j(a)p_X)\le j(a)$, proving $J^2(f)\le J(f)$. Extensivity gives the reverse.

For $g:Y\to Z$, write $b=i_Zg r_Y$. Using $p_Y\le j(p_Y)$ and multiplicativity,
\[
 J(g)J(f)=r_Z j(b)p_Yj(a)i_X
          \le r_Z j(bp_Ya)i_X=J(gf).
\]
The last equality uses $r_Yi_Y=1_Y$. This proves the nucleus law. For old $f$, shuttling both sides yields $r_Y j(a)i_X\le j(f)$ and $i_Y j(f)r_X\le j(a)$; the latter gives $j(f)\le J(f)$. Hence restriction is $j$.

For any other extension $M$, the same inequality gives $i_Y M(f)r_X\le M(a)=j(a)$, so $M(f)\le J(f)$; conversely $J(f)=r_Y M(a)i_X\le M(f)$. This proves uniqueness, independence of the chosen splits and the order isomorphism.

For $J$-closed $f$, $A=j(i_Y f r_X)$ satisfies $p_Y A p_X=i_YJ(f)r_X=i_Yf r_X$, so $j(p_Y A p_X)=A$. For a $j$-closed corner arrow $a$, $r_Ya i_X$ is $J$-closed since $j(p_Y a p_X)=a$. These formulas are monotone and inverse. The image of $J(gf)$ is $j(i_Zgf r_X)$; in the old quotient the composition of the images of the closed $g,f$ equals $j(j(i_Zg r_Y)j(i_Yf r_X))=j(i_Zgf r_X)$ by the nucleus law and extensivity. The corner identity is $j(p_X)$.
\end{proof}
Both ordinary Karoubi envelopes of powerset categories and splitting any designated idempotents of an arbitrary quantaloid satisfy the hypothesis. Retract density is essential to the proof: adding a disconnected nontrivial quantale creates nuclei unrelated to the old object. Five supplemental Lean declarations strictly verify the typed sandwich identity, extension inflation, monotonicity, shuttle inequality and exact restriction in an arbitrary locally partially ordered category with monotone composition. The remaining idempotence, composition and uniqueness arguments are written above. The five passed strict replay on Lean 4.28.0, request \texttt{[historical check receipt omitted]}.


```

```tex
\section*{Remaining bridge obligation}
The companion finite-incidence theorem identifies finite diagrams up to relative isomorphism under a fixed role grammar and sufficiently discriminating connected count tests. It does not identify the class of all lawful records or their actual morphisms merely from the count profiles of separately observed instances. Obtaining these data requires a complete grammar and independently justified map law, or a sufficiently dense presentation with an explicit completeness theorem. The present constructive result starts after that step; replacing the missing input by its desired category would not close the unrestricted bridge.

Even unique relative object classes do not guarantee functorial lift. For each map $f$ in a small original source category, let $L(f)$ be the finite set of actual allowed lifts between already chosen finite expansions. A strict reconstruction functor exists exactly when every finite subsystem of constraints -- choose each lift, preserve identities, respect all composition equations -- has a solution. Indeed they are closed finite-coordinate constraints in the compact product $\prod_f L(f)$, and finite consistency supplies the finite intersection property (including nonemptiness of the individual factors). Nonemptiness of every separate fibre alone gives no composition guarantee. For infinite lift sets an additional compactness principle is needed. The four-cycle obstruction of the companion manuscript is thus relevant also after object recovery is exact.

The companion two-label countermodel family survives any proposed reconstruction from evidence factoring through a fixed joint-return width even with complete word equality. The results jointly identify the residual observation and transport distinctions, not an unrestricted recovery method. Their conditional positive scope is nonetheless substantially stronger than arbitrary rewriting to a common encoding because it returns actual protected readouts, their determined equality kernel, witness composition, and the whole compatible grade-law space.
\end{document}
```

# Supplemental typed Lean results

```lean
import Mathlib
namespace RetractNucleusAudit
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable [∀ X Y : C, PartialOrder (X ⟶ Y)]
variable (mc : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
variable (O : C → Prop)
structure PNuc where
  k : ∀ {X Y : C}, O X → O Y → (X ⟶ Y) → (X ⟶ Y)
  ext : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), f ≤ k hx hy f
  mono : ∀ {X Y : C} (hx : O X) (hy : O Y) {f g : X ⟶ Y}, f ≤ g → k hx hy f ≤ k hx hy g
  idem : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), k hx hy (k hx hy f) = k hx hy f
  mul : ∀ {X Y Z : C} (hx : O X) (hy : O Y) (hz : O Z) (f : X ⟶ Y) (g : Y ⟶ Z), k hx hy f ≫ k hy hz g ≤ k hx hz (f ≫ g)
variable (K : PNuc O)
variable (B : C → C) (hb : ∀ X, O (B X))
variable (i : ∀ X, X ⟶ B X) (r : ∀ X, B X ⟶ X)
variable (sp : ∀ X, i X ≫ r X = 𝟙 X)
def extend {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  i X ≫ K.k (hb X) (hb Y) (r X ≫ f ≫ i Y) ≫ r Y

omit [∀ X Y : C, PartialOrder (X ⟶ Y)] in
include sp in
theorem sandwich {X Y : C} (f : X ⟶ Y) :
    i X ≫ (r X ≫ f ≫ i Y) ≫ r Y = f := by
  simp only [← Category.assoc, sp, Category.id_comp]
  rw [Category.assoc, sp, Category.comp_id]

include mc sp in
theorem ext_of_extension {X Y : C} (f : X ⟶ Y) :
    f ≤ extend O K B hb i r f := by
  have h := mc (le_refl (i X)) (mc (K.ext (hb X) (hb Y) (r X ≫ f ≫ i Y)) (le_refl (r Y)))
  rw [sandwich B i r sp f] at h
  exact h

include mc in
theorem mono_of_extension {X Y : C} {f g : X ⟶ Y} (h : f ≤ g) :
    extend O K B hb i r f ≤ extend O K B hb i r g := by
  exact mc le_rfl (mc (K.mono _ _ (mc le_rfl (mc h le_rfl))) le_rfl)

include mc in
theorem shuttle {X Y Z U : C} (hx : O X) (hy : O Y) (hz : O Z) (hu : O U)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ U) :
    f ≫ K.k hy hz g ≫ h ≤ K.k hx hu (f ≫ g ≫ h) := by
  calc
    _ ≤ K.k hx hy f ≫ K.k hy hz g ≫ K.k hz hu h := mc (K.ext hx hy f) (mc le_rfl (K.ext hz hu h))
    _ ≤ K.k hx hy f ≫ K.k hy hu (g ≫ h) := mc le_rfl (K.mul hy hz hu g h)
    _ ≤ _ := K.mul hx hy hu f (g ≫ h)

include mc sp in
theorem raw_restrict {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y) :
    extend O K B hb i r f = K.k hx hy f := by
  apply le_antisymm
  · have h := shuttle mc O K hx (hb X) (hb Y) hy (i X) (r X ≫ f ≫ i Y) (r Y)
    rw [sandwich B i r sp f] at h
    exact h
  · have h := shuttle mc O K (hb X) hx hy (hb Y) (r X) f (i Y)
    have h' := mc (le_refl (i X)) (mc h (le_refl (r Y)))
    rw [sandwich B i r sp (K.k hx hy f)] at h'
    exact h'

end RetractNucleusAudit

```

# Supplemental strict statement skeleton

```lean
import Mathlib
namespace RetractNucleusAudit
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable [∀ X Y : C, PartialOrder (X ⟶ Y)]
variable (mc : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
variable (O : C → Prop)
structure PNuc where
  k : ∀ {X Y : C}, O X → O Y → (X ⟶ Y) → (X ⟶ Y)
  ext : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), f ≤ k hx hy f
  mono : ∀ {X Y : C} (hx : O X) (hy : O Y) {f g : X ⟶ Y}, f ≤ g → k hx hy f ≤ k hx hy g
  idem : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), k hx hy (k hx hy f) = k hx hy f
  mul : ∀ {X Y Z : C} (hx : O X) (hy : O Y) (hz : O Z) (f : X ⟶ Y) (g : Y ⟶ Z), k hx hy f ≫ k hy hz g ≤ k hx hz (f ≫ g)
variable (K : PNuc O)
variable (B : C → C) (hb : ∀ X, O (B X))
variable (i : ∀ X, X ⟶ B X) (r : ∀ X, B X ⟶ X)
variable (sp : ∀ X, i X ≫ r X = 𝟙 X)
def extend {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  i X ≫ K.k (hb X) (hb Y) (r X ≫ f ≫ i Y) ≫ r Y

omit [∀ X Y : C, PartialOrder (X ⟶ Y)] in
include sp in
theorem sandwich {X Y : C} (f : X ⟶ Y) :
    i X ≫ (r X ≫ f ≫ i Y) ≫ r Y = f := by sorry

include mc sp in
theorem ext_of_extension {X Y : C} (f : X ⟶ Y) :
    f ≤ extend O K B hb i r f := by sorry

include mc in
theorem mono_of_extension {X Y : C} {f g : X ⟶ Y} (h : f ≤ g) :
    extend O K B hb i r f ≤ extend O K B hb i r g := by sorry

include mc in
theorem shuttle {X Y Z U : C} (hx : O X) (hy : O Y) (hz : O Z) (hu : O U)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ U) :
    f ≫ K.k hy hz g ≫ h ≤ K.k hx hu (f ≫ g ≫ h) := by sorry

include mc sp in
theorem raw_restrict {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y) :
    extend O K B hb i r f = K.k hx hy f := by sorry

end RetractNucleusAudit

```
