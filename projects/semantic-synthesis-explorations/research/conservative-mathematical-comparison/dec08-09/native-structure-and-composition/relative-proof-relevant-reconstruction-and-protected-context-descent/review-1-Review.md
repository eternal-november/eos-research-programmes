**Independent audit passed after a corrected proof step.** 57 source declarations replayed cleanly; full faithfulness plus retract coverage contracts the factor category via a natural transformation, but does not make the chosen factor initial. Six supplemental declarations check the corrected typed construction. The separate enriched probability supplement's 17 declarations also replayed cleanly.

# TeX audit

```tex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm,hyperref}
\newtheorem{proposition}{Proposition}
\title{Independent audit of relative proof-relevant reconstruction\\and the retract contraction correction}
\date{7 December 2026}\author{}
\begin{document}\maketitle
\section{Verdict and exact evidence}
The \textit{relative proof-relevant reconstruction manuscript} passes independent written audit after one substantive proof correction, accepted and patched in the source. Its conclusions survive unchanged. The \textit{57-declaration formal companion} was replayed against the exact supplied skeleton, with a fresh inert comment on both inputs, in Lean 4.28.0. Strict verification passed uncached with no errors or warnings:
\[
\texttt{[historical check receipt omitted]}.
\]
No extra sorries, statement axioms, definitional-equality relaxation, or \texttt{bv\_decide} were permitted. The checked core covers genuine relation-generated classes, coend quotient maps, representable necessity tests, and actual split-lift projection with explicit category-theoretic arrows. It does not formalize homotopy coends, Quillen's Theorem A, groupoid cardinality, or group cohomology; those portions were checked mathematically.

The companion \textit{enriched audit's 17-declaration probability supplement} was also independently replayed, uncached, at
\[
\texttt{[historical check receipt omitted]}.
\]
Its exact quasi-open versus universally context-open support theorem passes written review. Positivity of the actual fibre kernel on an open is exactly membership in its image, and second countability supplies the countably atomic full-support measure avoiding any measurable empty-interior image. The restriction to Borel contexts and to a supplied full-fibre-support kernel is material.

\section{Correction: a contractible factor category need not have an initial factor}
Let \(q:C\to D\) be fully faithful, and let
\(a\xrightarrow{i}q(c_0)\xrightarrow{r}a\) satisfy \(ri=1_a\).
For \(f:a\to b\), put \(t_0=(c_0,i,fr)\in\mathrm{Fact}_q(f)\).
For any \(t=(c,l,s)\), full faithfulness gives a unique lift \(h_t:c_0\to c\) of the \emph{specified} map \(lr\). The earlier draft incorrectly inferred that \(t_0\) was initial. Full faithfulness gives uniqueness of this specified lift, not uniqueness of all arrows in the factor category.

\begin{proposition}
The family \(h_t\) is a natural transformation
\(\operatorname{const}_{t_0}\Rightarrow1_{\mathrm{Fact}_q(f)}\).
Consequently the nerve is contractible, without any initial-object claim.
\end{proposition}
\begin{proof}
The factor equations are
\(q(h_t)i=lri=l\) and \(sq(h_t)=slr=fr\).
If \(k:t\to t'\), then
\(q(kh_t)=q(k)lr=l'r=q(h_{t'})\); faithfulness gives
\(kh_t=h_{t'}\), precisely naturality. On nerves, a natural transformation gives a homotopy between the constant and identity maps, hence contraction to the displayed object. At \(t_0\), the component has image \(ir\), an idempotent which need not be the identity.
\end{proof}
For a literal counterexample, let \(D\) be the full category of sets on a singleton and a two-element set, and \(C\) the full subcategory on the two-element set. Factor the singleton identity through a chosen point in the two-element set. Both its identity and the constant map to the chosen point are distinct endomorphisms of this factor. It is not initial. Nevertheless the natural transformation above contracts its factor category. The source's later context-restriction example now correctly uses contractibility, not initiality.

The appendix checks six new declarations together with an actual category structure on factor objects, full-faithful lifted cone arrows, and the genuine natural transformation. Strict verification passed:
\[
\texttt{[historical check receipt omitted]}.
\]
The categorical definitions are checked as well as the six theorem statements. The nerve-homotopy implication remains a standard written consequence.

\section{Main proof audit}
The four-level universal test separates actual support, class coverage, uniqueness of classes, and all homotopy. Mutual arrows through a raw object suffice only for support. Identity factorizations are necessary for universal surjectivity because the composite of representable pairs is slide-invariant. Connectedness of every factor category is the exact bijection condition: the inverse constructed using identity factorizations respects each base slide by a path in the factor category of that very composite. This is stronger than checking object coverage or the existence of unrelated native representatives.

The homotopy statement uses the actual two-sided bar, decomposed by total composite into nerves of factor categories. Bar Fubini and homotopy co-Yoneda then reduce arbitrary coefficients to representable tests. The truncated assertion is correctly interpreted in the category of truncated spaces; truncation preserves finite products and colimits into that category. It does not assert preservation of higher proof identities merely from component agreement.

For protected contexts, the key local step factors the \emph{actual residual arrow} of an already chosen lift. This proves the emanating edge-lift property, not just fresh existence over each base object. For the higher argument, the comma category from an arbitrary object to the inclusion of the target fibre is exactly the residual split-lift category. Two applications of the appropriate orientation of Theorem A prove the projection claim. Necessity is tested by a one-object discrete basis, whose base factor category is discrete and whose source fibres are exactly the displayed split-lift categories. The quantified claim is an iff for all basis functors; it is not claimed necessary for one selected basis that may avoid defective splits.

The arbitrary-context defect construction is valid: adjoining a terminal cone contracts the unrestricted raw factor category, while restricting the codiscrete native category to the old objects removes exactly that cone and recovers an arbitrary prescribed nonempty small category as the factor category. This exposes a genuine failure of unrestricted contextual preservation, including arbitrary first failed homotopy degree.

The groupoid-span part retains boundary alignment proofs and their stabilizers. Weak pullback witnesses are not conflated with a strict pullback, and action-groupoid transitivity, freeness, and cardinality answer different consumers. The displayed linear factorization invariants and stabilizer calculations track actual subspaces and proof automorphisms rather than only dimension counts. The coherent comparison obstruction is likewise correctly stronger than individual liftability: a central extension's multiplication defects must vanish up to an allowed coherent correction, with a non-split cyclic example witnessing failure.

\section{Prior-art and closure boundary}
The broad unmarked factorization criteria are existing mathematics, not novel consequences of the project. The primary \href{https://tac.mta.ca/tac/volumes/8/n20/8-20abs.html}{Adamek--El Bashir--Sobral--Velebil paper} explicitly identifies connected factorization categories with lax epimorphisms. \href{https://arxiv.org/html/1402.6984v3}{Groth--Stovicek, Theorem 6.10} explicitly identifies weakly contractible factorization nerves with homotopical epimorphisms. These source statements were independently checked. The meaningful project result is their exact integration with protected context, actual split witnesses, consumer-indexed proof grades, and explicit context-generated defects; no broad literature-priority claim is warranted.

The result starts from actual categories and functors already recognized or declared as residual semantic inputs. It neither infers missing proof syntax from scalar observations nor replaces native witness types by arbitrary encodings. A homotopy equivalence does not choose a literal coherent representative. Protected-context split-lift coverage must be rechecked after changing the context. Subject to those pins, the audited bridges and the contraction correction are sound.
\end{document}
```

# Six-declaration supplemental Lean source

```lean
import Mathlib
open CategoryTheory
namespace FactorAudit
universe v u
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
structure Factor (q : C ⥤ D) {a b : D} (f : a ⟶ b) where
  obj : C
  left : a ⟶ q.obj obj
  right : q.obj obj ⟶ b
  equation : left ≫ right = f
structure Arrow {q : C ⥤ D} {a b : D} {f : a ⟶ b} (x y : Factor q f) where
  hom : x.obj ⟶ y.obj
  left_eq : x.left ≫ q.map hom = y.left
  right_eq : q.map hom ≫ y.right = x.right
@[ext] theorem arrow_ext {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    {x y : Factor q f} (h k : Arrow x y) (heq : h.hom = k.hom) : h = k := by
  cases h
  cases k
  cases heq
  rfl
instance factorCategory {q : C ⥤ D} {a b : D} {f : a ⟶ b} : Category (Factor q f) where
  Hom x y := Arrow x y
  id x := ⟨𝟙 _,by simp,by simp⟩
  comp h k := ⟨h.hom ≫ k.hom,by
    rw [q.map_comp,← Category.assoc,h.left_eq,k.left_eq],by
    rw [q.map_comp,Category.assoc,k.right_eq,h.right_eq]⟩
  id_comp h := by apply arrow_ext; exact Category.id_comp _
  comp_id h := by apply arrow_ext; exact Category.comp_id _
  assoc h k l := by apply arrow_ext; exact Category.assoc _ _ _
def root {q : C ⥤ D} {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) : Factor q f :=
  ⟨c,i,r ≫ f,by rw [← Category.assoc,hir,Category.id_comp]⟩
noncomputable def coneArrow {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a)
    (x : Factor q f) : root f i r hir ⟶ x :=
  ⟨q.preimage (r ≫ x.left),by
    change i ≫ q.map (q.preimage (r ≫ x.left)) = x.left
    rw [q.map_preimage,← Category.assoc,hir,Category.id_comp],by
    change q.map (q.preimage (r ≫ x.left)) ≫ x.right = r ≫ f
    rw [q.map_preimage,Category.assoc,x.equation]⟩
theorem cone_naturality {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) {x y : Factor q f} (h : x ⟶ y) :
    coneArrow f i r hir x ≫ h = coneArrow f i r hir y := by
  apply arrow_ext
  apply q.map_injective
  change q.map (q.preimage (r ≫ x.left) ≫ h.hom) =
    q.map (q.preimage (r ≫ y.left))
  rw [q.map_comp,q.map_preimage,q.map_preimage,Category.assoc,h.left_eq]
noncomputable def contraction {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) :
    (Functor.const (Factor q f)).obj (root f i r hir) ⟶ 𝟭 (Factor q f) where
  app := coneArrow f i r hir
  naturality x y h := by
    change (𝟙 _) ≫ coneArrow f i r hir y = coneArrow f i r hir x ≫ h
    rw [Category.id_comp,cone_naturality]
theorem cone_root_image {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b)
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    q.map (coneArrow f i r hir (root f i r hir)).hom = r ≫ i := by
  exact q.map_preimage _
theorem split_idempotent {q : C ⥤ D} {a : D}
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
  simp only [Category.assoc]
  rw [← Category.assoc i r i,hir,Category.id_comp]
theorem constant_bool_not_identity : (fun _ : Bool => false) ≠ id := by
  intro h
  have := congrFun h true
  simp at this
theorem two_factor_endomorphisms :
    ∃ f g : Bool → Bool, f ≠ g ∧ f false = false ∧ g false = false ∧
      (fun _ : Bool => ()) ∘ f = (fun _ : Bool => ()) ∘ g := by
  exact ⟨(fun _ => false),id,constant_bool_not_identity,rfl,rfl,rfl⟩
end FactorAudit

```

# Exact statement skeleton

```lean
import Mathlib
open CategoryTheory
namespace FactorAudit
universe v u
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
structure Factor (q : C ⥤ D) {a b : D} (f : a ⟶ b) where
  obj : C
  left : a ⟶ q.obj obj
  right : q.obj obj ⟶ b
  equation : left ≫ right = f
structure Arrow {q : C ⥤ D} {a b : D} {f : a ⟶ b} (x y : Factor q f) where
  hom : x.obj ⟶ y.obj
  left_eq : x.left ≫ q.map hom = y.left
  right_eq : q.map hom ≫ y.right = x.right
@[ext] theorem arrow_ext {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    {x y : Factor q f} (h k : Arrow x y) (heq : h.hom = k.hom) : h = k := by
  sorry

instance factorCategory {q : C ⥤ D} {a b : D} {f : a ⟶ b} : Category (Factor q f) where
  Hom x y := Arrow x y
  id x := ⟨𝟙 _,by simp,by simp⟩
  comp h k := ⟨h.hom ≫ k.hom,by
    rw [q.map_comp,← Category.assoc,h.left_eq,k.left_eq],by
    rw [q.map_comp,Category.assoc,k.right_eq,h.right_eq]⟩
  id_comp h := by apply arrow_ext; exact Category.id_comp _
  comp_id h := by apply arrow_ext; exact Category.comp_id _
  assoc h k l := by apply arrow_ext; exact Category.assoc _ _ _
def root {q : C ⥤ D} {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) : Factor q f :=
  ⟨c,i,r ≫ f,by rw [← Category.assoc,hir,Category.id_comp]⟩
noncomputable def coneArrow {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b) {c : C}
    (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a)
    (x : Factor q f) : root f i r hir ⟶ x :=
  ⟨q.preimage (r ≫ x.left),by
    change i ≫ q.map (q.preimage (r ≫ x.left)) = x.left
    rw [q.map_preimage,← Category.assoc,hir,Category.id_comp],by
    change q.map (q.preimage (r ≫ x.left)) ≫ x.right = r ≫ f
    rw [q.map_preimage,Category.assoc,x.equation]⟩
theorem cone_naturality {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) {x y : Factor q f} (h : x ⟶ y) :
    coneArrow f i r hir x ≫ h = coneArrow f i r hir y := by
  sorry

noncomputable def contraction {q : C ⥤ D} [q.Full] [q.Faithful] {a b : D}
    (f : a ⟶ b) {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a)
    (hir : i ≫ r = 𝟙 a) :
    (Functor.const (Factor q f)).obj (root f i r hir) ⟶ 𝟭 (Factor q f) where
  app := coneArrow f i r hir
  naturality x y h := by
    change (𝟙 _) ≫ coneArrow f i r hir y = coneArrow f i r hir x ≫ h
    rw [Category.id_comp,cone_naturality]
theorem cone_root_image {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b)
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    q.map (coneArrow f i r hir (root f i r hir)).hom = r ≫ i := by
  sorry

theorem split_idempotent {q : C ⥤ D} {a : D}
    {c : C} (i : a ⟶ q.obj c) (r : q.obj c ⟶ a) (hir : i ≫ r = 𝟙 a) :
    (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
  sorry

theorem constant_bool_not_identity : (fun _ : Bool => false) ≠ id := by
  sorry

theorem two_factor_endomorphisms :
    ∃ f g : Bool → Bool, f ≠ g ∧ f false = false ∧ g false = false ∧
      (fun _ : Bool => ()) ∘ f = (fun _ : Bool => ()) ∘ g := by
  sorry

end FactorAudit

```
