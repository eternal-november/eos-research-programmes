# Exact cuts and nested recovery, December 13–14, 2026

This archive studies given full restrictions of a category or nonsymmetric set-operad. It separates forcing a shared boundary, reconstructing directly from several charts, and reconstructing through a prescribed series of cuts. The hypotheses on native factorization, chart fullness and units are essential. No general transport theorem, completion of the [Transport contract](../../contracts/transport-between-theories.md), or formal Lean verification is claimed.

## Fixed cover and single cuts

- [What a shared part forces when it is split](what-a-shared-part-forces-when-it-is-split.tex) supplies the fixed-cover background: overlapping partitions and actual refinement arrows support different gluing claims. It is retained as background; the later reviews below are not reviews of this entire text.
- [Which occurrences must two parts share?](which-occurrences-must-two-parts-share.tex) derives a graph from proper factorizations before choosing the seam. The [review of §§2–5](review-category-single-cut.tex) distinguishes necessary sharing from the sufficiency result with well-founded crossing descent; ordinary and coherent grades use different tests.
- [Which parts must stay shared when a split branches?](which-parts-must-stay-shared-when-a-split-branches.tex) uses partial operadic compositions so regrouping across siblings is not lost. The [review of §§2–4](review-operad-single-cut.tex) records the descent hypothesis and the integer-valued weight shortcut; arbitrary positive real weights do not give it.

## Direct and successive cuts

- [Can two exact cuts be made together?](can-two-exact-cuts-be-made-together.tex) asks whether four full patches recover the native operations and their equations. Independent single-cut success can omit an equation on the joint cover. Conversely, direct assembly may work although neither sequential order reconstructs its intermediate parts. [Review of §§2–4](review-direct-first.tex) · [second review and finite check](review-direct-second.tex).
- [When does a cut survive inside another part?](when-does-a-cut-survive-inside-another-part.tex) gives a localization test for new indispensable edges on the old seam, under well-founded proper factorization, and separates the whole from prescribed intermediate assemblies. The [review of §§2–6](review-nested-cut.tex) requires a nonidentity arrow in the Section 2 factorization analysis; moves between factorizations may still be identities.

Review files preserve their original scopes; they do not certify adjacent papers. This is a selected result chain, not a full archive of the related transport notes. Internal-only references are cited by title or mapped to their source files here.

## Common refinements with both maps retained

The [common-refinement companion](common-refinements/README.md) compares an all-edge positive criterion with a finite-depth obstruction in a different substitution theory. It addresses existence and reconciliation of common finer presentations, not the previous fixed-chart gluing problem.

## Transport under changes of question and authority

The [transport dossier](transport/README.md) separates supplying a useful reply, gaining lawful entry to a subsidiary question, and retaining operations that later surroundings can use. The three manuscripts and their written checks specify the allowed comparison families.

## Replacement and refitting

The [replacement/refit pair](replacement-and-refitting/README.md) asks which independently usable parts can also be revised independently. A reciprocal comparison identifies the precise reversible case in which the two approaches agree.
