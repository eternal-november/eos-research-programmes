# Dynamic epistemic assembly

The more-informed actor can change without an extra leader signal.
This construction recognizes comparability of two actors' complete
native histories, derives memory under that hypothesis, and emits
two separate local transducers.

[Semantics and proof](Dynamic_Epistemic_Assembly.tex) specifies the
native authority and sure-termination profile. The implementation
reuses the authored open assembly world, protocol, original checker
and driver, with no new authored world syntax. Each actual native
cut must deliver a common closing label after any private prefix.
Equal closing labels identify the issuer and native terminality.
The scheduler selects only granted commands or authored autonomous
events; controllers respond to every grant it selects.

- `arena.mjs` uses synchronized native histories to classify real
  information relations. An incomparable cut has a counter-triple
  separately replayed on the original native law.
- `tracking.mjs` folds compatible history pairs into changing stars
  of fine support sets over complete native configurations. The
  resulting finite prescription game yields an exact least
  sure attractor, with no given horizon or guessed memory rows.
- `synthesis.mjs` emits ordinary report transducers and checks and
  installs the same image on the original law. Common stars and
  ranks are proof data, not observations. A semantic loss under
  the forced-grant hierarchy, incomparability, unsupported framing,
  and exhausted exploration or realization budgets are distinct.

Run `node check.mjs`. The structural suite varies native support,
grant ordering and queued catch-up. It distinguishes genuine
order reversals from incomparable histories, tests a separately
verified late hierarchy that cannot meet its forced response, and
retains nontermination when the native close is withheld. This is
the two-actor sure fragment, not the general dynamic or recurring
hierarchy algorithms in the cited work.
