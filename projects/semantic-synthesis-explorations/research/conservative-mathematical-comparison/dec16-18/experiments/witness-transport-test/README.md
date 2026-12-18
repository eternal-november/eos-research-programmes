# Witness transport across two typed cuts

A bounded Semantic Synthesis experiment, not a proof for arbitrary refinements.

Run the main check with `python3 transport-test.py` and the independent timing control with `node timing-control.js`. Both are dependency-free. The checked outputs are included. An exhaustive native replay is a correctness oracle, not the performance baseline.

## What the test changes

The native process prepares one shared mode, makes a stochastic timed exit, and finishes using that mode. The two synthesis orders open the setup/execution seam or the prefix/finish seam first. They do not reorder the deployed events. For reuse, the alternatives are a strong indexed witness model with explicit boundary changes and a presentation with local squares that paste. Both may use the same trusted indexed certificates. The promised grade is the selected controller with its named certificates in the frozen model, not just its optimized score, and not every possible proof identity.

A correct renaming preserves the physical mode only after the local chart labels are decoded. A false local match can join different native modes even when both local scores are unchanged. A report received too late cannot index the pre-installation choice, even when a clairvoyant score computed after the fact looks perfect.

## Main results

Seed 48219: both fresh orders agreed with the exhaustive native oracle on all 128 generated models. Both transport implementations recovered the same selected witness in both directions, and both rejected 112 additional invalid joins. The named controls also reject an omitted native receipt and an invented view; the retained source history index, rather than the proposed transport record, sets that scope. A tied alternative can be lawful and still not be the selected witness.

On the 128 valid cases, for each transport direction, each implementation read 949 history entries, 1,898 boundary-map entries and 1,898 cached certificates, checked 949 joins and 949 views, and did no fresh score evaluations. Each also made 128 history-coverage and 128 named-witness checks. The mixed-cell presentation constructed 1,898 local square records in addition. This test shows no operational advantage from the additional presentation; the indexed implementation already retains and checks the mixed data. This does not test the reuse of a pasting theorem across a large family of different compositions.

Fresh setup-first vs suffix-first used 2,237 vs 3,253 score-atom reads and 923 vs 362 setup tests. Neither count prices an operation or establishes faster runtime. Counts exclude preparing the trusted history index, chart tables, and proposed references, as well as the independent replay oracle.

## Independent timing control

Two hidden worlds have opposite deadline-winning modes. A timely authorized report permits the mode table mapping the two reports to modes 0 and 1; renaming reports changes the table's labels without changing its native behavior. Delivering the report after commitment removes that policy. A genuinely available fallback restores a winner, but not if the requested witness must use the original mode family. Full finite policy enumeration agrees with intersecting winning modes on the actual pre-commitment observation classes in all five fixtures. The proof-side world index is not a controller observation. The report partition here is fixed independently of the chosen mode.

## Limits and next contrast

Static finite laws, given cuts, a frozen certificate store, and supplied boundary maps. The experiment does not derive cuts or observation rights, certify independent nonlinear dynamics, or test arbitrary pasting. The operation counts are not wall-clock timings. A materially different follow-up would use an earlier lawful probe that changes both the later available observations and the native transition law, so a later caller's obligation is not indexed by a fixed view from the outset.


## Project context

- [Typed Decomposition in Semantic Synthesis](../../README.md), companion note *How Typed Cuts Generate Joint Classifications*, gives the setup / timed exit / finish example.
- [Source-qualified continuation at a native timed cut](https://github.com/eternal-november/eos-research-programmes/blob/fbf1c3c135d7fafc0191c41be377c6a07c7286ce/projects/semantic-synthesis-explorations/research/Source_Qualified_Continuation_Synthesis.tex#L25-L47) is the antecedent for indexing control choices by the actual decision address and view.
