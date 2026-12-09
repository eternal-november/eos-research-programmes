# Review protocol and coverage audit

**Question.** How do large language models enter compiler frameworks, what artifacts do they produce, which component consumes them, and what evidence supports preservation and useful optimization? The review covers source-conditioned transformation, pass and schedule selection, learned lowering, compiler construction, validation, testing and supporting infrastructure. It distinguishes a deployed compiler component from a standalone program generator operating on a compiler-like task.

**Search date:** 9 December 2026. The evidence register contains 197 bibliographic records: 132 Direct, 28 Enabling, 16 Adjacent and 21 Context. These counts include classical comparators, discovery surveys and four software/documentation/engineering-report records. They are not counts of independent experiments. Reading depth is 64 full-text/full-material examinations, 132 primary-abstract examinations and one metadata-only lead. The metadata-only entry does not support an empirical efficacy claim.

## Discovery and screening

Discovery used two web indexes, targeted primary-source and proceedings queries, scholarly keyword queries, arXiv records, author pages and backward citation tracing. Three search streams covered optimization/backends, construction/correctness/testing, and translation/accelerators. Follow-up queries targeted named systems, negative evaluations, theorem boundaries, publication versions and recent work. The [search log](evidence/search-log.tsv) contains 308 query or retrieval entries. It retains selected reached URLs and records missing result lists or shared batch attribution. It is not an exhaustive ranked-result export, and its entries are not 308 independent discovery queries.

The review explicitly reconciles two seed inventories. All 163 bibliography entries in *The New Compiler Stack*, arXiv:2601.02045v1, received bibliography/citing-context screening. All 47 method-table entries from *A Survey of Code-to-Code Translation: From Statistical Rule-Based Systems to LLM Agents* received catalogue screening. Generic adaptation techniques and model baselines in those tables are not presumed to be independent compiler studies. The combined [seed ledger](evidence/seed-screen.tsv) retains 210 rows, of which 71 link to indexed records. Unmatched entries retain the initial scope judgment and unresolved primary-review state. A candidate label is not a final inclusion decision or a claim that its primary paper was read.

The supplementary [kernel catalogue](evidence/kernel-catalogue.tsv) contains 300 entries from [awesome-kernel-agent](https://github.com/youyve/awesome-kernel-agent/tree/e82eb40ed0d9c9dac6c3ba1cca8697a2f4ff7cc9), snapshot commit `e82eb40ed0d9c9dac6c3ba1cca8697a2f4ff7cc9`, committed 1 December 2026. Its stated literature cutoff is 27 November. The inventory has 269 paper leads, 13 blog/report leads and 18 software/model/platform leads. All 300 received metadata-only triage. Across the merged evidence register, 38 entries link to primary-source records and 262 remain unextracted leads. A separate table retains 54 ancillary resource links. These overlapping inventories are not added to the record count. Catalogue metadata comes from a CC-BY-4.0 resource; upstream descriptive blurbs are not reproduced here.

## Eligibility and coding

| Class | Inclusion rule | Boundary retained |
| --- | --- | --- |
| Direct | A language model selects, transforms, lowers, implements, validates or tests a compiler-relevant artifact with an identified input representation and downstream consumer | Source-conditioned optimization can qualify outside LLVM; integration into a production compiler is a separate fact |
| Enabling | Primary contribution is a benchmark, dataset, representation, build/diagnostic aid or other support infrastructure | A benchmark can evaluate direct compiler tasks without itself constituting a transformation method |
| Adjacent | Task-trained neural compilation without broad code pretraining, generic performance-oriented code generation, reverse engineering, or compiler-inspired agent orchestration | Retained to challenge overbroad terminology and supply controls |
| Context | Classical compiler/search/verification methods, experimental infrastructure, surveys and specialized predecessors | Presence in the bibliography does not imply LLM integration |

The LLM convention includes general pretrained language/code models and large autoregressive models trained across compiler corpora. Specialized task-trained neural predecessors remain comparators. Small pretrained code models can qualify when their role satisfies the interface rule; parameter count alone is not the criterion. Model origin is preserved in the individual records.

The primary contribution determines a record's mutually exclusive scope count; mixed roles remain in its fields. Benchmark-primary records such as CIRBench, IR-OptSet, LLVM-Bench and PeepholeBench are Enabling. Method papers that construct validation or testing workflows remain Direct. Software or technical reports retain their source type and unconfirmed publication status. Publication and preprint versions of the same study are consolidated when identified; substantive follow-ups remain distinct and are not treated as independent replications by default.

## Extraction and claim discipline

Each record identifies the model role, emitted artifact, consumer, correctness oracle, evaluation population, result, limitations and primary locator. Full-text labels include full primary documentation/model cards for the four non-paper records; they do not mean all appendices and implementations were audited. Abstract-level extraction supports the described task and the authors' stated result, with unexamined methodological details left explicit. Numerical findings are attributed reports, not replicated measurements. Unresolved version differences, theorem assumptions and conflicting assurance claims are preserved.

The manuscript distinguishes parse/type acceptance, finite testing, runtime safety checks, bounded validation and checked theorems. It separately records numerical approximation, memory/thread safety, functional preservation, workload coverage and search cost. A mixed test/proof pipeline does not inherit its strongest evidence label for every branch. A proof about a translated model does not by itself certify the translation from the executable.

## Residuals and update procedure

This is a broad critical scoping review, not a registered systematic database census or a pooled meta-analysis. No complete forward-citation search, field-wide recall estimate, independent double screening of every record, experimental replication or fresh compiler/proof verification was performed. Primary coverage of the 2026 kernel-generation literature is explicitly incomplete. Metadata-triaged candidates can change scope after primary inspection. Research announcements and unpublished systems can change rapidly; lack of a record does not establish novelty.

To update, preserve a candidate's canonical identity and existing evidence, retrieve its primary source, record the version and actual reading depth, then revise its scope, claims and links. New numeric claims require a population, baseline, metric and acceptance procedure. Keep unresolved cases unresolved instead of forcing a verdict. Recompute exports and counts, update the manuscript's stated denominators, and run the consistency checks described in the [package entry point](README.md).
