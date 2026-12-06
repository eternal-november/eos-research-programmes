# Large language models in controller synthesis

Which parts of controller construction are delegated to a language model, what executable artifact is produced, and which correctness claims survive the handoff?

The [26-page scoping review](llms_in_controller_synthesis.pdf) compares requirements translation and reactive synthesis, PLC logic, feedback and gain design, control certificates, sector applications, robot policy programs and behavior trees, and policy learning through rewards, data or corrections. The [plain-text review](review-text.txt) provides searchable PDF text with explicit page boundaries. PDF typography and table layout remain authoritative.

The [evidence workbook](controller_synthesis_evidence.xlsx) contains 190 indexed records through **4 December 2026**. The review and workbook use the same study identifiers, S001–S190. Counts describe this corpus, not the prevalence of methods throughout the field.

## Scope and evidential limits

A **direct** record constructs, repairs, tunes or benchmarks an executable policy that can respond to new observations. This includes reactive software strategies, physical feedback laws, supervisory behavior trees, cyclic PLC logic, configured receding-horizon controllers, and policies learned by an inner algorithm. Reward generation qualifies when the pipeline actually derives or evaluates the resulting feedback policy. **Enabling** records construct an input or obligation without establishing the corresponding end-to-end synthesis result. **Adjacent** records cover boundary cases and technical comparators; **context** records supply foundations and discovery resources.

| Scope | Records |
| --- | ---: |
| Direct | 124 |
| Enabling | 31 |
| Adjacent | 18 |
| Context | 17 |
| Total | 190 |

The direct records are assigned one primary synthesis family for counting. This partition does not imply that a system has only one architectural role.

| Primary family | Direct records |
| --- | ---: |
| Embodied policy programs, skills and behavior trees | 32 |
| Controller architecture and gain design | 23 |
| Learning policies via rewards, data or corrections | 17 |
| Industrial logic and PLC synthesis | 16 |
| Search or distillation of feedback programs | 15 |
| Formal strategy or certified feedback synthesis | 11 |
| Cost, constraints and receding-horizon synthesis | 10 |

All 123 rows of the LLM4Control discovery catalogue and all 221 rows of From Planner to Policy received catalogue-level screening. Within the robotics catalogue, 81 entries received primary-source follow-up; the other 140 were screened on titles and interface metadata. The evidence records preserve these differences in screening depth. The search log contains 292 discovery and verification entries, and the citation ledger records 16 individually traced links. Catalogue snapshots are identified in the workbook Summary sheet.

The search supplies neither a field-wide recall estimate nor independent double screening. Ranked supplementary searches are discovery routes, not an exhaustive database census. Quantitative findings are author-reported and conditional on the stated benchmark, budget, representation and comparator. Neither inclusion in the corpus nor this repository deposit constitutes fresh replication or formal verification. In particular, controller construction, successful simulation, model-relative certification and successful physical deployment are distinct evidence claims.

## Reading routes

| Question | PDF pages |
| --- | --- |
| What was included, and how was it found? | 2–3 |
| What must synthesis deliver, relative to classical methods? | 4 |
| How do requirements translation, reactive synthesis and checked search connect? | 5–6 |
| What changes for cyclic industrial control logic? | 7 |
| How are feedback structures, gains and certificates obtained? | 8–9 |
| How do application domains change the synthesis problem? | 10 |
| How are robot programs, skills, rewards and constraints constructed? | 11–12 |
| What do comparisons establish, where do claims fail to transfer, and which experiments discriminate explanations? | 13–15 |
| Where are the cited records and source links? | 16–26 |

## Supporting evidence

The tab-separated exports preserve the four evidence tables' cell values, removing only presentation rows and the empty left margin. UTF-8 TSV uses standard CSV quoting for tabs, quotation marks and multiline cells. Summary exports preserve the full sheet grid, separately retaining formulas and stored values. The workbook is the authoritative evidence table; these exports make its records searchable and diffable.

| File | Content |
| --- | --- |
| [studies.tsv](evidence/studies.tsv) | 190 records with scope, family, authors, publication, model role, synthesized artifact, evidence, limits and source URL |
| [seed-screen.tsv](evidence/seed-screen.tsv) | 344 catalogue-row dispositions, rationales and links to study IDs where assigned |
| [search-log.tsv](evidence/search-log.tsv) | 292 recorded queries or retrievals and their purposes |
| [citation-tracing.tsv](evidence/citation-tracing.tsv) | 16 citation links, locations, directions and screening outcomes |
| [summary-formulas.tsv](evidence/summary-formulas.tsv) | Summary formulas and discovery-catalogue revision identifiers |
| [summary-values.tsv](evidence/summary-values.tsv) | Stored Summary values; these are not recalculated by the exporter |
| [counts.json](evidence/counts.json) | Counts computed directly from the evidence records |
| [checksums.json](checksums.json) | SHA-256 digests and byte counts for the PDF, workbook and derived exports |

## Reproduce and check the exports

From this directory, install the pinned export dependencies and run the exporter:

```sh
python -m pip install -r requirements.txt
python export_evidence.py
python export_evidence.py --check
```

[export_evidence.py](export_evidence.py) extracts the PDF text, exports the workbook cells, computes corpus counts, checks study-ID uniqueness and source-URL presence, and records file digests. `--check` compares regenerated exports byte for byte without changing files. It verifies faithful extraction and internal consistency; it does not re-run literature searches, validate the papers' empirical claims, or regenerate the PDF's typesetting.
