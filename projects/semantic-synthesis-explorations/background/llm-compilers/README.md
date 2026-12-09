# LLMs in compiler frameworks

Where do language models enter compilation, and which correctness and performance claims survive the actual tool interfaces?

This critical scoping review maps **197 records through 9 December 2026**: **132 Direct**, 28 Enabling, 16 Adjacent and 21 Context. It covers pass and schedule selection, source/IR/assembly transformation, learned backends, translation and migration, heterogeneous kernels and HLS, compiler implementation, proof generation, translation validation, compiler testing, diagnostics and type support. Classical methods and bounded decompilation comparisons remain explicit controls.

Start with the [50-page review in PDF](llms_in_compiler_frameworks.pdf), its matching [TeX source](review.tex), or the [searchable Markdown manuscript](review.md). The [annotated evidence workbook](llm_compiler_evidence.xlsx) exposes the complete register, scope/reading-depth counts, screening ledgers and search log. Full primary material was examined for 64 records; 132 records have primary-abstract extraction and one is metadata-only. Four full-material records concern software, documentation or an engineering report rather than conventional papers. The report contains about 10,400 words of analysis plus a 197-entry reference register.

The comparison follows the model's output and its accepting consumer. Selecting an existing transformation, generating a replacement program, constructing a reusable compiler pass, generating tests and producing a proof create different obligations. Compilation success, finite tests, memory safety, bounded validation, numerical approximation and semantic preservation remain separate evidence. Reported results are attributed to their original populations and baselines; no experiments or formal checks from the cited papers were independently rerun.

## Find the answer by question

| Question | Starting point |
| --- | --- |
| Which integration interfaces are being studied? | [Compiler contracts and interfaces](review.md#compiler-contracts-before-model-architectures) |
| What changes relative to existing compiler learning and search? | [Classical comparators](review.md#what-predates-llms-and-what-changes) |
| How are models choosing passes and schedules? | [Selection](review.md#selecting-transformations-passes-and-schedules) |
| What does generated IR or assembly actually guarantee? | [Generated transformations](review.md#generating-ir-and-assembly-transformations) |
| Are complete compilers or reusable components being generated? | [Backends and reusable components](review.md#learned-backends-and-reusable-compiler-components) |
| How is existing code translated across languages? | [Source translation and project migration](review.md#source-to-source-translation-and-project-migration) |
| How do kernel agents interact with real compiler frameworks? | [Accelerators and hardware synthesis](review.md#accelerator-kernels-tensor-lowering-and-hardware-synthesis) |
| What does a “verified GPU kernel” claim cover? | [Kernel proof boundaries](review.md#gpu-kernel-verification-the-property-and-the-translation-boundary) |
| How should reported improvements be compared? | [Evaluation and evidence](review.md#how-to-compare-the-evidence) |
| Which findings transfer to semantic synthesis? | [Synthesis implications](review.md#implications-for-semantic-synthesis) |

## Coverage and supporting materials

The [protocol](REVIEW_PROTOCOL.md) states eligibility, classification, search limitations and update rules. The [data dictionary](DATA_DICTIONARY.md) defines the evidence fields. The [BibTeX register](references.bib) preserves extracted authors and source URLs.

| Evidence | JSON | TSV |
| --- | --- | --- |
| 197 indexed records | [Studies](evidence/studies.json) | [Studies](evidence/studies.tsv) |
| 163 compiler-survey bibliography rows and 47 translation-method entries | [Seed screening](evidence/seed-screen.json) | [Seed screening](evidence/seed-screen.tsv) |
| 300 kernel-catalogue leads, with metadata triage and 38 primary-record links | [Kernel inventory](evidence/kernel-catalogue.json) | [Kernel inventory](evidence/kernel-catalogue.tsv) |
| Focused inclusion, exclusion, version and reserve decisions | [Decisions](evidence/screening-decisions.json) | [Decisions](evidence/screening-decisions.tsv) |
| 308 query/retrieval entries | [Search log](evidence/search-log.json) | [Search log](evidence/search-log.tsv) |
| 54 ancillary catalogue resource links | [Resource links](evidence/kernel-catalogue-resources.json) | [Resource links](evidence/kernel-catalogue-resources.tsv) |

The inventories overlap the corpus and each other; their counts must not be added. The remaining 262 kernel-catalogue entries are leads without independent primary extraction. The [snapshot metadata](evidence/kernel-catalogue-snapshot-metadata.json) identifies the external catalogue revision and license. No field-wide recall estimate, exhaustive kernel-paper census, complete forward-citation search, independent double screening or pooled performance effect is claimed. The review supports a broad, inspectable comparison; it cannot establish novelty from absence.

## Reproduce and check

The authoritative manuscript is `review.md`; the structured evidence inputs are the JSON tables. From this directory, run:

```sh
python build.py
python build.py --pdf
node build_workbook.mjs
python build.py
python build.py --check
```

`build.py` uses the Python standard library to export TSV and BibTeX, validate IDs and manuscript citations, and refresh [SHA-256 checksums](checksums.json). `--pdf` additionally requires Pandoc, XeLaTeX and the fonts declared in the manuscript. `build_workbook.mjs` requires an environment providing the exact JavaScript dependency listed in [package.json](package.json); it regenerates the workbook and checks summary counts against the evidence JSON. The final plain build refreshes checksums after rendering both artifacts. `--check` validates without rewriting files. These checks establish package consistency, not the correctness or reproducibility of the cited experiments.

The recorded [workbook verification](verification-workbook.json) and [validation scope](VALIDATION.md) describe the checks actually performed and their limits.
