# Evidence-map data dictionary

The JSON files are authoritative structured inputs; TSV exports and the workbook expose the same evidence for filtering. No field is a certification of the paper's result. Long source lists or nested metadata are JSON-encoded in TSV cells. Empty evaluation fields on foundational context records mean the field is not used for that record, not that an experiment failed.

| File / field | Meaning |
| --- | --- |
| `studies.json`: `id` | Local cross-reference, C001–C197, matching the manuscript's register |
| `key` | Stable descriptive citation key, also used in BibTeX |
| `title`, `authors`, `year`, `publication`, `status`, `url`, optional `doi` | Extracted bibliographic identity; `unknown` publication status is retained for four non-journal/conference primary materials rather than guessing peer review |
| `scope` | Direct, Enabling, Adjacent or Context under the protocol's primary-contribution rule |
| `family` | More specific research topic; not an exhaustive or mutually exclusive field taxonomy |
| `model_role` | Intervention performed by the model, separated from conventional tools |
| `generated_artifact`, `consumer` | Output and downstream acceptance/execution interface |
| `correctness_oracle` | Actual reported acceptance witness and its scope; not a uniform correctness score |
| `evaluation`, `main_result`, `limitations` | Population/comparison, attributed result, and material restrictions |
| `source_depth`, `evidence_locator` | Full text/material, primary abstract or metadata; location supporting the extraction |
| `discovery_route`, `source_access_date`, optional version fields | Route and available source-version information; an access date is not a publication date |
| `extraction_stream` | Evidence-map grouping for audit, not an independence claim |
| `seed-screen.json` | 163 compiler-survey bibliography rows and 47 translation-method-table rows; initial judgment and primary-record links retained separately |
| `kernel-catalogue.json` | 300 external catalogue entries; metadata triage remains distinct from primary extraction |
| `matched_record`, `matched_id`, `match_basis` | Identified corpus correspondence; absence means not linked, not excluded as irrelevant |
| `screening-decisions.json` | Additional inclusion, exclusion, version and reserve notes from focused searches; overlaps other ledgers |
| `search-log.json` | Query/retrieval entry, purpose and selected source URLs; missing raw results and batch attribution are preserved |
| `counts.json` | Recomputed record, scope, reading-depth and inventory counts; inventory rows overlap studies |
| `kernel-catalogue-resources.json` | 54 links from the catalogue's resource section, outside its 300-entry paper/tool denominator |
| `kernel-catalogue-snapshot-metadata.json` | Source revision, original snapshot hashes, license and catalogue dates |

Classification changes can require updating linked dispositions, corpus counts and manuscript denominators. The included checker validates referential consistency and schema; it does not adjudicate scholarly interpretation, prove source authenticity or reproduce reported experiments.
