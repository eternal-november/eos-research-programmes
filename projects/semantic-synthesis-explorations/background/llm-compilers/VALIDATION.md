# Validation record

Checks recorded on 9 December 2026 concern this review package. They do not rerun the experiments or proof assistants in the cited literature.

The structured-register check passes for 197 unique IDs, citation keys and primary URLs. All required evidence fields are present; the four scope counts and three reading-depth counts agree with the register. All manuscript citations resolve to the 197-entry reference register. Linked seed, kernel-catalogue and screening IDs resolve to corpus records. TSV exports and BibTeX are generated from the JSON evidence; `python build.py --check` checks schema, counts, local artifact links and reference consistency without rewriting files.

The PDF was generated from the deposited Markdown and matching TeX using Pandoc 3.1.11.1 and XeLaTeX/TeX Live 2025, with DejaVu Serif, DejaVu Sans and DejaVu Sans Mono. The final PDF has 50 pages. Text extraction finds all 197 reference IDs and no Unicode replacement characters. No extracted text block extends into the outer 20-point page boundary. Page montages were visually inspected across the document, with larger views of the contents, catalogue methodology and reference pages. These are document checks, not evidence of scientific correctness.

The [workbook verification record](verification-workbook.json) records comparison of 26,479 saved data cells against canonical JSON, 2,843 retained URL occurrences and 3,986 native hyperlinks. Cached count formulas agree with the register, and a controlled classification change updates the summary. Frozen identifiers, filters, styles and worksheet structure were checked; eight rendered ranges spanning all six sheets were inspected. No native Excel or LibreOffice application check was performed.

The substantive review was cross-checked for assurance and denominator errors in the compiler-correctness, GPU-verification and industrial sections. This targeted audit is not independent double screening of the whole literature. The package preserves the actual reading depth and unresolved source disputes. The checksums identify the delivered files; they do not certify the sources, search recall or empirical findings.
