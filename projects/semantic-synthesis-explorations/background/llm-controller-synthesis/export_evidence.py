#!/usr/bin/env python3
"""Export the deposited review and workbook into searchable, diffable text.

This reproduces derived exports, not the original PDF typesetting or searches.
Run from any directory; --check compares without changing files.
"""

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path

import fitz
import openpyxl


ROOT = Path(__file__).resolve().parent
TABLES = {
    "Studies": "studies.tsv",
    "SeedScreen": "seed-screen.tsv",
    "Search": "search-log.tsv",
    "Citation tracing": "citation-tracing.tsv",
}


def tsv(rows):
    out = io.StringIO(newline="")
    csv.writer(out, delimiter="\t", lineterminator="\n").writerows(rows)
    return out.getvalue().encode("utf-8")


def exports():
    workbook = openpyxl.load_workbook(
        ROOT / "controller_synthesis_evidence.xlsx", data_only=False
    )
    result = {}
    records = {}
    for sheet, filename in TABLES.items():
        ws = workbook[sheet]
        # Row 5 contains field names; column A is presentation spacing.
        rows = list(ws.iter_rows(min_row=5, min_col=2, values_only=True))
        records[sheet] = [dict(zip(rows[0], row)) for row in rows[1:]]
        result["evidence/" + filename] = tsv(rows)

    # Preserve every Summary cell, including formulas and presentation blanks.
    result["evidence/summary-formulas.tsv"] = tsv(workbook["Summary"].values)
    cached = openpyxl.load_workbook(
        ROOT / "controller_synthesis_evidence.xlsx", data_only=True
    )
    result["evidence/summary-values.tsv"] = tsv(cached["Summary"].values)

    studies = records["Studies"]
    ids = [s["Study ID"] for s in studies]
    if len(ids) != len(set(ids)) or any(not x for x in ids):
        raise ValueError("Missing or duplicated study identifiers")
    scope = Counter(s["Scope"] for s in studies)
    if sum(scope.values()) != len(studies):
        raise ValueError("Scope counts do not partition the study table")
    for s in studies:
        if not str(s["Source URL"]).startswith(("https://", "http://")):
            raise ValueError("Missing source URL for " + s["Study ID"])

    with fitz.open(ROOT / "llms_in_controller_synthesis.pdf") as pdf:
        text = "\n\n".join(
            f"=== PDF page {n} ===\n\n" + page.get_text(sort=True).strip()
            for n, page in enumerate(pdf, 1)
        ) + "\n"
        pages = len(pdf)
    result["review-text.txt"] = text.encode("utf-8")
    summary = {
        "review_cutoff": "2026-12-04",
        "pdf_pages": pages,
        "indexed_studies": len(studies),
        "scope_counts": dict(sorted(scope.items())),
        "direct_synthesis_families": dict(sorted(Counter(
            s["Synthesis family (direct studies)"]
            for s in studies if s["Scope"] == "Direct"
        ).items())),
        "seed_rows": len(records["SeedScreen"]),
        "seed_catalogues": dict(sorted(Counter(
            s["Catalogue"] for s in records["SeedScreen"]
        ).items())),
        "search_rows": len(records["Search"]),
        "citation_tracing_rows": len(records["Citation tracing"]),
    }
    result["evidence/counts.json"] = (
        json.dumps(summary, ensure_ascii=False, indent=2) + "\n"
    ).encode("utf-8")
    manifest = {}
    for name in ("llms_in_controller_synthesis.pdf", "controller_synthesis_evidence.xlsx"):
        data = (ROOT / name).read_bytes()
        manifest[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    for name, data in sorted(result.items()):
        manifest[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    result["checksums.json"] = (
        json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")
    return result, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing exports without writing")
    args = parser.parse_args()
    files, summary = exports()
    for name, data in files.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit("Missing or changed export: " + name)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    print(json.dumps(summary, indent=2))
    print(f"{'Verified' if args.check else 'Wrote'} {len(files)} derived files.")


if __name__ == "__main__":
    main()
