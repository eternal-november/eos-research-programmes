#!/usr/bin/env python3
"""Reproduce the bounded independent audit of coordinate_learning.py.

This preserves the original audit cases: all affine maps in dimensions 1--3,
all compositions of two 2-bit affine maps, frame-process cases at dimensions
2 and 3, and the designated nonlinear bijection witness. It does not claim
exhaustive coverage of arbitrary dimensions or event histories.

Run: python audit_affine.py --output audit_results.json
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

import coordinate_learning as model


def audit():
    counts = {
        "affine_maps_classified": 0,
        "invertible_maps_checked": 0,
        "inverse_payload_checks": 0,
        "composition_payload_checks": 0,
    }
    for dimension in (1, 2, 3):
        for columns in itertools.product(range(1 << dimension), repeat=dimension):
            for offset in range(1 << dimension):
                action = model.AffineAction(dimension, offset, columns)
                outputs = [
                    model.independent_row_interpreter(action, value)
                    for value in range(1 << dimension)
                ]
                bijective = len(set(outputs)) == (1 << dimension)
                counts["affine_maps_classified"] += 1
                try:
                    inverse = model.invert_affine(action)
                except ValueError:
                    assert not bijective
                    continue
                assert bijective
                counts["invertible_maps_checked"] += 1
                for value, output in enumerate(outputs):
                    assert model.independent_row_interpreter(inverse, output) == value
                    counts["inverse_payload_checks"] += 1

    maps = [
        model.AffineAction(2, offset, columns)
        for columns in itertools.product(range(4), repeat=2)
        for offset in range(4)
    ]
    for outer in maps:
        for inner in maps:
            composed = model.compose(outer, inner)
            for value in range(4):
                expected = model.independent_row_interpreter(
                    outer, model.independent_row_interpreter(inner, value)
                )
                assert model.independent_row_interpreter(composed, value) == expected
                counts["composition_payload_checks"] += 1

    for dimension in (2, 3):
        result = model.frame_process_case(dimension)
        assert result["all_payloads_enumerated_per_checked_prefix"]

    assert model.nonlinear_bijection_witness()["true_encoded_value"] == 5

    return {
        "audit": "Bounded independent affine composition and inverse audit",
        "status": "passed",
        "counts": counts,
        "inverse_audit_dimensions": [1, 2, 3],
        "composition_audit_dimension": 2,
        "frame_process_dimensions": [2, 3],
        "frame_event_prefixes_per_dimension": 64,
        "frame_all_payloads_at_each_checked_prefix": True,
        "nonlinear_bijection_witness_passed": True,
        "scope": "These are the original bounded audit cases, not all dimensions or event histories.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output", default=str(Path(__file__).with_name("audit_results.json"))
    )
    args = parser.parse_args()
    result = audit()
    output = Path(args.output)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output.resolve()), **result}, indent=2))


if __name__ == "__main__":
    main()
