#!/usr/bin/env python3
"""Exact coordinate-learning and predictive-register witnesses.

This is a controlled model experiment, not an empirical claim about arbitrary
hidden-context discovery. No third-party dependencies are required.

Run: python coordinate_learning.py --output coordinate_results.json
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import random


@dataclass(frozen=True)
class AffineAction:
    dimension: int
    offset: int
    columns: tuple[int, ...]

    def __call__(self, value: int) -> int:
        assert 0 <= value < 1 << self.dimension
        result = self.offset
        for bit, column in enumerate(self.columns):
            if (value >> bit) & 1:
                result ^= column
        return result


class ExactExperimentInterface:
    """Both auxiliary and ordinary learners get this identical interface.

    An experiment resets to an arbitrary n-bit state, takes one selected action,
    and returns all n output bits. Reset/read traffic is explicitly counted.
    Source action execution time is NOT modeled as one bit operation: action
    calls are separately counted from input/output bit traffic and source work.
    """

    def __init__(self, actions):
        self.actions = tuple(actions)
        self.dimension = actions[0].dimension
        self.experiments = 0
        self.input_bits = 0
        self.output_bits = 0

    def query(self, action: int, state: int) -> int:
        self.experiments += 1
        self.input_bits += self.dimension
        self.output_bits += self.dimension
        return self.actions[action](state)

    def counts(self):
        return {
            "reset_action_read_experiments": self.experiments,
            "state_preparation_bits": self.input_bits,
            "observation_bits": self.output_bits,
        }


def learn_affine(interface):
    learned = []
    d = interface.dimension
    for action in range(len(interface.actions)):
        offset = interface.query(action, 0)
        columns = tuple(interface.query(action, 1 << i) ^ offset for i in range(d))
        learned.append(AffineAction(d, offset, columns))
    return tuple(learned)


def check_in_affine_class(interface, candidate):
    """Independent oracle checks, sound ONLY under the common affine promise.

    Two affine maps agreeing at zero and every basis vector agree everywhere.
    This checker deliberately does not assert affine membership of an arbitrary
    oracle. The out-of-class witness below demonstrates that missing obligation.
    """
    d = interface.dimension
    if len(candidate) != len(interface.actions):
        return False
    probes = (0,) + tuple(1 << i for i in range(d))
    for a, model in enumerate(candidate):
        if model.dimension != d or len(model.columns) != d:
            return False
        for state in probes:
            if interface.query(a, state) != model(state):
                return False
    return True


def random_actions(d, count, seed):
    rng = random.Random(seed)
    return tuple(AffineAction(d, rng.getrandbits(d),
                              tuple(rng.getrandbits(d) for _ in range(d)))
                 for _ in range(count))


def identity_action(d):
    return AffineAction(d, 0, tuple(1 << i for i in range(d)))


def compose(outer, inner):
    assert outer.dimension == inner.dimension
    return AffineAction(outer.dimension, outer(inner.offset),
                        tuple(outer(column) ^ outer.offset for column in inner.columns))


def invert_affine(action):
    """Gauss-Jordan on rows, separately from composition's column operation."""
    d = action.dimension
    rows = [sum(((column >> row) & 1) << i for i, column in enumerate(action.columns))
            | (1 << (d + row)) for row in range(d)]
    for col in range(d):
        pivot = next((r for r in range(col, d) if (rows[r] >> col) & 1), None)
        if pivot is None:
            raise ValueError("singular affine linear part")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for row in range(d):
            if row != col and ((rows[row] >> col) & 1):
                rows[row] ^= rows[col]
    inverse_columns = tuple(sum(((rows[row] >> (d + col)) & 1) << row for row in range(d))
                            for col in range(d))
    inverse_linear = AffineAction(d, 0, inverse_columns)
    return AffineAction(d, inverse_linear(action.offset), inverse_columns)


def random_invertible_actions(d, count, seed):
    rng = random.Random(seed)
    actions = []
    for _ in range(count):
        columns = [1 << i for i in range(d)]
        for _ in range(8 * d):
            i, j = rng.sample(range(d), 2)
            if rng.randrange(2):
                columns[i] ^= columns[j]
            else:
                columns[i], columns[j] = columns[j], columns[i]
        actions.append(AffineAction(d, rng.getrandbits(d), tuple(columns)))
    return tuple(actions)


def frame_process_case(d, action_count=3, seed=83):
    """Learn actual crossings and compose them into an auxiliary context process.

    The consumer interface is arbitrary encode(payload) and decode(encoded) in
    the current frame. An event selects an unknown affine frame generator. Its
    pointwise calibration oracle is common to auxiliary and ordinary methods.
    """
    reference = random_invertible_actions(d, action_count, seed + d)
    learner_oracle = ExactExperimentInterface(reference)
    learned = learn_affine(learner_oracle)
    checker_oracle = ExactExperimentInterface(reference)
    assert check_in_affine_class(checker_oracle, learned)
    generator_inverse = tuple(invert_affine(a) for a in learned)
    identity = identity_action(d)
    for forward, inverse in zip(learned, generator_inverse):
        assert compose(forward, inverse) == identity
        assert compose(inverse, forward) == identity

    rng = random.Random(seed * 100 + d)
    events = tuple(rng.randrange(action_count) for _ in range(64))
    context = identity
    reverse = identity
    ordinary_context = identity
    forward_checks = 0
    reverse_checks = 0
    coefficient_checks = 0
    for position, event in enumerate(events):
        context = compose(learned[event], context)
        reverse = compose(reverse, generator_inverse[event])
        ordinary_context = compose(learned[event], ordinary_context)
        assert context == ordinary_context
        # Exact all-payload identity certificate, not a random trajectory claim.
        assert compose(context, reverse) == identity
        assert compose(reverse, context) == identity
        coefficient_checks += 2 * d * (d + 1)
        values = range(1 << d) if d <= 6 else (0,) + tuple(1 << i for i in range(d))
        for payload in values:
            # Independent source replay uses row evaluation and the event history.
            expected = payload
            for past in events[:position + 1]:
                expected = independent_row_interpreter(reference[past], expected)
            assert context(payload) == expected
            assert reverse(context(payload)) == payload
            forward_checks += 1
            reverse_checks += 1
    return {
        "dimension": d,
        "generator_count": action_count,
        "calibration": learner_oracle.counts(),
        "independent_calibration_check": checker_oracle.counts(),
        "events_checked": len(events),
        "source_replay_payload_checks": forward_checks,
        "roundtrip_payload_checks": reverse_checks,
        "inverse_identity_coefficient_bits_covered": coefficient_checks,
        "coefficient_coverage_is_not_instrumented_python_bit_operations": True,
        "all_payloads_enumerated_per_checked_prefix": d <= 6,
        "otherwise_basis_plus_exact_affine_identity_certificate": d > 6,
        "ordinary_same_information_implementation_identical": True,
        "stored_forward_and_reverse_context_bits": 2 * d * (d + 1),
        "stored_forward_and_reverse_generator_bits": 2 * action_count * d * (d + 1),
        "dense_bit_costs": {"generator_inversion": "O(k*d^3)",
                            "context_update_per_event": "O(d^3)",
                            "encode_or_decode": "O(d^2)"},
        "bounded_experiment_is_not_all_histories_enumeration": True,
    }


def nonlinear_bijection_witness():
    d = 3

    class ExceptionalBijection:
        dimension = d

        def __call__(self, value):
            return 5 if value == 3 else 3 if value == 5 else value

    action = ExceptionalBijection()
    source = (action,)
    learned = learn_affine(ExactExperimentInterface(source))
    accepted = check_in_affine_class(ExactExperimentInterface(source), learned)
    assert accepted and learned == (identity_action(d),)
    assert len({action(x) for x in range(1 << d)}) == 1 << d
    assert learned[0](3) != action(3)
    return {"dimension": d, "probe_states": [0, 1, 2, 4],
            "source_is_bijective": True,
            "source": "swap states 3 and 5; fix every other state",
            "basis_checker_accepts_identity": accepted,
            "witness_payload": 3, "true_encoded_value": 5, "learned_encoded_value": 3,
            "conclusion": "Invertibility and basis agreement do not certify the affine-family promise."}


def independent_row_interpreter(action, value):
    """Evaluate row dot products instead of the learner's column-XOR loop."""
    result = 0
    for row in range(action.dimension):
        coefficient_mask = sum(((column >> row) & 1) << i
                               for i, column in enumerate(action.columns))
        bit = ((coefficient_mask & value).bit_count() & 1) ^ ((action.offset >> row) & 1)
        result |= bit << row
    return result


def learning_case(d, action_count=3):
    reference = random_actions(d, action_count, 937 + d)
    auxiliary_interface = ExactExperimentInterface(reference)
    auxiliary = learn_affine(auxiliary_interface)
    checker_interface = ExactExperimentInterface(reference)
    assert check_in_affine_class(checker_interface, auxiliary)

    # An ordinary parameterized program can run precisely this same learner.
    ordinary_interface = ExactExperimentInterface(reference)
    ordinary = learn_affine(ordinary_interface)
    ordinary_checker = ExactExperimentInterface(reference)
    assert check_in_affine_class(ordinary_checker, ordinary)
    assert ordinary == auxiliary == reference
    assert auxiliary_interface.counts() == ordinary_interface.counts()
    assert checker_interface.counts() == ordinary_checker.counts()

    exhaustive = 0
    if d <= 8:
        for action, model in zip(reference, auxiliary):
            for state in range(1 << d):
                assert independent_row_interpreter(action, state) == model(state)
                exhaustive += 1

    # Since the common model type is affine, equality of all coefficients is
    # an exact audit for all states. It is not a claim of testing 2**d states.
    coefficient_checks = action_count * d * (d + 1)
    for original, learned in zip(reference, auxiliary):
        for bit in range(d):
            assert ((original.offset >> bit) & 1) == ((learned.offset >> bit) & 1)
            for old, new in zip(original.columns, learned.columns):
                assert ((old >> bit) & 1) == ((new >> bit) & 1)

    return {
        "dimension": d,
        "actions": action_count,
        "admissible_global_states": 1 << d,
        "all_states_consumer_distinguishable": True,
        "learning": auxiliary_interface.counts(),
        "independent_checking": checker_interface.counts(),
        "learned_parameter_bits": coefficient_checks,
        "ordinary_same_information_costs_equal": True,
        "exhaustive_audit_state_action_pairs": exhaustive,
        "exact_coefficient_audit_bits": coefficient_checks,
        "flat_table_state_action_entries_if_materialized": action_count * (1 << d),
        "flat_table_counts_are_formula_not_executed_benchmark": True,
        "online_general_affine_update_bit_work_upper_bound": "O(d^2)",
        "common_source_execution_cost": "charged per experiment; bit complexity depends on source implementation",
    }


def out_of_class_witness():
    d = 4
    identity = AffineAction(d, 0, tuple(1 << i for i in range(d)))

    class ExceptionalAction:
        dimension = d

        def __call__(self, value):
            return value ^ (1 if value == 3 else 0)

    source = (ExceptionalAction(),)
    candidate = learn_affine(ExactExperimentInterface(source))
    accepted = check_in_affine_class(ExactExperimentInterface(source), candidate)
    assert accepted and candidate == (identity,)
    assert source[0](3) != candidate[0](3)
    return {
        "dimension": d,
        "probe_states": [0, 1, 2, 4, 8],
        "candidate": "identity map",
        "checker_accepts_basis_data": accepted,
        "distinguishing_state": 3,
        "reference_output_at_witness": source[0](3),
        "candidate_output_at_witness": candidate[0](3),
        "conclusion": "Basis certification is sound within the affine class; the structural promise is a separate obligation.",
    }


def rotate_packed(value, d):
    # Observation is least-significant bit. Rotation brings next bit to front.
    return (value >> 1) | ((value & 1) << (d - 1))


def predictive_coordinates(value, d):
    # Definition by consumer tests, independent of bit-unpacking implementation.
    values = []
    current = value
    for _ in range(d):
        values.append(current & 1)
        current = rotate_packed(current, d)
    return tuple(values)


def register_case(d):
    observed_states = set()
    checked_steps = 0
    for state in range(1 << d):
        c = predictive_coordinates(state, d)
        observed_states.add(c)
        assert c[0] == (state & 1)
        # Exact crossing back from coordinates to packed state.
        assert sum(bit << i for i, bit in enumerate(c)) == state
        rotate_c = c[1:] + c[:1]
        flip_c = (1 - c[0],) + c[1:]
        assert predictive_coordinates(rotate_packed(state, d), d) == rotate_c
        assert predictive_coordinates(state ^ 1, d) == flip_c
        checked_steps += 2
    assert len(observed_states) == 1 << d
    return {
        "coordinate_bits": d,
        "global_states": 1 << d,
        "consumer_equivalence_classes": 1 << d,
        "checked_state_action_pairs": checked_steps,
        "coordinate_update_laws": ["rotate: (c1,...,c[d-1],c0)",
                                   "flip: (1-c0,c1,...,c[d-1])"],
        "current_output": "c0",
        "crossing_is_invertible": True,
        "ordinary_ring_buffer_or_bit_vector_has_same_structure": True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default="coordinate_results.json")
    args = parser.parse_args()
    results = {
        "experiment": "Exact predictive coordinates and paid affine identification",
        "scope": [
            "The register witness discovers no unknown coordinates; its tests are explicitly constructed and algebraically checked.",
            "The affine learner knows the coordinate interface and the affine-family promise, not the unknown coefficients.",
            "All coordinates are observed and arbitrary state reset is allowed equally to auxiliary and ordinary learners.",
            "The intended affine consumer sees full state; no global-state distinction is discarded.",
            "Exactness is mathematical within the family; the experiment does not establish arbitrary black-box affine membership.",
            "Query counts include a separate checker repeating source probes. Input preparation and observation bit counts are shown separately.",
            "No human specification-effort or general-purpose solver-speed claim is measured.",
        ],
        "affine_learning": [learning_case(d) for d in (2, 4, 8, 16, 32, 64)],
        "changing_affine_frames": [frame_process_case(d) for d in (2, 4, 6, 8, 16)],
        "nonlinear_bijective_frame_counterexample": nonlinear_bijection_witness(),
        "structural_promise_counterexample": out_of_class_witness(),
        "predictive_register": [register_case(d) for d in (1, 2, 4, 8, 12)],
        "theoretical_query_lower_bound": {
            "per_action": "d+1",
            "reason": "2**(d*(d+1)) affine maps and at most 2**d possible answers per query; an exact decision tree needs depth at least d+1.",
            "assumptions": "arbitrary affine maps; each query returns only one d-bit action output; deterministic exact identification",
        },
    }
    path = Path(args.output)
    path.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps({"output": str(path.resolve()),
                      "affine_dimensions": [row["dimension"] for row in results["affine_learning"]],
                      "exhaustive_affine_state_action_checks": sum(row["exhaustive_audit_state_action_pairs"] for row in results["affine_learning"]),
                      "exhaustive_register_state_action_checks": sum(row["checked_state_action_pairs"] for row in results["predictive_register"]),
                      "out_of_class_counterexample_confirmed": True}, indent=2))


if __name__ == "__main__":
    main()
