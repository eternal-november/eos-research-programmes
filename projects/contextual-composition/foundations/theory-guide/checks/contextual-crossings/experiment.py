#!/usr/bin/env python3
"""Reproducible finite experiment for context-assisted representation crossings.

No third-party dependencies. Run:
    python experiment.py --output results.json

Contract: deterministic complete Moore machines, a fixed shared input alphabet,
all source states admissible for initialization, exact consumer output after each
input or representation switch. Raw state identifiers and nuisance state are not
consumer observations. A crossing may therefore choose any future-equivalent
representative; it is not required to recover the original hidden state.

Counts are deterministic table-entry inspections, not inferred timing speedups.
The implemented refinement is deliberately simple Moore refinement, not an
optimized partition-refinement implementation or a lower-bound claim.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
import json
from pathlib import Path
import random


@dataclass(frozen=True)
class Machine:
    transition: tuple[tuple[int, ...], ...]
    output: tuple[int, ...]

    @property
    def n(self):
        return len(self.output)

    @property
    def k(self):
        return len(self.transition[0])


@dataclass
class Certificate:
    q: list[int]
    transition: list[list[int]]
    output: list[int]
    representatives: list[list[int]]
    machine_sizes: list[int]


def canonical_labels(keys):
    labels = {}
    answer = []
    for key in keys:
        if key not in labels:
            labels[key] = len(labels)
        answer.append(labels[key])
    return answer


def disjoint_union(machines):
    k = machines[0].k
    assert all(machine.k == k for machine in machines)
    transition = []
    output = []
    offset = 0
    for machine in machines:
        transition.extend(tuple(offset + nxt for nxt in row) for row in machine.transition)
        output.extend(machine.output)
        offset += machine.n
    return Machine(tuple(transition), tuple(output))


def construct_context(machines):
    # Use offset views of the input tables rather than copying all transitions.
    # Thus every transition access is charged explicitly below.
    n = sum(machine.n for machine in machines)
    k = machines[0].k
    assert all(machine.k == k for machine in machines)
    q = canonical_labels(output for machine in machines for output in machine.output)
    reads = 0
    passes = 0
    refinement_history = [len(set(q))]
    while True:
        keys = []
        offset = 0
        for machine in machines:
            for state in range(machine.n):
                successors = []
                for action in range(k):
                    successors.append(q[offset + machine.transition[state][action]])
                    reads += 1
                keys.append((q[offset + state], tuple(successors)))
            offset += machine.n
        new_q = canonical_labels(keys)
        passes += 1
        refinement_history.append(len(set(new_q)))
        if new_q == q:
            break
        q = new_q
    count = len(set(q))
    first = [None] * count
    offset = 0
    for component_index, machine in enumerate(machines):
        for state in range(machine.n):
            context = q[offset + state]
            if first[context] is None:
                first[context] = (component_index, state, offset)
        offset += machine.n
    quotient_transition = []
    for component_index, state, offset in first:
        machine = machines[component_index]
        quotient_transition.append([q[offset + machine.transition[state][action]] for action in range(k)])
        reads += k
    quotient_output = [machines[component_index].output[state] for component_index, state, _ in first]
    reps = []
    offset = 0
    for component in machines:
        current = [-1] * count
        for state in range(component.n):
            context = q[offset + state]
            if current[context] < 0:
                current[context] = state
        reps.append(current)
        offset += component.n
    cert = Certificate(q, quotient_transition, quotient_output, reps, [m.n for m in machines])
    counts = {
        "source_output_reads": n + count,
        "source_transition_reads": reads,
        "representative_selection_source_state_visits": n,
        "refinement_passes_including_stability_pass": passes,
        "context_counts_after_each_pass": refinement_history,
        "certificate_q_entries": n,
        "context_transition_entries": count * k,
        "context_output_entries": count,
        "representative_entries": len(machines) * count,
    }
    return cert, counts


def check_certificate(machines, cert):
    """Sound finite homomorphism checker; does not use construction history."""
    n = sum(machine.n for machine in machines)
    k = machines[0].k
    count = len(cert.output)
    counts = {"source_output_reads": 0, "source_transition_reads": 0,
              "crossing_representative_checks": 0}
    if len(cert.q) != n or len(cert.transition) != count:
        return False, "shape", counts
    if any(not 0 <= context < count for context in cert.q):
        return False, "context_index", counts
    if any(len(row) != k or any(not 0 <= nxt < count for nxt in row)
           for row in cert.transition):
        return False, "context_transition_index", counts
    offset = 0
    for machine in machines:
        for state in range(machine.n):
            counts["source_output_reads"] += 1
            if machine.output[state] != cert.output[cert.q[offset + state]]:
                return False, {"kind": "output", "source_state": offset + state}, counts
            for action in range(k):
                nxt = machine.transition[state][action]
                counts["source_transition_reads"] += 1
                if cert.q[offset + nxt] != cert.transition[cert.q[offset + state]][action]:
                    return False, {"kind": "transition", "source_state": offset + state,
                                   "action": action}, counts
        offset += machine.n
    if len(cert.representatives) != len(machines):
        return False, "representative_shape", counts
    offset = 0
    for index, component in enumerate(machines):
        if len(cert.representatives[index]) != count:
            return False, "representative_shape", counts
        for context, state in enumerate(cert.representatives[index]):
            counts["crossing_representative_checks"] += 1
            if not 0 <= state < component.n:
                return False, {"kind": "unrepresented_context", "presentation": index,
                               "context": context}, counts
            if cert.q[offset + state] != context:
                return False, {"kind": "wrong_representative", "presentation": index,
                               "context": context}, counts
        offset += component.n
    return True, None, counts


def distinguishing_word(machine, left, right):
    """Independent BFS on pairs; None exactly when no finite word separates."""
    queue = deque([(left, right, ())])
    visited = {(left, right)}
    while queue:
        left, right, word = queue.popleft()
        if machine.output[left] != machine.output[right]:
            return word
        for action in range(machine.k):
            pair = (machine.transition[left][action], machine.transition[right][action])
            if pair not in visited:
                visited.add(pair)
                queue.append((pair[0], pair[1], word + (action,)))
    return None


def shuffled(machine, seed):
    rng = random.Random(seed)
    old_to_new = list(range(machine.n))
    rng.shuffle(old_to_new)
    transition = [None] * machine.n
    output = [None] * machine.n
    for old, new in enumerate(old_to_new):
        transition[new] = tuple(old_to_new[nxt] for nxt in machine.transition[old])
        output[new] = machine.output[old]
    return Machine(tuple(transition), tuple(output))


def product_machine(contexts, nuisance):
    # Action 0 advances the relevant cycle; action 1 moves only nuisance state.
    # All contexts are distinguishable by future visits to output 1.
    transition = []
    output = []
    for context in range(contexts):
        for noise in range(nuisance):
            transition.append((((context + 1) % contexts) * nuisance + (noise + 3) % nuisance,
                               context * nuisance + (noise + 1) % nuisance))
            output.append(int(context == 0))
    return Machine(tuple(transition), tuple(output))


def delayed_machine(depth):
    # Output becomes 1 after depth consecutive action-0 inputs. Action 1 resets.
    return Machine(tuple((min(state + 1, depth), 0) for state in range(depth + 1)),
                   tuple(int(state == depth) for state in range(depth + 1)))


def random_machine(states, seed):
    rng = random.Random(seed)
    transition = tuple(tuple(rng.randrange(states) for _ in range(2)) for _ in range(states))
    output = tuple(rng.randrange(2) for _ in range(states))
    return Machine(transition, output)


def crossing(machines, cert, source, target, state):
    offset = sum(machine.n for machine in machines[:source])
    return cert.representatives[target][cert.q[offset + state]]


def words(alphabet_size, maximum_length):
    for length in range(maximum_length + 1):
        yield from product(range(alphabet_size), repeat=length)


def assert_switching_correct(machines, cert, maximum_length):
    """Input alphabet is extended by 'switch representation'; every sequence checked."""
    assert len(machines) == 2
    count = 0
    k = machines[0].k
    for initial_presentation, original in enumerate(machines):
        for initial_state in range(original.n):
            initial_context = cert.q[sum(m.n for m in machines[:initial_presentation]) + initial_state]
            for sequence in words(k + 1, maximum_length):
                source_state = initial_state
                current_presentation = initial_presentation
                current_state = initial_state
                # The ordinary compiled quotient uses the same table, but evolves
                # independently below; it never needs an auxiliary-process API.
                auxiliary_context = initial_context
                ordinary_state = initial_context
                for action in sequence:
                    if action == k:
                        target = 1 - current_presentation
                        current_state = crossing(machines, cert, current_presentation, target, current_state)
                        current_presentation = target
                    else:
                        source_state = original.transition[source_state][action]
                        current_state = machines[current_presentation].transition[current_state][action]
                        auxiliary_context = cert.transition[auxiliary_context][action]
                        ordinary_state = cert.transition[ordinary_state][action]
                    expected = original.output[source_state]
                    assert machines[current_presentation].output[current_state] == expected
                    assert cert.output[auxiliary_context] == expected
                    assert cert.output[ordinary_state] == expected
                    offset = sum(m.n for m in machines[:current_presentation])
                    assert cert.q[offset + current_state] == auxiliary_context
                count += 1
    return count


def run_case(name, machines, expected_contexts=None):
    cert, build = construct_context(machines)
    valid, failure, checking = check_certificate(machines, cert)
    assert valid, (name, failure)
    contexts = len(cert.output)
    if expected_contexts is not None:
        assert contexts == expected_contexts, (name, contexts, expected_contexts)
    n = sum(m.n for m in machines)
    k = machines[0].k
    # An ordinary implementation of the quotient uses exactly the same constructor
    # and checker. Equality is established by the common executable pipeline,
    # rather than an invented benchmark against an unnecessarily flat learner.
    return {
        "name": name,
        "presentation_states": [m.n for m in machines],
        "total_source_states": n,
        "alphabet_size": k,
        "consumer_context_states": contexts,
        "construction": build,
        "checking": checking,
        "auxiliary_and_ordinary_quotient": {
            "same_constructor_and_checker": True,
            "construction_plus_checking_transition_reads": build["source_transition_reads"] + checking["source_transition_reads"],
            "online_input_transition_lookups": 1,
            "initial_source_to_context_q_lookups": 1,
            "switch_representative_lookups_with_maintained_context": 1,
            "crossing_lookups_without_maintained_context": 2,
        },
        "ordinary_direct_execution": {
            "extra_quotient_construction_transition_reads": 0,
            "extra_quotient_certificate_transition_reads": 0,
            "online_input_transition_lookups": 1,
            "retained_original_transition_entries": machines[0].n * k,
            "retained_original_output_entries": machines[0].n,
            "crossing_interface_provided": False,
            "admissible_only_if_consumer_does_not_require_representation_switches": True,
        },
        "storage_entries": {
            "all_original_transition_entries": n * k,
            "full_q_certificate_entries": n,
            "fully_materialized_two_crossing_tables": n,
            "factorized_crossing_q_plus_representatives": n + len(machines) * contexts,
            "context_transition_and_output_entries": contexts * (k + 1),
            "retained_representative_entries": len(machines) * contexts,
            "q_can_be_dropped_after_initialization_only_without_later_arbitrary_state_injection": True,
        },
    }, cert


def exhaustive_small_validation():
    machines_checked = 0
    pair_searches = 0
    for states in range(1, 4):
        for entries in product(range(states), repeat=states * 2):
            transition = tuple(tuple(entries[2 * s:2 * s + 2]) for s in range(states))
            for output in product(range(2), repeat=states):
                machine = Machine(transition, output)
                cert, _ = construct_context([machine])
                accepted, failure, _ = check_certificate([machine], cert)
                assert accepted, failure
                for left, right in combinations(range(states), 2):
                    word = distinguishing_word(machine, left, right)
                    assert (cert.q[left] == cert.q[right]) == (word is None)
                    pair_searches += 1
                machines_checked += 1
    return {"complete_binary_input_binary_output_machines_with_1_to_3_states": machines_checked,
            "independent_pair_bfs_checks": pair_searches,
            "all_certificates_accepted_and_partitions_matched": True}


def copy_cert(cert):
    return Certificate(list(cert.q), [list(row) for row in cert.transition], list(cert.output),
                       [list(row) for row in cert.representatives], list(cert.machine_sizes))


def mutation_validation():
    machines = [shuffled(product_machine(4, 3), 501), shuffled(product_machine(4, 5), 502)]
    cert, _ = construct_context(machines)
    mutations = {}
    bad = copy_cert(cert)
    bad.output[0] ^= 1
    mutations["wrong_consumer_output"] = bad
    bad = copy_cert(cert)
    bad.transition[0][0] = (bad.transition[0][0] + 1) % len(bad.output)
    mutations["wrong_context_transition"] = bad
    bad = copy_cert(cert)
    bad.q[0] = (bad.q[0] + 1) % len(bad.output)
    mutations["wrong_source_crossing_label"] = bad
    bad = copy_cert(cert)
    bad.representatives[1][0] = bad.representatives[1][1]
    mutations["wrong_target_representative"] = bad
    bad = copy_cert(cert)
    bad.representatives[1][0] = -1
    mutations["missing_target_representative"] = bad
    failures = {}
    for name, bad in mutations.items():
        accepted, reason, _ = check_certificate(machines, bad)
        assert not accepted, name
        failures[name] = reason
    # Consistent label permutation is harmless and must not be rejected.
    permutation = list(reversed(range(len(cert.output))))
    renamed = copy_cert(cert)
    renamed.q = [permutation[c] for c in cert.q]
    for old, new in enumerate(permutation):
        renamed.output[new] = cert.output[old]
        renamed.transition[new] = [permutation[nxt] for nxt in cert.transition[old]]
        for presentation in range(len(machines)):
            renamed.representatives[presentation][new] = cert.representatives[presentation][old]
    accepted, reason, _ = check_certificate(machines, renamed)
    assert accepted, reason
    delayed = delayed_machine(6)
    current_output_only = Certificate(list(delayed.output), [[0, 0], [1, 0]], [0, 1], [[0, 6]], [7])
    accepted, reason, _ = check_certificate([delayed], current_output_only)
    assert not accepted
    failures["current_output_only_partition"] = reason
    return {"rejected_mutations": failures, "consistent_context_renaming_accepted": True}


def construct_by_product_exploration(left, right):
    """Ordinary exact baseline: synchronized product relation plus explicit maps.

    The initial states are any states with output 1. In the selected family this
    identifies the same phase and arbitrary nuisance values. For coprime nuisance
    periods, synchronized exploration reaches every pair with the same phase.
    """
    def first_one(machine):
        for state, output in enumerate(machine.output):
            if output == 1:
                return state, state + 1
        raise AssertionError("The selected family must contain an output-one state")
    lstart, left_start_reads = first_one(left)
    rstart, right_start_reads = first_one(right)
    start = (lstart, rstart)
    queue = deque([start])
    relation = {start}
    map_lr = [-1] * left.n
    map_rl = [-1] * right.n
    transition_reads = 0
    output_reads = left_start_reads + right_start_reads
    while queue:
        lstate, rstate = queue.popleft()
        output_reads += 2
        assert left.output[lstate] == right.output[rstate]
        if map_lr[lstate] < 0:
            map_lr[lstate] = rstate
        if map_rl[rstate] < 0:
            map_rl[rstate] = lstate
        for action in range(left.k):
            pair = (left.transition[lstate][action], right.transition[rstate][action])
            transition_reads += 2
            if pair not in relation:
                relation.add(pair)
                queue.append(pair)
    assert all(state >= 0 for state in map_lr + map_rl)
    return relation, map_lr, map_rl, {
        "source_transition_reads": transition_reads,
        "source_output_reads": output_reads,
        "initial_matching_state_output_reads": left_start_reads + right_start_reads,
        "visited_synchronized_state_pairs": len(relation),
        "emitted_crossing_entries": left.n + right.n,
        "stored_relation_state_identifier_entries": 2 * len(relation),
    }


def check_product_certificate(left, right, relation, map_lr, map_rl):
    transition_reads = 0
    output_reads = 0
    for lstate, rstate in relation:
        assert 0 <= lstate < left.n and 0 <= rstate < right.n
        output_reads += 2
        assert left.output[lstate] == right.output[rstate]
        for action in range(left.k):
            pair = (left.transition[lstate][action], right.transition[rstate][action])
            transition_reads += 2
            assert pair in relation
    assert len(map_lr) == left.n and len(map_rl) == right.n
    for lstate, rstate in enumerate(map_lr):
        assert (lstate, rstate) in relation
    for rstate, lstate in enumerate(map_rl):
        assert (lstate, rstate) in relation
    return {
        "source_transition_reads": transition_reads,
        "source_output_reads": output_reads,
        "crossing_relation_membership_checks": left.n + right.n,
        "independent_check_succeeded": True,
    }


def product_baseline_experiment():
    results = []
    for contexts, p, q in [(4, 7, 11), (4, 31, 37), (4, 61, 67)]:
        machines = [shuffled(product_machine(contexts, p), 8000 + p),
                    shuffled(product_machine(contexts, q), 9000 + q)]
        quotient_case, cert = run_case(f"product_baseline_m{contexts}_p{p}_q{q}", machines, contexts)
        relation, map_lr, map_rl, build = construct_by_product_exploration(*machines)
        assert len(relation) == contexts * p * q
        check = check_product_certificate(*machines, relation, map_lr, map_rl)
        # Independent diagnostic with the other method's certificate. This is not
        # the product method's correctness argument, and is accounted separately.
        offset = machines[0].n
        for left_state, right_state in enumerate(map_lr):
            assert cert.q[left_state] == cert.q[offset + right_state]
        for right_state, left_state in enumerate(map_rl):
            assert cert.q[left_state] == cert.q[offset + right_state]
        quotient_total = quotient_case["construction"]["source_transition_reads"] + quotient_case["checking"]["source_transition_reads"]
        product_total = build["source_transition_reads"] + check["source_transition_reads"]
        results.append({
            "contexts": contexts, "nuisance_periods": [p, q],
            "presentation_states": [machine.n for machine in machines],
            "total_source_states": sum(machine.n for machine in machines),
            "synchronized_product_pairs": len(relation),
            "quotient_construction": quotient_case["construction"],
            "quotient_checking": quotient_case["checking"],
            "ordinary_quotient_has_identical_cost": True,
            "product_exploration_construction": build,
            "product_relation_checking": check,
            "quotient_construction_plus_check_transition_reads": quotient_total,
            "product_construction_plus_check_transition_reads": product_total,
            "product_over_quotient_transition_read_ratio": product_total / quotient_total,
            "diagnostic_crossing_checks_using_quotient_labels": {
                "label_reads": 2 * sum(machine.n for machine in machines),
                "all_emitted_crossings_preserve_context": True,
                "not_used_as_uncharged_product_certificate": True,
            },
        })
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default="results.json")
    args = parser.parse_args()
    cases = []
    for contexts, left_nuisance, right_nuisance in [
        (2, 1, 1), (2, 8, 12), (2, 64, 96),
        (4, 1, 1), (4, 8, 12), (4, 64, 96),
        (8, 1, 1), (8, 8, 12), (8, 64, 96),
        (16, 1, 1), (16, 8, 12), (16, 64, 96),
    ]:
        machines = [shuffled(product_machine(contexts, left_nuisance), 1000 + contexts + left_nuisance),
                    shuffled(product_machine(contexts, right_nuisance), 2000 + contexts + right_nuisance)]
        case, _ = run_case(f"product_m{contexts}_r{left_nuisance}_{right_nuisance}", machines, contexts)
        cases.append(case)
    for depth in [4, 12, 32]:
        base = delayed_machine(depth)
        machines = [shuffled(base, 3000 + depth), shuffled(base, 4000 + depth)]
        case, _ = run_case(f"delayed_trigger_depth{depth}", machines, depth + 1)
        witness = distinguishing_word(base, 0, 1)
        assert witness == (0,) * (depth - 1)
        case["current_output_alias_witness"] = {
            "states": [0, 1], "same_current_output": True,
            "shortest_distinguishing_input": list(witness),
            "length": len(witness),
            "output_one_probability_after_exactly_depth_iid_uniform_inputs_from_zero": 2.0 ** (-depth),
            "probability_assumption": "Independent uniform choices between advance and reset; exactly depth inputs.",
        }
        cases.append(case)
    for states, seed in [(16, 610), (64, 611), (128, 612), (128, 613)]:
        base = random_machine(states, seed)
        machines = [shuffled(base, seed + 1000), shuffled(base, seed + 2000)]
        case, _ = run_case(f"unstructured_n{states}_seed{seed}", machines)
        cases.append(case)
    switching_cases = [
        [shuffled(product_machine(3, 2), 901), shuffled(product_machine(3, 3), 902)],
        [shuffled(delayed_machine(4), 903), shuffled(delayed_machine(4), 904)],
        [shuffled(random_machine(5, 905), 906), shuffled(random_machine(5, 905), 907)],
    ]
    switching_sequences = 0
    for machines in switching_cases:
        cert, _ = construct_context(machines)
        assert check_certificate(machines, cert)[0]
        switching_sequences += assert_switching_correct(machines, cert, 6)
    result = {
        "experiment": "Costed finite context construction and certified representation crossings",
        "schema_version": 1,
        "assumptions": [
            "Finite deterministic complete Moore machines with two input symbols and binary consumer output.",
            "Every state is admissible for initialization; the certificate checks all source states and edges.",
            "The two presentations have compatible consumer residual behavior; target representatives exist for each shared context.",
            "Crossings preserve present and all future outputs, not hidden nuisance state or raw state identity.",
            "Source state labels are independently shuffled; the constructor receives only explicit transition and output tables.",
            "All table lookups have unit cost; arbitrary-width identifiers, bit-complexity, memory allocation, and human effort are not modeled.",
            "Source specification correctness and common input validation are outside the additional quotient-construction cost on all sides.",
            "Ordinary direct execution is an admissible baseline only when a crossing interface is not itself required.",
        ],
        "counting_notes": [
            "Construction transition reads are k*N per refinement pass plus k*m for quotient materialization.",
            "Verification reads every source output and every source transition exactly once, then checks one representative per context per presentation.",
            "Joint refinement is polynomial but not claimed optimal; these operation counts describe this implementation only.",
            "The ordinary quotient baseline uses the identical construction and certificate: context naming confers no intrinsic savings.",
            "Direct source execution and quotient execution each require one transition-table lookup per input; no per-step asymptotic time advantage is claimed.",
            "Factorized crossings with materialized q maps use N+2m entries, exceeding N flat crossing entries for exactly two presentations.",
            "After a one-time initialization, a continuously maintained context can avoid q lookups, but only if later arbitrary source-state injection is absent.",
        ],
        "cases": cases,
        "fair_named_baseline": {
            "name": "Synchronized product exploration with a checked closed relation and explicit bidirectional crossings",
            "scope": "A legitimate exact construction algorithm, not the best possible ordinary method; ordinary quotient construction matches the context method.",
            "family": "Shared phase modulo m, nuisance modulo p or q; action 0 advances phase and nuisance by 1 and 3 respectively; action 1 advances only nuisance by 1. The nuisance periods are coprime.",
            "results": product_baseline_experiment(),
        },
        "validation": {
            **exhaustive_small_validation(),
            **mutation_validation(),
            "switching_input_sequences_checked": switching_sequences,
            "switching_sequence_maximum_length": 6,
            "switching_alphabet": ["input_0", "input_1", "switch_presentation"],
            "all_switching_traces_and_ordinary_quotient_traces_agreed": True,
        },
    }
    output = Path(args.output).resolve()
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"results_path": str(output), "case_count": len(cases),
                      "validation": result["validation"],
                      "selected_cases": [{"name": c["name"], "N": c["total_source_states"],
                                          "m": c["consumer_context_states"],
                                          "build_transition_reads": c["construction"]["source_transition_reads"],
                                          "check_transition_reads": c["checking"]["source_transition_reads"]}
                                         for c in cases if c["name"] in
                                         {"product_m4_r64_96", "product_m16_r64_96",
                                          "delayed_trigger_depth32", "unstructured_n128_seed612"}]}, indent=2))


if __name__ == "__main__":
    main()
