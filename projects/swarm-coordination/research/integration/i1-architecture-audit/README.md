# I1 inventory-to-architecture audit

The contract is v0.3.1 (#367). This is an audited development route, not
an architecture freeze or acceptance. The scoped studies for 110 labels
are leads; the original statuses remain open. The route table is authored;
the seam table names the producer, consumer, and next kind of verification.
Neither imputes causes or settles applicability from labels.

Obtain the five pinned inputs at the exact revision and path in INPUTS.tsv.
Then run, from the packet directory:

    python3 -B audit.py inputs /tmp/swarm-census.tsv | cmp EXPECTED.txt -
    cmp census.tsv /tmp/swarm-census.tsv
    python3 -B readiness.py inputs | cmp CORE_EXPECTED.txt -

The six deliberate mutations test inventory and crosswalk integrity and
guard against promotion through this routing-only interface.
The readiness replay loads the exact common interpreter and tests both
controls and a positive joint remedy. These are authored scope probes.
They do not count as native faults or independent requirements evidence.
