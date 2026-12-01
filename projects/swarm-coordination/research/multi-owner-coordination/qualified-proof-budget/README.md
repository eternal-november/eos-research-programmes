# Budgeting qualified alternatives for a later report

[Exact condition and scope](Proof_Reserve.tex).
A second valid closure can leave a previously owed report without receive
capacity. The pinned sender threshold controls TX and RX together.
Restore PINS.tsv inputs and run:

    sh build.sh
    python3 -B proof_budget.py | cmp proof_expected.txt -

This executes actual broker accounting and authored receipt qualification.
It does not assume a pre-charge deduplication feature, a field availability
law, or an independently selected mission.
