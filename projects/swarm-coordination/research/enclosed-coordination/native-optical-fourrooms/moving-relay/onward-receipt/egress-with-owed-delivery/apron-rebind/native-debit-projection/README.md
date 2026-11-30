# Native radio debit witness for the I2 evaluator adapter

A small, source-pin-checked wrapper exports real outgoing and incoming
charges separately from callbacks. See Native_Debit_Projection.tex for a
matched obstruction to recovering charge by counter subtraction. The pinned
SubT accounting uses a rolling interval, including the equality boundary.

Run sh reproduce.sh with Python 3, NumPy, Git and a C++17 compiler. PINS.tsv
identifies every required upstream file and exact blob. EXPECTED.txt
contains the dedicated debit law controls. EXPECTED_MISSION.txt and live.py
are the unchanged #1209 development mission expectations and driver;
the wire adapter adds evaluator-only charge checks and does not change
controller observations or the authored grants and tracks. These checks
qualify the resource accounting plane, not geometry admission, full
independent scoring, or I2 acceptance.
