# I1 durable receipt and revived authority
Read Revived_Authority.tex for the supported family and kernel.
Materialize INPUTS.tsv: each line is local destination, GitHub repository,
commit, repository path, and Git blob. Each retrieved input must match its
pin. Use Python 3, NumPy, SQLite and a C++17 compiler.

    sh replay.sh | cmp EXPECTED.txt -

Revived_Authority.lean was checked with Lean 4.36.0 and Mathlib.
The shared source fixture and gate are from selected pinned simulation code.
No deployed controller, hardware effect, reverse radio, independent mission
or inventory-wide disposition is attested.
