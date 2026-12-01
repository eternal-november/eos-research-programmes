# Recompute only the live routing certificate; keep the unpaid receipt

Use the Git pins in `CARRIED_SOURCES.tsv` and run
`sh reproduce_carry.sh <staging-root>`. The closed archive takes no argument.
Requires Git, Python 3.10+ with SQLite, and a C++17 toolchain. The script
also reruns the original indexed-writer suite before the recurrence.
See [the recurrence envelope and cost bill](Carried_Recurrence.tex).
