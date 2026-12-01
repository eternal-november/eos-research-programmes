# Score private cave episodes in all four assemblies

Run `sh reproduce_assessor.sh` in the artifact for the disclosed
calibrations. For an assessor-selected input, run
`sh reproduce_assessor.sh STAGING_ROOT ABSOLUTE_PUBLIC_CARD ABSOLUTE_PRIVATE_TAPE`.
Stage the exact files in `ASSESSOR_SOURCES.tsv`. Requires Linux, Git,
C++17, Python, NumPy and SciPy/HiGHS. See
[Assessment_Scope.tex](Assessment_Scope.tex) before interpreting outcomes.

Keep the event tape and raw output with the assessor until the comparison
scope is frozen and receipt is authorized. Source hash output is for
comparing traces, not hiding the selected event sequence.
