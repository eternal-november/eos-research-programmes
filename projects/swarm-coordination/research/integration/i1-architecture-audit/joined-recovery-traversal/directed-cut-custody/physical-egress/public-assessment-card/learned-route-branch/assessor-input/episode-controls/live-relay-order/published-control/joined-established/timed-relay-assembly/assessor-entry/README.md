# Run the existing cave compound control on assessor-selected inputs

Run `sh evaluate.sh` in the source archive for the disclosed calibrations.
To run a private event file, use
`sh evaluate.sh STAGING_ROOT ABSOLUTE_PUBLIC_CARD ABSOLUTE_PRIVATE_EVENTS`.
The staged files are addressed by the Git hashes in `ASSESSMENT_SOURCES.tsv`.
C++17, Git, Python, NumPy and SciPy/HiGHS are required.

The runner separates public mission geometry from the assessor's private event
tape and reports both arms even if they diverge. Keep the private event file
outside the staging tree. Only send results or case IDs back before both
implementations and scoring are pinned. No external choice has been run here.

See [Assessment_Scope.tex](Assessment_Scope.tex) for the positive and adverse
calibration, the source model boundary and what the package cannot certify.
