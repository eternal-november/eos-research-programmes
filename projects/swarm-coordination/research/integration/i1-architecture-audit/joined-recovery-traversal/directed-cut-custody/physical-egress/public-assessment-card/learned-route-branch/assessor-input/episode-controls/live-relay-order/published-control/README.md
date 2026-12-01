# Compare published motion and report flow at the same local decision cuts

[Interface, comparison and residuals](Live_Comparison.tex). Stage the 105
Git-pinned files in `COPS_SOURCES.tsv` and run
`sh reproduce_cops_live.sh <staging-directory>`. The cold archive includes the
staged inputs. Requires Python 3.10+, NumPy, SciPy with HiGHS, Git and C++17.
COPS is used through unchanged upstream model rows and decoder with the
previously verified HiGHS adapter, not represented by the direct BFS.
