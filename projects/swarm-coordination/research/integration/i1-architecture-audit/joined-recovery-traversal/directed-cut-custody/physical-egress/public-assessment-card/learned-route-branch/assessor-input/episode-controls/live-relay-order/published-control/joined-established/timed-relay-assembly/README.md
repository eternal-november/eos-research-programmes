# Actual three-mechanism comparison on the same civil recovery run

Stage the Git blobs in `TRIPLE_SOURCES.tsv` and run
`sh reproduce_triple.sh <staging-directory>`. The closed archive supplies
the exact dependencies, including original baseline licenses. The script
verifies them before building native sources and replaying both arms.
Python with NumPy and SciPy, Git, SQLite, and C++17 are required.
See [Joined_Three_Mechanisms.tex](Joined_Three_Mechanisms.tex) for what is
actually matched and what the result leaves open.
