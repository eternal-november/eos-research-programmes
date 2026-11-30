Run `python3 -B check_matrix.py [output.tsv]` from the complete archive.
The checker reads the original pinned inventory sources and independently
runs the three pinned replay packages from fresh temporary directories.
It requires Python 3, NumPy, SQLite, Git and C++17. It can verify and
produce the optional joined TSV without network access. The disposition
overlay is scoped, with explicit residuals; it changes no controller
and claims no inventory-wide or independent I1 pass.
