Run sh replay.sh in the complete Space archive using Python 3, NumPy,
and a C++17 compiler. For repository reconstruction, materialize
each first-column relative path from the pinned revision in INPUTS.tsv.
The replay checks every raw Git object ID, builds offline in a temporary
directory, and leaves the inputs unmodified.
