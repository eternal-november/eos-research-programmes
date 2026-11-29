# Qualified historical export across two effect owners

For each fixture named in INPUTS.tsv fetch the exact sources into
separate directories. The warehouse fixture includes a second
INPUTS.tsv supplied by the pinned original; materialize its dependencies.
The brake fixture likewise has a pinned native manifest. The added
warehouse_scope.py is an exact copy of the earlier scoped warehouse
adapter from the pin identified in the manifest.

    sh replay.sh /path/to/warehouse /path/to/brake | cmp EXPECTED.txt -

Python 3.11+, NumPy, SQLite and Git suffice for the portable reporting
replay; the pinned legacy brake replay is independently runnable using
the original #973 instructions. Check Qualified_Export.lean with Lean
4.36 and Mathlib. No stock authenticated channel or hardware claimed.
