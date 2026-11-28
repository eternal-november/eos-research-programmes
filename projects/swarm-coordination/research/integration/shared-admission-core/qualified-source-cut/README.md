# One source-cut check for qualified evidence, scope and cumulative failure

    while IFS="$(printf '\t')" read -r f p rev h; do test "$(git hash-object "$f")" = "$h" || exit 1; done < SOURCE.tsv
    python3 -B compare.py | diff -u EXPECTED.txt -

The dependency ledger is not an acceptance report. Input source files
are pinned snapshots, separated from the common checker and new adapter.
