#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < INPUTS.tsv
python3 -B compare.py
python3 -B replay.py
python3 -B strict.py
