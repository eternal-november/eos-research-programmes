#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
P="$(CDPATH= cd -- "$1" && pwd)"
U="$(CDPATH= cd -- "$2" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f repo revision path blob; do
  test "$(git hash-object "$P/$f")" = "$blob"
done < "$H/PARENT_INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo ver path hash; do
  test "$(git hash-object "$U/$f")" = "$hash"
  cp "$U/$f" "$D/$f"
done < "$P/INPUTS.tsv"
cd "$D"
python3 -B extract_radio.py
python3 -B extract_visible.py
python3 -B "$P/project_graph.py"
python3 -B "$H/derive.py" "$P/witness.cpp" > continuation.cpp
g++ -O2 -std=c++17 -Wno-return-type -I "$D" -I "$P" continuation.cpp -o native
./native
