#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
P="$(CDPATH= cd -- "$1" && pwd)"
U="$(CDPATH= cd -- "$2" && pwd)"
V="$(CDPATH= cd -- "$3" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f blob; do
  test "$(git hash-object "$V/$f")" = "$blob"
done < "$H/PREDECESSOR.tsv"
while IFS="$(printf '\t')" read -r f repo revision path blob; do
  test "$(git hash-object "$P/$f")" = "$blob"
done < "$V/PARENT_INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo ver path hash; do
  test "$(git hash-object "$U/$f")" = "$hash"
  cp "$U/$f" "$D/$f"
done < "$P/INPUTS.tsv"
cd "$D"
python3 -B extract_radio.py
python3 -B extract_visible.py
python3 -B "$P/project_graph.py"
python3 -B "$V/derive.py" "$P/witness.cpp" > old.cpp
python3 -B "$H/extend.py" old.cpp > continuation.cpp
g++ -O2 -std=c++17 -Wno-return-type -I "$D" -I "$P" continuation.cpp -o native
./native
