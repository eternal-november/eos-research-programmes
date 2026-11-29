#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
U="$(CDPATH= cd -- "$1" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f repo ver path hash; do
  test "$(git hash-object "$U/$f")" = "$hash"
  cp "$U/$f" "$D/$f"
done < "$H/INPUTS.tsv"
cd "$D"
python3 -B extract_radio.py
python3 -B extract_visible.py
python3 -B "$H/project_graph.py"
g++ -O2 -std=c++17 -Wno-return-type -I "$D" -I "$H" "$H/occupied.cpp" -o native
./native > source.tsv
cat source.tsv
python3 -B "$H/audit.py" source.tsv
