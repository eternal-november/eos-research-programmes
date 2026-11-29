#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
R="$(CDPATH= cd -- "$1" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$R/$f")" = "$hash"
 cp "$R/$f" "$D/$f"
done < "$H/RADIO_INPUTS.tsv"
cd "$D"
python3 -B extract_radio.py
python3 -B extract_visible.py
g++ -O2 -std=c++17 -Wno-return-type -I "$D" "$H/wire.cpp" -o native
python3 -B "$H/audit.py" --fixture > fixture.tsv
./native < fixture.tsv > radio.tsv
python3 -B "$H/audit.py" radio.tsv
