#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
R="$(CDPATH= cd -- "$1" && pwd)"
A="$(CDPATH= cd -- "$2" && pwd)"
S="$(CDPATH= cd -- "$3" && pwd)"
F="$(CDPATH= cd -- "$4" && pwd)"
O="$(CDPATH= cd -- "$5" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$R/$f")" = "$hash"
 cp "$R/$f" "$D/$f"
done < "$H/RADIO_INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$A/$f")" = "$hash"
done < "$H/ACTUATOR_INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$S/$f")" = "$hash"
done < "$H/ADMIN_INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$F/$f")" = "$hash"
done < "$H/FENCE_INPUTS.tsv"
python3 -B "$H/instrument.py" "$O" "$D"
cp "$H/monitor.py" "$D/monitor.py"
cd "$D"
python3 -B extract_radio.py
python3 -B extract_visible.py
g++ -O2 -std=c++17 -Wno-return-type -I "$D" "$D/wire.cpp" -o native
python3 -B "$D/run.py" "$A" "$D/native" "$S" "$F"
