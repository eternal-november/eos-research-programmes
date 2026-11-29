#!/bin/sh
set -eu
cd "$(dirname "$0")"
src="$(realpath "$1")"
rhcr="$(realpath "$2")"
t="$(mktemp -d)"
trap 'rm -rf "$t"; rm -f transport' EXIT
test "$(git hash-object "$src/isolated.py")" = 610a81b316a9b3538106387467c4e2f4437b28f4
test "$(git hash-object "$src/upstream_replay.cpp")" = 8fcff1aa0e7052c2c0038644e5c206f1dab3841b
test "$(git hash-object "$src/extract_radio.py")" = '3763e755ff46b57e79d760a0f400f978fcff910e'
cp "$src/extract_radio.py" "$src/upstream_replay.cpp" "$t"
for i in 0 1 2 3 4 5; do cp "$src/src$i" "$t"; done
(cd "$t"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$t" transport.cpp -o transport
python3 -B replay.py "$src" > "$t/occurrence"
cmp PY_EXPECTED.txt "$t/occurrence"
sed -n 's/^native input //p' "$t/occurrence" | python3 -B run.py "$rhcr" > "$t/reservation"
cmp CPP_EXPECTED.txt "$t/reservation"
{ python3 -B joined.py "$src"; python3 -B replacement.py "$src"; python3 -B inflight.py "$src"; } | tee "$t/summary"
cmp EXPECTED.txt "$t/summary"
