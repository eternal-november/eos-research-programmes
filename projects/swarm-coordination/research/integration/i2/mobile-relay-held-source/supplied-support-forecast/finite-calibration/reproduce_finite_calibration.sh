#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path hash; do
    test "$(git hash-object "$source/$n")" = "$hash"
    install -D "$source/$n" "$tmp/$n"
done < FINITE_CALIBRATION_PINS.tsv
cp maze/finite_gate_calibration.py maze/finite_gate_native.py "$tmp/maze/"
cd "$tmp"
sh build.sh
PYTHONPATH="$tmp/maze:$tmp" python3 -B maze/finite_gate_calibration.py > output.txt
PYTHONPATH="$tmp/maze:$tmp" python3 -B maze/finite_gate_native.py >> output.txt
cmp "$here/FINITE_CALIBRATION_EXPECTED.txt" output.txt
cat output.txt
