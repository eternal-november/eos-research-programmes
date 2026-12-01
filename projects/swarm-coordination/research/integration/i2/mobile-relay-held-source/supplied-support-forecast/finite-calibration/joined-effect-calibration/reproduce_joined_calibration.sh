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
done < JOINED_CALIBRATION_PINS.tsv
cp prepare_joint_calibration.py "$tmp/"
cp maze/joined_calibration.py "$tmp/maze/"
cd "$tmp"
sh build.sh
python3 -B prepare_joint_calibration.py
PYTHONPATH="$tmp/maze:$tmp" python3 -B maze/joined_calibration.py > output.txt
cmp "$here/JOINED_CALIBRATION_EXPECTED.txt" output.txt
cat output.txt
