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
done < RESERVE_PINS.tsv
cp maze/forecast_reserve.py "$tmp/maze/"
cd "$tmp"
sh build.sh
python3 -B prepare_joint_calibration.py
python3 -B prepare_private.py
PYTHONPATH="$tmp/maze:$tmp" python3 -B maze/forecast_reserve.py > actual.txt
cmp "$here/RESERVE_EXPECTED.txt" actual.txt
cat actual.txt
