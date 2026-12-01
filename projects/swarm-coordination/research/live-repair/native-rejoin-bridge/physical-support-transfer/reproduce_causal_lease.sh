#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < CAUSAL_LEASE_PINS.tsv
cp maze/formation_causal_lease.py "$work/maze/"
cd "$work"
sh build.sh
python3 -B maze/formation_causal_lease.py > observed.txt
cmp "$here/CAUSAL_LEASE_EXPECTED.txt" observed.txt
cat observed.txt
