#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name rep rev path sha; do
 test "$(git hash-object "$source/$name")" = "$sha"
 install -D "$source/$name" "$work/$name"
done < SOURCES.tsv
cp maze/mixture_forecast.py "$work/maze/"
cd "$work"
sh reproduce_gate_charged_forecast.sh >/dev/null
python3 -B maze/mixture_forecast.py > actual.txt
cmp "$here/EXPECTED.txt" actual.txt
cat actual.txt
