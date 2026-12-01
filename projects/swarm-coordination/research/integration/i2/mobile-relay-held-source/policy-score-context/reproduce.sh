#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
input=${1:-$root}
input=$(cd "$input" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
 test "$(git hash-object "$input/$name")" = "$sha"
 install -D "$input/$name" "$work/$name"
done < SOURCES_SCORE.tsv
cp maze/prepare_policy_score.py maze/policy_score_context.py "$work/maze/"
cd "$work"
sh reproduce_gate_charged_forecast.sh >/dev/null
python3 -B "$root/exact_score.py" > exact.txt
cmp "$root/EXACT_EXPECTED.txt" exact.txt
python3 -B maze/prepare_policy_score.py
python3 -B maze/policy_score_context.py > native.txt
cmp "$root/NATIVE_EXPECTED.txt" native.txt
cat exact.txt native.txt
