#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo rev path sha; do
    test "$(git hash-object "$source/$name")" = "$sha"
    install -D "$source/$name" "$work/$name"
done < AUDIT_SOURCES.tsv
cp maze/audit.py maze/tap.py "$work/maze/"
cd "$work"
sh build.sh
python3 -B maze/revise_actor.py
python3 -B maze/tap.py
python3 -B maze/audit.py > actual-audit.txt
cmp "$here/AUDIT_EXPECTED.txt" actual-audit.txt
cat actual-audit.txt
