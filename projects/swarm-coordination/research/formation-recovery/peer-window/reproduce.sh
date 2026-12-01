#!/bin/sh
set -eu
cd "$(dirname "$0")"
home=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r n repo rev path sha; do
 test "$(git hash-object "$n")" = "$sha"
 cp --parents "$n" "$work/"
done < SOURCES.tsv
cp formation_role.py formation_replay.py "$work/"
cd "$work"
sh build.sh
python3 -B formation_replay.py > actual
cmp "$home/EXPECTED.txt" actual
cat actual
