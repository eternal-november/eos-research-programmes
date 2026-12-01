#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work/"
done < SOURCES.tsv
cp migration.py adapt_migration.py portable_exercise.sha expected.txt "$work/"
cd "$work"
sh input/build.sh
python3 -B patch_port.py input
python3 -B adapt_migration.py
python3 -B migration.py > actual
cmp expected.txt actual
cat actual
