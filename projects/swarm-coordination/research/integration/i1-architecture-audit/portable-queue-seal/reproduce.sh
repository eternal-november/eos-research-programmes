#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work/"
done < SOURCES.tsv
cp exercise.py plan.py patch_port.py old_writer.sha expected.txt "$work/"
cd "$work"
sh input/build.sh
python3 -B patch_port.py input
python3 -B exercise.py > actual
cmp expected.txt actual
cat actual
