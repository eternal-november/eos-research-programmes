#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < INPUTS.tsv
cp INPUTS.tsv "$work"
cp test_restart.py sent_worker.py install_restart.py "$work/braking"
cp named_api.py "$work/braking/inputs/"
cd "$work/braking"
export PYTHONPATH="$work"
python3 -B prepare.py
python3 -B ../insert_ports.py brake
python3 -B install_restart.py
python3 -B test_restart.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
