#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here/brake"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < INPUTS.tsv
cp INPUTS.tsv "$work"
cp test_restart.py sent_worker.py install_restart.py "$work/braking"
cp named_api.py "$work/braking/inputs/"
cp "$here/session.py" "$here/brake_hooks.py" "$here/brake_overlay.py" "$work/braking/"
cd "$work/braking"
export PYTHONPATH="$work"
python3 -B prepare.py
python3 -B ../insert_ports.py brake
python3 -B install_restart.py
python3 -B brake_overlay.py
python3 -B test_joined_restart.py > actual
diff -u "$here/brake/EXPECTED.txt" actual
cat actual
