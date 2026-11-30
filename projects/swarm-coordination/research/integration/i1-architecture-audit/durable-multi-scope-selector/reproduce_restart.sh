#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < STAGED.tsv
cp durable_runtime.py snapshot_runtime.py scope_change.py smoke_durable.py native_restart_both.py "$work/"
cd "$work"
export PYTHONPATH="$work"
export OPENBLAS_NUM_THREADS=1
python3 -B smoke_durable.py > smoke
diff -u "$here/SMOKE.txt" smoke
cat smoke
cp check_install.py braking/
cp yard/rejoin.cpp yard/prepare_rejoin.py yard/owner_end.cc yard/old_event.cc yard/radio/
(cd yard && python3 -B adapt_cascade.py authority && python3 -B extend_tail.py &&
 cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B ../adapt_cascade.py radio &&
 g++ -std=c++17 -O2 -Wno-return-type -I . cascade.cpp -o cascade)
(cd braking && python3 -B prepare.py && python3 -B ../insert_ports.py brake)
python3 -B ports.py
python3 -B compare_joint.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
python3 -B native_restart_both.py > restarted
diff -u "$here/RESTART_EXPECTED.txt" restarted
cat restarted
python3 -B scope_change.py > changed
diff -u "$here/SCOPE_EXPECTED.txt" changed
cat changed
