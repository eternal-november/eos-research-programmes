#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit original sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < SOURCE.tsv
cp adapt_candidate.py adapt_typed.py native_typed.py late_debit.py scope_probe.py typed_local.py "$work"
cd "$work"
export PYTHONPATH="$work:$work/yard"
export OPENBLAS_NUM_THREADS=1
cp check_install.py braking/
cp yard/rejoin.cpp yard/prepare_rejoin.py yard/owner_end.cc yard/old_event.cc yard/radio/
(cd yard && python3 -B adapt_cascade.py authority && python3 -B extend_tail.py &&
 cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B ../adapt_cascade.py radio)
(cd braking && python3 -B prepare.py && python3 -B ../insert_ports.py brake)
python3 -B ports.py
python3 -B adapt_typed.py
(cd yard/radio && g++ -std=c++17 -O2 -Wno-return-type -I . local_hold.cpp -o local_hold)
python3 -B late_debit.py > late
diff -u "$here/EXPECTED_LATE.txt" late
cat late
python3 -B native_typed.py "$work" > actual
diff -u "$here/EXPECTED_LOCAL.txt" actual
cat actual
