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
cp INPUTS.tsv residual.py bind_guard.py prepare_brake.py brake_guard_test.py "$work"
cd "$work"
cp check_install.py brake_guard_test.py braking/
cp yard/rejoin.cpp yard/prepare_rejoin.py yard/owner_end.cc yard/old_event.cc yard/radio/
export PYTHONPATH="$work"
export OPENBLAS_NUM_THREADS=1
(cd yard && python3 -B adapt_cascade.py authority && python3 -B extend_tail.py &&
 python3 -B conditional_setup.py authority && python3 -B release_setup.py source && python3 -B detach_setup.py &&
 python3 -B ../bind_guard.py &&
 cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B ../adapt_cascade.py radio &&
 python3 -B ../conditional_setup.py radio && python3 -B ../release_setup.py radio &&
 g++ -std=c++17 -O2 -Wno-return-type -I . release.cpp -o release)
(cd yard && python3 -B guarded_yard.py) > actual
(cd braking && python3 -B prepare.py && python3 -B ../insert_ports.py brake &&
 python3 -B ../prepare_brake.py && python3 -B brake_guard_test.py) >> actual
diff -u "$here/EXPECTED.txt" actual
cat actual
