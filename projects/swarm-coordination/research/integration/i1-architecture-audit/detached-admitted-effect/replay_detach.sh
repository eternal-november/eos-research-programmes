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
cp detach_setup.py detach_cases.py "$work"
cp "$work"/old_event.cc "$work/radio/"
cp "$work"/rejoin.cpp "$work"/prepare_rejoin.py "$work"/owner_end.cc "$work/radio/"
cd "$work"
python3 -B adapt_cascade.py authority
python3 -B extend_tail.py
python3 -B conditional_setup.py authority
python3 -B release_setup.py source
python3 -B detach_setup.py
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B ../adapt_cascade.py radio &&
 python3 -B ../conditional_setup.py radio &&
 python3 -B ../release_setup.py radio &&
 g++ -std=c++17 -O2 -Wno-return-type -I . release.cpp -o release)
OPENBLAS_NUM_THREADS=1 python3 -B exercise_detach.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
