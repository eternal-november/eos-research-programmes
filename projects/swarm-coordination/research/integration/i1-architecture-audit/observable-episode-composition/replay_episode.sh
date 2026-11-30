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
cp INPUTS.tsv episode.py serve_image.py check_install.py insert_ports.py "$work"
cd "$work"
export PYTHONPATH="$work"
export OPENBLAS_NUM_THREADS=1
{ (cd warehouse && python3 -B choose_wire.py &&
 (cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . choose_wire.cpp -o choose_wire) &&
 python3 -B ../insert_ports.py warehouse && cp ../check_install.py . && python3 -B check_install.py warehouse)
(cd braking && python3 -B prepare.py && python3 -B ../insert_ports.py brake &&
 cp ../check_install.py . && python3 -B check_install.py brake); } > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
