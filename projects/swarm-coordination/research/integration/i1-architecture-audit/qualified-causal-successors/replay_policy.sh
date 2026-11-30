#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp policy_certificate.py policy_sources.py "$cold"
cp round_trip.cpp "$cold/radio"
cd "$cold"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . round_trip.cpp -o round_trip)
OPENBLAS_NUM_THREADS=1 python3 -B policy_sources.py warehouse > actual
(cd brake-bin && python3 -B prepare.py && PYTHONPATH="$cold/brake-bin:$cold" python3 -B "$cold/policy_sources.py" brake) >> actual
diff -u "$here/POLICY_EXPECTED.txt" actual
cat actual
