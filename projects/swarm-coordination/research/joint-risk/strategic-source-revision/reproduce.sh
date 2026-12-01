#!/bin/sh
set -eu
src=$(cd "${1:?pass a staged joined source directory}" && pwd)
cd "$(dirname "$0")"
sh ../swarm-reactive-scope/build.sh "$src"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B episode.py ../swarm-reactive-scope/runtime > "$w/base"
cmp EXPECTED.jsonl "$w/base"
python3 -B compare_law.py "$w/base" > "$w/law"
cmp LAW_EXPECTED.txt "$w/law"
python3 -B revision.py ../swarm-reactive-scope/runtime > "$w/revision"
cmp REVISION_EXPECTED.jsonl "$w/revision"
python3 -B revision_grade.py "$w/revision" > "$w/grade"
cmp REVISION_GRADE_EXPECTED.txt "$w/grade"
printf '%s\n' '82 paired native cases and the corresponding fixed-law scores reproduced'
