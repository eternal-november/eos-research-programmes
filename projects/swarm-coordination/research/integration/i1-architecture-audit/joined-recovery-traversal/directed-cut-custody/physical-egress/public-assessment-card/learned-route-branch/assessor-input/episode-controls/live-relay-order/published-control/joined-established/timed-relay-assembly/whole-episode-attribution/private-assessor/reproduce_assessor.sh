#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < ASSESSOR_SOURCES.tsv
cp "$here/evaluate_four.py" "$here/score_regression.py" "$work/"
cd "$work/held"
sh input/build.sh
(
 cd vda
 python3 -B extract.py
 sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
 "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
python3 -B extract.py
python3 -B top.py
"${CXX:-g++}" -std=c++17 -Wall -Wextra native_rifl.cpp -o native_rifl
cd ..
python3 -B adopt.py
python3 -B prepare.py
python3 -B prepare_layout.py
export OPENBLAS_NUM_THREADS=1
if [ "$#" -eq 3 ]; then
    python3 -B evaluate_four.py "$2" "$3"
elif [ "$#" -le 1 ]; then
    python3 -B score_regression.py
    (
      for c in tight slack nominal-event; do
        python3 -B evaluate_four.py "$here/public-known.json" "$here/$c.json"
      done
      python3 -B evaluate_four.py "$here/public-changed.json" "$here/changed-geometry.json"
    ) > observed.jsonl
    cmp "$here/EXPECTED.jsonl" observed.jsonl
    ec=0
    python3 -B evaluate_four.py "$here/public-known.json" "$here/malformed.json" > invalid.jsonl || ec=$?
    test "$ec" -eq 2
    test "$(cat invalid.jsonl)" = '{"status": "invalid-input"}'
    python3 - <<'PY'
import json
q=list(map(json.loads,open("observed.jsonl")))
assert len(q)==4 and all(r["matched_native_trace"] for r in q)
rows=[[v['score'] for v in r['arms'].values()] for r in q]
assert all(v["settlement"]=="209/8" and v["report_status"]=="settled" for v in rows[0]+rows[1])
assert all(v["egress_status"]=="owed" and not v["full"] for v in rows[0])
assert all(v["egress_status"]=="verified" and v["full"] for v in rows[1])
assert all(not v["rifl_index_recovered"] and v["full"] for v in rows[2])
assert all(v["full"] for v in rows[3])
print("Four measured arms per calibration, including settled report with egress still owed")
PY
else
    echo 'Usage: reproduce_assessor.sh [staging-root [absolute-public-card absolute-private-events]]' >&2
    exit 2
fi
