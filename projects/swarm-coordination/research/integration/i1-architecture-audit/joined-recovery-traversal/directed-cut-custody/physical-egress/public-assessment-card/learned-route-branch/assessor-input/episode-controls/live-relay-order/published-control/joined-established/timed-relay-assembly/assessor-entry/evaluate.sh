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
done < ASSESSMENT_SOURCES.tsv
cp "$here/assess_frozen.py" "$work/"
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
    python3 -B assess_frozen.py "$2" "$3"
elif [ "$#" -le 1 ]; then
    for g in public-known public-alternate public-changed; do
        for t in calibration-live calibration-boundary; do
            python3 -B assess_frozen.py "$here/$g.json" "$here/$t.json"
        done
    done > calibration.jsonl
    cmp "$here/EXPECTED.jsonl" calibration.jsonl
    python3 - <<'PY'
import json
rows=list(map(json.loads,open("calibration.jsonl")))
assert len(rows)==6 and all(r["matched_native_trace"] for r in rows)
assert [r["candidate"]["service_floor"] for r in rows]==[True,False]*3
assert rows[0]["candidate"]["selection"] != rows[2]["candidate"]["selection"]
assert rows[0]["candidate"]["egress_moves"] != rows[4]["candidate"]["egress_moves"]
print("Six matched native calibration pairs; three complete, three boundary; changed placement alters actual route timing.")
PY
else
    printf '%s\n' 'Usage: evaluate.sh [staging-root [absolute-public-card absolute-private-events]]' >&2
    exit 2
fi
