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
done < TRIPLE_SOURCES.tsv
cp compare_triple.py relay_slot_solver.py "$work/"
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
export CIVIL_MAP_SUPPORT_CARD="$work/known-alt.json" CIVIL_RELAY_CARD="$work/relay-positions.json"
python3 -B compare_triple.py > observed.jsonl
cmp "$here/TRIPLE_EXPECTED.jsonl" observed.jsonl
tail -1 observed.jsonl
