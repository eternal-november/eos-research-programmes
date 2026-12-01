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
done < CARD_SOURCES.tsv
cp map_support.py run_maps.py assess_episode.py nominal.py nominal_actor.py "$work/"
cd "$work/held"
sh input/build.sh
(
 cd vda
 python3 -B extract.py
 sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
 "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
cd ..
python3 -B prepare.py
python3 -B prepare_layout.py
export CIVIL_MAP_SUPPORT_CARD="$here/known-alt.json"
python3 -B assess_episode.py > observed.jsonl
cmp "$here/CONTROL_EXPECTED.jsonl" observed.jsonl
cat observed.jsonl
