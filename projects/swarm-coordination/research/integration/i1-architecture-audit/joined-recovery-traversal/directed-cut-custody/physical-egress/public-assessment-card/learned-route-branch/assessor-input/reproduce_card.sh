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
cp map_support.py run_maps.py evaluate_card.py "$work/"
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
for events in known-alt-events erased-events; do
    python3 -B evaluate_card.py "$here/$events.json" > observed.txt
    cmp "$here/CARD_EXPECTED.txt" observed.txt
    cat observed.txt
done
export CIVIL_MAP_SUPPORT_CARD="$here/declined-oracle.json"
if python3 -B evaluate_card.py "$here/known-alt-events.json" > rejected.txt 2> rejected-error.txt; then
    exit 1
fi
test ! -s rejected.txt
grep -q 'ValueError: unexpected public map support' rejected-error.txt
printf '%s\n' 'public oracle field rejected'
