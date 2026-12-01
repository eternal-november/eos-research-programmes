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
done < RELAY_SOURCES.tsv
cp live_relay.py live_relay_actor.py live_custody_actor.py "$work/"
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
export CIVIL_MAP_SUPPORT_CARD="$work/known-alt.json"
export CIVIL_RELAY_CARD="$here/relay-positions.json"
python3 -B live_relay.py > observed.jsonl
cmp "$here/RELAY_EXPECTED.jsonl" observed.jsonl
cat observed.jsonl
export CIVIL_RELAY_CARD="$here/relay-positions-alternate.json"
python3 -B live_relay.py "$here/exposed-early-events.json" > alt.json
cmp "$here/RELAY_ALT_EXPECTED.json" alt.json
cat alt.json
