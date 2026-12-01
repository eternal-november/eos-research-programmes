#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
source=$(cd "${1:?pass the #1369 joined runtime source directory}" && pwd)
work="$here/runtime"
mkdir -p "$work"
old="$here/../swarm-i1-isolated-transfer"
cd "$old"
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$n")" = "$sha"
done < COMPARED.tsv
test "$(git hash-object "$source/JOIN_SOURCES.tsv")" = "$(cat JOIN_MANIFEST.sha)"
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < "$source/JOIN_SOURCES.tsv"
while IFS="$(printf '\t')" read -r n sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    cp "$source/$n" "$work/$n"
done < JOIN_ROOT.tsv
(cd "$work/held" && sh input/build.sh &&
 cd vda &&
 python3 -B extract.py &&
 sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc &&
 "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension)
(cd "$work/held" && python3 -B adapt.py)
(cd "$work/foot" && python3 -B maze/revise_actor.py)
(cd "$work" && python3 -B prepare.py)
python3 -B prepare_isolated.py "$work"
