#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
source=$(cd "${1:?pass the #1369 joined runtime source directory}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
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
python3 -B admission_ablation.py "$work"
python3 -B run.py "$work" > "$work/observed.jsonl"
cmp JOINED_EXPECTED.jsonl "$work/observed.jsonl"
printf '%s\n' "paired isolated survey and positioned receipt reproduced"
