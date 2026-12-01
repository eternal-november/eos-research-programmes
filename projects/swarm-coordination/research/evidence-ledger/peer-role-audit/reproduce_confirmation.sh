#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
 test "$(git hash-object "$name")" = "$sha"
 cp --parents "$name" "$work/"
done < SOURCES.tsv
while IFS="$(printf '\t')" read -r name repo commit path sha; do
 test "$(git hash-object "$name")" = "$sha"
 cp --parents "$name" "$work/"
done < PARENTS.tsv
cp receiver.py integrate.py confirmation.py EXPECTED.txt "$work/"
cd "$work"
sh input/build.sh
(
 cd vda
 python3 -B extract.py
 sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
 "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
python3 -B integrate.py
python3 -B confirmation.py > actual
cmp EXPECTED.txt actual
cat actual
