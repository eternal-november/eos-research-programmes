#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < COMPARATORS.tsv
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  install -D "$name" "$work/$name"
done < SOURCES.tsv
cp adapt.py plant.sha image.py machine.py check.py refine.py score_service.py typed-expected.txt envelope.py "$work/"
cd "$work"
sh input/build.sh
(
  cd vda
  python3 -B extract.py
  sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
  "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
python3 -B refine.py
python3 -B score_service.py > actual
cmp typed-expected.txt actual
cat actual
