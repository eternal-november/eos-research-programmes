#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work/"
done < SOURCES_RIFL.tsv
cp extract.py top.py native_rifl.cpp comparator.py connect.py comparison.sha lifetime.py rifl_expected.txt lifetime_expected.txt "$work/"
cd "$work"
sh input/build.sh
(
  cd vda
  python3 -B extract.py
  sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
  g++ -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
python3 -B extract.py
python3 -B top.py
g++ -std=c++17 -Wall -Wextra native_rifl.cpp -o native_rifl
python3 -B connect.py
python3 -B joined.py > paired.txt
cmp rifl_expected.txt paired.txt
cat paired.txt
python3 -B lifetime.py > consumers.txt
cmp lifetime_expected.txt consumers.txt
cat consumers.txt
