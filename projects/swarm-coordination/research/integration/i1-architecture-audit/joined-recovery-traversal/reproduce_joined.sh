#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < JOIN_SOURCES.tsv
cp joined.py matrix.py prepare.py receive_entry.py "$work/"
cd "$work/held"
sh input/build.sh
(
 cd vda
 python3 -B extract.py
 sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
 "${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
)
python3 -B adapt.py
cd ../foot
python3 -B maze/revise_actor.py
cd ..
python3 -B prepare.py
python3 -B joined.py > short.txt
cmp "$here/EXPECTED.txt" short.txt
cat short.txt
if test "${FULL_MATRIX:-0}" = 1; then
    python3 -B matrix.py > matrix.txt
    cmp "$here/MATRIX_EXPECTED.txt" matrix.txt
    cat matrix.txt
fi
