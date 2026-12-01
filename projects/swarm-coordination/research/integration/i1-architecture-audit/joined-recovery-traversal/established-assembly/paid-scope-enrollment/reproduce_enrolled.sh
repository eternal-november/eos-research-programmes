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
done < ENROLLED_SOURCES.tsv
cp permit_schedule.py scope_port.py prepare_enrolled.py enrolled_run.py "$work/"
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
cd ../foot
python3 -B maze/revise_actor.py
cd ..
python3 -B adopt.py
python3 -B prepare.py
python3 -B prepare_enrolled.py
python3 -B enrolled_run.py > actual.txt
cmp "$here/ENROLLED_EXPECTED.txt" actual.txt
cat actual.txt
