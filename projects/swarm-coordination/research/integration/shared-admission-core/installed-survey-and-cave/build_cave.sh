#!/bin/sh
set -eu
stage=$(cd "${1:?staged cave assessor source}" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
cd "$stage"
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$n")" = "$sha"
    install -D "$n" "$work/$n"
done < ASSESSOR_SOURCES.tsv
test "$(git hash-object evaluate_four.py)" = "$(cat "$(dirname "$0")/ASSESSOR.sha")"
cp evaluate_four.py "$work/"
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
cd "$work"
python3 -B adopt.py
python3 -B prepare.py
python3 -B prepare_layout.py
