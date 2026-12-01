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
done < EGRESS_SOURCES.tsv
cp exit_plan.py exit_actor.py run_egress.py prepare_egress.py "$work/"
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
python3 -B contact_overlay.py
python3 -B prepare_egress.py
for n in braid-kr braid-rb tree; do
    CIVIL_LAYOUT=$n python3 -B run_egress.py
done | tee observed.txt
cmp "$here/EGRESS_EXPECTED.txt" observed.txt
