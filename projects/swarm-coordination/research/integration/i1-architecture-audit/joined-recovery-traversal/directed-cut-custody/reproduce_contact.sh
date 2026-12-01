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
done < BYPASS_SOURCES.tsv
cp shape_policy.py detour_actor.py run_bypass.py contact_roles.py contact_overlay.py prepare_layout.py run_contact.py "$work/"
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
for name in braid-kr braid-rb tree; do
    CIVIL_LAYOUT=$name python3 -B run_contact.py
done | tee observed.txt
cmp "$here/CONTACT_EXPECTED.txt" observed.txt
