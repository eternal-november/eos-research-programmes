#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
if test "$#" -gt 1; then
    test "$#" -eq 4
    public=$(realpath "$2")
    model=$(realpath "$3")
    private=$(realpath "$4")
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < TYPED_SOURCES.tsv
cp public_card.py typed_scope.py typed_actor.py prepare_typed.py cards.py run_typed.py check_rejected.py "$work/"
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
python3 -B prepare_typed.py
if test "$#" -gt 1; then
    CIVIL_LAYOUT=assessor CIVIL_CARD="$public" CIVIL_MODEL="$model" python3 -B run_typed.py --case "$private"
else
    for key in kr rb tree kr-west; do
        p="$work/$key.json"
        model=$(python3 -Bc 'from cards import write; import sys; print(write(*sys.argv[1:]))' "$p" "$key")
        echo "$key"
        CIVIL_LAYOUT=assessor CIVIL_CARD="$p" CIVIL_MODEL="$model" python3 -B run_typed.py
    done > observed.txt
    python3 -B check_rejected.py >> observed.txt
    cmp "$here/TYPED_EXPECTED.txt" observed.txt
    cat observed.txt
fi
