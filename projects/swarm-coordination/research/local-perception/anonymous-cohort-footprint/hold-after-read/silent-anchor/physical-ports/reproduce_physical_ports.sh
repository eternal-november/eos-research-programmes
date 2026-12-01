#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref p h; do
   test "$(git hash-object "$source/$n")" = "$h"
   install -D "$source/$n" "$tmp/$n"
done < PHYSICAL_PINS.tsv
cp physical_ports.py "$tmp/"
cd "$tmp"
cp broker-pins.tsv PINS.tsv
sh build.sh
PYTHONPATH="$tmp/plant:$tmp" python3 -B physical_ports.py > output.txt
cmp "$here/PHYSICAL_EXPECTED.txt" output.txt
cat output.txt
