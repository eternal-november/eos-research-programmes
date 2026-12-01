#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo ref path sha; do
    test "$(git hash-object "$source/$name")" = "$sha"
    install -D "$source/$name" "$work/$name"
done < PORTFOLIO_SOURCES.tsv
cp maze/portfolio.py "$work/maze/"
cd "$work"
sh check_rebind.sh
sh check_select.sh
python3 -B maze/portfolio.py > actual-portfolio.txt
cmp "$here/PORTFOLIO_EXPECTED.txt" actual-portfolio.txt
cat actual-portfolio.txt
