#!/bin/sh
set -eu
work="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B "$work/lifecycle_extract.py" "$tmp"
python3 -B "$work/extend.py" "$tmp/parent_extended.inc"
g++ -std=c++17 -O2 -Wall -Wextra -pedantic -I "$tmp" "$work/lifecycle.cc" -o "$tmp/check"
"$tmp/check"
