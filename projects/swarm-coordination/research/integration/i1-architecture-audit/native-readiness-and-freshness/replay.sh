#!/bin/sh
set -eu
base="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B "$base/extract.py" "$tmp"
g++ -std=c++17 -O2 -Wall -Wextra -pedantic -I "$tmp" "$base/verify.cc" -o "$tmp/check"
"$tmp/check"
