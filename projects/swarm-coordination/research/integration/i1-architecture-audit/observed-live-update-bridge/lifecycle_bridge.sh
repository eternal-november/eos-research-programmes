#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
base="$1"
python3 -B "$base/lifecycle_extract.py" "$tmp"
python3 -B "$base/extend.py" "$tmp/parent_extended.inc"
sed '/^using PoseRow=/,$d' "$base/lifecycle.cc" > "$tmp/life_prefix.inc"
g++ -std=c++17 -O2 -Wall -Wextra -pedantic -I "$tmp" "$here/native_lifetime.cc" -o "$tmp/check"
"$tmp/check" > "$tmp/leaves"
python3 -B "$here/lifetime_adapter.py" "$tmp/leaves"
