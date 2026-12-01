#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
old=$(cd "${1:?path to pinned warehouse/transport}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
while IFS="$(printf '\t')" read -r path hash; do
 test "$(git hash-object "$old/$path")" = "$hash"
done < "$here/REUSE.tsv"
cp -R "$old" "$tmp/radio"
sh "$tmp/radio/build.sh"
python3 -B "$here/replay.py" "$tmp/radio" > "$tmp/result"
cmp "$here/EXPECTED.jsonl" "$tmp/result"
cat "$tmp/result"
