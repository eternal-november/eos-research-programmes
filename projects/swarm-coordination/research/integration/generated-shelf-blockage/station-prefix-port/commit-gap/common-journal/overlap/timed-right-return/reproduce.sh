#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?path to earlier live-amendment stage}" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
while IFS="$(printf '\t')" read -r path hash; do
 test "$(git hash-object "$base/$path")" = "$hash"
done < "$here/REUSE.tsv"
mkdir -p "$scratch"/engine "$scratch"/results
cp "$base"/new/native_helpers.py "$base"/new/effect_actor.py "$base"/interval/scope_source.py "$base"/interval/scope_writer.py "$scratch"/engine/
cp "$here"/replay.py "$here"/return_owner.py "$here"/window.py "$base"/escrow/dispatch.py "$base"/escrow/policy.py "$scratch"/engine/
sh "$base"/interval/build_cave.sh "$base"/cave "$scratch"/cave
sh "$here"/grid.sh "$scratch"/engine "$scratch"/cave "$base"/cave "$scratch"/results
python3 -B "$here"/verify.py "$scratch"/results > "$scratch"/audit
cmp "$here"/EXPECTED.jsonl "$scratch"/audit
cat "$scratch"/audit
