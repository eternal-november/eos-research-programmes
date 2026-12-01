#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
source=$(cd "${1:?pass staged strategic-source cycle}" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for d in swarm-risk-strategic-source swarm-i1-isolated-transfer swarm-i1-joined-source swarm-reactive-scope; do
 cp -a "$source/$d" "$w/$d"
done
cd "$w"
while IFS="$(printf '\t')" read -r file sha; do
 test "$(git hash-object "$file")" = "$sha"
done < "$here/REUSE.tsv"
sh "$w/swarm-reactive-scope/build.sh" "$w/swarm-i1-joined-source"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 SOURCE_JOBS="${SOURCE_JOBS:-6}"
python3 -B "$here/native.py" "$w/swarm-reactive-scope/runtime" "$w/swarm-risk-strategic-source" > "$w/native"
test "$(sha256sum "$w/native" | cut -d ' ' -f1)" = "$(cat "$here/NATIVE.sha")"
python3 -B "$here/bounds.py" "$w/native" > "$w/summary"
cmp "$here/EXPECTED.txt" "$w/summary"
cat "$w/summary"
