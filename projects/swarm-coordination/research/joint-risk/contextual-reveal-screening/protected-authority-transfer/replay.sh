#!/bin/bash
set -euo pipefail
h=$(cd "$(dirname "$0")";pwd)
cd "$h"
while IFS=$'\t' read -r f repo ref path sha;do
  test "$(git hash-object "$f")" = "$sha"
done < INPUTS.tsv
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir/radio" "$dir/gate"
cp up/* "$dir/radio"
cp effective_transport.cpp "$dir/radio/"
(cd "$dir/radio"; python3 -B extract.py; python3 -B pose-extract.py; python3 -B prepare.py
 g++ -std=c++17 -O2 -Wno-return-type -I . effective_transport.cpp -o effective_transport)
cp gate/* "$dir/gate"
cp effective.py authority.py authority_case.py writer/live_replay.py "$dir/gate/"
patch --output="$dir/gate/worker_scoped.py" gate/worker.py writer/writer.patch
patch --output="$dir/gate/scope_writer.py" writer/scope_writer.py scope.patch
patch --output="$dir/gate/handoff_check.py" effective_check.py handoff_probe.patch
diff "$h/EXPECTED.json" <(cd "$dir/gate"; python3 -B handoff_check.py)
cat "$h/EXPECTED.json"
