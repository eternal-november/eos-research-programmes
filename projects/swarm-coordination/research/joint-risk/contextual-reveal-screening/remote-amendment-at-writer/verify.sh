#!/bin/bash
set -euo pipefail
h=$(cd "$(dirname "$0")";pwd)
g=$(cd "${2:-$h/../overlap-certificate/native_gate}";pwd)
w=$(cd "${3:-$h/../live-amendment-at-writer}";pwd)
up=$(cd "$1";pwd)
cold=$(mktemp -d)
trap 'rm -r "$cold"' EXIT
mkdir "$cold/radio" "$cold/gate"
while IFS=$'\t' read -r f repo ref path blob;do
    test "$(git hash-object "$up/$f")" = "$blob"
    cp "$up/$f" "$cold/radio/$f"
done < "$h/RADIO_PINS.tsv"
test "$(git hash-object "$up/prepare.py")" = '78f84d83edd30db4aa23bd8842672f7524a88918'
cp "$h/transport.cpp" "$cold/radio/"
(cd "$cold/radio"; python3 -B extract.py; python3 -B pose-extract.py; python3 -B "$up/prepare.py"
 g++ -std=c++17 -O2 -Wno-return-type -I . transport.cpp -o transport)
while IFS=$'\t' read -r f blob path;do
    test "$(git hash-object "$g/$f")" = "$blob"
    cp "$g/$f" "$cold/gate/$f"
done < "$g/PINS.tsv"
cp "$w/"{live_replay.py,scope_writer.py} "$cold/gate/"
cp "$h/remote_replay.py" "$cold/gate/"
cd "$cold/gate"
patch --output=worker_scoped.py worker.py "$w/writer.patch"
diff "$h/EXPECTED.json" <(python3 -B remote_replay.py)
