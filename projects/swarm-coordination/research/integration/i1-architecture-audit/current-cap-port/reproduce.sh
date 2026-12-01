#!/bin/sh
set -eu
cd "$(dirname "$0")"
envdir=$(CDPATH= cd -- "$1" && pwd)
common=$(CDPATH= cd -- "$2" && pwd)
rail=$(CDPATH= cd -- "$3" && pwd)
test "$(git hash-object "$envdir/radio_io.py")" = e626d0d5fb17d4d348c9e33a6e8b14d9de05b3be
test "$(git hash-object "$envdir/native.cpp")" = fc8496e1e6ffa447367fd4535593b92d95e2b11d
test "$(git hash-object "$envdir/build.sh")" = 5e8606815c560d79196d41f2c1cc3f86ccdf8b19
test "$(git hash-object "$envdir/PINS.tsv")" = addccedf22097ec62aa8fb3605260bb0a0b15499
test "$(git hash-object "$rail/rail.cpp")" = f23ff2b29c54eb174bbf67da4042d205ac6225d0
test "$(git hash-object "$common/core.py")" = 687bf1250c6725992b6de696d0781d7948b4a89e
test "$(git hash-object "$common/live_amendment.py")" = 367da7dd90ec969a1ff740ecfe467effd574e20c
test "$(git hash-object "$common/runtime.py")" = 23ef691f944fa1c06faaae060ccccee46e17c699
test "$(git hash-object "$common/stack.py")" = 20d63940c0bbb72bb8bdbc6d90c152a5b218f24f
sh "$envdir/build.sh"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp risk_port.py "$d"
sed 's/if(k==4)std::cout<<"cut "/std::cout<<"cut "/' "$rail/rail.cpp" > "$d/rail.cpp"
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror "$d/rail.cpp" -o "$d/rail"
python3 -B "$d/risk_port.py" "$envdir" "$common" > "$d/actual"
cmp expected.txt "$d/actual"
cat "$d/actual"
