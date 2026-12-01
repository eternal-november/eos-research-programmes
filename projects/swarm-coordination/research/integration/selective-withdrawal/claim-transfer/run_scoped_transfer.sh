#!/bin/sh
set -eu
this=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
base=$(CDPATH= cd -- "$1" && pwd)
cave=$(CDPATH= cd -- "$2" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for file in SOURCE.tsv fixture.cpp receiver.py extract.py validator.upstream acceptance.upstream stitcher.upstream; do
    cp "$base/$file" "$d/$file"
done
cp "$this/accepted_extension.cpp" "$this/durable_scope.py" "$d"
cd "$d"
test "$(git hash-object fixture.cpp)" = bd782cfe9b9798a6948e6697e29fdb040d357d05
test "$(git hash-object receiver.py)" = be62ee669c6194af7c75f35107ae58736b36a547
python3 -B extract.py
sed -e 's/int main(){/int pinned_receiver_fixture(){/' -e '$i\ return 0;' fixture.cpp > original.inc
"${CXX:-g++}" -std=c++17 -Wall -Wextra -Werror accepted_extension.cpp -o accepted_extension
{ ./accepted_extension; python3 -B durable_scope.py "$cave"; } > replay.txt
cmp "$this/SCOPED_TRANSFER_EXPECTED.txt" replay.txt
cat replay.txt
