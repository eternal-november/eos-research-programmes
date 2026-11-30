#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
python3 -B verify_attachment.py > "$work/audit"
diff -u AUDIT_RESULTS.txt "$work/audit"
cat "$work/audit"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < INSTALL_PINS.tsv
cp bounded_envelope.py "$work"
cd "$work"
export PYTHONPATH="$work"
export OPENBLAS_NUM_THREADS=1
cp check_install.py braking/
(cp yard/rejoin.cpp yard/prepare_rejoin.py yard/owner_end.cc yard/old_event.cc yard/radio/)
(cd yard && python3 -B adapt_cascade.py authority && python3 -B extend_tail.py &&
 cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B ../adapt_cascade.py radio)
(cd braking && python3 -B prepare.py && python3 -B ../insert_ports.py brake)
python3 -B ports.py
python3 -B bounded_envelope.py "$work" > envelope
diff -u "$here/ENVELOPE_RESULTS.txt" envelope
cat envelope
