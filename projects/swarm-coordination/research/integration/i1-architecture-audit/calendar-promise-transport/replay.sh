#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object prior_release.py)" = "735b40c7410b1e4b29d7d3ef1b8d087c7665ce69"
export OPENBLAS_NUM_THREADS=1
got=$({ python3 -B verify.py; python3 -B live.py; })
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
