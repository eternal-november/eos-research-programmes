#!/bin/sh
set -eu
cd "$(dirname "$0")"
got=$(OPENBLAS_NUM_THREADS=1 python3 -B check.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
