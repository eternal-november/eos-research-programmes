#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sh build.sh
PYTHONPATH=.:prepared-deployment python3 -B induced-effect/exercise.py > got-response.txt
diff -u induced-effect/EXPECTED.txt got-response.txt
