#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
{ python3 -B audit.py; python3 -B selective.py; } > got.txt
diff -u EXPECTED.txt got.txt
