#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sh build.sh
PYTHONPATH=.:prepared-deployment:induced-effect python3 -B scoped-probe/check.py > got-scoped.txt
diff -u scoped-probe/EXPECTED.txt got-scoped.txt
