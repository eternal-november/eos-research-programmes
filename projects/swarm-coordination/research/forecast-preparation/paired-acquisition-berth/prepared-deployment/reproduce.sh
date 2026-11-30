#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sh build.sh
PYTHONPATH=. python3 -B prepared-deployment/pilot.py > got-deploy.txt
diff -u prepared-deployment/EXPECTED.txt got-deploy.txt
