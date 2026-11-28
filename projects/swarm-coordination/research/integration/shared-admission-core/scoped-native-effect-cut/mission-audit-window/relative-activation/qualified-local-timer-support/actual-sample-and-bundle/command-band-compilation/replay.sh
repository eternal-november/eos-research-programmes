#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256 >&2
python3 -B check.py
