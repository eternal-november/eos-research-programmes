#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B check_source.py
python3 -B extract_radio.py
g++ -std=c++17 -O2 -Wall -Wextra shim.cpp -o shim
g++ -std=c++17 -O2 -Wno-return-type charge.cpp -o charge
(./shim; python3 -B profile.py) | cmp EXPECTED.txt -
