# Contextual continuation profiles on pinned native warehouse handoffs

The predeclared typed tests compute residual sections and compare
their attained images and reflection against actual archived
native rows. Rerun the exact source extraction if desired:

    bash native.sh > rebuilt.jsonl
    cmp rebuilt.jsonl RECORDS.jsonl
    python3 -B profiles.py RECORDS.jsonl | cmp - EXPECTED.txt

Full source fixtures are in Space. Additional comparator uses the
local C API of libz3 4.13.3.0; it is deliberately not the criterion
for whether the contextual organization is scientifically useful.

    python3 -B comparator/compare.py | cmp - comparator/EXPECTED.txt
