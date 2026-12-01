# Recipient history after a role rebind

[Exact view criterion, service bound and replay scope](Recipient_View.tex).
Truthful reports that are separately lawful can disclose a protected fact when a
later role amendment makes the same principal receive both. A qualified record
of finalized non-delivery recovers service in exactly the empty-view cases.
Silence or an out-of-scope qualification is not that record.

Reproduce by staging the broker input files at the paths and Git blob hashes
in `PINS.tsv`, then:

    sh build.sh
    python3 -B replay.py | cmp expected.txt -

`native.cpp` executes the pinned broker logic with fixture endpoints. The
authorization, protected-view boundary and one-attempt rule are modeled. The
same-input direct controller is replayed for every case. No privacy claim
outside the declared views, no independent mission and no I1 closure.
