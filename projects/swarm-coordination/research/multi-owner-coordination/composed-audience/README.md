# Joining recipient views across role changes

[Statement, proof, exact lower bound and two developments](Audience_Amendment.tex).
A sufficient view of earlier deliveries to one audience need not survive a
later audience merge. An exact report lawful now can block a later mandatory
report, unless the early authority permits an otherwise fresh recipient.

Stage the exact PINS.tsv inputs as for the
[prior recipient replay](../rebound-recipient-view/README.md), then:

    sh build.sh
    python3 -B quotient.py | cmp quotient_expected.txt -
    python3 -B join_classes.py | cmp classes_expected.txt -
    python3 -B composed_audience.py | cmp audience_expected.txt -
    python3 -B staged_audience.py | cmp staged_expected.txt -

The pinned broker computes actual delivery and charges. Authority, closure and
observer boundaries are authored. The same-access full-view control agrees;
not an independent acceptance run or empirical privacy guarantee.
