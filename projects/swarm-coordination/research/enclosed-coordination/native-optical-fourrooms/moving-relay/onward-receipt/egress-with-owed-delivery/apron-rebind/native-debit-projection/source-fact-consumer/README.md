# Independent source-fact consumer for the pinned I2 development mission

The #1210 native debit adapter is composed here with an evaluator-only
stream of actual physical stops, gauge observations, the source-held
report, authority change, authorized offer, and actual radio events.
A separate consumer computes the result vector without case labels or
precomputed success flags. It uses the source manifest for this existing
fixture. Its output is compared to the original mission ledgers. Scope,
law, and trust boundary are detailed in Mission_Facts.tex.

Run sh reproduce.sh using Python 3, NumPy, Git, and a C++17 compiler
with the exact auxiliary files identified in PINS.tsv. This is evaluator
development, not an acceptance freeze, independent geometry or new
controller. The instrumentation does not change actual local inputs.
