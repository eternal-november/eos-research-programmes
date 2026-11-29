# Exact carried admission information before a future cap

Run `sh replay.sh /path/to/native-radio-inputs` with C++17, Python 3 and Git. RADIO_INPUTS.tsv pins source byte hashes; EXPECTED.txt is the verified output. Risk_Profiles.lean uses Lean 4.36 and Mathlib.

Rows are indexed by native capacity, export format, lost calibration packet and lost export packet. In each history row the four sensor symbols are generated under the stipulated common-mode laws; transport itself does not estimate those laws. The report contains exact rational failure and service scores, not Monte Carlo estimates.
