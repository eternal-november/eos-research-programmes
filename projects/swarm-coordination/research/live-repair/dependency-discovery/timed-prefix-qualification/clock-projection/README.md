# Exact retirement of a clock bridge

Run `sh replay.sh /path/to/radio-inputs /path/to/actuator-inputs` with C++17, Python 3, SQLite and Git. The two manifests describe each exact upstream source input by repository, path and blob hash. Output should match EXPECTED.txt. Clock_Closure.lean checks under Lean 4.36.0 and Mathlib.

The physical integer clocks in the model have fixed unit rate and offset. Radio delivery ticks are a serialized sharing/accounting fixture; the communication test does not measure real simultaneity, oscillator drift or expiry accuracy.
