# Exact native feasibility for two old duties over one sender

Civil pinned replay and exact earliest/latest representatives for two
named deliveries with current eligibility and only a frozen prior debit.

    bash replay.sh up | cmp - EXPECTED.txt

Space holds pinned inputs. Lean 4.28 with Mathlib checks ExtremePair.lean.
