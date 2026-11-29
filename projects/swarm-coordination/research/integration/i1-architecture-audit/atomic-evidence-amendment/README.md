# Check amendment and evidence deletion as one transaction

Fetch the INPUTS.tsv file and verify its Git blob. Concatenate Residual_Invariant.lean and Amendment_Check.lean (with a newline between) and check the result with Lean 4.36.0 and Mathlib. Amendment_Check.lean is the checked supplement, not a standalone Lean module. The finite accepted/rejected examples are proved by evaluation. See the TeX note for the commit, port and source boundaries.
