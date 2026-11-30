# Qualified pairwise risk and live exposure revision

A single interval of failure under a shared clock can make
pairwise risk summaries exact. A repair can break that
sufficiency, require a different tree, or preserve the same
tree even when the intervals fragment. This fixture checks
the actual relay windows and applies versioned source
qualifications. It also distinguishes a new prospective
risk cap from a cap that still covers a paid earlier attempt.

See `Cohort_Tree.tex`. Restore the exact source dependencies
listed in the TSVs, then run `sh reproduce.sh`.
