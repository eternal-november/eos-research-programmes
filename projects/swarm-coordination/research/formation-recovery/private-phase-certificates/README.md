# Continuous formation certificates with private observations

[Model, exact finite reduction, and replay boundaries](Product_Phase_Certificates.tex).
The exact [known-world corridor method](../wide-corridor-bounds/exact-continuous/README.md) shortens
a safe trajectory inside each convex cell. This directory composes
that method with agent-specific information constraints at fixed
physical observation cuts. First form compatible cells, then shorten
the joint trajectory without changing shared times or exposing
another robot's private observation.

Run `sh reproduce.sh` (Python 3, NumPy and SciPy with HiGHS for the
route audit; the other checks use only exact Python fractions).
There is no measured radio timing, hardware, arbitrary-information
synthesis, runtime advantage, or independent mission claim. In
particular the time and contents of each observation are inputs,
not predictions of an observation that may be acquired by moving.
