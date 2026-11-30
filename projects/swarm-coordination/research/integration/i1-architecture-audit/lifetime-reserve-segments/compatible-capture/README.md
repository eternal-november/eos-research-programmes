# Compatible capture contexts and a live shared reserve

The algebra composes two serial reserve summaries only across
source-qualified compatible pairs. In the joined replay, owners initially
use the same physical capture. Rebinding the second owner to a fresh
cut can invalidate the earlier shared proof even before any second
debit has been sent.

See `Source_Coupling.tex` for the exact composition and the
scope of the stronger local-read alternative. Restore the exact
source dependencies listed in the TSVs and run `sh reproduce.sh`.
The sample and radio adapters are simulators, not a field or
independent contract validation.
