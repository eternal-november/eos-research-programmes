# Stochastic recurrent maintenance in physical time

Synthesizes an operator for the supplied local guarded recurrent laws and
fixed cyclic route. The route, hidden evolving states, timer semantics,
observed clock and admitted service calls are not learned or redesigned.
The executable has to be safe on the whole native support and achieve
each site's almost-sure lower bound on qualifying commits per elapsed
physical time. A mean across installation populations is not the
acceptance criterion.

[The proof](Stochastic_Physical_Service_Rates.tex) gives exact controlled
transport for a joint marked law, class-wise physical rate verification,
and a distinct occupation-measure result for a fully informed adverse
scheduler who chooses before the draw. The executable implements fully
resolved positive finite rational conditional rows, not that adverse
scheduler extension. Finite-memory completeness is only for the declared
deterministic observation-memory grammar, not a claim about all POMDPs,
or even all memory sizes. The run horizon remains unbounded.

[The stochastic law](law.mjs) decorates the actual original-law first
events with a supplied conditional joint row. A selector reads part of
the normalized pre-cut, including actual input, route position, local
mode, physical residual time or periodic phase, as needed. An atom names
a specific native effect and successor by its finite descriptor. Explicit
rows must cover all distinct native alternatives bijectively with
positive total mass exactly one; only an otherwise-unweighted single
transition has implicit unit mass. No numerical time discretization or
joint transition table is authored by this layer, no unmatched native
outcome is silently removed, and source probabilities never become a
controller observation.

[Search](synthesis.mjs) builds a callback-to-callback semi-Markov summary
that retains joint probabilities, elapsed duration, actual observations,
and the count of actual qualifying commits. It assigns actions from
native grants and bounded controller memory on reachable delivered
histories. [The gate](checker.mjs) checks the same emitted instructions
on the independently reconstructed primitive original-law chain using
absolute event times, not the summary or a search result. It verifies
sure physical safety, no zero-duration support cycle, and exact
stationary balances for every reachable bottom class. Installation
refuses a stale or invalid certificate before exposing an indefinite
weighted reference driver. Its optional explicit support choice is a
diagnostic, not a fairness or probability proof.

Run from the repository root:

    node projects/semantic-synthesis-explorations/prototype/stochastic-recurring-maintenance/check.mjs

The conformance families cover source-derived conditional distributions
of evolving hidden state and delivery, multiple recurrent classes with
the same service count per event but different physical durations,
and changing only observed timing to change which timer is safe. A
positive rate with probabilistic retries also passes while the sure
recurrence checker finds a supported starving cycle.
They compare callback and native results against exact analytic rates,
show how a favorable population mean masks a bad recurrent class,
and reject an incomplete probability row or a forged class witness
rather than dispatch. The bounded driver traces confirm the interface;
the native balance and support checks establish the unbounded claim.
