# Semantic Synthesis Explorations

How can categorical semantics guide the construction of executable controllers from a world description and one specification that may already contain authored procedures?

Start with the [Semantic Synthesis Research Contract v0.3.1](contracts/Semantic_Synthesis_Research_Contract_v0_3_1.tex) ([v0.3](contracts/Semantic_Synthesis_Research_Contract_v0_3.tex)). This exploratory project is separate from [Swarm coordination](../swarm-coordination/).

## Results

- [What can a component forget about a shared controller?](research/Shared_Policy_Boundaries.tex) For finite serial stochastic modules and a single expected terminal score, a joint boundary summary can discard private policy names, but it must retain shared bindings. Includes a proof, counterexamples to coarser summaries, and an exact linear representation for bounded-width scopes with an obstruction at unbounded width.
