# A connectivity repair that must keep a live formation duty

The runnable DEA-DR-k component is from the authors' HeRoLab repository. It
is **not** the earlier full HeRo swarm stack. This control stays in its
connected-input regime: a three-robot path becomes a 2-vertex-connected
triangle. The comparison adds an independently scored old fixed-site duty,
then checks whether the original plan still works. A full-information
competent extension (joint LP) also gets both constraints.

Start with Connection_and_Hold.tex. The exact author source is intentionally
not copied here; retrieve `DEA_DR_k.py` from
[the pinned author repository](https://github.com/herolab-uga/distributed-fast-connectivity-restroration/blob/dc81b72f6e924a95c01cdbe119287fe7a4b27253/DEA_DR_k.py).
The runner rejects any different Git blob. It requires NumPy, Pandas,
Matplotlib, SciPy, NetworkX (normal), g++, Git and the Box2D source identified
by the transitive BOX_PINS.tsv in the [pinned previous rail fixture](https://github.com/eternal-november/eos-research-programmes/blob/a4454ed51bba61f151b0d87aff5e9a7cfbc1edab/projects/swarm-coordination/research/formation-recovery/coupled-greatest-envelope/PARENT_PINS.tsv).
Populate `source/box2d` and `source/BOX_PINS.tsv` next to this directory's
scripts. Then run `sh reproduce.sh /path/to/DEA_DR_k.py`.
`EXACT_SMALL_GRAPH=1` opts into the included cut-enumerating replacement for
the small graph operations if NetworkX is unavailable. That mode was executed
in the development environment. Normal mode additionally checks the replacement
against NetworkX over all 74 labeled undirected simple graphs on 2–4 nodes;
that mode was not run in this environment. No altered author source is used.
