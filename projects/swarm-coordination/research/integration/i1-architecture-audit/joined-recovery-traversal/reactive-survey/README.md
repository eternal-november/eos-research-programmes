# Can an isolated survey react after it has started moving?

A persistent onboard process starts with the same safe prefix in both admissible panel placements and later receives the actual source ray. It changes direction from a common staging position. Waiting at the first waypoint misses one branch on a cut-3 cue; staging preserves both at cut 3. The exact common-motion frontier rules out a uniform cut-4 guarantee in this six-cut model. Earlier custody, gate, physical visit and report delivery remain distinct.

See the [statement and limits](Reactive_Survey.tex). Ordinary per-tick selection and the published COPS and MOSAIC fragments with the same staging adapter agree. No independent transfer or comparative advancement is claimed.

## Replay

Stage the two source directories using the [joined and comparator manifests from the isolated survey](../isolated-survey/README.md), at the pinned [isolated survey revision](https://github.com/eternal-november/eos-research-programmes/tree/76500ee90bba2ed68d1e311cdbb98a078b972434/projects/swarm-coordination/research/integration/i1-architecture-audit/joined-recovery-traversal/isolated-survey). In the replay layout, put the staged comparator and isolated-survey scripts in a sibling directory named `swarm-i1-isolated-transfer`, and pass the path to the staged joined source directory:

```sh
REACTIVE_JOBS=4 sh reproduce.sh /path/to/staged-joined-source
```

The command builds the pinned native sources, verifies the exact staging frontier, and runs 80 cases across three arms plus the wait diagnostic. The [requirements fixture](EXPECTED.jsonl) can be regenerated with `python3 -B expected.py` independently of the run. Requires Git, C++17, Python, NumPy and SciPy.
