# When is a recovery reserve reusable after an owner changes?

A current negative does not release a live exercise. A definitive source-side retirement can release it, but the new issuer needs an actual, timely receipt. When the incumbent can profitably keep the old option, lawful retirement is not automatically accepted. The simulated minimum reserve rises when that holder has already sunk effort. If silence triggers the high offer, that policy can even make withholding a truthful cheap certificate profitable.

Read the [source and accounting law](supplied/Succession_Reserve.tex), [enacted consent comparison](voluntary/Voluntary_Succession.tex), and [scope of the disclosure mechanism](disclosure/Information_And_Consent.tex). A separately authorized preparer can supply the class without the incumbent's veto, but only if its own and the receiver's radio windows have room. This is a scoped civil comparison; all credits are simulated, and matched direct controls tie. No full R5/I1 or independent acceptance is claimed.

## Reproduce

Use the [reactive survey's pinned native sources and staging instructions](../../integration/i1-architecture-audit/joined-recovery-traversal/reactive-survey/README.md) at [its immutable revision](https://github.com/eternal-november/eos-research-programmes/tree/353f9bc361e5a5b15abcf454606442d814349092/projects/swarm-coordination/research/integration/i1-architecture-audit/joined-recovery-traversal/reactive-survey). Keep that revision's `build.sh` in a directory named `swarm-reactive-scope` alongside these three case directories. Stage the earlier isolated source and comparison files as described in the linked instructions. Build and compare each case separately:

```sh
sh supplied/reproduce.sh /path/to/staged-joined-source
SUCC_JOBS=4 sh voluntary/reproduce.sh /path/to/staged-joined-source
sh disclosure/reproduce.sh /path/to/staged-joined-source
```

The commands run 144 paired reserve cases, 180 paired voluntary cases (plus two indifference controls), and 36 paired disclosure histories (plus one forced-revelation control). There are also 4,410 exact finite comparisons of the voluntary threshold. Requires Python and C++17. Each requirements projection is regenerated from a small independently defined table, not by replaying the candidate.
