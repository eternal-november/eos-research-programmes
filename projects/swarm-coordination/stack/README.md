# Swarm stack: bounded simulator reference

Start here to run the integrated recovery path. **This is a reference
build for two declared simulator profiles, not a deployed swarm or a
completed I1 acceptance.** [Research experiments](../research/) remain
available as experiments and source evidence. Passing those experiments
does not enable another feature in this build.

## Run

Extract the pinned portable bundle and, from its root, run:

```sh
sh stack/run.sh source-stage
```

The `stack` directory is the versioned source. The adjacent
`source-stage` comes with the portable bundle; a Git checkout on its
own deliberately does not vendor the native source inputs. A
`STAGE.sha256` check rejects changed or missing inputs before the
build. The runner builds the same pinned robot and broker sources
used in the research fixtures. Requirements: Linux, Python 3.10+
with NumPy and SciPy, Git, a C++17 compiler, and standard shell tools.
No network access is used by the runner once the sources are staged.

## What actually runs together

```text
qualified local evidence    -> durable role -> shared finite continuation kernel
                                  |                      |
                       exact declared profile         request / hold
                                  |                      |
                native delivered events <- source-specific verifier and effect writer
```

- **Kernel** (`kernel.py`): given the admitted worlds and what the
  current actor can actually observe in each, choose a continuation
  lawful in every world that still looks the same. For optional
  preparations, check the observations remaining *after* each
  candidate action. An exhaustive same-information implementation
  is the reference. Endpoint names, byte encodings and fault labels
  do not appear in the kernel.
- **Role** (`dispatcher.py`): persist the profile, cut, and typed
  observation locally, then resolve them after restart. Lost installation and
  observation replies can be retried exactly; a conflicting record or
  profile is refused. A decision
  to request an effect is not execution. The native effect owner
  still checks current scope and commits or refuses using its own
  evidence. The running role does not read another owner's journal.
- **Profiles and adapters** (`profiles.py`, `interfaces.py`,
  `adapters/`): declare the authorized alternatives and charge
  budget, and translate the pinned local transport at the boundary.
  In the cave, the credential is a terminal absence at the old
  receiver. In the warehouse it is a commissioned read-only request
  for a station outcome. Identical original byte tags do not make
  them interchangeable. The pinned local source supplies the
  underlying transfer, journal, motion, radio and physical checks;
  the adapter does not replace them or infer qualifications from an
  arbitrary packet.

## Supported mission slice

| Profile | Installed role's next step | Verified existing service |
| --- | --- | --- |
| Cave return after original retirement | Request exact custody at a qualified fallback | Actual surface delivery, prior work and diagnostics, and egress |
| Warehouse repair after a lost station response | Request the exact station rank from a qualified local source | Already landed items are retained; native suffix delivers the rest |

The build covers a fixed protected port, an authorized transfer
(including lost transfer), a separate optional-report receiver, and
a protected third port, within the declared source schedules. Boundary
tests hold on a late, expired, wrong-source or wrong-kind proof when
no other choice is established. The native audit checks entire trace
digests against the pinned controls, not just completion flags.

Not part of this entry point: the brake profile, other stopped or
degraded missions, arbitrary fault compositions, autonomous hardware
or topology discovery, unbounded live synthesis, and inventory-wide
acceptance. New profiles require a producer/consumer check, not just
a new scenario string. See [the scope and seam](BOUNDARY.md) before
adding one.
