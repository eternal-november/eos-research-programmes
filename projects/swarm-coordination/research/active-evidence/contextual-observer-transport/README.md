# Qualified clock observer at the original effect port

Run `sh verify.sh` with Python 3 and Git. The Python entry point materializes
the byte-pinned #892 gate subprocess twice, compares the original raw query and
the transactional observer at every distinct original gate cut, and exercises
the observer interface's refusal on absent or mis-scoped evidence. See the TeX
for the law proved in Lean and scope of the check. No new fault class, RF run,
end-to-end mission, blind transfer, or timing benchmark is claimed.

Reconstruction: verify the inputs first. In the original `bridge.py`,
`gate_setup` creates the clock tables before promotion, and the native bridge
and echo callbacks are the only trusted writers. In `worker.py`, the exact
keyed receipt is checked before creating a new effect. The overlay changes
only schema wiring and the bounded observer read in those paths.
`verify.py` imports the original pinned clock arithmetic and the gate
worker harness, then interposes at the already qualified records, rather
than implying it exercised the outside sources in the native driver.
Review the callback qualification and finite clock model again before
extending to another supplier. An unqualified context may not borrow the
same numeric interval from another era.
