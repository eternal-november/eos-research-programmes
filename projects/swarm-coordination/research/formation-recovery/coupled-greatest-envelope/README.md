# Joint trajectories under a monotone allowance

Can two individually best paths be combined when their rails are shared?
Not in general. Difference constraints instead give a greatest jointly
feasible profile, which supports the declared monotone held allowance.
See Joint_Envelope.tex. Restore source/ with PARENT_PINS.tsv and
its transitive pins, then run sh reproduce.sh.

Late_Waypoint.tex adds one live waypoint insertion rather than a held prefix
cap. Run sh reproduce_increment.sh to check the exact update and native
counterpart read versus full recomputation.
