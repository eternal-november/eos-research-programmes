# Compare contact scheduling before the current effect check

[Exact upstream scope, resource adapter, and joined result](Published_Schedule_Boundary.tex).
Uses the pinned NASA [MOSAIC source](https://github.com/nasa/MOSAIC/blob/af396ec450bd9f6f95fc5c603e13964035e05cd6/schedulers/mosaic_schedulers/schedulers/tv_milp/MOSAICSolver.py)
and the existing [cave endpoint fixture](../mobile-relay-held-source/ENDPOINT_AUTHORITY_README.md).

Retrieve that source file unmodified and restore the pinned cave
source tree. Run:

```sh
sh reproduce.sh "$UNMODIFIED_MOSAIC_FILE" "$CAVE_SOURCE"
```

The expected upstream blob is `0d8cb66df991db3134339779c0d8c6440cbc127d`.
The wrapper checks that blob and the exact exercised cave transitive
pins. Python 3 with NumPy and SciPy/HiGHS, Git and C++17 are required.
This extracts and runs the upstream model setup on a separate
linear adapter. It does not install or run the stock MOSAIC solver.
No field system, external service, or live robot is contacted.
