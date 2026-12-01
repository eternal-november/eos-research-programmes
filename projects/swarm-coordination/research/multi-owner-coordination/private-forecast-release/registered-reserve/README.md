# Registered calibration reserve under private receipt duties

Stage the immutable files named in `RESERVE_PINS.tsv` and run
`sh reproduce_forecast_reserve.sh <staging-directory>`. The closed
archive includes the staged inputs. The entry point validates the
Git blob digests, rebuilds the original broker, executes the role-local
mounts, and compares the exact expected outcomes. See
[Forecast_Trial_Reserve.tex](Forecast_Trial_Reserve.tex) for the
statistical and scheduling assumptions.
