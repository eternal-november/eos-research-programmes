# Deployment law changes during a forecast cohort

Place the pinned input blobs from `REGIME_PINS.tsv` in the stated local
layout and run `sh reproduce_regime.sh <staging-directory>`. The cold
archive includes those inputs. The launcher rebuilds the pinned broker
and compares the exact-law and paired runtime replay output.
See [Forecast_Regime_Cut.tex](Forecast_Regime_Cut.tex) for scope.
