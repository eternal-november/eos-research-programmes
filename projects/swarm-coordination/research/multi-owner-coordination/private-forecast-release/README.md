# Limited-trust finite forecast qualification

Stage the immutable files named in `PRIVATE_PINS.tsv` and run
`sh reproduce_private_forecast.sh <staging-directory>`. The closed archive
contains the required inputs. The entry point verifies pinned Git blobs,
builds the native broker, and replays the matched views and actuations.
See [Private_Forecast_Release.tex](Private_Forecast_Release.tex) for the
named privacy projection and the release law.
