# Forecast production inside the effect-port timeline

Stage the immutable files named in `JOINED_CALIBRATION_PINS.tsv` and run
`sh reproduce_joined_calibration.sh <staging-directory>`. The cold
archive supplies the staged inputs. The launcher validates the Git blob
hashes, builds the existing native broker, installs the named
observation ports around the pinned gate procedure, and checks the
complete expected replay output. Python, SQLite, Git and C++17 are
required. See [Joined_Calibration.tex](Joined_Calibration.tex) for
comparison scope and statistical assumptions.
