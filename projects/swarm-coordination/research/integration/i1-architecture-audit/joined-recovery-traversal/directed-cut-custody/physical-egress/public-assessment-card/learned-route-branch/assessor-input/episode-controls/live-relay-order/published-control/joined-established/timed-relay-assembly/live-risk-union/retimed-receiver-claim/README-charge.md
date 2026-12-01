# Risk-qualified relay with an independently retimed older receipt

Stage the exact files listed in `RISK_CHARGE_PINS.tsv` and run
`sh reproduce_risk_charge.sh <staging-directory>`. The archive has
the pinned source layout. The script validates it, builds the actual
native broker, recovery and baseline components, and compares the
joined realized outcome against the saved trace rows.
Requires Python, NumPy, SciPy, SQLite, Git, and C++17.
See [Joint_Risk_And_Receiver_Capacity.tex](Joint_Risk_And_Receiver_Capacity.tex).
