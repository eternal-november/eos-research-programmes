# Effect-local context binding

Fetch every row in `INPUTS.tsv` from its repository, revision and path into `source/` under the first-column name. Then run `sh replay.sh`. This checks the exact input blob contents before executing. See the TeX note for the assumptions and `EXPECTED.txt` for the scoped result.
