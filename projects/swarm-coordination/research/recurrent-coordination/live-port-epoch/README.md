# Stage a live port epoch cutover without dropping the old jobs

[Exact dense boundary, path synthesis and scope](Live_Port_Epoch.tex).
Run `sh reproduce.sh` after restoring `paced_source.py` from
[SOURCE.tsv](SOURCE.tsv). Checked fixed and live-cutover models share
the original paced FIFO transfer primitive. A port swap can satisfy
both steady configurations yet fail in the mixed interval. With a
fixed cut window this subclass has exact bounded synthesis; a dense
swap corridor requires rollout skew growing with length. Ordinary
difference constraints tie. This is a restricted moonshot result.
