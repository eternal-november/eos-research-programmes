# Remote authority and the native gate writer

Run `bash verify.sh RADIO_REFERENCE [GATE_REFERENCE [WRITER_REFERENCE]]`.
The radio inputs are pinned in RADIO_PINS.tsv; include the prepare.py from
PR #697 in the same supplied directory. The two optional paths default to
the existing repository studies. All comparisons are scoped source replays,
not full Gazebo or physical trials. The compact portable backup includes all
required reference inputs.
