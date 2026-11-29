# A common cut for three actual source suppliers

This is a small overlay for the prior installed comparison, not a copied
vendor tree. The portable replay bundle, with the exact prior inputs, pinned
upstream source routes and this overlay already installed, is indexed in the
[swarm research evidence Space](https://chatgpt.com/space/page_f5a09a52f6b881919b10d91ecf2caa80)
at SHA-256 d6195039141d197df51a80f5d0082deb754344b979aaa8b28bc36f3979454365.
From that extracted root compare bash result/run-all.sh against the included
EXPECTED-coverage.jsonl and run bash result/run-controls.sh. The archive
has the same outcome records as the 495-case baseline. Use the existing 15
paired change controls to check the new cut-level distinctions.

To apply only these sources, extract the same Space's prior paired coverage
run with a conventional rendezvous assembly (SHA-256
213b730865cd5a6e4ebda57d3e84ba9d965743cbf65d3665569d804060ccfaf5).
Verify that its result/joint.py Git blob is 4f39e272ac425de1b165b734a9d79c1b3cba76c8. Copy the four
overlay scripts from this directory into that result directory and run
python3 -B result/wire_assembly.py exactly once before running the tests.
Review the TeX for the admitted source boundary. No portable authentication
or performance advance is asserted.
