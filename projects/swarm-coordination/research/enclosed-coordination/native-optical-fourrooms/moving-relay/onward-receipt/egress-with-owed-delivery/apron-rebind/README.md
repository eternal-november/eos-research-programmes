# Relay apron rebind after durable custody

Development successor to PR #1208. After the relay accepts the exact
inspection payload, its own source may retire the original phase-zero
upload grant and authorize a different receiver at the phase-one gauge
apron. The independent gauge notice now shares the replacement receiver.
One installed inspector image still certifies both safe returns and an
authorized upload attempt. A blocked upload remains owed in the relay's
ledger; nobody claims remote confirmation from a reverse custody ACK.
The direct reachability comparator has the same local evidence and
physical/menu constraints.

Read Apron_Rebind.tex for the law, source/authorization boundary,
discriminator, and exclusions. PINS.tsv lists the exact required dependency
files. Run sh reproduce.sh with Python 3, NumPy, Git and a C++17 compiler.
