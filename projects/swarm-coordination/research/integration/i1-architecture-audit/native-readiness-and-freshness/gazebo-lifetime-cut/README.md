# Gazebo capture evidence and entity lifetime

Run sh replay.sh, comparing stdout against EXPECTED.txt. Python 3 and a
C++17 g++ are required. Retrieve INPUTS.tsv dependencies unchanged into
this directory. Runner Step, View operations, ECM lifecycle/StateMap
operations, broadcaster PostUpdate/PoseUpdate/deletion, and prior SubT
ingress/dispatch are selected pinned native function bodies. Their harness
uses serial update, component/graph/message/transport/RF stand-ins. No full
Gazebo or radio run, concurrency, transport delay, physics, or hardware is
claimed. Component content in StateMap is fixed and equal across matched
runs, allowing isolation of its native remove flag and entity list.

Lifetime.lean checks the exact limited inference from capture-time life
and retirement-free intervals under a fixed incarnation. See TeX for
comparison against source-local admission, whole-update coverage and lease.
