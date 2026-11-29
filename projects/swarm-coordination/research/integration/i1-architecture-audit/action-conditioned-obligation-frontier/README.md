# Recovery that activates a new duty

This slice interprets the existing residual decoder criterion (#975) at
the ARIAC action-conditioned continuation. It is a native method extraction,
not an independently selected transfer, deployment, or positive I1 advance.

Inputs:
- NIST ARIAC 2024.5.0 commit 1fafeddf892454da41543a7958298649b2378bcf:
  ariac_plugins/src/task_manager_plugin.cpp (blob 4b6bc2cea406d4813145d9f565318a4ebe345be8);
  ariac_sensors/src/ariac_camera_plugin.cpp (blob 6813b084f9d45cb173f5796c08541eb20180a7ff).
  Copy those exact files to this directory by basename.
- The actual entry.jsonl produced by the clean source-writer comparison in
  #1104 using the #1103 source bundle. Do not pair rows from unrelated runs.
- For Lean reuse concatenate the exact Residual_Invariant.lean from #975
  (blob 74ea4f851e74025a3d515b55eb36585bbf358da1) before Reuse.lean.
  Kernel.lean is separately checkable.

Source check (Linux, Git, Python 3, C++17):
    
    python3 Extract.py
    g++ -O2 -std=c++17 replay.cpp -o source-test
    ./source-test > source-cuts.txt
    python3 -B verify.py source-cuts.txt path/to/entry.jsonl
    g++ -O2 -std=c++17 one_shot.cpp -o one-shot
    ./one-shot

The output lines of these two checks match the checked-in expectations.
The fixture supplies explicit source record inputs. Flags and stand-in
images are not physical observations. Source subscription, commit, and
one-use admission are audited separately from completed motion or service.
