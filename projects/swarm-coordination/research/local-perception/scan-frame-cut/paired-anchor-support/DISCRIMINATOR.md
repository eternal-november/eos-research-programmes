R1/L2 pivot after #1069/#1070: making perception evidence sufficient
across a frame revision, not another reserve table. Source Nav2 #537
uses source stamp and target now over a fixed frame; successful lookup
does not promise the underlying gauge stayed fixed. Carry only lawful
colocated identity-paired anchors at both relevant cuts. Use an explicitly
bounded-error rigid transform law, test exact directional occupancy
confirmation against direct geometric optimization. Two matched
landmarks can constrain translation differently from an independent
heading plus inflated position radius; selected control needs one
safe halfspace and an actual ready action, not necessarily full pose.
If using pinned callback, distinguish point-emitter identity, transform
lookup, native timing and mocked calibration error. No field proof,
standalone SLAM, independent selection or unsupported sensor promises.
