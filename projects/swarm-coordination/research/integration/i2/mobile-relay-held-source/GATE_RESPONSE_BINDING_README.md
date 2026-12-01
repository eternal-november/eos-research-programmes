# Rebind before consuming a forecast

[Law, producer qualifications and controls](Gate_Response_Binding.tex).
Run `sh reproduce_gate_response_binding.sh`. The companion first
checks the unchanged #1324 replay, then reconstructs the response
projection algebraically and checks plant-installation, held receipt,
mixed-binding splice, and carry behavior in the simulator. The active
plant law used to actually move the gate is read by the source
inside its effect scope; the forecast consumer sees current
certificate values rather than the plant row. The controller
retains the no-arm service path when proof is missing.

This version demonstrates one trusted simulated source. A changed
row or a recalled grant may be outside that envelope in other
systems. An arithmetic feasibility pass is not an attestation of
measurement provenance, and no independent acceptance is implied.
